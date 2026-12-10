#!/usr/bin/env python3
"""CAS Truth Gate for Ramanujan's Lost Notebook formalization catalog.

Verifies JSON catalog entries using:
  1. Fast exact truncated Puiseux/Laurent power-series arithmetic over Q up to O(q^N).
  2. High-precision (50-digit) mpmath numerical fallback at 5 points |q| < 0.25
     for radicals / irrational constants / analytic expressions.
  3. Modular congruence verification (domain == "congruence", congruence_mod == M).

Built-in primitives (available in sympy_lhs / sympy_rhs with variable `q` or `x`):
  qpoch(a, q_arg, k), qpoch_inf(a, q_pow), G(z), H(z), chi(z), f_neg(z),
  phi(z), psi(z), p_gen(z), tau_gen(z), f_theta(a, b),
  P(z)/E2(z), Q(z)/E4(z), R(z)/E6(z), dissect(series, m, r), sqrt(z), Rational(a, b).
"""

from __future__ import annotations

import argparse
import ast
import glob
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple, Union

import mpmath as mp
import sympy as sp

REQUIRED_FIELDS = (
    "id",
    "book_page",
    "pdf_index",
    "section",
    "raw_latex",
    "sympy_lhs",
    "sympy_rhs",
    "domain",
    "tier",
    "transcription_source",
    "notes",
)

NUMERIC_TEST_POINTS = [
    mp.mpf("0.05"),
    mp.mpf("0.11"),
    mp.mpf("0.16"),
    mp.mpf("0.20"),
    mp.mpf("0.23"),
]


class ExactSeriesUnsupported(Exception):
    """Raised when an expression requires mpmath numerical fallback."""


def _lcm(a: int, b: int) -> int:
    return math.lcm(a, b)


def _is_rational_square(val: Fraction) -> Optional[Fraction]:
    if val < 0:
        return None
    if val == 0:
        return Fraction(0)
    rn = math.isqrt(val.numerator)
    rd = math.isqrt(val.denominator)
    if rn * rn == val.numerator and rd * rd == val.denominator:
        return Fraction(rn, rd)
    return None


class QSeries:
    """Exact truncated Puiseux/Laurent series over Q: sum_{e < prec} c_e * q^e + O(q^prec)."""

    __slots__ = ("terms", "prec")

    def __init__(self, terms: Dict[Fraction, Fraction], prec: Fraction):
        self.prec = Fraction(prec)
        self.terms: Dict[Fraction, Fraction] = {
            Fraction(e): Fraction(c)
            for e, c in terms.items()
            if c != 0 and Fraction(e) < self.prec
        }

    @classmethod
    def const(cls, val: Union[int, Fraction], prec: Fraction) -> "QSeries":
        f = Fraction(val)
        return cls({Fraction(0): f} if f != 0 else {}, prec)

    @classmethod
    def var(cls, prec: Fraction) -> "QSeries":
        return cls({Fraction(1): Fraction(1)}, prec)

    def _coerce(self, other: Any) -> "QSeries":
        if isinstance(other, QSeries):
            return other
        if isinstance(other, (int, Fraction)):
            return QSeries.const(other, self.prec)
        if isinstance(other, sp.Rational):
            return QSeries.const(Fraction(int(other.p), int(other.q)), self.prec)
        raise ExactSeriesUnsupported(f"Unsupported scalar type: {type(other).__name__}")

    def truncate(self, new_prec: Fraction) -> "QSeries":
        p = min(self.prec, Fraction(new_prec))
        return QSeries(self.terms, p)

    def valuation(self) -> Fraction:
        if not self.terms:
            return self.prec
        return min(self.terms.keys())

    def leading_term(self) -> Optional[Tuple[Fraction, Fraction]]:
        if not self.terms:
            return None
        e0 = min(self.terms.keys())
        return (e0, self.terms[e0])

    def __pos__(self) -> "QSeries":
        return self

    def __neg__(self) -> "QSeries":
        return QSeries({e: -c for e, c in self.terms.items()}, self.prec)

    def __add__(self, other: Any) -> "QSeries":
        o = self._coerce(other)
        p = min(self.prec, o.prec)
        out: Dict[Fraction, Fraction] = {}
        for e, c in self.terms.items():
            if e < p:
                out[e] = c
        for e, c in o.terms.items():
            if e < p:
                v = out.get(e, Fraction(0)) + c
                if v == 0:
                    out.pop(e, None)
                else:
                    out[e] = v
        return QSeries(out, p)

    def __radd__(self, other: Any) -> "QSeries":
        return self.__add__(other)

    def __sub__(self, other: Any) -> "QSeries":
        return self.__add__(-self._coerce(other))

    def __rsub__(self, other: Any) -> "QSeries":
        return self._coerce(other).__sub__(self)

    def __mul__(self, other: Any) -> "QSeries":
        o = self._coerce(other)
        if not self.terms or not o.terms:
            p = min(self.prec + o.valuation(), o.prec + self.valuation())
            return QSeries({}, p)
        v1 = self.valuation()
        v2 = o.valuation()
        p = min(self.prec + v2, o.prec + v1)

        items1 = sorted(self.terms.items())
        items2 = sorted(o.terms.items())
        out: Dict[Fraction, Fraction] = {}
        for e1, c1 in items1:
            if e1 + v2 >= p:
                break
            for e2, c2 in items2:
                e = e1 + e2
                if e >= p:
                    break
                out[e] = out.get(e, Fraction(0)) + c1 * c2
        return QSeries(out, p)

    def __rmul__(self, other: Any) -> "QSeries":
        return self.__mul__(other)

    def inverse(self) -> "QSeries":
        lt = self.leading_term()
        if lt is None:
            raise ZeroDivisionError("Cannot invert zero QSeries")
        e0, c0 = lt
        rel_prec = self.prec - e0
        if rel_prec <= 0:
            raise ExactSeriesUnsupported("Insufficient precision for series inversion")

        # Write self = c0 * q^e0 * (1 + T), where T has strictly positive exponents
        t_terms: Dict[Fraction, Fraction] = {}
        denom = 1
        for e, c in self.terms.items():
            if e == e0:
                continue
            de = e - e0
            if de < rel_prec:
                t_terms[de] = c / c0
                denom = _lcm(denom, de.denominator)

        if not t_terms:
            return QSeries({-e0: Fraction(1) / c0}, self.prec - 2 * e0)

        max_k = math.ceil(rel_prec * denom)
        t_int: List[Tuple[int, Fraction]] = sorted(
            (int(de * denom), coeff) for de, coeff in t_terms.items() if int(de * denom) < max_k
        )

        y: List[Fraction] = [Fraction(0)] * max_k
        y[0] = Fraction(1)
        for k in range(1, max_k):
            acc = Fraction(0)
            for j, tj in t_int:
                if j > k:
                    break
                acc -= tj * y[k - j]
            y[k] = acc

        inv_c0 = Fraction(1) / c0
        out_prec = self.prec - 2 * e0
        out: Dict[Fraction, Fraction] = {}
        for k, yk in enumerate(y):
            if yk != 0:
                exp = -e0 + Fraction(k, denom)
                if exp < out_prec:
                    out[exp] = yk * inv_c0
        return QSeries(out, out_prec)

    def __truediv__(self, other: Any) -> "QSeries":
        o = self._coerce(other)
        return self * o.inverse()

    def __rtruediv__(self, other: Any) -> "QSeries":
        return self._coerce(other) * self.inverse()

    def sqrt(self) -> "QSeries":
        lt = self.leading_term()
        if lt is None:
            return QSeries({}, self.prec / 2)
        e0, c0 = lt
        root_c0 = _is_rational_square(c0)
        if root_c0 is None:
            raise ExactSeriesUnsupported(
                f"Leading coefficient {c0} is not a rational square; use mpmath fallback"
            )
        rel_prec = self.prec - e0
        if rel_prec <= 0:
            raise ExactSeriesUnsupported("Insufficient precision for sqrt")

        t_terms: Dict[Fraction, Fraction] = {}
        denom = 1
        for e, c in self.terms.items():
            if e == e0:
                continue
            de = e - e0
            if de < rel_prec:
                t_terms[de] = c / c0
                denom = _lcm(denom, de.denominator)

        if not t_terms:
            return QSeries({e0 / 2: root_c0}, self.prec - e0 / 2)

        max_k = math.ceil(rel_prec * denom)
        t_map: Dict[int, Fraction] = {
            int(de * denom): coeff for de, coeff in t_terms.items() if int(de * denom) < max_k
        }
        y: List[Fraction] = [Fraction(0)] * max_k
        y[0] = Fraction(1)
        half = Fraction(1, 2)
        for k in range(1, max_k):
            conv = Fraction(0)
            for i in range(1, k):
                yi = y[i]
                if yi != 0:
                    y_ki = y[k - i]
                    if y_ki != 0:
                        conv += yi * y_ki
            y[k] = (t_map.get(k, Fraction(0)) - conv) * half

        out_prec = self.prec - e0 / 2
        out: Dict[Fraction, Fraction] = {}
        for k, yk in enumerate(y):
            if yk != 0:
                exp = e0 / 2 + Fraction(k, denom)
                if exp < out_prec:
                    out[exp] = yk * root_c0
        return QSeries(out, out_prec)

    def __pow__(self, exponent: Any) -> "QSeries":
        if isinstance(exponent, QSeries):
            if len(exponent.terms) == 0:
                return QSeries.const(1, self.prec)
            if len(exponent.terms) == 1 and Fraction(0) in exponent.terms:
                exponent = exponent.terms[Fraction(0)]
            else:
                raise ExactSeriesUnsupported("Non-constant exponent in QSeries.__pow__")

        if isinstance(exponent, int):
            exp_f = Fraction(exponent)
        elif isinstance(exponent, Fraction):
            exp_f = exponent
        elif isinstance(exponent, sp.Rational):
            exp_f = Fraction(int(exponent.p), int(exponent.q))
        else:
            raise ExactSeriesUnsupported(f"Unsupported exponent: {exponent!r}")

        if exp_f == 0:
            return QSeries.const(1, self.prec)

        if exp_f.denominator == 1:
            n = int(exp_f.numerator)
            if n < 0:
                return self.inverse() ** (-n)
            # Fast path for single monomial
            if len(self.terms) == 1:
                (e0, c0), = self.terms.items()
                return QSeries({e0 * n: c0 ** n}, self.prec + (n - 1) * e0)
            res = QSeries.const(1, self.prec + max(Fraction(0), (n - 1) * self.valuation()))
            base = self
            m = n
            while m > 0:
                if m & 1:
                    res = res * base
                m >>= 1
                if m > 0:
                    base = base * base
            return res

        # Single monomial with fractional power, e.g. q**(1/4) or (-q)**(1/2)
        if len(self.terms) == 1:
            (e0, c0), = self.terms.items()
            if c0 == 1:
                return QSeries({e0 * exp_f: Fraction(1)}, self.prec)
            if exp_f.denominator == 2:
                r = _is_rational_square(c0)
                if r is not None:
                    return QSeries({e0 * exp_f: r ** exp_f.numerator}, self.prec)
            raise ExactSeriesUnsupported(f"Monomial power ({c0}*q^{e0})**{exp_f} unsupported exactly")

        if exp_f.denominator == 2:
            return self.sqrt() ** int(exp_f.numerator)

        raise ExactSeriesUnsupported(f"Fractional power {exp_f} on non-monomial series")

    def dissect(self, m: int, r: int) -> "QSeries":
        """Extract sum_{n >= 0} [q^{m*n + r}] self * q^n."""
        m_i = int(m)
        r_i = int(r)
        if m_i <= 0:
            raise ValueError("Dissection modulus m must be positive")
        new_prec = Fraction(math.floor((self.prec - r_i + m_i - 1) / m_i))
        out: Dict[Fraction, Fraction] = {}
        for e, c in self.terms.items():
            if e.denominator == 1:
                k = int(e.numerator)
                if k >= r_i and (k - r_i) % m_i == 0:
                    n = (k - r_i) // m_i
                    if n < new_prec:
                        out[Fraction(n)] = c
        return QSeries(out, max(Fraction(0), new_prec))

    def fingerprint(self, order: int) -> str:
        items = [
            f"{e}:{c}"
            for e, c in sorted(self.terms.items())
            if e < order
        ]
        return ";".join(items)


class QSeriesContext:
    """Provides all Ramanujan q-series primitives at a fixed working precision."""

    def __init__(self, prec: int):
        self.prec = Fraction(prec)
        self.q = QSeries.var(self.prec)
        self._cache: Dict[Tuple[Any, ...], QSeries] = {}

    def _to_series(self, val: Any) -> QSeries:
        if isinstance(val, QSeries):
            return val
        if isinstance(val, (int, Fraction)):
            return QSeries.const(val, self.prec)
        raise ExactSeriesUnsupported(f"Cannot convert {type(val).__name__} to QSeries")

    def _key(self, s: QSeries) -> Tuple[Tuple[Fraction, Fraction], ...]:
        return tuple(sorted(s.terms.items()))

    def qpoch(self, a: Any, q_arg: Any, k: Any) -> QSeries:
        k_int = int(k)
        if k_int < 0:
            raise ExactSeriesUnsupported("Negative k in qpoch")
        if k_int == 0:
            return QSeries.const(1, self.prec)
        a_s = self._to_series(a)
        q_s = self._to_series(q_arg)
        one = QSeries.const(1, self.prec)
        res = one
        cur = a_s
        for _ in range(k_int):
            if cur.valuation() >= self.prec:
                break
            res = res * (one - cur)
            cur = cur * q_s
        return res

    def qpoch_inf(self, a: Any, q_pow: Any = None) -> QSeries:
        if q_pow is None:
            q_pow = a
        a_s = self._to_series(a)
        q_s = self._to_series(q_pow)
        vq = q_s.valuation()
        if vq <= 0:
            raise ExactSeriesUnsupported("qpoch_inf requires positive valuation in q_pow")

        cache_key = ("qpoch_inf", self._key(a_s), self._key(q_s))
        if cache_key in self._cache:
            return self._cache[cache_key]

        # Fast path when a and q_pow are single monomials
        if len(a_s.terms) == 1 and len(q_s.terms) == 1:
            (ea, ca), = a_s.terms.items()
            (eq, cq), = q_s.terms.items()
            # Multiply in place into a dict
            coeffs: Dict[Fraction, Fraction] = {Fraction(0): Fraction(1)}
            cur_e = ea
            cur_c = ca
            while cur_e < self.prec:
                updates: Dict[Fraction, Fraction] = {}
                for e, c in coeffs.items():
                    ne = e + cur_e
                    if ne < self.prec:
                        updates[ne] = updates.get(ne, Fraction(0)) - c * cur_c
                for ne, dc in updates.items():
                    nv = coeffs.get(ne, Fraction(0)) + dc
                    if nv == 0:
                        coeffs.pop(ne, None)
                    else:
                        coeffs[ne] = nv
                cur_e += eq
                cur_c *= cq
            res = QSeries(coeffs, self.prec)
            self._cache[cache_key] = res
            return res

        one = QSeries.const(1, self.prec)
        res = one
        cur = a_s
        while cur.valuation() < self.prec:
            res = res * (one - cur)
            cur = cur * q_s
        self._cache[cache_key] = res
        return res

    def f_neg(self, z: Any) -> QSeries:
        z_s = self._to_series(z)
        cache_key = ("f_neg", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        # Fast Euler pentagonal number theorem for monomial z = c * q^e
        if len(z_s.terms) == 1:
            (ez, cz), = z_s.terms.items()
            if ez <= 0:
                raise ExactSeriesUnsupported("f_neg requires positive valuation")
            terms: Dict[Fraction, Fraction] = {Fraction(0): Fraction(1)}
            k = 1
            while True:
                p1 = k * (3 * k - 1) // 2
                e1 = ez * p1
                if e1 >= self.prec:
                    break
                sign = Fraction(-1) if (k & 1) else Fraction(1)
                terms[e1] = sign * (cz ** p1)
                p2 = k * (3 * k + 1) // 2
                e2 = ez * p2
                if e2 < self.prec:
                    terms[e2] = sign * (cz ** p2)
                k += 1
            res = QSeries(terms, self.prec)
            self._cache[cache_key] = res
            return res
        res = self.qpoch_inf(z_s, z_s)
        self._cache[cache_key] = res
        return res

    def chi(self, z: Any) -> QSeries:
        z_s = self._to_series(z)
        return self.qpoch_inf(-z_s, z_s * z_s)

    def G(self, z: Any) -> QSeries:
        z_s = self._to_series(z)
        cache_key = ("G", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        z5 = z_s ** 5
        z4 = z_s ** 4
        res = (self.qpoch_inf(z_s, z5) * self.qpoch_inf(z4, z5)).inverse()
        self._cache[cache_key] = res
        return res

    def H(self, z: Any) -> QSeries:
        z_s = self._to_series(z)
        cache_key = ("H", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        z5 = z_s ** 5
        z2 = z_s ** 2
        z3 = z_s ** 3
        res = (self.qpoch_inf(z2, z5) * self.qpoch_inf(z3, z5)).inverse()
        self._cache[cache_key] = res
        return res

    def phi(self, z: Any) -> QSeries:
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("phi requires positive valuation")
        res = QSeries.const(1, self.prec)
        n = 1
        while vz * (n * n) < self.prec:
            res = res + 2 * (z_s ** (n * n))
            n += 1
        return res

    def psi(self, z: Any) -> QSeries:
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("psi requires positive valuation")
        res = QSeries.const(1, self.prec)
        n = 1
        while vz * (n * (n + 1) // 2) < self.prec:
            res = res + (z_s ** (n * (n + 1) // 2))
            n += 1
        return res

    def f_theta(self, a: Any, b: Any) -> QSeries:
        """Ramanujan's general theta function f(a, b) = (-a; ab)_inf (-b; ab)_inf (ab; ab)_inf."""
        a_s = self._to_series(a)
        b_s = self._to_series(b)
        ab = a_s * b_s
        return self.qpoch_inf(-a_s, ab) * self.qpoch_inf(-b_s, ab) * self.qpoch_inf(ab, ab)

    def p_gen(self, z: Any) -> QSeries:
        return self.f_neg(z).inverse()

    def tau_gen(self, z: Any) -> QSeries:
        z_s = self._to_series(z)
        return z_s * (self.f_neg(z_s) ** 24)

    def _eisenstein(self, z: Any, weight: int, coeff: int) -> QSeries:
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("Eisenstein series requires positive valuation")
        max_n = math.ceil(self.prec / vz)
        res = QSeries.const(1, self.prec)
        # Compute divisor power sums sigma_{weight-1}(n)
        pow_k = weight - 1
        sigma = [0] * (max_n + 1)
        for d in range(1, max_n + 1):
            dp = d ** pow_k
            for m in range(d, max_n + 1, d):
                sigma[m] += dp
        # Fast path if z_s is a monomial c*q^e
        if len(z_s.terms) == 1:
            (ez, cz), = z_s.terms.items()
            terms: Dict[Fraction, Fraction] = {Fraction(0): Fraction(1)}
            cur_c = cz
            for n in range(1, max_n + 1):
                exp = ez * n
                if exp >= self.prec:
                    break
                terms[exp] = Fraction(coeff * sigma[n]) * cur_c
                cur_c *= cz
            return QSeries(terms, self.prec)
        cur = z_s
        for n in range(1, max_n + 1):
            if cur.valuation() >= self.prec:
                break
            res = res + Fraction(coeff * sigma[n]) * cur
            cur = cur * z_s
        return res

    def P(self, z: Any) -> QSeries:
        return self._eisenstein(z, 2, -24)

    def Q(self, z: Any) -> QSeries:
        return self._eisenstein(z, 4, 240)

    def R(self, z: Any) -> QSeries:
        return self._eisenstein(z, 6, -504)

    def sigma_gen(self, k: Any, a: Any = 0, z: Any = None) -> QSeries:
        """sum_{n >= 1} n^a * sigma_k(n) * z^n (default z = q)."""
        k_i = int(k)
        a_i = int(a)
        z_s = self.q if z is None else self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("sigma_gen requires positive valuation in z")
        max_n = math.ceil(self.prec / vz)
        sigma = [0] * (max_n + 1)
        for d in range(1, max_n + 1):
            dp = d ** k_i
            for m in range(d, max_n + 1, d):
                sigma[m] += dp
        if len(z_s.terms) == 1:
            (ez, cz), = z_s.terms.items()
            terms: Dict[Fraction, Fraction] = {}
            cur_c = cz
            for n in range(1, max_n + 1):
                exp = ez * n
                if exp >= self.prec:
                    break
                coeff = (n ** a_i) * sigma[n]
                if coeff != 0:
                    terms[exp] = Fraction(coeff) * cur_c
                cur_c *= cz
            return QSeries(terms, self.prec)
        res = QSeries.const(0, self.prec)
        cur = z_s
        for n in range(1, max_n + 1):
            if cur.valuation() >= self.prec:
                break
            coeff = (n ** a_i) * sigma[n]
            if coeff != 0:
                res = res + Fraction(coeff) * cur
            cur = cur * z_s
        return res

    def qderiv(self, s: Any) -> QSeries:
        """q * d/dq (s) = sum_e e * c_e * q^e."""
        s_s = self._to_series(s)
        terms = {e: e * c for e, c in s_s.terms.items() if e != 0}
        return QSeries(terms, s_s.prec)

    def legendre_lambert(self, p: Any, k: Any = 1, den_pow: Any = 1, z: Any = None) -> QSeries:
        """sum_{n >= 1} (n/p) * n^k * f_{den_pow}(z^n), where f_d(u) = sum_{m >= 1} m^{d-1} u^m.

        den_pow=1: u/(1-u), den_pow=2: u/(1-u)^2, den_pow=3: u(1+u)/(1-u)^3.
        """
        p_i = int(p)
        k_i = int(k)
        d_i = int(den_pow)
        if d_i < 1:
            raise ValueError("den_pow in legendre_lambert must be >= 1")
        z_s = self.q if z is None else self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("legendre_lambert requires positive valuation in z")
        max_n = math.ceil(self.prec / vz)
        coeffs = [0] * (max_n + 1)
        for n in range(1, max_n + 1):
            leg = int(sp.jacobi_symbol(n, p_i))
            if leg == 0:
                continue
            nk = leg * (n ** k_i)
            for m in range(1, max_n // n + 1):
                coeffs[n * m] += nk * (m ** (d_i - 1))
        if len(z_s.terms) == 1:
            (ez, cz), = z_s.terms.items()
            terms: Dict[Fraction, Fraction] = {}
            cur_c = cz
            for n in range(1, max_n + 1):
                exp = ez * n
                if exp >= self.prec:
                    break
                if coeffs[n] != 0:
                    terms[exp] = Fraction(coeffs[n]) * cur_c
                cur_c *= cz
            return QSeries(terms, self.prec)
        res = QSeries.const(0, self.prec)
        cur = z_s
        for n in range(1, max_n + 1):
            if cur.valuation() >= self.prec:
                break
            if coeffs[n] != 0:
                res = res + Fraction(coeffs[n]) * cur
            cur = cur * z_s
        return res

    def dissect(self, s: Any, m: Any, r: Any) -> QSeries:
        return self._to_series(s).dissect(int(m), int(r))

    def sqrt(self, val: Any) -> QSeries:
        if isinstance(val, QSeries):
            return val.sqrt()
        r = _is_rational_square(Fraction(val))
        if r is None:
            raise ExactSeriesUnsupported(f"sqrt({val}) is irrational; use mpmath fallback")
        return QSeries.const(r, self.prec)

    def env(self) -> Dict[str, Any]:
        return {
            "q": self.q,
            "x": self.q,
            "qpoch": self.qpoch,
            "qpoch_inf": self.qpoch_inf,
            "G": self.G,
            "H": self.H,
            "chi": self.chi,
            "f_neg": self.f_neg,
            "phi": self.phi,
            "psi": self.psi,
            "f_theta": self.f_theta,
            "p_gen": self.p_gen,
            "tau_gen": self.tau_gen,
            "P": self.P,
            "E2": self.P,
            "Q": self.Q,
            "E4": self.Q,
            "R": self.R,
            "E6": self.R,
            "sigma_gen": self.sigma_gen,
            "qderiv": self.qderiv,
            "legendre_lambert": self.legendre_lambert,
            "dissect": self.dissect,
            "sqrt": self.sqrt,
            "Rational": Fraction,
        }


class MpmathContext:
    """High-precision numerical evaluator (65 dps) for |q| < 0.25."""

    def __init__(self, q_val: mp.mpf):
        self.q = mp.mpf(q_val)
        self.eps = mp.mpf("1e-62")

    def qpoch(self, a: Any, q_arg: Any, k: Any) -> mp.mpf:
        k_int = int(round(float(k)))
        res = mp.mpf(1)
        cur = mp.mpf(a)
        qv = mp.mpf(q_arg)
        for _ in range(k_int):
            res *= 1 - cur
            cur *= qv
        return res

    def qpoch_inf(self, a: Any, q_pow: Any = None) -> mp.mpf:
        if q_pow is None:
            q_pow = a
        cur = mp.mpf(a)
        qv = mp.mpf(q_pow)
        if abs(qv) >= 1:
            raise ValueError(f"mpmath qpoch_inf requires |q_pow| < 1, got {qv}")
        res = mp.mpf(1)
        for _ in range(20000):
            if abs(cur) < self.eps:
                break
            res *= 1 - cur
            cur *= qv
        return res

    def f_neg(self, z: Any) -> mp.mpf:
        return self.qpoch_inf(z, z)

    def chi(self, z: Any) -> mp.mpf:
        zv = mp.mpf(z)
        return self.qpoch_inf(-zv, zv * zv)

    def G(self, z: Any) -> mp.mpf:
        zv = mp.mpf(z)
        z5 = zv ** 5
        return 1 / (self.qpoch_inf(zv, z5) * self.qpoch_inf(zv ** 4, z5))

    def H(self, z: Any) -> mp.mpf:
        zv = mp.mpf(z)
        z5 = zv ** 5
        return 1 / (self.qpoch_inf(zv ** 2, z5) * self.qpoch_inf(zv ** 3, z5))

    def phi(self, z: Any) -> mp.mpf:
        zv = mp.mpf(z)
        s = mp.mpf(1)
        n = 1
        while True:
            t = 2 * (zv ** (n * n))
            if abs(t) < self.eps:
                break
            s += t
            n += 1
        return s

    def psi(self, z: Any) -> mp.mpf:
        zv = mp.mpf(z)
        s = mp.mpf(1)
        n = 1
        while True:
            t = zv ** (n * (n + 1) // 2)
            if abs(t) < self.eps:
                break
            s += t
            n += 1
        return s

    def f_theta(self, a: Any, b: Any) -> mp.mpf:
        av = mp.mpf(a)
        bv = mp.mpf(b)
        ab = av * bv
        return self.qpoch_inf(-av, ab) * self.qpoch_inf(-bv, ab) * self.qpoch_inf(ab, ab)

    def p_gen(self, z: Any) -> mp.mpf:
        return 1 / self.f_neg(z)

    def tau_gen(self, z: Any) -> mp.mpf:
        zv = mp.mpf(z)
        return zv * (self.f_neg(zv) ** 24)

    def _eisenstein(self, z: Any, weight: int, coeff: int) -> mp.mpf:
        zv = mp.mpf(z)
        pow_k = weight - 1
        s = mp.mpf(1)
        n = 1
        while True:
            qn = zv ** n
            term = coeff * (n ** pow_k) * qn / (1 - qn)
            if abs(term) < self.eps:
                break
            s += term
            n += 1
        return s

    def P(self, z: Any) -> mp.mpf:
        return self._eisenstein(z, 2, -24)

    def Q(self, z: Any) -> mp.mpf:
        return self._eisenstein(z, 4, 240)

    def R(self, z: Any) -> mp.mpf:
        return self._eisenstein(z, 6, -504)

    def env(self) -> Dict[str, Any]:
        return {
            "q": self.q,
            "x": self.q,
            "qpoch": self.qpoch,
            "qpoch_inf": self.qpoch_inf,
            "G": self.G,
            "H": self.H,
            "chi": self.chi,
            "f_neg": self.f_neg,
            "phi": self.phi,
            "psi": self.psi,
            "f_theta": self.f_theta,
            "p_gen": self.p_gen,
            "tau_gen": self.tau_gen,
            "P": self.P,
            "E2": self.P,
            "Q": self.Q,
            "E4": self.Q,
            "R": self.R,
            "E6": self.R,
            "sqrt": mp.sqrt,
            "Rational": lambda a, b: mp.mpf(a) / mp.mpf(b),
        }


def _safe_eval_ast(node: ast.AST, env: Dict[str, Any], num_ctor: Any) -> Any:
    if isinstance(node, ast.Expression):
        return _safe_eval_ast(node.body, env, num_ctor)
    if isinstance(node, ast.Constant):
        if isinstance(node.value, (int, float)):
            return num_ctor(node.value)
        raise ValueError(f"Disallowed constant: {node.value!r}")
    if isinstance(node, ast.Name):
        if node.id in env:
            return env[node.id]
        raise NameError(f"Unknown identifier in expression: {node.id!r}")
    if isinstance(node, ast.UnaryOp):
        operand = _safe_eval_ast(node.operand, env, num_ctor)
        if isinstance(node.op, ast.UAdd):
            return +operand
        if isinstance(node.op, ast.USub):
            return -operand
        raise ValueError(f"Unsupported unary op: {type(node.op).__name__}")
    if isinstance(node, ast.BinOp):
        left = _safe_eval_ast(node.left, env, num_ctor)
        right = _safe_eval_ast(node.right, env, num_ctor)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Div):
            return left / right
        if isinstance(node.op, ast.Pow):
            return left ** right
        raise ValueError(f"Unsupported binary op: {type(node.op).__name__}")
    if isinstance(node, ast.Call):
        if not isinstance(node.func, ast.Name) or node.func.id not in env:
            raise ValueError(f"Disallowed function call: {ast.dump(node.func)}")
        func = env[node.func.id]
        args = [_safe_eval_ast(a, env, num_ctor) for a in node.args]
        kwargs = {kw.arg: _safe_eval_ast(kw.value, env, num_ctor) for kw in node.keywords}
        return func(*args, **kwargs)
    raise ValueError(f"Disallowed AST node: {type(node).__name__}")


def eval_qseries(expr_str: str, ctx: QSeriesContext) -> QSeries:
    tree = ast.parse(expr_str, mode="eval")
    val = _safe_eval_ast(tree, ctx.env(), lambda v: Fraction(v) if isinstance(v, int) else Fraction(str(v)))
    return ctx._to_series(val)


def eval_mpmath(expr_str: str, ctx: MpmathContext) -> mp.mpf:
    tree = ast.parse(expr_str, mode="eval")
    val = _safe_eval_ast(tree, ctx.env(), mp.mpf)
    return mp.mpf(val)


def _infer_dissect_scale(exprs: List[str]) -> int:
    """Inspect AST for dissect(series, m, r) calls to scale internal working order."""
    scale = 1
    for expr_str in exprs:
        try:
            tree = ast.parse(expr_str, mode="eval")
        except SyntaxError:
            continue
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id == "dissect"
                and len(node.args) >= 2
                and isinstance(node.args[1], ast.Constant)
                and isinstance(node.args[1].value, int)
                and node.args[1].value > 1
            ):
                scale = max(scale, int(node.args[1].value))
    return scale


def check_pair(
    lhs_str: str,
    rhs_str: str,
    domain: str,
    order: int,
    congruence_mod: Optional[int] = None,
    verify_numeric: bool = False,
) -> Tuple[bool, str, str, Optional[str]]:
    """Verify LHS == RHS (or LHS == RHS mod M).

    Returns (passed, method, fingerprint, discrepancy).
    """
    dom = (domain or "q_series").lower()
    dissect_scale = _infer_dissect_scale([lhs_str, rhs_str])
    base_work_order = order * dissect_scale + dissect_scale

    # Exact QSeries path (for q_series and congruence)
    if dom != "numeric":
        for pad in (12, 32, 64):
            ctx = QSeriesContext(base_work_order + pad)
            try:
                lhs_s = eval_qseries(lhs_str, ctx)
                rhs_s = eval_qseries(rhs_str, ctx)
                diff = lhs_s - rhs_s
                if diff.prec < order:
                    continue

                if dom == "congruence" or congruence_mod is not None:
                    if not congruence_mod:
                        return (False, "q_series_congruence", "", "Missing congruence_mod for congruence domain")
                    mod = int(congruence_mod)
                    bad: List[str] = []
                    for e, c in sorted(diff.terms.items()):
                        if e >= order:
                            break
                        if math.gcd(c.denominator, mod) != 1 or (c.numerator % mod) != 0:
                            bad.append(f"q^{e}: diff={c} (mod {mod} != 0)")
                            if len(bad) >= 3:
                                break
                    if bad:
                        return (False, f"q_series_congruence(mod {mod})", "", "; ".join(bad))
                    fp = f"mod={mod}|lhs={lhs_s.fingerprint(min(order, 12))}"
                    return (True, f"q_series_congruence(mod {mod})", fp, None)

                # Standard formal power / Puiseux series equality
                bad_terms = [
                    (e, c) for e, c in sorted(diff.terms.items()) if e < order and c != 0
                ]
                if bad_terms:
                    shown = "; ".join(f"q^{e}: lhs-rhs={c}" for e, c in bad_terms[:3])
                    return (False, "q_series_exact", "", shown)

                fp = lhs_s.fingerprint(min(order, 20))
                if verify_numeric and dissect_scale == 1:
                    ok_num, _, _, disc_num = _check_mpmath(lhs_str, rhs_str)
                    if not ok_num:
                        return (False, "q_series_exact+mpmath", "", f"Exact series matched O(q^{order}) but mpmath failed: {disc_num}")
                    return (True, "q_series_exact+mpmath50", fp, None)
                return (True, "q_series_exact", fp, None)

            except ExactSeriesUnsupported:
                if dom == "congruence" or dissect_scale > 1:
                    return (False, "q_series_exact", "", "Exact series unsupported for congruence/dissect expression")
                break
            except ZeroDivisionError as exc:
                return (False, "q_series_exact", "", f"ZeroDivisionError: {exc}")
        if dom == "congruence" or dissect_scale > 1:
            return (False, "q_series_exact", "", f"Insufficient series precision for order={order}")

    # mpmath 50-digit fallback at 5 points |q| < 0.25
    return _check_mpmath(lhs_str, rhs_str)


def _check_mpmath(lhs_str: str, rhs_str: str) -> Tuple[bool, str, str, Optional[str]]:
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        tol = mp.mpf("1e-50")
        fps: List[str] = []
        for qv in NUMERIC_TEST_POINTS:
            mctx = MpmathContext(qv)
            lv = eval_mpmath(lhs_str, mctx)
            rv = eval_mpmath(rhs_str, mctx)
            err = abs(lv - rv)
            scale = max(mp.mpf(1), abs(lv), abs(rv))
            if err > tol * scale:
                return (
                    False,
                    "mpmath_50digit",
                    "",
                    f"At q={mp.nstr(qv, 4)}: |lhs-rhs|={mp.nstr(err, 6)} (lhs={mp.nstr(lv, 15)}, rhs={mp.nstr(rv, 15)})",
                )
            fps.append(f"{mp.nstr(qv, 3)}:{mp.nstr(lv, 25)}")
        return (True, "mpmath_50digit", "|".join(fps), None)
    except Exception as exc:
        return (False, "mpmath_50digit", "", f"Evaluation error: {exc}")
    finally:
        mp.mp.dps = old_dps


def compute_sha256(entry: dict, order: int, method: str, fingerprint: str) -> str:
    payload = {
        "id": entry["id"],
        "book_page": entry["book_page"],
        "sympy_lhs": entry["sympy_lhs"],
        "sympy_rhs": entry["sympy_rhs"],
        "domain": entry["domain"],
        "order": order,
        "method": method,
        "fingerprint": fingerprint,
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def verify_entry(entry: dict, order: int, verify_numeric: bool = False) -> dict:
    missing = [k for k in REQUIRED_FIELDS if k not in entry]
    if missing:
        return {
            "id": entry.get("id", "<missing>"),
            "status": "OCR_RETRY",
            "method": "schema_check",
            "sha256": None,
            "discrepancy": f"Missing required fields: {missing}",
        }

    tier = entry.get("tier")
    domain = str(entry.get("domain", "q_series"))
    if tier == 3 or domain.lower() == "tier3_isolated":
        return {
            "id": entry["id"],
            "status": "TIER3_ISOLATED",
            "method": "isolated",
            "sha256": None,
            "discrepancy": None,
            "order": order,
        }

    eff_order = max(order, int(entry.get("min_order") or 0))
    congruence_mod = entry.get("congruence_mod") or entry.get("modulus")

    if entry.get("ramanujan_slip"):
        orig_ok, orig_method, _, orig_disc = check_pair(
            entry["sympy_lhs"],
            entry["sympy_rhs"],
            domain,
            eff_order,
            congruence_mod=congruence_mod,
            verify_numeric=False,
        )
        if orig_ok:
            return {
                "id": entry["id"],
                "status": "OCR_RETRY",
                "method": orig_method,
                "sha256": None,
                "discrepancy": "Marked ramanujan_slip=True, but original LHS == RHS passed!",
                "order": eff_order,
            }
        corr_lhs = entry.get("corrected_sympy_lhs")
        corr_rhs = entry.get("corrected_sympy_rhs")
        if corr_lhs is None or corr_rhs is None:
            return {
                "id": entry["id"],
                "status": "OCR_RETRY",
                "method": orig_method,
                "sha256": None,
                "discrepancy": f"Marked ramanujan_slip=True without corrected_sympy_lhs/rhs (orig diff: {orig_disc})",
                "order": eff_order,
            }
        corr_ok, corr_method, corr_fp, corr_disc = check_pair(
            corr_lhs,
            corr_rhs,
            domain,
            eff_order,
            congruence_mod=congruence_mod,
            verify_numeric=verify_numeric,
        )
        if not corr_ok:
            return {
                "id": entry["id"],
                "status": "OCR_RETRY",
                "method": corr_method,
                "sha256": None,
                "discrepancy": f"Corrected formula failed: {corr_disc}",
                "order": eff_order,
            }
        corr_entry = dict(entry, sympy_lhs=corr_lhs, sympy_rhs=corr_rhs)
        sha = compute_sha256(corr_entry, eff_order, corr_method, corr_fp)
        return {
            "id": entry["id"],
            "status": "RAMANUJAN_SLIP",
            "method": corr_method,
            "sha256": sha,
            "discrepancy": orig_disc,
            "order": eff_order,
        }

    ok, method, fp, disc = check_pair(
        entry["sympy_lhs"],
        entry["sympy_rhs"],
        domain,
        eff_order,
        congruence_mod=congruence_mod,
        verify_numeric=verify_numeric,
    )
    if ok:
        sha = compute_sha256(entry, eff_order, method, fp)
        return {
            "id": entry["id"],
            "status": "CAS_PASS",
            "method": method,
            "sha256": sha,
            "discrepancy": None,
            "order": eff_order,
        }
    return {
        "id": entry["id"],
        "status": "OCR_RETRY",
        "method": method,
        "sha256": None,
        "discrepancy": disc,
        "order": eff_order,
    }


def resolve_inputs(input_paths: List[str], run_all: bool) -> List[Path]:
    files: List[Path] = []
    if input_paths:
        for p in input_paths:
            files.append(Path(p))
    if run_all:
        repo_root = Path(__file__).resolve().parent.parent
        catalog_dir = repo_root / "catalog" / "pages"
        if catalog_dir.exists():
            files.extend(sorted(catalog_dir.glob("*.json")))
    # Deduplicate while preserving order
    seen = set()
    unique: List[Path] = []
    for f in files:
        r = f.resolve()
        if r not in seen:
            seen.add(r)
            unique.append(f)
    return unique


def main() -> int:
    parser = argparse.ArgumentParser(
        description="CAS Truth Gate for Ramanujan Lost Notebook JSON catalogs."
    )
    parser.add_argument(
        "--input",
        action="append",
        default=[],
        help="Path to a JSON catalog file (repeatable).",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Verify all JSON files in catalog/pages/*.json.",
    )
    parser.add_argument(
        "--order",
        type=int,
        default=50,
        help="Truncation order N for O(q^N) power-series verification (default: 50).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit non-zero if any entry fails with OCR_RETRY.",
    )
    parser.add_argument(
        "--verify-numeric",
        action="store_true",
        help="Also cross-check exact q-series entries with 50-digit mpmath.",
    )
    parser.add_argument(
        "--update",
        action="store_true",
        help="Stamp cas_status, cas_sha256, cas_order, cas_method back into the JSON catalog files.",
    )
    args = parser.parse_args()

    files = resolve_inputs(args.input, args.all)
    if not files:
        print("No input catalog files specified or found (use --input <path> or --all).", file=sys.stderr)
        return 2

    counts = {"CAS_PASS": 0, "RAMANUJAN_SLIP": 0, "TIER3_ISOLATED": 0, "OCR_RETRY": 0}
    total = 0

    for path in files:
        if not path.exists():
            print(f"ERROR: Catalog file not found: {path}", file=sys.stderr)
            return 2
        with path.open("r", encoding="utf-8") as fh:
            entries = json.load(fh)
        if not isinstance(entries, list):
            print(f"ERROR: {path} must contain a JSON list of entry dicts.", file=sys.stderr)
            return 2

        print(f"=== {path} ({len(entries)} entries, order={args.order}) ===")
        for entry in entries:
            total += 1
            res = verify_entry(entry, args.order, verify_numeric=args.verify_numeric)
            st = res["status"]
            counts[st] = counts.get(st, 0) + 1
            sha_short = res["sha256"][:12] if res["sha256"] else "-"
            line = f"  [{st:14s}] {res['id']:22s} ({res['method']}, sha={sha_short})"
            if res["discrepancy"]:
                line += f"  DIFF: {res['discrepancy']}"
            print(line)

            if args.update:
                entry["cas_status"] = st
                entry["cas_sha256"] = res["sha256"]
                entry["cas_order"] = res.get("order", args.order)
                entry["cas_method"] = res["method"]
                if st == "RAMANUJAN_SLIP":
                    entry["corrected_cas_status"] = "CAS_PASS"
                elif "corrected_cas_status" in entry:
                    del entry["corrected_cas_status"]
                if res["discrepancy"]:
                    entry["cas_discrepancy"] = res["discrepancy"]
                elif "cas_discrepancy" in entry:
                    del entry["cas_discrepancy"]

        if args.update:
            with path.open("w", encoding="utf-8") as fh:
                json.dump(entries, fh, indent=2, ensure_ascii=False)
                fh.write("\n")

    print(
        f"\nSUMMARY: total={total} CAS_PASS={counts['CAS_PASS']} "
        f"RAMANUJAN_SLIP={counts['RAMANUJAN_SLIP']} "
        f"TIER3_ISOLATED={counts['TIER3_ISOLATED']} "
        f"OCR_RETRY={counts['OCR_RETRY']}"
    )

    if args.strict and counts["OCR_RETRY"] > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
