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


def _is_rational_cube(val: Fraction) -> Optional[Fraction]:
    if val == 0:
        return Fraction(0)
    sgn = -1 if val < 0 else 1
    an = abs(val.numerator)
    ad = val.denominator
    rn = round(an ** (1.0 / 3.0))
    while (rn + 1) ** 3 <= an:
        rn += 1
    while rn > 0 and rn ** 3 > an:
        rn -= 1
    rd = round(ad ** (1.0 / 3.0))
    while (rd + 1) ** 3 <= ad:
        rd += 1
    while rd > 0 and rd ** 3 > ad:
        rd -= 1
    if rn ** 3 == an and rd ** 3 == ad:
        return Fraction(sgn * rn, rd)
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

    def cbrt(self) -> "QSeries":
        lt = self.leading_term()
        if lt is None:
            return QSeries({}, self.prec / 3)
        e0, c0 = lt
        root_c0 = _is_rational_cube(c0)
        if root_c0 is None:
            raise ExactSeriesUnsupported(
                f"Leading coefficient {c0} is not a rational cube; use mpmath fallback"
            )
        rel_prec = self.prec - e0
        if rel_prec <= 0:
            raise ExactSeriesUnsupported("Insufficient precision for cbrt")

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
            return QSeries({e0 / 3: root_c0}, self.prec - 2 * e0 / 3)

        max_k = math.ceil(rel_prec * denom)
        t_map: Dict[int, Fraction] = {
            int(de * denom): coeff for de, coeff in t_terms.items() if int(de * denom) < max_k
        }
        y: List[Fraction] = [Fraction(0)] * max_k
        y2: List[Fraction] = [Fraction(0)] * max_k
        y[0] = Fraction(1)
        y2[0] = Fraction(1)
        third = Fraction(1, 3)
        for k in range(1, max_k):
            conv3 = Fraction(0)
            for i in range(1, k):
                yi = y[i]
                if yi != 0 and y2[k - i] != 0:
                    conv3 += yi * y2[k - i]
            conv2 = Fraction(0)
            for j in range(1, k):
                yj = y[j]
                if yj != 0 and y[k - j] != 0:
                    conv2 += yj * y[k - j]
            yk = (t_map.get(k, Fraction(0)) - conv2 - conv3) * third
            y[k] = yk
            y2[k] = 2 * yk + conv2

        out_prec = self.prec - 2 * e0 / 3
        out: Dict[Fraction, Fraction] = {}
        for k, yk in enumerate(y):
            if yk != 0:
                exp = e0 / 3 + Fraction(k, denom)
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

        if exp_f.denominator == 3:
            return self.cbrt() ** int(exp_f.numerator)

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

    # ------------------------------------------------------------------
    # Wave 2B: Exact formal q-continued fractions & false theta series
    # ------------------------------------------------------------------

    def qcf_eval(self, a_terms: Any, b_terms: Any) -> QSeries:
        """Finite-depth continued fraction a_0 / (b_0 + a_1 / (b_1 + ... + a_{m-1}/b_{m-1}))."""
        if not isinstance(a_terms, (list, tuple)) or not isinstance(b_terms, (list, tuple)):
            raise ValueError("qcf_eval expects list/tuple arguments (a_terms, b_terms)")
        if len(a_terms) == 0 or len(a_terms) != len(b_terms):
            raise ValueError("qcf_eval requires equal-length non-empty a_terms and b_terms")
        a_s = [self._to_series(x) for x in a_terms]
        b_s = [self._to_series(x) for x in b_terms]
        c = b_s[-1]
        for k in range(len(a_s) - 1, 0, -1):
            c = b_s[k - 1] + a_s[k] / c
        return a_s[0] / c

    def _qcf_from_numerators(self, a_list: List[QSeries]) -> QSeries:
        """Evaluate 1 / (1 + a_1 / (1 + a_2 / ... + a_M / 1)) via backward convergents."""
        one = QSeries.const(1, self.prec)
        c = one
        for k in range(len(a_list) - 1, -1, -1):
            c = one + a_list[k] / c
        return c.inverse()

    def qcf_rr(self, z: Any) -> QSeries:
        """Normalized Rogers-Ramanujan CF: 1 / (1 + z / (1 + z^2 / (1 + z^3 / ...)))."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("qcf_rr requires positive valuation in z")
        cache_key = ("qcf_rr", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        m = 1
        while vz * (m + 1) * (m + 2) // 2 < self.prec + 2:
            m += 1
        one = QSeries.const(1, self.prec)
        c = one
        for k in range(m, 0, -1):
            c = one + (z_s ** k) / c
        res = c.inverse()
        self._cache[cache_key] = res
        return res

    def qcf_cubic(self, z: Any) -> QSeries:
        """Normalized Ramanujan cubic CF: 1 / (1 + (z+z^2) / (1 + (z^2+z^4) / ...))."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("qcf_cubic requires positive valuation in z")
        cache_key = ("qcf_cubic", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        m = 1
        while vz * (m + 1) * (m + 2) // 2 < self.prec + 2:
            m += 1
        one = QSeries.const(1, self.prec)
        c = one
        for k in range(m, 0, -1):
            zk = z_s ** k
            c = one + (zk + zk * zk) / c
        res = c.inverse()
        self._cache[cache_key] = res
        return res

    def qcf_gg(self, z: Any) -> QSeries:
        """Normalized Ramanujan-Gollnitz-Gordon CF: 1 / (1 + z + z^2 / (1 + z^3 + z^4 / ...))."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("qcf_gg requires positive valuation in z")
        cache_key = ("qcf_gg", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        m = 1
        while vz * m * (m + 1) < self.prec + 2 or vz * (2 * m + 1) < self.prec + 2:
            m += 1
        one = QSeries.const(1, self.prec)
        c = one + (z_s ** (2 * m + 1))
        for k in range(m, 0, -1):
            c = one + (z_s ** (2 * k - 1)) + (z_s ** (2 * k)) / c
        res = c.inverse()
        self._cache[cache_key] = res
        return res

    def qcf_p44(self, a: Any, b: Any, z: Any) -> QSeries:
        """Book p. 44 master CF: odd k -> z^(2k) + a*z^k; even k -> z^(2k) + b*z^k."""
        a_s = self._to_series(a)
        b_s = self._to_series(b)
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("qcf_p44 requires positive valuation in z")
        cache_key = ("qcf_p44", self._key(a_s), self._key(b_s), self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        nums: List[QSeries] = []
        cum_v = Fraction(0)
        k = 1
        while cum_v < self.prec + 2:
            zk = z_s ** k
            ak = zk * zk + (a_s if (k & 1) else b_s) * zk
            if not ak.terms:
                break
            vk = ak.valuation()
            if vk <= 0:
                raise ExactSeriesUnsupported(f"qcf_p44 numerator at k={k} has non-positive valuation {vk}")
            nums.append(ak)
            cum_v += vk
            k += 1
        res = self._qcf_from_numerators(nums)
        self._cache[cache_key] = res
        return res

    def qcf_alt(self, a: Any, b: Any, z: Any) -> QSeries:
        """Book p. 42/54 alternating CF: 1 / (1 + a*z / (1 + b*z / (1 + a*z^2 / (1 + b*z^2 / ...))))."""
        a_s = self._to_series(a)
        b_s = self._to_series(b)
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("qcf_alt requires positive valuation in z")
        cache_key = ("qcf_alt", self._key(a_s), self._key(b_s), self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        nums: List[QSeries] = []
        cum_v = Fraction(0)
        k = 1
        while cum_v < self.prec + 2:
            j = (k + 1) // 2
            ak = (a_s if (k & 1) else b_s) * (z_s ** j)
            if not ak.terms:
                break
            vk = ak.valuation()
            if vk <= 0:
                raise ExactSeriesUnsupported(f"qcf_alt numerator at k={k} has non-positive valuation {vk}")
            nums.append(ak)
            cum_v += vk
            k += 1
        res = self._qcf_from_numerators(nums)
        self._cache[cache_key] = res
        return res

    def qcf_eisenstein(self, a: Any, b: Any, z: Any) -> QSeries:
        """Book p. 43/44 Eisenstein-Heine CF: odd k -> a*z^k; even k -> a*z^k + b*z^(k/2)."""
        a_s = self._to_series(a)
        b_s = self._to_series(b)
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("qcf_eisenstein requires positive valuation in z")
        cache_key = ("qcf_eisenstein", self._key(a_s), self._key(b_s), self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        nums: List[QSeries] = []
        cum_v = Fraction(0)
        k = 1
        while cum_v < self.prec + 2:
            if k & 1:
                ak = a_s * (z_s ** k)
            else:
                ak = a_s * (z_s ** k) + b_s * (z_s ** (k // 2))
            if not ak.terms:
                break
            vk = ak.valuation()
            if vk <= 0:
                raise ExactSeriesUnsupported(
                    f"qcf_eisenstein numerator at k={k} has non-positive valuation {vk}"
                )
            nums.append(ak)
            cum_v += vk
            k += 1
        res = self._qcf_from_numerators(nums)
        self._cache[cache_key] = res
        return res

    def false_theta(self, a: Any, b: Any) -> QSeries:
        """Rogers false theta function: sum_{n>=0} a^(n(n+1)/2) b^(n(n-1)/2) - sum_{n>=1} a^(n(n-1)/2) b^(n(n+1)/2)."""
        a_s = self._to_series(a)
        b_s = self._to_series(b)
        va = a_s.valuation()
        vb = b_s.valuation()
        if va + vb <= 0:
            raise ExactSeriesUnsupported("false_theta requires v(a) + v(b) > 0")
        res = QSeries.const(1, self.prec)
        n = 1
        while True:
            t1 = n * (n + 1) // 2
            t2 = n * (n - 1) // 2
            v_pos = va * t1 + vb * t2
            v_neg = va * t2 + vb * t1
            if v_pos >= self.prec and v_neg >= self.prec:
                break
            if v_pos < self.prec:
                res = res + (a_s ** t1) * (b_s ** t2)
            if v_neg < self.prec:
                res = res - (a_s ** t2) * (b_s ** t1)
            n += 1
        return res

    # ------------------------------------------------------------------
    # Wave 2A: Basic hypergeometric, Appell-Lerch, and Mock Theta functions
    # ------------------------------------------------------------------

    def _parse_poch_params(self, params: Any, q_base: QSeries) -> List[Tuple[QSeries, QSeries]]:
        if not isinstance(params, (list, tuple)):
            raise ValueError("qhyper parameter lists must be lists or tuples")
        out: List[Tuple[QSeries, QSeries]] = []
        for item in params:
            if isinstance(item, (list, tuple)) and len(item) == 2:
                out.append((self._to_series(item[0]), self._to_series(item[1])))
            else:
                out.append((self._to_series(item), q_base))
        return out

    def qhyper(self, a_list: Any, b_list: Any, q_base: Any, z: Any, w: Any = 1) -> QSeries:
        """Generic basic hypergeometric series:
        sum_{n>=0} [prod (a_i; q_i)_n / prod (b_j; r_j)_n] * z^n * w^(n(n-1)/2).
        Elements of a_list/b_list are either `val` (using q_base) or `(val, base)`.
        """
        qb = self._to_series(q_base)
        z_s = self._to_series(z)
        w_s = self._to_series(w)
        vz = z_s.valuation()
        vw = w_s.valuation()
        if vw < 0 or (vw == 0 and vz <= 0):
            raise ExactSeriesUnsupported("qhyper requires w valuation > 0 or (w val == 0 and z val > 0)")
        a_pairs = self._parse_poch_params(a_list, qb)
        b_pairs = self._parse_poch_params(b_list, qb)
        one = QSeries.const(1, self.prec)
        res = one
        num = one
        den = one
        cur_pow = one
        cur_w = one
        a_cur = [p[0] for p in a_pairs]
        b_cur = [p[0] for p in b_pairs]
        n = 0
        while True:
            cur_pow = cur_pow * z_s * cur_w
            cur_w = cur_w * w_s
            for i, (_, qi) in enumerate(a_pairs):
                num = num * (one - a_cur[i])
                a_cur[i] = a_cur[i] * qi
            for j, (_, rj) in enumerate(b_pairs):
                den = den * (one - b_cur[j])
                b_cur[j] = b_cur[j] * rj
            n += 1
            if not num.terms:
                break
            if cur_pow.valuation() + num.valuation() - den.valuation() >= self.prec:
                break
            res = res + cur_pow * num / den
        return res

    def appell_sum(
        self, c_quad: Any, c_lin: Any, a_den: Any, b_den: Any, z: Any = None, sgn: Any = 1
    ) -> QSeries:
        """Bilateral Appell-Lerch / Lambert sum:
        sum_{n=-inf}^{inf} sgn^n * z^(c_quad*n(n-1)/2 + c_lin*n) / (1 - a_den * z^(b_den*n)).
        """
        cq = int(c_quad)
        cl = int(c_lin)
        bd = int(b_den)
        sg = int(sgn)
        if cq <= 0 or bd <= 0:
            raise ValueError("appell_sum requires c_quad > 0 and b_den > 0")
        z_s = self.q if z is None else self._to_series(z)
        a_s = self._to_series(a_den)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("appell_sum requires positive valuation in z")
        one = QSeries.const(1, self.prec)
        # n = 0 term
        res = (one - a_s).inverse()
        # n >= 1 terms
        n = 1
        while True:
            exp_p = cq * n * (n - 1) // 2 + cl * n
            if vz * exp_p >= self.prec:
                break
            sign_f = Fraction(-1) if (sg < 0 and (n & 1)) else Fraction(1)
            den_p = one - a_s * (z_s ** (bd * n))
            res = res + sign_f * (z_s ** exp_p) / den_p
            n += 1
        # n = -m (m >= 1): z^(cq*m(m+1)/2 - cl*m) / (1 - a * z^(-bd*m))
        #                = -a^{-1} * z^(cq*m(m+1)/2 + (bd - cl)*m) / (1 - a^{-1} * z^(bd*m))
        inv_a = a_s.inverse()
        va_inv = inv_a.valuation()
        m = 1
        while True:
            exp_m = cq * m * (m + 1) // 2 + (bd - cl) * m
            if va_inv + vz * exp_m >= self.prec:
                break
            sign_f = Fraction(-1) if (sg < 0 and (m & 1)) else Fraction(1)
            den_m = one - inv_a * (z_s ** (bd * m))
            res = res - sign_f * inv_a * (z_s ** exp_m) / den_m
            m += 1
        return res

    def omega_diff(self, fn: Any, z: Any, shift: Any = 0) -> QSeries:
        """Exact cube-root-of-unity difference:
        (w^shift * fn(w * z) - w^(2*shift) * fn(w^2 * z)) / (w - w^2),
        where w = exp(2*pi*i/3) and z is a monomial c * q^e with e > 0.
        """
        if not callable(fn):
            raise ValueError("omega_diff first argument must be a callable q-series primitive")
        z_s = self._to_series(z)
        if len(z_s.terms) != 1:
            raise ExactSeriesUnsupported("omega_diff requires monomial z = c * q^e")
        (ez, cz), = z_s.terms.items()
        if ez <= 0:
            raise ExactSeriesUnsupported("omega_diff requires positive valuation in z")
        s_i = int(shift)
        if ez >= 1:
            base_series = fn(self.q)
        else:
            sub_prec = math.ceil(self.prec / ez) + 4
            sub_ctx = QSeriesContext(sub_prec)
            sub_fn = getattr(sub_ctx, fn.__name__)
            base_series = sub_fn(sub_ctx.q)
        out: Dict[Fraction, Fraction] = {}
        for e, coeff in base_series.terms.items():
            if e.denominator != 1:
                raise ExactSeriesUnsupported("omega_diff requires integer-exponent base series")
            n = int(e.numerator)
            ne = ez * n
            if ne >= self.prec:
                continue
            r = (n + s_i) % 3
            if r == 1:
                out[ne] = coeff * (cz ** n)
            elif r == 2:
                out[ne] = -coeff * (cz ** n)
        return QSeries(out, self.prec)

    # --- 3rd-order mock theta functions (Last Letter pp. 129-130 & Watson/LN pp. 15, 17, 31) ---

    def f3(self, z: Any) -> QSeries:
        """3rd-order f(q) = sum_{n>=0} q^(n^2) / (-q; q)_n^2."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("f3 requires positive valuation")
        cache_key = ("f3", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            f = one + (z_s ** n)
            den = den * f * f
            res = res + (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def phi3(self, z: Any) -> QSeries:
        """3rd-order phi(q) = sum_{n>=0} q^(n^2) / (-q^2; q^2)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("phi3 requires positive valuation")
        cache_key = ("phi3", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        z2 = z_s * z_s
        res = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            den = den * (one + (z2 ** n))
            res = res + (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def psi3(self, z: Any) -> QSeries:
        """3rd-order psi(q) = sum_{n>=1} q^(n^2) / (q; q^2)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("psi3 requires positive valuation")
        cache_key = ("psi3", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            den = den * (one - (z_s ** (2 * n - 1)))
            res = res + (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def chi3(self, z: Any) -> QSeries:
        """3rd-order chi(q) = sum_{n>=0} q^(n^2) / prod_{k=1}^n (1 - q^k + q^(2k))."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("chi3 requires positive valuation")
        cache_key = ("chi3", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            zn = z_s ** n
            den = den * (one - zn + zn * zn)
            res = res + (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def omega3(self, z: Any) -> QSeries:
        """3rd-order omega(q) = sum_{n>=0} q^(2n(n+1)) / (q; q^2)_{n+1}^2."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("omega3 requires positive valuation")
        cache_key = ("omega3", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one
        n = 0
        while vz * (2 * n * (n + 1)) < self.prec:
            f = one - (z_s ** (2 * n + 1))
            den = den * f * f
            res = res + (z_s ** (2 * n * (n + 1))) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def nu3(self, z: Any) -> QSeries:
        """3rd-order nu(q) = sum_{n>=0} q^(n(n+1)) / (-q; q^2)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("nu3 requires positive valuation")
        cache_key = ("nu3", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one
        n = 0
        while vz * (n * (n + 1)) < self.prec:
            den = den * (one + (z_s ** (2 * n + 1)))
            res = res + (z_s ** (n * (n + 1))) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def rho3(self, z: Any) -> QSeries:
        """3rd-order rho(q) = sum_{n>=0} q^(2n(n+1)) / prod_{k=0}^n (1 + q^(2k+1) + q^(4k+2))."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("rho3 requires positive valuation")
        cache_key = ("rho3", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one
        n = 0
        while vz * (2 * n * (n + 1)) < self.prec:
            u = z_s ** (2 * n + 1)
            den = den * (one + u + u * u)
            res = res + (z_s ** (2 * n * (n + 1))) / den
            n += 1
        self._cache[cache_key] = res
        return res

    # --- 5th-order mock theta functions (Last Letter pp. 130-131 & LN pp. 18-25) ---

    def f0_5(self, z: Any) -> QSeries:
        """5th-order f_0(q) = sum_{n>=0} q^(n^2) / (-q; q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("f0_5 requires positive valuation")
        cache_key = ("f0_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            den = den * (one + (z_s ** n))
            res = res + (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def phi0_5(self, z: Any) -> QSeries:
        """5th-order phi_0(q) = sum_{n>=0} q^(n^2) (-q; q^2)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("phi0_5 requires positive valuation")
        cache_key = ("phi0_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        prod = one
        n = 1
        while vz * (n * n) < self.prec:
            prod = prod * (one + (z_s ** (2 * n - 1)))
            res = res + (z_s ** (n * n)) * prod
            n += 1
        self._cache[cache_key] = res
        return res

    def psi0_5(self, z: Any) -> QSeries:
        """5th-order psi_0(q) = sum_{n>=0} q^((n+1)(n+2)/2) (-q; q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("psi0_5 requires positive valuation")
        cache_key = ("psi0_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        prod = one
        n = 0
        while vz * ((n + 1) * (n + 2) // 2) < self.prec:
            if n > 0:
                prod = prod * (one + (z_s ** n))
            res = res + (z_s ** ((n + 1) * (n + 2) // 2)) * prod
            n += 1
        self._cache[cache_key] = res
        return res

    def F0_5(self, z: Any) -> QSeries:
        """5th-order F_0(q) = sum_{n>=0} q^(2n^2) / (q; q^2)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("F0_5 requires positive valuation")
        cache_key = ("F0_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (2 * n * n) < self.prec:
            den = den * (one - (z_s ** (2 * n - 1)))
            res = res + (z_s ** (2 * n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def chi0_5(self, z: Any) -> QSeries:
        """5th-order chi_0(q) = sum_{n>=0} q^n / (q^(n+1); q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("chi0_5 requires positive valuation")
        cache_key = ("chi0_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        res = QSeries.const(1, self.prec)
        n = 1
        while vz * n < self.prec:
            res = res + (z_s ** n) / self.qpoch(z_s ** (n + 1), z_s, n)
            n += 1
        self._cache[cache_key] = res
        return res

    def f1_5(self, z: Any) -> QSeries:
        """5th-order f_1(q) = sum_{n>=0} q^(n(n+1)) / (-q; q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("f1_5 requires positive valuation")
        cache_key = ("f1_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (n * (n + 1)) < self.prec:
            den = den * (one + (z_s ** n))
            res = res + (z_s ** (n * (n + 1))) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def phi1_5(self, z: Any) -> QSeries:
        """5th-order phi_1(q) = sum_{n>=0} q^((n+1)^2) (-q; q^2)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("phi1_5 requires positive valuation")
        cache_key = ("phi1_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        prod = one
        n = 0
        while vz * ((n + 1) * (n + 1)) < self.prec:
            if n > 0:
                prod = prod * (one + (z_s ** (2 * n - 1)))
            res = res + (z_s ** ((n + 1) * (n + 1))) * prod
            n += 1
        self._cache[cache_key] = res
        return res

    def psi1_5(self, z: Any) -> QSeries:
        """5th-order psi_1(q) = sum_{n>=0} q^(n(n+1)/2) (-q; q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("psi1_5 requires positive valuation")
        cache_key = ("psi1_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        prod = one
        n = 0
        while vz * (n * (n + 1) // 2) < self.prec:
            if n > 0:
                prod = prod * (one + (z_s ** n))
            res = res + (z_s ** (n * (n + 1) // 2)) * prod
            n += 1
        self._cache[cache_key] = res
        return res

    def F1_5(self, z: Any) -> QSeries:
        """5th-order F_1(q) = sum_{n>=0} q^(2n(n+1)) / (q; q^2)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("F1_5 requires positive valuation")
        cache_key = ("F1_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one
        n = 0
        while vz * (2 * n * (n + 1)) < self.prec:
            den = den * (one - (z_s ** (2 * n + 1)))
            res = res + (z_s ** (2 * n * (n + 1))) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def chi1_5(self, z: Any) -> QSeries:
        """5th-order chi_1(q) = sum_{n>=0} q^n / (q^(n+1); q)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("chi1_5 requires positive valuation")
        cache_key = ("chi1_5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        res = QSeries.const(0, self.prec)
        n = 0
        while vz * n < self.prec:
            res = res + (z_s ** n) / self.qpoch(z_s ** (n + 1), z_s, n + 1)
            n += 1
        self._cache[cache_key] = res
        return res

    def Phi5(self, z: Any) -> QSeries:
        """Mock Theta Conjecture auxiliary Phi(q) = -1 + sum_{n>=0} q^(5n^2) / ((q; q^5)_{n+1} (q^4; q^5)_n)."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("Phi5 requires positive valuation")
        cache_key = ("Phi5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        z5 = z_s ** 5
        z4 = z_s ** 4
        res = QSeries.const(-1, self.prec)
        n = 0
        while vz * (5 * n * n) < self.prec:
            den = self.qpoch(z_s, z5, n + 1) * self.qpoch(z4, z5, n)
            res = res + (z_s ** (5 * n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def Psi5(self, z: Any) -> QSeries:
        """Mock Theta Conjecture auxiliary Psi(q) = -1 + sum_{n>=0} q^(5n^2) / ((q^2; q^5)_{n+1} (q^3; q^5)_n)."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("Psi5 requires positive valuation")
        cache_key = ("Psi5", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        z5 = z_s ** 5
        z2 = z_s ** 2
        z3 = z_s ** 3
        res = QSeries.const(-1, self.prec)
        n = 0
        while vz * (5 * n * n) < self.prec:
            den = self.qpoch(z2, z5, n + 1) * self.qpoch(z3, z5, n)
            res = res + (z_s ** (5 * n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    # --- 6th-order mock theta functions (LN pp. 2, 4, 6, 13, 17; Andrews-Hickerson 1991) ---

    def phi6(self, z: Any) -> QSeries:
        """6th-order phi(q) = sum_{n>=0} (-1)^n q^(n^2) (q; q^2)_n / (-q; q)_{2n}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("phi6 requires positive valuation")
        cache_key = ("phi6", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        num_p = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            num_p = num_p * (one - (z_s ** (2 * n - 1)))
            den = den * (one + (z_s ** (2 * n - 1))) * (one + (z_s ** (2 * n)))
            sgn = -1 if (n & 1) else 1
            res = res + sgn * (z_s ** (n * n)) * num_p / den
            n += 1
        self._cache[cache_key] = res
        return res

    def psi6(self, z: Any) -> QSeries:
        """6th-order psi(q) = sum_{n>=0} (-1)^n q^((n+1)^2) (q; q^2)_n / (-q; q)_{2n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("psi6 requires positive valuation")
        cache_key = ("psi6", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        num_p = one
        den = one + z_s
        n = 0
        while vz * ((n + 1) * (n + 1)) < self.prec:
            if n > 0:
                num_p = num_p * (one - (z_s ** (2 * n - 1)))
                den = den * (one + (z_s ** (2 * n))) * (one + (z_s ** (2 * n + 1)))
            sgn = -1 if (n & 1) else 1
            res = res + sgn * (z_s ** ((n + 1) * (n + 1))) * num_p / den
            n += 1
        self._cache[cache_key] = res
        return res

    def rho6(self, z: Any) -> QSeries:
        """6th-order rho(q) = sum_{n>=0} q^(n(n+1)/2) (-q; q)_n / (q; q^2)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("rho6 requires positive valuation")
        cache_key = ("rho6", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        num_p = one
        den = one
        n = 0
        while vz * (n * (n + 1) // 2) < self.prec:
            if n > 0:
                num_p = num_p * (one + (z_s ** n))
            den = den * (one - (z_s ** (2 * n + 1)))
            res = res + (z_s ** (n * (n + 1) // 2)) * num_p / den
            n += 1
        self._cache[cache_key] = res
        return res

    def sigma6(self, z: Any) -> QSeries:
        """6th-order sigma(q) = sum_{n>=0} q^((n+1)(n+2)/2) (-q; q)_n / (q; q^2)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("sigma6 requires positive valuation")
        cache_key = ("sigma6", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        num_p = one
        den = one
        n = 0
        while vz * ((n + 1) * (n + 2) // 2) < self.prec:
            if n > 0:
                num_p = num_p * (one + (z_s ** n))
            den = den * (one - (z_s ** (2 * n + 1)))
            res = res + (z_s ** ((n + 1) * (n + 2) // 2)) * num_p / den
            n += 1
        self._cache[cache_key] = res
        return res

    def lambda6(self, z: Any) -> QSeries:
        """6th-order lambda(q) = sum_{n>=0} (-1)^n q^n (q; q^2)_n / (-q; q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("lambda6 requires positive valuation")
        cache_key = ("lambda6", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        num_p = one
        den = one
        n = 1
        while vz * n < self.prec:
            num_p = num_p * (one - (z_s ** (2 * n - 1)))
            den = den * (one + (z_s ** n))
            sgn = -1 if (n & 1) else 1
            res = res + sgn * (z_s ** n) * num_p / den
            n += 1
        self._cache[cache_key] = res
        return res

    def mu6(self, z: Any) -> QSeries:
        """6th-order mu(q) = Cesaro sum of sum_{n>=0} (-1)^n (q; q^2)_n / (-q; q)_n
        = 1/2 + 1/2 * sum_{n>=0} (-1)^n (q; q^2)_n (q^(n+1) + q^(2n+1)) / (-q; q)_{n+1}.
        """
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("mu6 requires positive valuation")
        cache_key = ("mu6", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        half = Fraction(1, 2)
        res = QSeries.const(half, self.prec)
        num_p = one
        den = one
        n = 0
        while vz * (n + 1) < self.prec:
            if n > 0:
                num_p = num_p * (one - (z_s ** (2 * n - 1)))
            den = den * (one + (z_s ** (n + 1)))
            sgn = -half if (n & 1) else half
            res = res + sgn * num_p * ((z_s ** (n + 1)) + (z_s ** (2 * n + 1))) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def gamma6(self, z: Any) -> QSeries:
        """6th-order gamma(q) = sum_{n>=0} q^(n^2) (q; q)_n / (q^3; q^3)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("gamma6 requires positive valuation")
        cache_key = ("gamma6", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            zn = z_s ** n
            den = den * (one + zn + zn * zn)
            res = res + (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    # --- 7th-order mock theta functions (Last Letter p. 131) ---

    def F0_7(self, z: Any) -> QSeries:
        """7th-order F_0(q) = sum_{n>=0} q^(n^2) / (q^(n+1); q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("F0_7 requires positive valuation")
        cache_key = ("F0_7", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        res = QSeries.const(1, self.prec)
        n = 1
        while vz * (n * n) < self.prec:
            res = res + (z_s ** (n * n)) / self.qpoch(z_s ** (n + 1), z_s, n)
            n += 1
        self._cache[cache_key] = res
        return res

    def F1_7(self, z: Any) -> QSeries:
        """7th-order F_1(q) = sum_{n>=1} q^(n^2) / (q^n; q)_n."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("F1_7 requires positive valuation")
        cache_key = ("F1_7", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        res = QSeries.const(0, self.prec)
        n = 1
        while vz * (n * n) < self.prec:
            res = res + (z_s ** (n * n)) / self.qpoch(z_s ** n, z_s, n)
            n += 1
        self._cache[cache_key] = res
        return res

    def F2_7(self, z: Any) -> QSeries:
        """7th-order F_2(q) = sum_{n>=0} q^(n(n+1)) / (q^(n+1); q)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("F2_7 requires positive valuation")
        cache_key = ("F2_7", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        res = QSeries.const(0, self.prec)
        n = 0
        while vz * (n * (n + 1)) < self.prec:
            res = res + (z_s ** (n * (n + 1))) / self.qpoch(z_s ** (n + 1), z_s, n + 1)
            n += 1
        self._cache[cache_key] = res
        return res

    # --- 10th-order mock theta functions (LN p. 9; Choi 1999) ---

    def phi10(self, z: Any) -> QSeries:
        """10th-order phi(q) = sum_{n>=0} q^(n(n+1)/2) / (q; q^2)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("phi10 requires positive valuation")
        cache_key = ("phi10", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one
        n = 0
        while vz * (n * (n + 1) // 2) < self.prec:
            den = den * (one - (z_s ** (2 * n + 1)))
            res = res + (z_s ** (n * (n + 1) // 2)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def psi10(self, z: Any) -> QSeries:
        """10th-order psi(q) = sum_{n>=0} q^((n+1)(n+2)/2) / (q; q^2)_{n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("psi10 requires positive valuation")
        cache_key = ("psi10", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one
        n = 0
        while vz * ((n + 1) * (n + 2) // 2) < self.prec:
            den = den * (one - (z_s ** (2 * n + 1)))
            res = res + (z_s ** ((n + 1) * (n + 2) // 2)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def X10(self, z: Any) -> QSeries:
        """10th-order X(q) = sum_{n>=0} (-1)^n q^(n^2) / (-q; q)_{2n}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("X10 requires positive valuation")
        cache_key = ("X10", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            den = den * (one + (z_s ** (2 * n - 1))) * (one + (z_s ** (2 * n)))
            sgn = -1 if (n & 1) else 1
            res = res + sgn * (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def chi10(self, z: Any) -> QSeries:
        """10th-order chi(q) = sum_{n>=0} (-1)^n q^((n+1)^2) / (-q; q)_{2n+1}."""
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("chi10 requires positive valuation")
        cache_key = ("chi10", self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        den = one + z_s
        n = 0
        while vz * ((n + 1) * (n + 1)) < self.prec:
            if n > 0:
                den = den * (one + (z_s ** (2 * n))) * (one + (z_s ** (2 * n + 1)))
            sgn = -1 if (n & 1) else 1
            res = res + sgn * (z_s ** ((n + 1) * (n + 1))) / den
            n += 1
        self._cache[cache_key] = res
        return res

    # ------------------------------------------------------------------
    # Wave 3: Partial theta, generalized f_a(q), bilateral 1_psi_1, Lambert sums
    # ------------------------------------------------------------------

    def fa_mock(self, a: Any, z: Any) -> QSeries:
        """Book p. 2 generalized 3rd-order family:
        f_a(z) = 1 + sum_{n>=1} z^(n^2) / prod_{k=1}^n (1 + a*z^k + z^(2k)).
        """
        a_s = self._to_series(a)
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("fa_mock requires positive valuation in z")
        cache_key = ("fa_mock", self._key(a_s), self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        den = one
        n = 1
        while vz * (n * n) < self.prec:
            zn = z_s ** n
            den = den * (one + a_s * zn + zn * zn)
            res = res + (z_s ** (n * n)) / den
            n += 1
        self._cache[cache_key] = res
        return res

    def fa_prod_inf(self, a: Any, z: Any) -> QSeries:
        """Infinite quadratic product prod_{k>=1} (1 + a*z^k + z^(2k))."""
        a_s = self._to_series(a)
        z_s = self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("fa_prod_inf requires positive valuation in z")
        cache_key = ("fa_prod_inf", self._key(a_s), self._key(z_s))
        if cache_key in self._cache:
            return self._cache[cache_key]
        one = QSeries.const(1, self.prec)
        res = one
        k = 1
        while True:
            zk = z_s ** k
            term = a_s * zk + zk * zk
            if term.valuation() >= self.prec:
                break
            res = res * (one + term)
            k += 1
        self._cache[cache_key] = res
        return res

    def partial_theta(self, c_quad: Any, c_lin: Any, a: Any = 1, z: Any = None) -> QSeries:
        """Unilateral partial theta series:
        sum_{n>=0} a^n * z^(c_quad*n(n-1)/2 + c_lin*n).
        """
        cq = int(c_quad)
        cl = int(c_lin)
        if cq <= 0:
            raise ValueError("partial_theta requires c_quad > 0")
        a_s = self._to_series(a)
        z_s = self.q if z is None else self._to_series(z)
        vz = z_s.valuation()
        va = a_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("partial_theta requires positive valuation in z")
        res = QSeries.const(1, self.prec)
        cur_a = QSeries.const(1, self.prec)
        n = 1
        while True:
            exp = cq * n * (n - 1) // 2 + cl * n
            cur_a = cur_a * a_s
            if va * n + vz * exp >= self.prec:
                break
            res = res + cur_a * (z_s ** exp)
            n += 1
        return res

    def lambert_sum(
        self,
        num_step: Any,
        num_r: Any,
        den_step: Any,
        den_r: Any,
        a_den: Any = 1,
        z: Any = None,
        sgn: Any = 1,
    ) -> QSeries:
        """Generalized arithmetic-progression Lambert series:
        sum_{n>=0} sgn^n * z^(num_step*n + num_r) / (1 - a_den * z^(den_step*n + den_r)).
        """
        ns = int(num_step)
        nr = int(num_r)
        ds = int(den_step)
        dr = int(den_r)
        sg = int(sgn)
        if ns <= 0 or ds <= 0 or dr <= 0:
            raise ValueError("lambert_sum requires num_step > 0, den_step > 0, den_r > 0")
        a_s = self._to_series(a_den)
        z_s = self.q if z is None else self._to_series(z)
        vz = z_s.valuation()
        if vz <= 0:
            raise ExactSeriesUnsupported("lambert_sum requires positive valuation in z")
        one = QSeries.const(1, self.prec)
        res = QSeries.const(0, self.prec)
        n = 0
        while True:
            ne = ns * n + nr
            if vz * ne >= self.prec:
                break
            de = ds * n + dr
            sign_f = Fraction(-1) if (sg < 0 and (n & 1)) else Fraction(1)
            res = res + sign_f * (z_s ** ne) / (one - a_s * (z_s ** de))
            n += 1
        return res

    def bilat_1psi1(self, a: Any, b: Any, q_base: Any, z: Any) -> QSeries:
        """Ramanujan's bilateral _1 psi_1 summation:
        sum_{n=-inf}^{inf} (a; q)_n / (b; q)_n * z^n.
        """
        a_s = self._to_series(a)
        b_s = self._to_series(b)
        qb = self._to_series(q_base)
        z_s = self._to_series(z)
        vz = z_s.valuation()
        w_neg = b_s / (a_s * z_s)
        vw = w_neg.valuation()
        if vz <= 0 or vw <= 0:
            raise ExactSeriesUnsupported("bilat_1psi1 requires v(z) > 0 and v(b/(a*z)) > 0")
        one = QSeries.const(1, self.prec)
        res = one
        num = one
        den = one
        a_cur = a_s
        b_cur = b_s
        z_pow = one
        while True:
            z_pow = z_pow * z_s
            num = num * (one - a_cur)
            den = den * (one - b_cur)
            a_cur = a_cur * qb
            b_cur = b_cur * qb
            if not num.terms:
                break
            if z_pow.valuation() + num.valuation() - den.valuation() >= self.prec:
                break
            res = res + z_pow * num / den
        qa = qb / a_s
        qb_inv = qb / b_s
        num = one
        den = one
        w_pow = one
        while True:
            w_pow = w_pow * w_neg
            num = num * (one - qb_inv)
            den = den * (one - qa)
            qb_inv = qb_inv * qb
            qa = qa * qb
            if not num.terms:
                break
            if w_pow.valuation() + num.valuation() - den.valuation() >= self.prec:
                break
            res = res + w_pow * num / den
        return res

    def partial_prod_diff(self, a: Any, q_pow: Any, inv: Any = 0) -> QSeries:
        """Partial-product tail sum (Book p. 14 Uchimura/divisor Lambert identity):
        inv == 0: sum_{n>=0} ((a; q_pow)_inf - (a; q_pow)_n)
        inv != 0: sum_{n>=0} (1/(a; q_pow)_inf - 1/(a; q_pow)_n).
        """
        a_s = self._to_series(a)
        q_s = self._to_series(q_pow)
        if q_s.valuation() <= 0:
            raise ExactSeriesUnsupported("partial_prod_diff requires positive valuation in q_pow")
        inv_flag = int(inv) != 0
        one = QSeries.const(1, self.prec)
        prod_inf = self.qpoch_inf(a_s, q_s)
        target = prod_inf.inverse() if inv_flag else prod_inf
        res = QSeries.const(0, self.prec)
        cur_p = one
        cur_a = a_s
        while True:
            term = target - (cur_p.inverse() if inv_flag else cur_p)
            if not term.terms or term.valuation() >= self.prec:
                break
            res = res + term
            if cur_a.valuation() >= self.prec:
                break
            cur_p = cur_p * (one - cur_a)
            cur_a = cur_a * q_s
        return res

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
            # Wave 2B continued fractions & false theta
            "qcf_eval": self.qcf_eval,
            "qcf_rr": self.qcf_rr,
            "qcf_cubic": self.qcf_cubic,
            "qcf_gg": self.qcf_gg,
            "qcf_p44": self.qcf_p44,
            "qcf_alt": self.qcf_alt,
            "qcf_eisenstein": self.qcf_eisenstein,
            "false_theta": self.false_theta,
            # Wave 2A basic hypergeometric, Appell-Lerch, cube-root diff
            "qhyper": self.qhyper,
            "appell_sum": self.appell_sum,
            "omega_diff": self.omega_diff,
            # 3rd-order mock theta
            "f3": self.f3,
            "phi3": self.phi3,
            "psi3": self.psi3,
            "chi3": self.chi3,
            "omega3": self.omega3,
            "nu3": self.nu3,
            "rho3": self.rho3,
            # 5th-order mock theta + Mock Theta Conjecture auxiliaries
            "f0_5": self.f0_5,
            "phi0_5": self.phi0_5,
            "psi0_5": self.psi0_5,
            "F0_5": self.F0_5,
            "chi0_5": self.chi0_5,
            "f1_5": self.f1_5,
            "phi1_5": self.phi1_5,
            "psi1_5": self.psi1_5,
            "F1_5": self.F1_5,
            "chi1_5": self.chi1_5,
            "Phi5": self.Phi5,
            "Psi5": self.Psi5,
            # 6th-order mock theta
            "phi6": self.phi6,
            "psi6": self.psi6,
            "rho6": self.rho6,
            "sigma6": self.sigma6,
            "lambda6": self.lambda6,
            "mu6": self.mu6,
            "gamma6": self.gamma6,
            # 7th-order mock theta
            "F0_7": self.F0_7,
            "F1_7": self.F1_7,
            "F2_7": self.F2_7,
            # 10th-order mock theta
            "phi10": self.phi10,
            "psi10": self.psi10,
            "X10": self.X10,
            "chi10": self.chi10,
            # Wave 3 partial theta, f_a(q), bilateral 1_psi_1, Lambert sums
            "fa_mock": self.fa_mock,
            "fa_prod_inf": self.fa_prod_inf,
            "partial_theta": self.partial_theta,
            "lambert_sum": self.lambert_sum,
            "bilat_1psi1": self.bilat_1psi1,
            "partial_prod_diff": self.partial_prod_diff,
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

    def _num(self, val: Any) -> Any:
        return val if isinstance(val, mp.mpc) else mp.mpf(val)

    def sigma_gen(self, k: Any, a: Any = 0, z: Any = None) -> mp.mpf:
        k_i = int(round(float(mp.re(k))))
        a_i = int(round(float(mp.re(a))))
        zv = self.q if z is None else self._num(z)
        s = mp.mpf(0)
        # sum_{n>=1} n^a sigma_k(n) z^n = sum_{d>=1} d^k * sum_{m>=1} (d*m)^a z^(d*m)
        # Direct sum over n using exact divisor power sum:
        n = 1
        while n < 20000:
            zn = zv ** n
            # Estimate size; exact sigma_k(n)
            sig = sum(d ** k_i for d in range(1, n + 1) if n % d == 0)
            term = (n ** a_i) * sig * zn
            s += term
            if n > 10 and abs(term) < self.eps:
                break
            n += 1
        return s

    def legendre_lambert(self, p: Any, k: Any = 1, den_pow: Any = 1, z: Any = None) -> mp.mpf:
        p_i = int(round(float(mp.re(p))))
        k_i = int(round(float(mp.re(k))))
        d_i = int(round(float(mp.re(den_pow))))
        zv = self.q if z is None else self._num(z)
        s = mp.mpf(0)
        n = 1
        while n < 20000:
            u = zv ** n
            if abs(u) < self.eps and n > 5:
                break
            leg = int(sp.jacobi_symbol(n, p_i))
            if leg != 0:
                if d_i == 1:
                    fd = u / (1 - u)
                elif d_i == 2:
                    fd = u / ((1 - u) ** 2)
                elif d_i == 3:
                    fd = u * (1 + u) / ((1 - u) ** 3)
                else:
                    fd = mp.mpf(0)
                    m = 1
                    um = u
                    while abs(um) * (m ** (d_i - 1)) >= self.eps:
                        fd += (m ** (d_i - 1)) * um
                        m += 1
                        um *= u
                s += leg * (n ** k_i) * fd
            n += 1
        return s

    # --- Wave 2B continued fractions & false theta (mpmath) ---

    def qcf_eval(self, a_terms: Any, b_terms: Any) -> Any:
        if not isinstance(a_terms, (list, tuple)) or not isinstance(b_terms, (list, tuple)):
            raise ValueError("qcf_eval expects list/tuple arguments")
        if len(a_terms) == 0 or len(a_terms) != len(b_terms):
            raise ValueError("qcf_eval requires equal-length non-empty lists")
        a_v = [self._num(x) for x in a_terms]
        b_v = [self._num(x) for x in b_terms]
        c = b_v[-1]
        for k in range(len(a_v) - 1, 0, -1):
            c = b_v[k - 1] + a_v[k] / c
        return a_v[0] / c

    def _qcf_from_numerators(self, a_list: List[Any]) -> Any:
        c = mp.mpf(1)
        for k in range(len(a_list) - 1, -1, -1):
            c = 1 + a_list[k] / c
        return 1 / c

    def qcf_rr(self, z: Any) -> Any:
        zv = self._num(z)
        if abs(zv) >= 1:
            raise ValueError(f"mpmath qcf_rr requires |z| < 1, got {zv}")
        m = 10
        while abs(zv) ** ((m + 1) * (m + 2) // 2) >= self.eps and m < 500:
            m += 1
        c = mp.mpf(1)
        for k in range(m, 0, -1):
            c = 1 + (zv ** k) / c
        return 1 / c

    def qcf_cubic(self, z: Any) -> Any:
        zv = self._num(z)
        if abs(zv) >= 1:
            raise ValueError(f"mpmath qcf_cubic requires |z| < 1, got {zv}")
        m = 10
        while abs(zv) ** ((m + 1) * (m + 2) // 2) >= self.eps and m < 500:
            m += 1
        c = mp.mpf(1)
        for k in range(m, 0, -1):
            zk = zv ** k
            c = 1 + (zk + zk * zk) / c
        return 1 / c

    def qcf_gg(self, z: Any) -> Any:
        zv = self._num(z)
        if abs(zv) >= 1:
            raise ValueError(f"mpmath qcf_gg requires |z| < 1, got {zv}")
        m = 10
        while (abs(zv) ** (m * (m + 1)) >= self.eps or abs(zv) ** (2 * m + 1) >= self.eps) and m < 500:
            m += 1
        c = 1 + (zv ** (2 * m + 1))
        for k in range(m, 0, -1):
            c = 1 + (zv ** (2 * k - 1)) + (zv ** (2 * k)) / c
        return 1 / c

    def qcf_p44(self, a: Any, b: Any, z: Any) -> Any:
        av = self._num(a)
        bv = self._num(b)
        zv = self._num(z)
        if abs(zv) >= 1:
            raise ValueError(f"mpmath qcf_p44 requires |z| < 1, got {zv}")
        nums: List[Any] = []
        prod_mag = mp.mpf(1)
        for k in range(1, 500):
            zk = zv ** k
            ak = zk * zk + (av if (k & 1) else bv) * zk
            if ak == 0:
                break
            nums.append(ak)
            prod_mag *= abs(ak)
            if k >= 10 and prod_mag < self.eps:
                break
        return self._qcf_from_numerators(nums)

    def qcf_alt(self, a: Any, b: Any, z: Any) -> Any:
        av = self._num(a)
        bv = self._num(b)
        zv = self._num(z)
        if abs(zv) >= 1:
            raise ValueError(f"mpmath qcf_alt requires |z| < 1, got {zv}")
        nums: List[Any] = []
        prod_mag = mp.mpf(1)
        for k in range(1, 500):
            j = (k + 1) // 2
            ak = (av if (k & 1) else bv) * (zv ** j)
            if ak == 0:
                break
            nums.append(ak)
            prod_mag *= abs(ak)
            if k >= 10 and prod_mag < self.eps:
                break
        return self._qcf_from_numerators(nums)

    def qcf_eisenstein(self, a: Any, b: Any, z: Any) -> Any:
        av = self._num(a)
        bv = self._num(b)
        zv = self._num(z)
        if abs(zv) >= 1:
            raise ValueError(f"mpmath qcf_eisenstein requires |z| < 1, got {zv}")
        nums: List[Any] = []
        prod_mag = mp.mpf(1)
        for k in range(1, 500):
            ak = av * (zv ** k) if (k & 1) else (av * (zv ** k) + bv * (zv ** (k // 2)))
            if ak == 0:
                break
            nums.append(ak)
            prod_mag *= abs(ak)
            if k >= 10 and prod_mag < self.eps:
                break
        return self._qcf_from_numerators(nums)

    def false_theta(self, a: Any, b: Any) -> Any:
        av = self._num(a)
        bv = self._num(b)
        s = mp.mpf(1)
        n = 1
        while n < 20000:
            t1 = n * (n + 1) // 2
            t2 = n * (n - 1) // 2
            term1 = (av ** t1) * (bv ** t2)
            term2 = (av ** t2) * (bv ** t1)
            s += term1 - term2
            if abs(term1) < self.eps and abs(term2) < self.eps:
                break
            n += 1
        return s

    # --- Wave 2A basic hypergeometric, Appell-Lerch, cube-root diff (mpmath) ---

    def _parse_poch_params(self, params: Any, q_base: Any) -> List[Tuple[Any, Any]]:
        out: List[Tuple[Any, Any]] = []
        for item in params:
            if isinstance(item, (list, tuple)) and len(item) == 2:
                out.append((self._num(item[0]), self._num(item[1])))
            else:
                out.append((self._num(item), q_base))
        return out

    def qhyper(self, a_list: Any, b_list: Any, q_base: Any, z: Any, w: Any = 1) -> Any:
        qb = self._num(q_base)
        zv = self._num(z)
        wv = self._num(w)
        a_pairs = self._parse_poch_params(a_list, qb)
        b_pairs = self._parse_poch_params(b_list, qb)
        res = mp.mpf(1)
        num = mp.mpf(1)
        den = mp.mpf(1)
        cur_pow = mp.mpf(1)
        cur_w = mp.mpf(1)
        a_cur = [p[0] for p in a_pairs]
        b_cur = [p[0] for p in b_pairs]
        for _ in range(20000):
            cur_pow *= zv * cur_w
            cur_w *= wv
            for i, (_, qi) in enumerate(a_pairs):
                num *= 1 - a_cur[i]
                a_cur[i] *= qi
            for j, (_, rj) in enumerate(b_pairs):
                den *= 1 - b_cur[j]
                b_cur[j] *= rj
            term = cur_pow * num / den
            res += term
            if abs(term) < self.eps:
                break
        return res

    def appell_sum(
        self, c_quad: Any, c_lin: Any, a_den: Any, b_den: Any, z: Any = None, sgn: Any = 1
    ) -> Any:
        cq = int(round(float(mp.re(c_quad))))
        cl = int(round(float(mp.re(c_lin))))
        bd = int(round(float(mp.re(b_den))))
        sg = int(round(float(mp.re(sgn))))
        zv = self.q if z is None else self._num(z)
        av = self._num(a_den)
        res = 1 / (1 - av)
        n = 1
        while n < 20000:
            exp_p = cq * n * (n - 1) // 2 + cl * n
            term = ((-1 if (sg < 0 and (n & 1)) else 1) * (zv ** exp_p)) / (1 - av * (zv ** (bd * n)))
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        inv_a = 1 / av
        m = 1
        while m < 20000:
            exp_m = cq * m * (m + 1) // 2 + (bd - cl) * m
            term = -((-1 if (sg < 0 and (m & 1)) else 1) * inv_a * (zv ** exp_m)) / (
                1 - inv_a * (zv ** (bd * m))
            )
            res += term
            if abs(term) < self.eps:
                break
            m += 1
        return res

    def omega_diff(self, fn: Any, z: Any, shift: Any = 0) -> Any:
        w = mp.exp(2j * mp.pi / 3)
        s_i = int(round(float(mp.re(shift))))
        zv = self._num(z)
        val = ((w ** s_i) * fn(w * zv) - (w ** (2 * s_i)) * fn((w * w) * zv)) / (w - w * w)
        return mp.re(val) if abs(mp.im(val)) < mp.mpf("1e-50") else val

    # --- 3rd-order mock theta (mpmath) ---

    def f3(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            f = 1 + (zv ** n)
            den *= f * f
            term = (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def phi3(self, z: Any) -> Any:
        zv = self._num(z)
        z2 = zv * zv
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            den *= 1 + (z2 ** n)
            term = (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def psi3(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            den *= 1 - (zv ** (2 * n - 1))
            term = (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def chi3(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            zn = zv ** n
            den *= 1 - zn + zn * zn
            term = (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def omega3(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            f = 1 - (zv ** (2 * n + 1))
            den *= f * f
            term = (zv ** (2 * n * (n + 1))) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def nu3(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            den *= 1 + (zv ** (2 * n + 1))
            term = (zv ** (n * (n + 1))) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def rho3(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            u = zv ** (2 * n + 1)
            den *= 1 + u + u * u
            term = (zv ** (2 * n * (n + 1))) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    # --- 5th-order mock theta (mpmath) ---

    def f0_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            den *= 1 + (zv ** n)
            term = (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def phi0_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        prod = mp.mpf(1)
        n = 1
        while n < 20000:
            prod *= 1 + (zv ** (2 * n - 1))
            term = (zv ** (n * n)) * prod
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def psi0_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        prod = mp.mpf(1)
        n = 0
        while n < 20000:
            if n > 0:
                prod *= 1 + (zv ** n)
            term = (zv ** ((n + 1) * (n + 2) // 2)) * prod
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def F0_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            den *= 1 - (zv ** (2 * n - 1))
            term = (zv ** (2 * n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def chi0_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        n = 1
        while n < 20000:
            term = (zv ** n) / self.qpoch(zv ** (n + 1), zv, n)
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def f1_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            den *= 1 + (zv ** n)
            term = (zv ** (n * (n + 1))) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def phi1_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        prod = mp.mpf(1)
        n = 0
        while n < 20000:
            if n > 0:
                prod *= 1 + (zv ** (2 * n - 1))
            term = (zv ** ((n + 1) * (n + 1))) * prod
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def psi1_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        prod = mp.mpf(1)
        n = 0
        while n < 20000:
            if n > 0:
                prod *= 1 + (zv ** n)
            term = (zv ** (n * (n + 1) // 2)) * prod
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def F1_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            den *= 1 - (zv ** (2 * n + 1))
            term = (zv ** (2 * n * (n + 1))) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def chi1_5(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        n = 0
        while n < 20000:
            term = (zv ** n) / self.qpoch(zv ** (n + 1), zv, n + 1)
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def Phi5(self, z: Any) -> Any:
        zv = self._num(z)
        z5 = zv ** 5
        z4 = zv ** 4
        res = mp.mpf(-1)
        n = 0
        while n < 20000:
            term = (zv ** (5 * n * n)) / (self.qpoch(zv, z5, n + 1) * self.qpoch(z4, z5, n))
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def Psi5(self, z: Any) -> Any:
        zv = self._num(z)
        z5 = zv ** 5
        z2 = zv ** 2
        z3 = zv ** 3
        res = mp.mpf(-1)
        n = 0
        while n < 20000:
            term = (zv ** (5 * n * n)) / (self.qpoch(z2, z5, n + 1) * self.qpoch(z3, z5, n))
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    # --- 6th-order mock theta (mpmath) ---

    def phi6(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        num_p = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            num_p *= 1 - (zv ** (2 * n - 1))
            den *= (1 + (zv ** (2 * n - 1))) * (1 + (zv ** (2 * n)))
            term = (-1 if (n & 1) else 1) * (zv ** (n * n)) * num_p / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def psi6(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        num_p = mp.mpf(1)
        den = 1 + zv
        n = 0
        while n < 20000:
            if n > 0:
                num_p *= 1 - (zv ** (2 * n - 1))
                den *= (1 + (zv ** (2 * n))) * (1 + (zv ** (2 * n + 1)))
            term = (-1 if (n & 1) else 1) * (zv ** ((n + 1) * (n + 1))) * num_p / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def rho6(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        num_p = mp.mpf(1)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            if n > 0:
                num_p *= 1 + (zv ** n)
            den *= 1 - (zv ** (2 * n + 1))
            term = (zv ** (n * (n + 1) // 2)) * num_p / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def sigma6(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        num_p = mp.mpf(1)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            if n > 0:
                num_p *= 1 + (zv ** n)
            den *= 1 - (zv ** (2 * n + 1))
            term = (zv ** ((n + 1) * (n + 2) // 2)) * num_p / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def lambda6(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        num_p = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            num_p *= 1 - (zv ** (2 * n - 1))
            den *= 1 + (zv ** n)
            term = (-1 if (n & 1) else 1) * (zv ** n) * num_p / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def mu6(self, z: Any) -> Any:
        zv = self._num(z)
        half = mp.mpf("0.5")
        res = half
        num_p = mp.mpf(1)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            if n > 0:
                num_p *= 1 - (zv ** (2 * n - 1))
            den *= 1 + (zv ** (n + 1))
            term = (-half if (n & 1) else half) * num_p * ((zv ** (n + 1)) + (zv ** (2 * n + 1))) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def gamma6(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            zn = zv ** n
            den *= 1 + zn + zn * zn
            term = (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    # --- 7th-order mock theta (mpmath) ---

    def F0_7(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        n = 1
        while n < 20000:
            term = (zv ** (n * n)) / self.qpoch(zv ** (n + 1), zv, n)
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def F1_7(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        n = 1
        while n < 20000:
            term = (zv ** (n * n)) / self.qpoch(zv ** n, zv, n)
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def F2_7(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        n = 0
        while n < 20000:
            term = (zv ** (n * (n + 1))) / self.qpoch(zv ** (n + 1), zv, n + 1)
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    # --- 10th-order mock theta (mpmath) ---

    def phi10(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            den *= 1 - (zv ** (2 * n + 1))
            term = (zv ** (n * (n + 1) // 2)) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def psi10(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = mp.mpf(1)
        n = 0
        while n < 20000:
            den *= 1 - (zv ** (2 * n + 1))
            term = (zv ** ((n + 1) * (n + 2) // 2)) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def X10(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            den *= (1 + (zv ** (2 * n - 1))) * (1 + (zv ** (2 * n)))
            term = (-1 if (n & 1) else 1) * (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def chi10(self, z: Any) -> Any:
        zv = self._num(z)
        res = mp.mpf(0)
        den = 1 + zv
        n = 0
        while n < 20000:
            if n > 0:
                den *= (1 + (zv ** (2 * n))) * (1 + (zv ** (2 * n + 1)))
            term = (-1 if (n & 1) else 1) * (zv ** ((n + 1) * (n + 1))) / den
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    # --- Wave 3 primitives (mpmath) ---

    def fa_mock(self, a: Any, z: Any) -> Any:
        av = self._num(a)
        zv = self._num(z)
        res = mp.mpf(1)
        den = mp.mpf(1)
        n = 1
        while n < 20000:
            zn = zv ** n
            den *= 1 + av * zn + zn * zn
            term = (zv ** (n * n)) / den
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def fa_prod_inf(self, a: Any, z: Any) -> Any:
        av = self._num(a)
        zv = self._num(z)
        res = mp.mpf(1)
        k = 1
        while k < 20000:
            zk = zv ** k
            delta = av * zk + zk * zk
            if abs(delta) < self.eps:
                break
            res *= 1 + delta
            k += 1
        return res

    def partial_theta(self, c_quad: Any, c_lin: Any, a: Any = 1, z: Any = None) -> Any:
        cq = int(round(float(c_quad)))
        cl = int(round(float(c_lin)))
        av = self._num(a)
        zv = self.q if z is None else self._num(z)
        res = mp.mpf(1)
        cur_a = mp.mpf(1)
        n = 1
        while n < 20000:
            exp = cq * n * (n - 1) // 2 + cl * n
            cur_a *= av
            term = cur_a * (zv ** exp)
            res += term
            if abs(term) < self.eps:
                break
            n += 1
        return res

    def lambert_sum(
        self,
        num_step: Any,
        num_r: Any,
        den_step: Any,
        den_r: Any,
        a_den: Any = 1,
        z: Any = None,
        sgn: Any = 1,
    ) -> Any:
        ns = int(round(float(num_step)))
        nr = int(round(float(num_r)))
        ds = int(round(float(den_step)))
        dr = int(round(float(den_r)))
        sg = int(round(float(sgn)))
        av = self._num(a_den)
        zv = self.q if z is None else self._num(z)
        res = mp.mpf(0)
        n = 0
        while n < 20000:
            ne = ns * n + nr
            de = ds * n + dr
            sign_f = -1 if (sg < 0 and (n & 1)) else 1
            term = sign_f * (zv ** ne) / (1 - av * (zv ** de))
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            n += 1
        return res

    def bilat_1psi1(self, a: Any, b: Any, q_base: Any, z: Any) -> Any:
        av = self._num(a)
        bv = self._num(b)
        qb = self._num(q_base)
        zv = self._num(z)
        res = mp.mpf(1)
        num = mp.mpf(1)
        den = mp.mpf(1)
        a_cur = av
        b_cur = bv
        z_pow = mp.mpf(1)
        for n in range(1, 20000):
            z_pow *= zv
            num *= 1 - a_cur
            den *= 1 - b_cur
            a_cur *= qb
            b_cur *= qb
            term = z_pow * num / den
            res += term
            if abs(term) < self.eps:
                break
        w_neg = bv / (av * zv)
        qa = qb / av
        qb_inv = qb / bv
        num = mp.mpf(1)
        den = mp.mpf(1)
        w_pow = mp.mpf(1)
        for m in range(1, 20000):
            w_pow *= w_neg
            num *= 1 - qb_inv
            den *= 1 - qa
            qb_inv *= qb
            qa *= qb
            term = w_pow * num / den
            res += term
            if abs(term) < self.eps:
                break
        return res

    def partial_prod_diff(self, a: Any, q_pow: Any, inv: Any = 0) -> Any:
        av = self._num(a)
        qv = self._num(q_pow)
        inv_flag = int(round(float(inv))) != 0
        prod_inf = self.qpoch_inf(av, qv)
        target = (1 / prod_inf) if inv_flag else prod_inf
        res = mp.mpf(0)
        cur_p = mp.mpf(1)
        cur_a = av
        for n in range(20000):
            term = target - ((1 / cur_p) if inv_flag else cur_p)
            res += term
            if n > 0 and abs(term) < self.eps:
                break
            cur_p *= 1 - cur_a
            cur_a *= qv
        return res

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
            "legendre_lambert": self.legendre_lambert,
            "sqrt": mp.sqrt,
            "Rational": lambda a, b: mp.mpf(a) / mp.mpf(b),
            # Wave 2B continued fractions & false theta
            "qcf_eval": self.qcf_eval,
            "qcf_rr": self.qcf_rr,
            "qcf_cubic": self.qcf_cubic,
            "qcf_gg": self.qcf_gg,
            "qcf_p44": self.qcf_p44,
            "qcf_alt": self.qcf_alt,
            "qcf_eisenstein": self.qcf_eisenstein,
            "false_theta": self.false_theta,
            # Wave 2A basic hypergeometric, Appell-Lerch, cube-root diff
            "qhyper": self.qhyper,
            "appell_sum": self.appell_sum,
            "omega_diff": self.omega_diff,
            # 3rd-order mock theta
            "f3": self.f3,
            "phi3": self.phi3,
            "psi3": self.psi3,
            "chi3": self.chi3,
            "omega3": self.omega3,
            "nu3": self.nu3,
            "rho3": self.rho3,
            # 5th-order mock theta + Mock Theta Conjecture auxiliaries
            "f0_5": self.f0_5,
            "phi0_5": self.phi0_5,
            "psi0_5": self.psi0_5,
            "F0_5": self.F0_5,
            "chi0_5": self.chi0_5,
            "f1_5": self.f1_5,
            "phi1_5": self.phi1_5,
            "psi1_5": self.psi1_5,
            "F1_5": self.F1_5,
            "chi1_5": self.chi1_5,
            "Phi5": self.Phi5,
            "Psi5": self.Psi5,
            # 6th-order mock theta
            "phi6": self.phi6,
            "psi6": self.psi6,
            "rho6": self.rho6,
            "sigma6": self.sigma6,
            "lambda6": self.lambda6,
            "mu6": self.mu6,
            "gamma6": self.gamma6,
            # 7th-order mock theta
            "F0_7": self.F0_7,
            "F1_7": self.F1_7,
            "F2_7": self.F2_7,
            # 10th-order mock theta
            "phi10": self.phi10,
            "psi10": self.psi10,
            "X10": self.X10,
            "chi10": self.chi10,
            # Wave 3 partial theta, f_a(q), bilateral 1_psi_1, Lambert sums
            "fa_mock": self.fa_mock,
            "fa_prod_inf": self.fa_prod_inf,
            "partial_theta": self.partial_theta,
            "lambert_sum": self.lambert_sum,
            "bilat_1psi1": self.bilat_1psi1,
            "partial_prod_diff": self.partial_prod_diff,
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
    if isinstance(node, ast.List):
        return [_safe_eval_ast(el, env, num_ctor) for el in node.elts]
    if isinstance(node, ast.Tuple):
        return tuple(_safe_eval_ast(el, env, num_ctor) for el in node.elts)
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


def _has_series_only_op(exprs: List[str]) -> bool:
    """Detect operators (like qderiv) that operate on formal series rather than scalars."""
    for expr_str in exprs:
        try:
            tree = ast.parse(expr_str, mode="eval")
        except SyntaxError:
            continue
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id in ("qderiv", "dissect")
            ):
                return True
    return False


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
                if verify_numeric and dissect_scale == 1 and not _has_series_only_op([lhs_str, rhs_str]):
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
