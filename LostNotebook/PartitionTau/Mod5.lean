/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ramanujan's Partition Congruences Modulo 5 and 25 and the Generating Function (4.7)

This module formalizes Ramanujan's Section 1, 3, and 4 results from his manuscript
"Properties of `p(n)` and `τ(n)`" (Book pp. 135–140):

* `LN_p135_eq1_5`: `f(-x)^24 ≡ f(-x^25) / f(-x) (mod 5)`
* `LN_p136_eq1_8`: `p(5n + 4) ≡ 0 (mod 5)`
* `LN_p138_eq3_3`: `f(-x)^24 ≡ f(-x^5)^5 / f(-x) (mod 25)`
* `LN_p140_eq4_7`: `∑ p(5n+4) x^n = 5 f(-x^5)^5 / f(-x)^6` (Hardy's "most beautiful identity")
* `LN_p139_eq3_7`: `p(25n + 24) ≡ 0 (mod 25)`

It also exports shared prime-`p` Frobenius, scaling, cyclotomic product, and circulant-matrix
dissection tools reused by `LostNotebook.PartitionTau.Mod7`.
-/

@[expose] public section

open Finset Function PowerSeries
open scoped Matrix

namespace LostNotebook.PartitionTau

/-! ### Shared Prime-`p` Frobenius, Scaling, Cyclotomic Product, and Dissection Matrix Tools -/

section SharedInfrastructure

variable {R : Type*} [CommRing R]

/-- Composition of `PowerSeries.expand`: `(f.expand a).expand b = f.expand (a * b)`. -/
theorem expand_expand_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : R⟦X⟧) :
    (f.expand a ha).expand b hb = f.expand (a * b) (mul_ne_zero ha hb) := by
  ext n
  by_cases hab : a * b ∣ n
  · obtain ⟨m, rfl⟩ := hab
    have h1 : a * b * m = b * (a * m) := by ring
    rw [PowerSeries.coeff_expand_mul, h1, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (a * b) (mul_ne_zero ha hb) _ hab]
    by_cases hb' : b ∣ n
    · obtain ⟨k, rfl⟩ := hb'
      rw [PowerSeries.coeff_expand_mul]
      refine PowerSeries.coeff_expand_of_not_dvd a ha _ ?_
      rintro ⟨m, rfl⟩
      exact hab ⟨m, by ring⟩
    · exact PowerSeries.coeff_expand_of_not_dvd b hb _ hb'

/-- Compatibility of `PowerSeries.map` and `PowerSeries.expand`. -/
theorem map_expand_eq {S : Type*} [CommRing S] (φ : R →+* S) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp [PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

/-- The scaling ring endomorphism `X ↦ c * X` on `R⟦X⟧`, given coefficientwise by
`a_n ↦ c^n * a_n`. -/
noncomputable def scalePS (c : R) : R⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ c ^ n * f.coeff n
  map_one' := by
    ext n
    cases n <;> simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  map_zero' := by
    ext n
    simp
  map_add' f g := by
    ext n
    simp [mul_add]

@[simp]
theorem coeff_scalePS (c : R) (f : R⟦X⟧) (n : ℕ) :
    (scalePS c f).coeff n = c ^ n * f.coeff n := by
  simp [scalePS]

@[simp]
theorem scalePS_X (c : R) : scalePS c (X : R⟦X⟧) = PowerSeries.C c * X := by
  ext n
  rcases eq_or_ne n 1 with rfl | hne
  · simp
  · simp [PowerSeries.coeff_X, PowerSeries.coeff_C_mul, hne]

@[simp]
theorem scalePS_C (c r : R) : scalePS c (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  cases n <;> simp

theorem scalePS_expand_of_pow_eq_one {c : R} {p : ℕ} (hp : p ≠ 0) (hc : c ^ p = 1) (f : R⟦X⟧) :
    scalePS c (f.expand p hp) = f.expand p hp := by
  ext n
  by_cases hdiv : p ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_scalePS, pow_mul, hc, one_pow, one_mul]
  · rw [coeff_scalePS, PowerSeries.coeff_expand_of_not_dvd p hp _ hdiv, mul_zero]

theorem scalePS_qPochhammerInf (c : R) (a q : R⟦X⟧) :
    scalePS c (qPochhammerInf a q) = qPochhammerInf (scalePS c a) (scalePS c q) := by
  ext n
  rw [coeff_scalePS, coeff_qPochhammerInf, coeff_qPochhammerInf, ← coeff_scalePS, map_qPochhammer]

/-- Helper: stabilization of powers `f^m` against `g^m`. -/
lemma coeff_pow_eq_of_forall_coeff_eq {f g : R⟦X⟧} {m n : ℕ}
    (h : ∀ j ≤ n, f.coeff j = g.coeff j) :
    (f ^ m).coeff n = (g ^ m).coeff n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ ih (fun k hk ↦ h k (hk.trans hj)))
      h

/-- Prime-`p` Frobenius for finite q-Pochhammer in `(ZMod p)⟦X⟧`:
`((a; q)_N)^p = (a^p; q^p)_N`. -/
theorem qPochhammer_pow_prime_zmod {p : ℕ} [Fact p.Prime] (a q : (ZMod p)⟦X⟧) (N : ℕ) :
    (qPochhammer a q N) ^ p = qPochhammer (a ^ p) (q ^ p) N := by
  have : CharP (ZMod p)⟦X⟧ p := by
    refine ⟨fun n ↦ ?_⟩
    constructor
    · intro h
      have hc := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at hc
      exact (ZMod.natCast_eq_zero_iff n p).mp hc
    · intro hdvd
      rw [← map_natCast PowerSeries.C, (ZMod.natCast_eq_zero_iff n p).mpr hdvd, map_zero]
  unfold qPochhammer
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [sub_pow_char, one_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k p]

/-- Prime-`p` Frobenius for Euler's product in `(ZMod p)⟦X⟧`:
`f(-x)^p = f(-x^p)`. -/
theorem eulerProd_pow_prime_zmod {p : ℕ} [Fact p.Prime] :
    (eulerProd (ZMod p)) ^ p = eulerProdPow (ZMod p) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hqX : (X : (ZMod p)⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hqXp : ((X : (ZMod p)⟦X⟧) ^ p).constantCoeff = 0 := by
    rw [map_pow, hqX, zero_pow hp]
  ext n
  rw [eulerProd, eulerProdPow,
    coeff_pow_eq_of_forall_coeff_eq (g := qPochhammer (X : (ZMod p)⟦X⟧) X (n + 1))
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm),
    qPochhammer_pow_prime_zmod]
  exact coeff_qPochhammer_eq_coeff_qPochhammerInf hqXp (by omega)

/-- Lifting `(a + p * u)^p = a^p` in any commutative ring where `(p : A)^2 = 0`. -/
private lemma add_prime_mul_pow_eq {A : Type*} [CommRing A] {p : ℕ}
    (hp2 : (p : A) ^ 2 = 0) (a u : A) :
    (a + (p : A) * u) ^ p = a ^ p := by
  rw [add_comm, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
  have hzero : ∑ k ∈ Finset.range p,
      ((p : A) * u) ^ (k + 1) * a ^ (p - (k + 1)) * (p.choose (k + 1) : A) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
      have hfac : (p : A) * u * a ^ (p - 1) * (p : A) =
          ((p : A) ^ 2) * (a ^ (p - 1) * u) := by ring
      rw [hfac, hp2, zero_mul]
    | succ k =>
      have hfac : ((p : A) * u) ^ (k + 2) =
          ((p : A) ^ 2) * ((p : A) ^ k * u ^ (k + 2)) := by
        rw [mul_pow, pow_add]
        ring
      rw [hfac, hp2, zero_mul, zero_mul, zero_mul]
  rw [hzero, zero_add]

/-- Lifting `(1 - y)^p ≡ 1 - y^p (mod p)` to `(1 - y)^{p^2} = (1 - y^p)^p` in `(ZMod (p^2))⟦X⟧`. -/
private lemma one_sub_pow_prime_sq_zmod {p : ℕ} (hp : p.Prime) (y : (ZMod (p ^ 2))⟦X⟧) :
    (1 - y) ^ (p ^ 2) = (1 - y ^ p) ^ p := by
  have hp2 : (p : (ZMod (p ^ 2))⟦X⟧) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ← map_natCast PowerSeries.C, ZMod.natCast_self, map_zero]
  have h1 : ∃ u : (ZMod (p ^ 2))⟦X⟧, (1 - y) ^ p = (1 - y ^ p) + (p : (ZMod (p ^ 2))⟦X⟧) * u := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine ⟨y ^ 2 - y, ?_⟩
      simp only [Nat.cast_ofNat]
      ring
    · have hbin : (1 - y) ^ p = ∑ k ∈ Finset.range (p + 1),
          (-y) ^ k * (1 : (ZMod (p ^ 2))⟦X⟧) ^ (p - k) * (p.choose k : (ZMod (p ^ 2))⟦X⟧) := by
        simpa [sub_eq_add_neg, add_comm] using add_pow (-y) (1 : (ZMod (p ^ 2))⟦X⟧) p
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hsplit : ∑ k ∈ Finset.range p,
            (-y) ^ k * (1 : (ZMod (p ^ 2))⟦X⟧) ^ (p - k) * (p.choose k : (ZMod (p ^ 2))⟦X⟧) =
          (∑ k ∈ Finset.range (p - 1),
            (-y) ^ (k + 1) * (1 : (ZMod (p ^ 2))⟦X⟧) ^ (p - (k + 1)) *
              (p.choose (k + 1) : (ZMod (p ^ 2))⟦X⟧)) + 1 := by
        have hrange : Finset.range p = Finset.range ((p - 1) + 1) := by
          congr 1; omega
        rw [hrange, Finset.sum_range_succ']
        simp only [pow_zero, Nat.sub_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [hbin, Finset.sum_range_succ, hsplit]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, hodd.neg_pow]
      refine ⟨∑ k ∈ Finset.range (p - 1),
          (-y) ^ (k + 1) * ((p.choose (k + 1) / p : ℕ) : (ZMod (p ^ 2))⟦X⟧), ?_⟩
      have hmid : ∑ k ∈ Finset.range (p - 1),
            (-y) ^ (k + 1) * (1 : (ZMod (p ^ 2))⟦X⟧) ^ (p - (k + 1)) *
              (p.choose (k + 1) : (ZMod (p ^ 2))⟦X⟧) =
          (p : (ZMod (p ^ 2))⟦X⟧) * ∑ k ∈ Finset.range (p - 1),
            (-y) ^ (k + 1) * ((p.choose (k + 1) / p : ℕ) : (ZMod (p ^ 2))⟦X⟧) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [one_pow, mul_one]
        have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
        have hmul : p.choose (k + 1) = p * (p.choose (k + 1) / p) :=
          (Nat.mul_div_cancel' hdvd).symm
        conv_lhs => rw [hmul]
        rw [Nat.cast_mul]
        ring
      rw [hmid]
      ring
  obtain ⟨u, hu⟩ := h1
  have hpow : (1 - y) ^ (p ^ 2) = ((1 - y) ^ p) ^ p := by
    rw [← pow_mul]
    exact congrArg (fun k ↦ (1 - y) ^ k) (sq p)
  rw [hpow, hu]
  exact add_prime_mul_pow_eq hp2 (1 - y ^ p) u

/-- Prime-`p^2` Frobenius for Euler's product in `(ZMod (p^2))⟦X⟧`:
`f(-x)^{p^2} = f(-x^p)^p`. -/
theorem eulerProd_pow_prime_sq_zmod {p : ℕ} (hp : p.Prime) :
    (eulerProd (ZMod (p ^ 2))) ^ (p ^ 2) = (eulerProdPow (ZMod (p ^ 2)) p) ^ p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hqX : (X : (ZMod (p ^ 2))⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hqXp : ((X : (ZMod (p ^ 2))⟦X⟧) ^ p).constantCoeff = 0 := by
    rw [map_pow, hqX, zero_pow hp0]
  ext n
  rw [eulerProd, eulerProdPow,
    coeff_pow_eq_of_forall_coeff_eq (g := qPochhammer (X : (ZMod (p ^ 2))⟦X⟧) X (n + 1))
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm),
    coeff_pow_eq_of_forall_coeff_eq
      (g := qPochhammer ((X : (ZMod (p ^ 2))⟦X⟧) ^ p) (X ^ p) (n + 1))
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqXp (by omega)).symm)]
  congr 1
  unfold qPochhammer
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [one_sub_pow_prime_sq_zmod hp, mul_pow, ← pow_mul, ← pow_mul, mul_comm k p]

/-- Cyclotomic product identity for a primitive `p`-th root of unity `ω : ℂ` in `ℂ⟦X⟧`:
`∏_{j=0}^{p-1} (1 - ω^j * y) = 1 - y^p`. -/
lemma prod_one_sub_primitiveRoot_mul {p : ℕ} (hp : 0 < p) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (y : ℂ⟦X⟧) :
    ∏ j ∈ Finset.range p, ((1 : ℂ⟦X⟧) - PowerSeries.C (ω ^ j) * y) = 1 - y ^ p := by
  have hpoly : ∏ j ∈ Finset.range p, ((1 : Polynomial ℂ) - Polynomial.C (ω ^ j) * Polynomial.X) =
      1 - Polynomial.X ^ p := by
    have hroots : Polynomial.X ^ p - 1 =
        ∏ μ ∈ Polynomial.nthRootsFinset p (1 : ℂ), (Polynomial.X - Polynomial.C μ) :=
      Polynomial.X_pow_sub_one_eq_prod hp hω
    have : NeZero p := ⟨hp.ne'⟩
    have hset : Polynomial.nthRootsFinset p (1 : ℂ) = (Finset.range p).image (fun j ↦ ω ^ j) := by
      ext z
      rw [Polynomial.mem_nthRootsFinset hp, Finset.mem_image]
      constructor
      · intro hz
        obtain ⟨j, hj, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
        exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · rintro ⟨j, _, rfl⟩
        rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hinj : Set.InjOn (fun j : ℕ ↦ ω ^ j) (Finset.range p : Set ℕ) := hω.injOn_pow
    rw [hset, Finset.prod_image hinj] at hroots
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases hz : z = 0
    · subst hz
      simp [zero_pow hp.ne']
    · have hev := congrArg (Polynomial.eval z⁻¹) hroots
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C] at hev
      have hmul : z ^ p * (z⁻¹ ^ p - 1) = 1 - z ^ p := by
        rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
      have hprod_mul : z ^ p * ∏ j ∈ Finset.range p, (z⁻¹ - ω ^ j) =
          ∏ j ∈ Finset.range p, (1 - ω ^ j * z) := by
        rw [show z ^ p = ∏ _j ∈ Finset.range p, z by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [mul_sub, mul_inv_cancel₀ hz, mul_comm]
      calc ∏ j ∈ Finset.range p, Polynomial.eval z (1 - Polynomial.C (ω ^ j) * Polynomial.X)
          = ∏ j ∈ Finset.range p, (1 - ω ^ j * z) := by simp
        _ = z ^ p * ∏ j ∈ Finset.range p, (z⁻¹ - ω ^ j) := hprod_mul.symm
        _ = z ^ p * (z⁻¹ ^ p - 1) := by rw [← hev]
        _ = 1 - z ^ p := hmul
  have heval := congrArg (Polynomial.aeval (R := ℂ) y) hpoly
  simpa [map_prod, Polynomial.aeval_C, PowerSeries.algebraMap_eq] using heval

/-- **Prime-`p` Cyclotomic Product Identity for Euler's Product** over `ℂ`:
for `ζ = exp(2πi / p)`,
`f(-x^{p^2}) * ∏_{j=0}^{p-1} f(-ζ^j x) = f(-x^p)^{p + 1}`. -/
theorem eulerProd_cyclotomic_prod {p : ℕ} (hp : p.Prime) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    eulerProdPow ℂ (p * p) * ∏ j ∈ Finset.range p, scalePS (ζ ^ j) (eulerProd ℂ) =
      (eulerProdPow ℂ p) ^ (p + 1) := by
  intro ζ
  have hp0 : p ≠ 0 := hp.ne_zero
  have hppos : 0 < p := hp.pos
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp0
  have hqX : (X : ℂ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hqXp : ((X : ℂ⟦X⟧) ^ p).constantCoeff = 0 := by rw [map_pow, hqX, zero_pow hp0]
  have hqXp2 : ((X : ℂ⟦X⟧) ^ (p * p)).constantCoeff = 0 := by
    rw [map_pow, hqX, zero_pow (mul_ne_zero hp0 hp0)]
  ext n
  set M := n + 1
  have hMlt : n < M := by omega
  have hpMlt : n < p * M := by nlinarith
  have hLHS :
      (eulerProdPow ℂ (p * p) * ∏ j ∈ Finset.range p, scalePS (ζ ^ j) (eulerProd ℂ)).coeff n =
      (qPochhammer ((X : ℂ⟦X⟧) ^ (p * p)) (X ^ (p * p)) M *
        ∏ j ∈ Finset.range p, scalePS (ζ ^ j) (qPochhammer (X : ℂ⟦X⟧) X (p * M))).coeff n := by
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqXp2 (by omega)).symm)
      (fun k hk ↦ coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun j _ s hs ↦ ?_)
    rw [coeff_scalePS, coeff_scalePS, coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)]
    rfl
  have hRHS :
      ((eulerProdPow ℂ p) ^ (p + 1)).coeff n =
      ((qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) M) ^ p *
        qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) (p * M)).coeff n := by
    rw [pow_succ]
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun k hk ↦ coeff_pow_eq_of_forall_coeff_eq
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqXp (by omega)).symm))
      (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqXp (by omega)).symm)
  rw [hLHS, hRHS]
  congr 1
  have hswap :
      ∏ j ∈ Finset.range p, scalePS (ζ ^ j) (qPochhammer (X : ℂ⟦X⟧) X (p * M)) =
      ∏ k ∈ Finset.range (p * M),
        ∏ j ∈ Finset.range p, ((1 : ℂ⟦X⟧) - PowerSeries.C ((ζ ^ (k + 1)) ^ j) * X ^ (k + 1)) := by
    have hsc : ∀ j, scalePS (ζ ^ j) (qPochhammer (X : ℂ⟦X⟧) X (p * M)) =
        ∏ k ∈ Finset.range (p * M),
          ((1 : ℂ⟦X⟧) - PowerSeries.C ((ζ ^ (k + 1)) ^ j) * X ^ (k + 1)) := by
      intro j
      unfold qPochhammer
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [map_sub, map_one, map_mul, map_pow, scalePS_X, ← pow_succ', mul_pow,
        ← map_pow, ← pow_mul, ← pow_mul, mul_comm j (k + 1)]
    simp_rw [hsc]
    exact Finset.prod_comm
  rw [hswap]
  have hinner : ∀ k : ℕ,
      ∏ j ∈ Finset.range p, ((1 : ℂ⟦X⟧) - PowerSeries.C ((ζ ^ (k + 1)) ^ j) * X ^ (k + 1)) =
      if p ∣ (k + 1) then ((1 : ℂ⟦X⟧) - X ^ (k + 1)) ^ p
      else (1 : ℂ⟦X⟧) - X ^ (p * (k + 1)) := by
    intro k
    by_cases hdiv : p ∣ (k + 1)
    · rw [ite_eq_left hdiv]
      obtain ⟨m, hm⟩ := hdiv
      have h1 : ∀ j, (ζ ^ (k + 1)) ^ j = 1 := fun j ↦ by
        rw [hm, pow_mul, hζ.pow_eq_one, one_pow, one_pow]
      simp [h1]
    · rw [ite_eq_right hdiv]
      have hcop : (k + 1).Coprime p := (hp.coprime_iff_not_dvd.mpr hdiv).symm
      have hω : IsPrimitiveRoot (ζ ^ (k + 1)) p := hζ.pow_of_coprime (k + 1) hcop
      have := prod_one_sub_primitiveRoot_mul hppos hω ((X : ℂ⟦X⟧) ^ (k + 1))
      rwa [← pow_mul, mul_comm (k + 1) p] at this
  simp_rw [hinner]
  have hsplit :
      ∏ k ∈ Finset.range (p * M),
        (if p ∣ (k + 1) then ((1 : ℂ⟦X⟧) - X ^ (k + 1)) ^ p else 1 - X ^ (p * (k + 1))) =
      (∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ p ∣ (k + 1)), ((1 : ℂ⟦X⟧) - X ^ (k + 1)) ^ p) *
      (∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ ¬ p ∣ (k + 1)), ((1 : ℂ⟦X⟧) - X ^ (p * (k + 1)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (p * M)) (fun k ↦ p ∣ (k + 1))]
    congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Finset.mem_filter.mp hk).2]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.mem_filter.mp hk).2]
  rw [hsplit]
  have hbij_gen : ∀ (F : ℕ → ℂ⟦X⟧),
      ∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ p ∣ (k + 1)), F (k + 1) =
      ∏ j ∈ Finset.range M, F (p * (j + 1)) := by
    intro F
    refine Finset.prod_bij (fun k _ ↦ (k + 1) / p - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨m, hm⟩ := hk.2
      have hmpos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm
        omega
      rw [Finset.mem_range, hm, Nat.mul_div_cancel_left _ hppos]
      have hle : p * m ≤ p * M := by omega
      have : m ≤ M := Nat.le_of_mul_le_mul_left hle hppos
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter] at hk₁ hk₂
      obtain ⟨m₁, hm₁⟩ := hk₁.2
      obtain ⟨m₂, hm₂⟩ := hk₂.2
      have hm1pos : 1 ≤ m₁ := by
        by_contra h0
        have : m₁ = 0 := by omega
        rw [this, mul_zero] at hm₁; omega
      have hm2pos : 1 ≤ m₂ := by
        by_contra h0
        have : m₂ = 0 := by omega
        rw [this, mul_zero] at hm₂; omega
      rw [hm₁, hm₂, Nat.mul_div_cancel_left _ hppos, Nat.mul_div_cancel_left _ hppos] at heq
      have hmeq : m₁ = m₂ := by omega
      rw [hmeq] at hm₁
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hpos : 1 ≤ p * (j + 1) := by nlinarith
      refine ⟨p * (j + 1) - 1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        have hle : p * (j + 1) ≤ p * M := Nat.mul_le_mul_left p (by omega)
        exact ⟨by omega, ⟨j + 1, by omega⟩⟩
      · rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left _ hppos, Nat.add_sub_cancel]
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨m, hm⟩ := hk.2
      have hmpos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      rw [hm, Nat.mul_div_cancel_left _ hppos, Nat.sub_add_cancel hmpos]
  have hdiv_prod :
      ∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ p ∣ (k + 1)), ((1 : ℂ⟦X⟧) - X ^ (k + 1)) ^ p =
      (qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) M) ^ p := by
    unfold qPochhammer
    rw [Finset.prod_pow]
    congr 1
    rw [hbij_gen (fun t ↦ (1 : ℂ⟦X⟧) - X ^ t)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_add, show p + p * j = p * (j + 1) by ring]
  have hndiv_prod :
      qPochhammer ((X : ℂ⟦X⟧) ^ (p * p)) (X ^ (p * p)) M *
        ∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ ¬ p ∣ (k + 1)),
          ((1 : ℂ⟦X⟧) - X ^ (p * (k + 1))) =
      qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) (p * M) := by
    have hdiv2 :
        qPochhammer ((X : ℂ⟦X⟧) ^ (p * p)) (X ^ (p * p)) M =
        ∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ p ∣ (k + 1)),
          ((1 : ℂ⟦X⟧) - X ^ (p * (k + 1))) := by
      unfold qPochhammer
      symm
      rw [hbij_gen (fun t ↦ (1 : ℂ⟦X⟧) - X ^ (p * t))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, ← pow_add, show p * p + p * p * j = p * (p * (j + 1)) by ring]
    rw [hdiv2, Finset.prod_filter_mul_prod_filter_not]
    unfold qPochhammer
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_add, show p + p * k = p * (k + 1) by ring]
  rw [hdiv_prod]
  calc qPochhammer ((X : ℂ⟦X⟧) ^ (p * p)) (X ^ (p * p)) M *
        ((qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) M) ^ p *
          ∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ ¬ p ∣ (k + 1)),
            ((1 : ℂ⟦X⟧) - X ^ (p * (k + 1))))
      = (qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) M) ^ p *
          (qPochhammer ((X : ℂ⟦X⟧) ^ (p * p)) (X ^ (p * p)) M *
            ∏ k ∈ (Finset.range (p * M)).filter (fun k ↦ ¬ p ∣ (k + 1)),
              ((1 : ℂ⟦X⟧) - X ^ (p * (k + 1)))) := by ring
    _ = (qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) M) ^ p *
          qPochhammer ((X : ℂ⟦X⟧) ^ p) (X ^ p) (p * M) := by rw [hndiv_prod]

/-- The `p × p` multiplication matrix of the `p`-dissection of `f : R⟦X⟧` over `R⟦X⟧`.
Its `(r, col)` entry represents the coefficient of `X^r` in `X^col * f(X)` modulo `X^p = t`. -/
noncomputable def dissectMat (p : ℕ) (f : R⟦X⟧) : Matrix (Fin p) (Fin p) (R⟦X⟧) :=
  Matrix.of fun r col ↦
    if col.val ≤ r.val then dissect p (r.val - col.val) f
    else (X : R⟦X⟧) * dissect p (p + r.val - col.val) f

lemma map_dissectMat {S : Type*} [CommRing S] (φ : R →+* S) (p : ℕ) (f : R⟦X⟧) :
    (dissectMat p f).map (PowerSeries.map φ) = dissectMat p (PowerSeries.map φ f) := by
  refine Matrix.ext fun r col ↦ ?_
  simp only [Matrix.map_apply, dissectMat, Matrix.of_apply]
  split_ifs
  · exact map_dissect φ p _ f
  · rw [map_mul, PowerSeries.map_X, map_dissect]

/-- Core multiplication identity for `dissectMat`: for any vector `v : Fin p → R⟦X⟧`,
`f * (∑ col, (v col).expand p * X^col) = ∑ r, ((dissectMat p f *ᵥ v) r).expand p * X^r`. -/
theorem mul_sum_expand_eq_dissectMat_mulVec {p : ℕ} (hp : p ≠ 0) (f : R⟦X⟧)
    (v : Fin p → R⟦X⟧) :
    f * (∑ col : Fin p, (v col).expand p hp * (X : R⟦X⟧) ^ col.val) =
      ∑ r : Fin p, ((dissectMat p f *ᵥ v) r).expand p hp * (X : R⟦X⟧) ^ r.val := by
  have hf : f = ∑ s : Fin p, (dissect p s.val f).expand p hp * (X : R⟦X⟧) ^ s.val := by
    conv_lhs => rw [sum_dissect_expand hp f]
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (X : R⟦X⟧) ^ r * (dissect p r f).expand p hp)]
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  conv_lhs => rw [hf]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ col : Fin p,
      ∑ s : Fin p, ((dissect p s.val f).expand p hp * (X : R⟦X⟧) ^ s.val) *
          ((v col).expand p hp * (X : R⟦X⟧) ^ col.val) =
      ∑ r : Fin p, ((dissectMat p f r col * v col).expand p hp * (X : R⟦X⟧) ^ r.val) := by
    intro col
    refine Finset.sum_bij
      (fun s _ ↦ ⟨(s.val + col.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ _ s₂ _ h
      have hmod : (s₁.val + col.val) % p = (s₂.val + col.val) % p := congrArg Fin.val h
      have hs1 := s₁.isLt
      have hs2 := s₂.isLt
      have hcol' := col.isLt
      apply Fin.ext
      by_cases h1 : s₁.val + col.val < p <;> by_cases h2 : s₂.val + col.val < p
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · intro r _
      by_cases hle : col.val ≤ r.val
      · refine ⟨⟨r.val - col.val, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        simp [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt r.isLt]
      · refine ⟨⟨p + r.val - col.val, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        have hadd : p + r.val - col.val + col.val = p + r.val := by omega
        simp [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    · intro s _
      simp only [dissectMat, Matrix.of_apply, map_mul]
      by_cases hlt : s.val + col.val < p
      · have hmod : (s.val + col.val) % p = s.val + col.val := Nat.mod_eq_of_lt hlt
        have hle : col.val ≤ (s.val + col.val) % p := by omega
        rw [ite_eq_left hle, hmod, Nat.add_sub_cancel, pow_add]
        ring
      · have hmod : (s.val + col.val) % p = s.val + col.val - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hnle : ¬ col.val ≤ (s.val + col.val) % p := by omega
        rw [ite_eq_right hnle, hmod, show p + (s.val + col.val - p) - col.val = s.val by omega,
          map_mul, PowerSeries.expand_X]
        have hpow : (X : R⟦X⟧) ^ s.val * X ^ col.val = X ^ p * X ^ (s.val + col.val - p) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        calc (dissect p s.val f).expand p hp * (X : R⟦X⟧) ^ s.val *
              ((v col).expand p hp * (X : R⟦X⟧) ^ col.val)
            = (dissect p s.val f).expand p hp * (v col).expand p hp *
                ((X : R⟦X⟧) ^ s.val * X ^ col.val) := by ring
          _ = (dissect p s.val f).expand p hp * (v col).expand p hp *
                ((X : R⟦X⟧) ^ p * X ^ (s.val + col.val - p)) := by rw [hpow]
          _ = (X : R⟦X⟧) ^ p * (dissect p s.val f).expand p hp * (v col).expand p hp *
                X ^ (s.val + col.val - p) := by ring
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]

/-- **Adjugate Multiplication Identity** for `dissectMat`:
`f * ∑ col, (adjugate (dissectMat p f) col 0).expand p * X^col = (det (dissectMat p f)).expand p`. -/
theorem mul_adjugate_dissectMat {p : ℕ} (hp : p ≠ 0) (f : R⟦X⟧) :
    f * (∑ col : Fin p,
        ((dissectMat p f).adjugate col ⟨0, Nat.pos_of_ne_zero hp⟩).expand p hp *
          (X : R⟦X⟧) ^ col.val) =
      (dissectMat p f).det.expand p hp := by
  let z0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  rw [mul_sum_expand_eq_dissectMat_mulVec hp f (fun col ↦ (dissectMat p f).adjugate col z0)]
  have hmv : ∀ r : Fin p,
      (dissectMat p f *ᵥ fun col ↦ (dissectMat p f).adjugate col z0) r =
        if r = z0 then (dissectMat p f).det else 0 := by
    intro r
    have h := congrFun (congrFun (Matrix.mul_adjugate (dissectMat p f)) r) z0
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using h
  simp_rw [hmv]
  rw [Finset.sum_eq_single z0]
  · simp [z0]
  · intro r _ hr
    simp [hr]
  · intro hnot
    exact absurd (Finset.mem_univ z0) hnot

/-- **Vandermonde Norm Identity**: for a prime `p` and `ζ = exp(2πi / p)`,
`∏_{j=0}^{p-1} scalePS (ζ^j) f = (det (dissectMat p f)).expand p` in `ℂ⟦X⟧`. -/
theorem prod_scalePS_eq_det_dissectMat {p : ℕ} (hp : p.Prime) (f : ℂ⟦X⟧) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    ∏ j ∈ Finset.range p, scalePS (ζ ^ j) f =
      (dissectMat p f).det.expand p hp.ne_zero := by
  intro ζ
  have hp0 : p ≠ 0 := hp.ne_zero
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp0
  let v : Fin p → ℂ⟦X⟧ := fun j ↦ PowerSeries.C (ζ ^ j.val) * X
  let V : Matrix (Fin p) (Fin p) (ℂ⟦X⟧) := Matrix.vandermonde v
  let M : Matrix (Fin p) (Fin p) (ℂ⟦X⟧) :=
    (dissectMat p f).map (PowerSeries.expand p hp0)
  let D : Matrix (Fin p) (Fin p) (ℂ⟦X⟧) :=
    Matrix.diagonal fun j : Fin p ↦ scalePS (ζ ^ j.val) f
  have hVM : V * M = D * V := by
    refine Matrix.ext fun j col ↦ ?_
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, M, Matrix.vandermonde_apply, Matrix.map_apply]
    let e : Fin p → ℂ⟦X⟧ := fun k ↦ if k = col then 1 else 0
    have hbasis := mul_sum_expand_eq_dissectMat_mulVec hp0 f e
    have hLHS_b : ∑ k : Fin p, (e k).expand p hp0 * (X : ℂ⟦X⟧) ^ k.val = X ^ col.val := by
      rw [Finset.sum_eq_single col]
      · simp [e]
      · intro k _ hk; simp [e, hk]
      · intro hnot; exact absurd (Finset.mem_univ col) hnot
    have hRHS_b : ∀ r : Fin p, (dissectMat p f *ᵥ e) r = dissectMat p f r col := by
      intro r
      simp [Matrix.mulVec, dotProduct, e]
    rw [hLHS_b] at hbasis
    simp_rw [hRHS_b] at hbasis
    have hsc := congrArg (scalePS (ζ ^ j.val)) hbasis
    have hpow1 : (ζ ^ j.val) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [map_mul, map_pow, scalePS_X, map_sum] at hsc
    have hRHS_sc : ∑ r : Fin p, scalePS (ζ ^ j.val)
        ((dissectMat p f r col).expand p hp0 * (X : ℂ⟦X⟧) ^ r.val) =
        ∑ r : Fin p, v j ^ r.val * (dissectMat p f r col).expand p hp0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, scalePS_expand_of_pow_eq_one hp0 hpow1, map_pow, scalePS_X, mul_comm]
    rw [hRHS_sc] at hsc
    exact hsc.symm
  have hdet_eq : V.det * M.det = (∏ j : Fin p, scalePS (ζ ^ j.val) f) * V.det := by
    have h := congrArg Matrix.det hVM
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
  have hV_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    intro hzero
    have hcoeff1 := congrArg (PowerSeries.coeff 1) hzero
    simp only [v, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_true, mul_one,
      map_zero, sub_eq_zero] at hcoeff1
    have hij : j.val = i.val := hζ.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt)) hcoeff1
    exact absurd (Fin.ext hij) (ne_of_gt hj)
  have hM_det : M.det = (dissectMat p f).det.expand p hp0 := by
    change ((dissectMat p f).map (PowerSeries.expand p hp0).toRingHom).det = _
    exact (RingHom.map_det (PowerSeries.expand p hp0).toRingHom (dissectMat p f)).symm
  have hprod_fin : ∏ j ∈ Finset.range p, scalePS (ζ ^ j) f =
      ∏ j : Fin p, scalePS (ζ ^ j.val) f :=
    (Fin.prod_univ_eq_prod_range (fun j ↦ scalePS (ζ ^ j) f) p).symm
  rw [hprod_fin, ← hM_det]
  have hmul_eq : (∏ j : Fin p, scalePS (ζ ^ j.val) f) * V.det = M.det * V.det := by
    rw [← hdet_eq, mul_comm]
  exact mul_right_cancel₀ hV_ne hmul_eq

end SharedInfrastructure

/-! ### Section 1 & 3 Frobenius Congruences Modulo 5 and 25 -/

section FrobeniusMod5And25

/-- **Ramanujan's Frobenius Congruence Modulo 5** (MS p. 1, eq. `(1.5)`):
`f(-x)^24 ≡ f(-x^25) / f(-x) (mod 5)`, written in `(ZMod 5)⟦X⟧` using `partitionGenFun`.

Catalog ID: LN_p135_eq1_5 -/
theorem eulerProd_pow_24_mod_5 :
    (eulerProd (ZMod 5)) ^ 24 =
      eulerProdPow (ZMod 5) 25 * partitionGenFun (ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (eulerProd (ZMod 5)) ^ 5 = (eulerProd (ZMod 5)).expand 5 (by decide) := by
    rw [eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide)]
  have h25 : (eulerProd (ZMod 5)) ^ 25 = eulerProdPow (ZMod 5) 25 := by
    calc (eulerProd (ZMod 5)) ^ 25 = ((eulerProd (ZMod 5)) ^ 5) ^ 5 := by ring
      _ = ((eulerProd (ZMod 5)).expand 5 (by decide)) ^ 5 := by rw [h5]
      _ = ((eulerProd (ZMod 5)) ^ 5).expand 5 (by decide) := by rw [map_pow]
      _ = ((eulerProd (ZMod 5)).expand 5 (by decide)).expand 5 (by decide) := by rw [h5]
      _ = (eulerProd (ZMod 5)).expand 25 (by decide) :=
          expand_expand_eq (by decide) (by decide) _
      _ = eulerProdPow (ZMod 5) 25 := (eulerProdPow_eq_expand _ (by decide)).symm
  calc (eulerProd (ZMod 5)) ^ 24
      = (eulerProd (ZMod 5)) ^ 24 * (eulerProd (ZMod 5) * partitionGenFun (ZMod 5)) := by
          rw [eulerProd_mul_partitionGenFun, mul_one]
    _ = (eulerProd (ZMod 5)) ^ 25 * partitionGenFun (ZMod 5) := by ring
    _ = eulerProdPow (ZMod 5) 25 * partitionGenFun (ZMod 5) := by rw [h25]

/-- **Ramanujan's Frobenius Congruence Modulo 25** (MS p. 4, eq. `(3.3)`):
`f(-x)^24 ≡ f(-x^5)^5 / f(-x) (mod 25)`, written in `(ZMod 25)⟦X⟧`.

Catalog ID: LN_p138_eq3_3 -/
theorem eulerProd_pow_24_mod_25 :
    (eulerProd (ZMod 25)) ^ 24 =
      (eulerProdPow (ZMod 25) 5) ^ 5 * partitionGenFun (ZMod 25) := by
  have h25 : (eulerProd (ZMod 25)) ^ 25 = (eulerProdPow (ZMod 25) 5) ^ 5 :=
    eulerProd_pow_prime_sq_zmod (p := 5) (by decide)
  calc (eulerProd (ZMod 25)) ^ 24
      = (eulerProd (ZMod 25)) ^ 24 * (eulerProd (ZMod 25) * partitionGenFun (ZMod 25)) := by
          rw [eulerProd_mul_partitionGenFun, mul_one]
    _ = (eulerProd (ZMod 25)) ^ 25 * partitionGenFun (ZMod 25) := by ring
    _ = (eulerProdPow (ZMod 25) 5) ^ 5 * partitionGenFun (ZMod 25) := by rw [h25]

end FrobeniusMod5And25

/-! ### Ramanujan's First Partition Congruence `p(5n + 4) ≡ 0 (mod 5)` -/

section Mod5Congruence

private lemma pentagonal_mod_five (k : ℤ) :
    pentagonal k % 5 = 0 ∨ pentagonal k % 5 = 1 ∨ pentagonal k % 5 = 2 := by
  have h := two_mul_natCast_pentagonal k
  set q := k / 5
  have hdiv : k = 5 * q + k % 5 := by omega
  have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · rw [hr, add_zero] at hdiv
    have hmul : k * (3 * k - 1) = 5 * (q * (15 * q - 1)) := by rw [hdiv]; ring
    left; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 5 * (15 * q ^ 2 + 5 * q) + 2 := by rw [hdiv]; ring
    right; left; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 5 * (15 * q ^ 2 + 11 * q + 2) := by rw [hdiv]; ring
    left; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 5 * (15 * q ^ 2 + 17 * q + 4) + 4 := by rw [hdiv]; ring
    right; right; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 5 * (15 * q ^ 2 + 23 * q + 8) + 4 := by rw [hdiv]; ring
    right; right; omega

private lemma triNat_mod_five_cases (m : ℕ) :
    triNat m % 5 = 0 ∨ triNat m % 5 = 1 ∨ (triNat m % 5 = 3 ∧ 5 ∣ (2 * m + 1)) := by
  have h := two_mul_triNat m
  set q := m / 5
  have hdiv : m = 5 * q + m % 5 := (Nat.div_add_mod m 5).symm
  have hr : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · rw [hr, add_zero] at hdiv
    have hmul : m * (m + 1) = 5 * (q * (5 * q + 1)) := by rw [hdiv]; ring
    left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 5 * (5 * q ^ 2 + 3 * q) + 2 := by rw [hdiv]; ring
    right; left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 5 * (5 * q ^ 2 + 5 * q + 1) + 1 := by rw [hdiv]; ring
    right; right
    constructor
    · omega
    · exact ⟨2 * q + 1, by omega⟩
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 5 * (5 * q ^ 2 + 7 * q + 2) + 2 := by rw [hdiv]; ring
    right; left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 5 * (5 * q ^ 2 + 9 * q + 4) := by rw [hdiv]; ring
    left; omega

/-- Elementary Jacobi-pentagonal vanishing: `dissect 5 4 (f(-x)^4) = 0` in `(ZMod 5)⟦X⟧`. -/
theorem dissect_eulerProd_pow_four_mod5 :
    dissect 5 4 ((eulerProd (ZMod 5)) ^ 4) = 0 := by
  classical
  ext n
  rw [coeff_dissect, map_zero,
    show (eulerProd (ZMod 5)) ^ 4 = eulerProd (ZMod 5) * (eulerProd (ZMod 5)) ^ 3 by ring,
    jacobi_cube_identity, eulerProd_eq_pentagonalSeries, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = 5 * n + 4 := HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases hp : ∃ k : ℤ, pentagonal k = ab.1
  · obtain ⟨k, hk⟩ := hp
    by_cases ht : ∃ m : ℕ, triNat m = ab.2
    · obtain ⟨m, hm⟩ := ht
      have hkp := pentagonal_mod_five k
      have hmt := triNat_mod_five_cases m
      rw [hk] at hkp
      rw [hm] at hmt
      have hdvd : 5 ∣ (2 * m + 1) := by
        rcases hkp with h1 | h1 | h1 <;> rcases hmt with h2 | h2 | ⟨h2, hd⟩ <;> omega
      have hcube : (jacobiCubeSeries (ZMod 5)).coeff ab.2 = 0 := by
        simp only [jacobiCubeSeries, PowerSeries.coeff_mk]
        rw [dite_eq_left ⟨m, hm⟩]
        have hch : (⟨m, hm⟩ : ∃ t : ℕ, triNat t = ab.2).choose = m :=
          triNat_injective ((⟨m, hm⟩ : ∃ t : ℕ, triNat t = ab.2).choose_spec.trans hm.symm)
        rw [hch]
        have hcast : (2 * (m : ZMod 5) + 1) = ((2 * m + 1 : ℕ) : ZMod 5) := by push_cast; ring
        rw [hcast, (ZMod.natCast_eq_zero_iff (2 * m + 1) 5).mpr hdvd, mul_zero]
      rw [hcube, mul_zero]
    · have hcube : (jacobiCubeSeries (ZMod 5)).coeff ab.2 = 0 := by
        simp only [jacobiCubeSeries, PowerSeries.coeff_mk, dite_eq_right ht]
      rw [hcube, mul_zero]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 5) hp, zero_mul]

/-- **Ramanujan's First Partition Congruence** (generating-function form, MS p. 2, eq. `(1.8)`):
`dissect 5 4 (partitionGenFun (ZMod 5)) = 0`.

Catalog ID: LN_p136_eq1_8 -/
theorem dissect_partitionGenFun_mod5 :
    dissect 5 4 (partitionGenFun (ZMod 5)) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (eulerProd (ZMod 5)) ^ 5 = (eulerProd (ZMod 5)).expand 5 (by decide) := by
    rw [eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide)]
  have hpg : partitionGenFun (ZMod 5) =
      (eulerProd (ZMod 5)) ^ 4 * (partitionGenFun (ZMod 5)).expand 5 (by decide) := by
    calc partitionGenFun (ZMod 5)
        = partitionGenFun (ZMod 5) *
            ((eulerProd (ZMod 5) * partitionGenFun (ZMod 5)).expand 5 (by decide)) := by
            rw [eulerProd_mul_partitionGenFun, map_one, mul_one]
      _ = partitionGenFun (ZMod 5) *
            ((eulerProd (ZMod 5)).expand 5 (by decide) *
              (partitionGenFun (ZMod 5)).expand 5 (by decide)) := by rw [map_mul]
      _ = (partitionGenFun (ZMod 5) * (eulerProd (ZMod 5)) ^ 5) *
            (partitionGenFun (ZMod 5)).expand 5 (by decide) := by rw [← h5, mul_assoc]
      _ = ((partitionGenFun (ZMod 5) * eulerProd (ZMod 5)) * (eulerProd (ZMod 5)) ^ 4) *
            (partitionGenFun (ZMod 5)).expand 5 (by decide) := by ring
      _ = (eulerProd (ZMod 5)) ^ 4 * (partitionGenFun (ZMod 5)).expand 5 (by decide) := by
          rw [partitionGenFun_mul_eulerProd, one_mul]
  rw [hpg, dissect_expand_mul (by decide) (by decide), dissect_eulerProd_pow_four_mod5, zero_mul]

/-- **Ramanujan's First Partition Congruence** (arithmetic divisibility form, MS p. 2, eq. `(1.8)`):
`5 ∣ p(5n + 4)` for all `n : ℕ`.

Catalog ID: LN_p136_eq1_8 -/
theorem partitionCount_five_mul_add_four_dvd (n : ℕ) :
    5 ∣ partitionCount (5 * n + 4) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod5
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (5 * n + 4)) 5).mp h

end Mod5Congruence

/-! ### 5-Dissection of `f(-x)` and Ramanujan's "Most Beautiful Identity" `(4.7)` -/

section Ramanujan47

private lemma pentagonal_mod_five_eq_one_iff (k : ℤ) :
    pentagonal k % 5 = 1 ↔ ∃ m : ℤ, k = 5 * m + 1 := by
  have h := two_mul_natCast_pentagonal k
  constructor
  · intro h1
    set q := k / 5
    have hdiv : k = 5 * q + k % 5 := by omega
    have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr
    · rw [hr, add_zero] at hdiv
      have hmul : k * (3 * k - 1) = 5 * (q * (15 * q - 1)) := by rw [hdiv]; ring
      omega
    · exact ⟨q, by omega⟩
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 5 * (15 * q ^ 2 + 11 * q + 2) := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 5 * (15 * q ^ 2 + 17 * q + 4) + 4 := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 5 * (15 * q ^ 2 + 23 * q + 8) + 4 := by rw [hdiv]; ring
      omega
  · rintro ⟨m, rfl⟩
    have hmul : (5 * m + 1) * (3 * (5 * m + 1) - 1) = 5 * (15 * m ^ 2 + 5 * m) + 2 := by ring
    omega

private lemma pentagonal_one_sub_five_mul (t : ℤ) :
    pentagonal (1 - 5 * t) = 25 * pentagonal t + 1 := by
  have h1 := two_mul_natCast_pentagonal (1 - 5 * t)
  have h2 := two_mul_natCast_pentagonal t
  have hring : (1 - 5 * t) * (3 * (1 - 5 * t) - 1) = 25 * (t * (3 * t - 1)) + 2 := by ring
  omega

private lemma negOnePow_one_sub_five_mul (t : ℤ) :
    ((1 - 5 * t).negOnePow : ℤ) = -(t.negOnePow : ℤ) := by
  have h : 1 - 5 * t = (1 - 6 * t) + t := by ring
  rw [h, Int.negOnePow_add]
  have hodd : (1 - 6 * t).negOnePow = -1 := by
    rw [show (1 - 6 * t : ℤ) = 2 * (-3 * t) + 1 by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, Int.negOnePow_one, one_mul]
  rw [hodd]
  simp

/-- The `5`-dissection of `eulerProd R`:
`f(-x) = A(x^5) - x * f(-x^25) - x^2 * B(x^5)`, where
`A = dissect 5 0 (eulerProd R)` and `B = -dissect 5 2 (eulerProd R)`. -/
theorem eulerProd_dissect_five (R : Type*) [CommRing R] :
    eulerProd R =
      (dissect 5 0 (eulerProd R)).expand 5 (by decide) -
        X * (eulerProdPow R 5).expand 5 (by decide) -
        X ^ 2 * (-dissect 5 2 (eulerProd R)).expand 5 (by decide) := by
  have h3 : dissect 5 3 (eulerProd R) = 0 := by
    ext n
    rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
    rintro ⟨k, hk⟩
    have := pentagonal_mod_five k
    omega
  have h4 : dissect 5 4 (eulerProd R) = 0 := by
    ext n
    rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
    rintro ⟨k, hk⟩
    have := pentagonal_mod_five k
    omega
  have h1 : dissect 5 1 (eulerProd R) = -eulerProdPow R 5 := by
    ext n
    rw [coeff_dissect, map_neg, eulerProdPow_eq_expand R (by decide)]
    by_cases h5 : 5 ∣ n
    · obtain ⟨m, rfl⟩ := h5
      rw [PowerSeries.coeff_expand_mul, eulerProd_eq_pentagonalSeries]
      by_cases hex : ∃ t : ℤ, pentagonal t = m
      · obtain ⟨t, rfl⟩ := hex
        rw [show 5 * (5 * pentagonal t) + 1 = pentagonal (1 - 5 * t) by
            rw [pentagonal_one_sub_five_mul]; ring,
          PowerSeries.coeff_pentagonalSeries_pentagonal,
          PowerSeries.coeff_pentagonalSeries_pentagonal]
        have hsign : (((1 - 5 * t).negOnePow : ℤ) : R) = -((t.negOnePow : ℤ) : R) := by
          rw [negOnePow_one_sub_five_mul, Int.cast_neg]
        simpa using hsign
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hex, neg_zero]
        refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
        rintro ⟨k, hk⟩
        obtain ⟨u, rfl⟩ := (pentagonal_mod_five_eq_one_iff k).mp (by omega)
        have ht : pentagonal (-u) = m := by
          have h := pentagonal_one_sub_five_mul (-u)
          rw [show 1 - 5 * (-u) = 5 * u + 1 by ring] at h
          omega
        exact hex ⟨-u, ht⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd 5 (by decide) _ h5, neg_zero,
        eulerProd_eq_pentagonalSeries]
      refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
      rintro ⟨k, hk⟩
      obtain ⟨u, rfl⟩ := (pentagonal_mod_five_eq_one_iff k).mp (by omega)
      have h := pentagonal_one_sub_five_mul (-u)
      rw [show 1 - 5 * (-u) = 5 * u + 1 by ring] at h
      omega
  conv_lhs => rw [sum_dissect_expand (m := 5) (by decide) (eulerProd R)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    h1, h3, h4, map_zero, mul_zero, add_zero, map_neg]
  ring

/-- Key quadratic relation in the `5`-dissection of `eulerProd ℤ`:
`A * B = f(-x^5)^2`, proved via `dissect 5 4 (f(-x)^3) = 0` from Jacobi's cube identity. -/
theorem eulerProd_dissect_five_prod :
    dissect 5 0 (eulerProd ℤ) * (-dissect 5 2 (eulerProd ℤ)) = (eulerProdPow ℤ 5) ^ 2 := by
  set A : ℤ⟦X⟧ := dissect 5 0 (eulerProd ℤ)
  set C : ℤ⟦X⟧ := eulerProdPow ℤ 5
  set B : ℤ⟦X⟧ := -dissect 5 2 (eulerProd ℤ)
  have hf : eulerProd ℤ =
      A.expand 5 (by decide) - X * C.expand 5 (by decide) - X ^ 2 * B.expand 5 (by decide) :=
    eulerProd_dissect_five ℤ
  have hzero : dissect 5 4 ((eulerProd ℤ) ^ 3) = 0 := by
    classical
    ext n
    rw [coeff_dissect, map_zero, jacobi_cube_identity]
    simp only [jacobiCubeSeries, PowerSeries.coeff_mk]
    have hno : ¬ ∃ k : ℕ, triNat k = 5 * n + 4 := by
      rintro ⟨k, hk⟩
      rcases triNat_mod_five_cases k with h | h | ⟨h, _⟩ <;> omega
    exact dite_eq_right hno
  have hexp : dissect 5 4 ((eulerProd ℤ) ^ 3) = (3 : ℤ) • (B * (A * B - C ^ 2)) := by
    rw [hf]
    set a := A.expand 5 (by decide)
    set b := B.expand 5 (by decide)
    set c := C.expand 5 (by decide)
    have hcube : (a - X * c - X ^ 2 * b) ^ 3 =
        (a ^ 3 - 3 * (c * b ^ 2 * X ^ 5)) +
        X * (-3 * (a ^ 2 * c) - b ^ 3 * X ^ 5) +
        X ^ 2 * (3 * (a * c ^ 2) - 3 * (a ^ 2 * b)) +
        X ^ 3 * (6 * (a * b * c) - c ^ 3) +
        X ^ 4 * (3 * (b * (a * b - c ^ 2))) := by
      ring
    rw [hcube]
    have h0 : dissect 5 4 (a ^ 3 - 3 * (c * b ^ 2 * X ^ 5)) = 0 := by
      have heq : a ^ 3 - 3 * (c * b ^ 2 * X ^ 5) =
          (A ^ 3 - 3 * (C * B ^ 2 * X)).expand 5 (by decide) * 1 := by
        simp [a, b, c, map_sub, map_pow, map_mul, map_ofNat, PowerSeries.expand_X]
      rw [heq, dissect_mul_expand (by decide) (by decide)]
      have h1 : dissect 5 4 (1 : ℤ⟦X⟧) = 0 := by ext n; simp [PowerSeries.coeff_one]
      rw [h1, mul_zero]
    have h1 : dissect 5 4 (X * (-3 * (a ^ 2 * c) - b ^ 3 * X ^ 5)) = 0 := by
      have heq : -3 * (a ^ 2 * c) - b ^ 3 * X ^ 5 =
          (-3 * (A ^ 2 * C) - B ^ 3 * X).expand 5 (by decide) := by
        simp [a, b, c, map_sub, map_neg, map_pow, map_mul, map_ofNat, PowerSeries.expand_X]
      rw [heq, mul_comm, dissect_mul_expand (by decide) (by decide)]
      have hX : dissect 5 4 (X : ℤ⟦X⟧) = 0 := by
        ext n; rw [coeff_dissect, map_zero, PowerSeries.coeff_X, ite_eq_right (by omega)]
      rw [hX, mul_zero]
    have h2 : dissect 5 4 (X ^ 2 * (3 * (a * c ^ 2) - 3 * (a ^ 2 * b))) = 0 := by
      have heq : 3 * (a * c ^ 2) - 3 * (a ^ 2 * b) =
          (3 * (A * C ^ 2) - 3 * (A ^ 2 * B)).expand 5 (by decide) := by
        simp [a, b, c, map_sub, map_pow, map_mul, map_ofNat]
      rw [heq, mul_comm, dissect_mul_expand (by decide) (by decide)]
      have hX2 : dissect 5 4 ((X : ℤ⟦X⟧) ^ 2) = 0 := by
        ext n; rw [coeff_dissect, map_zero, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
      rw [hX2, mul_zero]
    have h3 : dissect 5 4 (X ^ 3 * (6 * (a * b * c) - c ^ 3)) = 0 := by
      have heq : 6 * (a * b * c) - c ^ 3 =
          (6 * (A * B * C) - C ^ 3).expand 5 (by decide) := by
        simp [a, b, c, map_sub, map_pow, map_mul, map_ofNat]
      rw [heq, mul_comm, dissect_mul_expand (by decide) (by decide)]
      have hX3 : dissect 5 4 ((X : ℤ⟦X⟧) ^ 3) = 0 := by
        ext n; rw [coeff_dissect, map_zero, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
      rw [hX3, mul_zero]
    have h4 : dissect 5 4 (X ^ 4 * (3 * (b * (a * b - c ^ 2)))) =
        (3 : ℤ) • (B * (A * B - C ^ 2)) := by
      have heq : 3 * (b * (a * b - c ^ 2)) =
          (3 * (B * (A * B - C ^ 2))).expand 5 (by decide) := by
        simp [a, b, c, map_sub, map_pow, map_mul, map_ofNat]
      rw [heq, mul_comm, dissect_mul_expand (by decide) (by decide)]
      have hX4 : dissect 5 4 ((X : ℤ⟦X⟧) ^ 4) = 1 := by
        ext n
        rw [coeff_dissect, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
        by_cases hn : n = 0
        · subst hn; simp
        · rw [ite_eq_right (by omega), ite_eq_right hn]
      rw [hX4, mul_one]
      simp [zsmul_eq_mul]
    simp only [dissect_add, h0, h1, h2, h3, h4, zero_add]
  rw [hzero] at hexp
  have hBunit : IsUnit B := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : B.constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [B, map_neg, coeff_dissect, mul_zero, zero_add, eulerProd_eq_pentagonalSeries]
      have h2 : pentagonal (-1) = 2 := by
        have := two_mul_natCast_pentagonal (-1)
        omega
      rw [← h2, PowerSeries.coeff_pentagonalSeries_pentagonal]
      decide
    rw [hc]
    exact isUnit_one
  have h3zero : PowerSeries.C (3 : ℤ) * (A * B - C ^ 2) = 0 := by
    have h1 : B * (PowerSeries.C (3 : ℤ) * (A * B - C ^ 2)) = 0 := by
      simp only [zsmul_eq_mul, Int.cast_ofNat, map_ofNat] at hexp ⊢
      linear_combination -hexp
    exact hBunit.mul_left_cancel (by rwa [mul_zero])
  have hsub : A * B - C ^ 2 = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) h3zero
    rw [PowerSeries.coeff_C_mul, map_zero] at hn
    rw [map_zero]
    omega
  exact sub_eq_zero.mp hsub

private lemma det_mod5_circulant {S : Type*} [CommRing S] (A B C t : S) :
    (!![A,       0,       0,       -t * B,  -t * C;
        -C,      A,       0,       0,       -t * B;
        -B,      -C,      A,       0,       0;
        0,       -B,      -C,      A,       0;
        0,       0,       -B,      -C,      A] : Matrix (Fin 5) (Fin 5) S).det =
      A ^ 5 - 5 * A ^ 2 * B ^ 2 * C * t - 5 * A * B * C ^ 3 * t - C ^ 5 * t - B ^ 5 * t ^ 2 := by
  set M : Matrix (Fin 5) (Fin 5) S :=
    !![A,       0,       0,       -t * B,  -t * C;
       -C,      A,       0,       0,       -t * B;
       -B,      -C,      A,       0,       0;
       0,       -B,      -C,      A,       0;
       0,       0,       -B,      -C,      A]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hm00 : M 0 0 = A := rfl
  have hm01 : M 0 1 = 0 := rfl
  have hm02 : M 0 2 = 0 := rfl
  have hm03 : M 0 3 = -t * B := rfl
  have hm04 : M 0 4 = -t * C := rfl
  have h0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      !![A,  0,  0, -t * B;
         -C, A,  0,  0;
         -B, -C, A,  0;
         0,  -B, -C, A] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : M.submatrix Fin.succ (Fin.succAbove 3) =
      !![-C, A,  0,  -t * B;
         -B, -C, A,  0;
         0,  -B, -C, 0;
         0,  0,  -B, A] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : M.submatrix Fin.succ (Fin.succAbove 4) =
      !![-C, A,  0,  0;
         -B, -C, A,  0;
         0,  -B, -C, A;
         0,  0,  -B, -C] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> rfl
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  rw [hm00, hm01, hm02, hm03, hm04, h0, h3, h4, hv3, hv4]
  simp only [mul_zero, zero_mul, add_zero]
  have hd4 : ∀ (m : Matrix (Fin 4) (Fin 4) S),
      m.det =
        m 0 0 * (m 1 1 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) - m 1 2 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) + m 1 3 * (m 2 1 * m 3 2 - m 2 2 * m 3 1)) -
        m 0 1 * (m 1 0 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) - m 1 2 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) + m 1 3 * (m 2 0 * m 3 2 - m 2 2 * m 3 0)) +
        m 0 2 * (m 1 0 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) - m 1 1 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) + m 1 3 * (m 2 0 * m 3 1 - m 2 1 * m 3 0)) -
        m 0 3 * (m 1 0 * (m 2 1 * m 3 2 - m 2 2 * m 3 1) - m 1 1 * (m 2 0 * m 3 2 - m 2 2 * m 3 0) + m 1 2 * (m 2 0 * m 3 1 - m 2 1 * m 3 0)) := by
    intro m
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    dsimp [Fin.lt_def, Fin.castSucc, Fin.succ]
    ring
  rw [hd4, hd4, hd4]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.val_zero]
  ring

/-- **Ramanujan's "Most Beautiful Identity"** (MS p. 6, eq. `(4.7)`), denominator-free form
over any commutative ring `R`:
`(∑ p(5n+4) x^n) * f(-x)^6 = 5 * f(-x^5)^5`.

Catalog ID: LN_p140_eq4_7 -/
theorem ramanujan_most_beautiful_identity (R : Type*) [CommRing R] :
    dissect 5 4 (partitionGenFun R) * (eulerProd R) ^ 6 =
      (5 : R) • (eulerProdPow R 5) ^ 5 := by
  suffices hZ : dissect 5 4 (partitionGenFun ℤ) * (eulerProd ℤ) ^ 6 =
      (5 : ℤ) • (eulerProdPow ℤ 5) ^ 5 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    rw [map_mul, map_pow, map_dissect, map_partitionGenFun, map_eulerProd,
      zsmul_eq_mul, map_mul, map_pow, map_eulerProdPow, Int.cast_ofNat, map_ofNat] at hmap
    rw [PowerSeries.smul_eq_C_mul, map_ofNat]
    exact hmap
  set A : ℤ⟦X⟧ := dissect 5 0 (eulerProd ℤ)
  set C : ℤ⟦X⟧ := eulerProdPow ℤ 5
  set B : ℤ⟦X⟧ := -dissect 5 2 (eulerProd ℤ)
  have hAB : A * B = C ^ 2 := eulerProd_dissect_five_prod
  let a := A.expand 5 (by decide)
  let c := C.expand 5 (by decide)
  let b := B.expand 5 (by decide)
  have hab : a * b = c ^ 2 := by
    simp only [a, b, c, ← map_mul, ← map_pow, hAB]
  have hf : eulerProd ℤ = a - c * X - b * X ^ 2 := by
    have h0 := eulerProd_dissect_five ℤ
    change eulerProd ℤ = a - X * c - X ^ 2 * b at h0
    rw [h0]; ring
  let Q : ℤ⟦X⟧ :=
    a ^ 4 + a ^ 3 * c * X + (2 : ℤ) • (a ^ 2 * c ^ 2 * X ^ 2) +
    (3 : ℤ) • (a * c ^ 3 * X ^ 3) + (5 : ℤ) • (c ^ 4 * X ^ 4) -
    (3 : ℤ) • (c ^ 3 * b * X ^ 5) + (2 : ℤ) • (c ^ 2 * b ^ 2 * X ^ 6) -
    c * b ^ 3 * X ^ 7 + b ^ 4 * X ^ 8
  have hPQ : eulerProd ℤ * Q = a ^ 5 - (11 : ℤ) • (c ^ 5 * X ^ 5) - b ^ 5 * X ^ 10 := by
    rw [hf]
    dsimp only [Q]
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    linear_combination
      (X ^ 8 * b ^ 3 - X ^ 7 * b ^ 2 * c + 2 * X ^ 6 * b * c ^ 2 - 6 * X ^ 5 * c ^ 3
        - 2 * X ^ 4 * a * c ^ 2 - X ^ 3 * a ^ 2 * c - X ^ 2 * a ^ 3) * hab
  have hnormZ : C * (A ^ 5 - (11 : ℤ) • (C ^ 5 * X) - B ^ 5 * X ^ 2) = (eulerProd ℤ) ^ 6 := by
    suffices hC :
        (C * (A ^ 5 - (11 : ℤ) • (C ^ 5 * X) - B ^ 5 * X ^ 2)).expand 5 (by decide) =
        ((eulerProd ℤ) ^ 6).expand 5 (by decide) by
      ext n
      have h := congrArg (PowerSeries.coeff (5 * n)) hC
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at h
      exact h
    suffices hC' :
        PowerSeries.map (Int.castRingHom ℂ)
          ((C * (A ^ 5 - (11 : ℤ) • (C ^ 5 * X) - B ^ 5 * X ^ 2)).expand 5 (by decide)) =
        PowerSeries.map (Int.castRingHom ℂ) (((eulerProd ℤ) ^ 6).expand 5 (by decide)) by
      ext n
      have h := congrArg (PowerSeries.coeff n) hC'
      simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at h
      exact Int.cast_injective h
    have hcyc := eulerProd_cyclotomic_prod (p := 5) (by decide)
    dsimp only at hcyc
    set aC := PowerSeries.map (Int.castRingHom ℂ) a
    set bC := PowerSeries.map (Int.castRingHom ℂ) b
    set cC := PowerSeries.map (Int.castRingHom ℂ) c
    have hprod5 :
        ∏ j ∈ Finset.range 5,
          scalePS (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) ^ j) (eulerProd ℂ) =
          aC ^ 5 - (11 : ℂ) • (cC ^ 5 * X ^ 5) - bC ^ 5 * X ^ 10 := by
      have hdet := prod_scalePS_eq_det_dissectMat (p := 5) (by decide) (eulerProd ℂ)
      dsimp only at hdet
      rw [hdet]
      have hdis1 : dissect 5 1 (eulerProd ℤ) = -C := by
        have h := congrArg (dissect 5 1) hf
        have hd0 : dissect 5 1 a = 0 := by
          rw [show a = A.expand 5 (by decide) * 1 by rw [mul_one],
            dissect_mul_expand (by decide) (by decide)]
          have : dissect 5 1 (1 : ℤ⟦X⟧) = 0 := by ext n; simp [PowerSeries.coeff_one]
          rw [this, mul_zero]
        have hd1 : dissect 5 1 (c * X) = C := by
          rw [dissect_mul_expand (by decide) (by decide)]
          have : dissect 5 1 (X : ℤ⟦X⟧) = 1 := by
            ext n
            rw [coeff_dissect, PowerSeries.coeff_X, PowerSeries.coeff_one]
            by_cases hn : n = 0
            · subst hn; simp
            · rw [ite_eq_right (by omega), ite_eq_right hn]
          rw [this, mul_one]
        have hd2 : dissect 5 1 (b * X ^ 2) = 0 := by
          rw [dissect_mul_expand (by decide) (by decide)]
          have : dissect 5 1 ((X : ℤ⟦X⟧) ^ 2) = 0 := by
            ext n; rw [coeff_dissect, map_zero, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
          rw [this, mul_zero]
        simpa [dissect_sub, hd0, hd1, hd2] using h
      have hdis2 : dissect 5 2 (eulerProd ℤ) = -B := by simp [B]
      have hdis3 : dissect 5 3 (eulerProd ℤ) = 0 := by
        ext n
        rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
        refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
        rintro ⟨k, hk⟩; have := pentagonal_mod_five k; omega
      have hdis4 : dissect 5 4 (eulerProd ℤ) = 0 := by
        ext n
        rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
        refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
        rintro ⟨k, hk⟩; have := pentagonal_mod_five k; omega
      have hdetZ : (dissectMat 5 (eulerProd ℤ)).det =
          A ^ 5 - (11 : ℤ) • (C ^ 5 * X) - B ^ 5 * X ^ 2 := by
        have hM : dissectMat 5 (eulerProd ℤ) =
            !![A,       0,       0,       -X * B,  -X * C;
               -C,      A,       0,       0,       -X * B;
               -B,      -C,      A,       0,       0;
               0,       -B,      -C,      A,       0;
               0,       0,       -B,      -C,      A] := by
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;>
            simp [dissectMat, A, hdis1, hdis2, hdis3, hdis4]
        rw [hM, det_mod5_circulant]
        simp only [zsmul_eq_mul, Int.cast_ofNat]
        linear_combination (-5 * A * B * C * X - 10 * C ^ 3 * X) * hAB
      have hdetC : (dissectMat 5 (eulerProd ℂ)).det =
          PowerSeries.map (Int.castRingHom ℂ) (dissectMat 5 (eulerProd ℤ)).det := by
        rw [← map_eulerProd ℤ (Int.castRingHom ℂ), ← map_dissectMat]
        exact (RingHom.map_det (PowerSeries.map (Int.castRingHom ℂ))
          (dissectMat 5 (eulerProd ℤ))).symm
      rw [hdetC, hdetZ, ← map_expand_eq]
      simp only [aC, bC, cC, a, b, c, map_sub, map_pow, map_mul, PowerSeries.expand_X,
        PowerSeries.map_X, zsmul_eq_mul, PowerSeries.smul_eq_C_mul, Int.cast_ofNat, map_ofNat]
      ring
    have hLHS_eq :
        PowerSeries.map (Int.castRingHom ℂ)
          ((C * (A ^ 5 - (11 : ℤ) • (C ^ 5 * X) - B ^ 5 * X ^ 2)).expand 5 (by decide)) =
        eulerProdPow ℂ (5 * 5) * (aC ^ 5 - (11 : ℂ) • (cC ^ 5 * X ^ 5) - bC ^ 5 * X ^ 10) := by
      have hC_exp : PowerSeries.map (Int.castRingHom ℂ) (C.expand 5 (by decide)) =
          eulerProdPow ℂ (5 * 5) := by
        rw [show C = eulerProdPow ℤ 5 from rfl, eulerProdPow_eq_expand ℤ (by decide),
          expand_expand_eq (by decide) (by decide), map_expand_eq, map_eulerProd,
          eulerProdPow_eq_expand ℂ (by decide)]
      rw [map_mul, map_mul, hC_exp]
      congr 1
      simp only [aC, bC, cC, a, b, c, map_sub, map_pow, map_mul,
        PowerSeries.expand_X, PowerSeries.map_X, zsmul_eq_mul, PowerSeries.smul_eq_C_mul,
        Int.cast_ofNat, map_ofNat]
      ring
    have hRHS_eq :
        PowerSeries.map (Int.castRingHom ℂ) (((eulerProd ℤ) ^ 6).expand 5 (by decide)) =
        (eulerProdPow ℂ 5) ^ (5 + 1) := by
      rw [map_expand_eq, map_pow, map_eulerProd, map_pow, eulerProdPow_eq_expand ℂ (by decide)]
    rw [hLHS_eq, hRHS_eq, ← hprod5]
    exact hcyc
  have hnorm_exp : c * (a ^ 5 - (11 : ℤ) • (c ^ 5 * X ^ 5) - b ^ 5 * X ^ 10) =
      ((eulerProd ℤ) ^ 6).expand 5 (by decide) := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hnormZ
    conv_lhs at h =>
      simp only [map_mul, map_sub, map_pow, zsmul_eq_mul, Int.cast_ofNat, map_ofNat,
        PowerSeries.expand_X]
    simpa only [a, b, c, zsmul_eq_mul, Int.cast_ofNat, ← pow_mul] using h
  have hpg_mul : partitionGenFun ℤ * ((eulerProd ℤ) ^ 6).expand 5 (by decide) = c * Q := by
    calc partitionGenFun ℤ * ((eulerProd ℤ) ^ 6).expand 5 (by decide)
        = partitionGenFun ℤ * (c * (a ^ 5 - (11 : ℤ) • (c ^ 5 * X ^ 5) - b ^ 5 * X ^ 10)) := by
            rw [hnorm_exp]
      _ = partitionGenFun ℤ * (c * (eulerProd ℤ * Q)) := by rw [← hPQ]
      _ = (partitionGenFun ℤ * eulerProd ℤ) * (c * Q) := by ring
      _ = c * Q := by rw [partitionGenFun_mul_eulerProd, one_mul]
  have hdis := congrArg (dissect 5 4) hpg_mul
  rw [dissect_expand_mul (by decide) (by decide)] at hdis
  have hQ4 : dissect 5 4 (c * Q) = (5 : ℤ) • C ^ 5 := by
    have hsplit : c * Q =
        ((C * A ^ 4 - 3 * (C ^ 4 * B * X)).expand 5 (by decide)) +
        X * ((C * A ^ 3 * C + 2 * (C ^ 3 * B ^ 2 * X)).expand 5 (by decide)) +
        X ^ 2 * ((2 * (C * A ^ 2 * C ^ 2) - C ^ 2 * B ^ 3 * X).expand 5 (by decide)) +
        X ^ 3 * ((3 * (C * A * C ^ 3) + C * B ^ 4 * X).expand 5 (by decide)) +
        X ^ 4 * ((5 * C ^ 5).expand 5 (by decide)) := by
      dsimp only [Q]
      simp only [a, b, c, map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.expand_X,
        zsmul_eq_mul, Int.cast_ofNat]
      ring
    rw [hsplit]
    have hd0 : ∀ f : ℤ⟦X⟧, dissect 5 4 (f.expand 5 (by decide)) = 0 := fun f ↦ by
      rw [show f.expand 5 (by decide) = f.expand 5 (by decide) * 1 by rw [mul_one],
        dissect_mul_expand (by decide) (by decide)]
      have : dissect 5 4 (1 : ℤ⟦X⟧) = 0 := by ext n; simp [PowerSeries.coeff_one]
      rw [this, mul_zero]
    have hd1 : ∀ f : ℤ⟦X⟧, dissect 5 4 (X * f.expand 5 (by decide)) = 0 := fun f ↦ by
      rw [mul_comm, dissect_mul_expand (by decide) (by decide)]
      have : dissect 5 4 (X : ℤ⟦X⟧) = 0 := by
        ext n; rw [coeff_dissect, map_zero, PowerSeries.coeff_X, ite_eq_right (by omega)]
      rw [this, mul_zero]
    have hd2 : ∀ f : ℤ⟦X⟧, dissect 5 4 (X ^ 2 * f.expand 5 (by decide)) = 0 := fun f ↦ by
      rw [mul_comm, dissect_mul_expand (by decide) (by decide)]
      have : dissect 5 4 ((X : ℤ⟦X⟧) ^ 2) = 0 := by
        ext n; rw [coeff_dissect, map_zero, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
      rw [this, mul_zero]
    have hd3 : ∀ f : ℤ⟦X⟧, dissect 5 4 (X ^ 3 * f.expand 5 (by decide)) = 0 := fun f ↦ by
      rw [mul_comm, dissect_mul_expand (by decide) (by decide)]
      have : dissect 5 4 ((X : ℤ⟦X⟧) ^ 3) = 0 := by
        ext n; rw [coeff_dissect, map_zero, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
      rw [this, mul_zero]
    have hd4 : ∀ f : ℤ⟦X⟧, dissect 5 4 (X ^ 4 * f.expand 5 (by decide)) = f := fun f ↦ by
      rw [mul_comm, dissect_mul_expand (by decide) (by decide)]
      have : dissect 5 4 ((X : ℤ⟦X⟧) ^ 4) = 1 := by
        ext n
        rw [coeff_dissect, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
        by_cases hn : n = 0
        · subst hn; simp
        · rw [ite_eq_right (by omega), ite_eq_right hn]
      rw [this, mul_one]
    simp only [dissect_add, hd0, hd1, hd2, hd3, hd4, zero_add]
    simp [zsmul_eq_mul]
  exact hdis.trans hQ4

/-- **Ramanujan's "Most Beautiful Identity"** (MS p. 6, eq. `(4.7)`), explicit form:
`∑ p(5n+4) x^n = 5 * f(-x^5)^5 * (partitionGenFun R)^6`.

Catalog ID: LN_p140_eq4_7 -/
theorem ramanujan_most_beautiful_identity_explicit (R : Type*) [CommRing R] :
    dissect 5 4 (partitionGenFun R) =
      (5 : R) • ((eulerProdPow R 5) ^ 5 * (partitionGenFun R) ^ 6) := by
  have h := congrArg (· * (partitionGenFun R) ^ 6) (ramanujan_most_beautiful_identity R)
  have h1 : dissect 5 4 (partitionGenFun R) * (eulerProd R) ^ 6 * (partitionGenFun R) ^ 6 =
      dissect 5 4 (partitionGenFun R) := by
    calc dissect 5 4 (partitionGenFun R) * (eulerProd R) ^ 6 * (partitionGenFun R) ^ 6
        = dissect 5 4 (partitionGenFun R) * ((eulerProd R * partitionGenFun R) ^ 6) := by ring
      _ = dissect 5 4 (partitionGenFun R) := by rw [eulerProd_mul_partitionGenFun, one_pow, mul_one]
  simpa [h1, smul_mul_assoc] using h

end Ramanujan47

/-! ### Ramanujan's Mod-25 Partition Congruence `p(25n + 24) ≡ 0 (mod 25)` -/

section Mod25Congruence

/-- **Ramanujan's Mod-25 Partition Congruence** (generating-function form, MS p. 5, eq. `(3.7)`):
`dissect 25 24 (partitionGenFun (ZMod 25)) = 0`.

Catalog ID: LN_p139_eq3_7 -/
theorem dissect_partitionGenFun_mod25 :
    dissect 25 24 (partitionGenFun (ZMod 25)) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcomp : dissect 25 24 (partitionGenFun ℤ) =
      dissect 5 4 (dissect 5 4 (partitionGenFun ℤ)) := by
    ext n
    simp only [coeff_dissect]
    rw [show 25 * n + 24 = 5 * (5 * n + 4) + 4 by omega]
  have hinner_mod5 :
      dissect 5 4 ((eulerProdPow (ZMod 5) 5) ^ 5 * (partitionGenFun (ZMod 5)) ^ 6) = 0 := by
    have h5 : (eulerProd (ZMod 5)) ^ 5 = (eulerProd (ZMod 5)).expand 5 (by decide) := by
      rw [eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide)]
    have hpg5 : (partitionGenFun (ZMod 5)) ^ 5 = (partitionGenFun (ZMod 5)).expand 5 (by decide) := by
      have hmul : (eulerProd (ZMod 5)) ^ 5 * (partitionGenFun (ZMod 5)).expand 5 (by decide) = 1 := by
        rw [h5, ← map_mul, eulerProd_mul_partitionGenFun, map_one]
      have hmul2 : (eulerProd (ZMod 5)) ^ 5 * (partitionGenFun (ZMod 5)) ^ 5 = 1 := by
        rw [← mul_pow, eulerProd_mul_partitionGenFun, one_pow]
      exact ((isUnit_eulerProd (ZMod 5)).pow 5).mul_left_cancel (hmul2.trans hmul.symm)
    have hrew : (eulerProdPow (ZMod 5) 5) ^ 5 * (partitionGenFun (ZMod 5)) ^ 6 =
        (((eulerProd (ZMod 5)) ^ 5 * partitionGenFun (ZMod 5)).expand 5 (by decide)) *
          partitionGenFun (ZMod 5) := by
      rw [map_mul, map_pow, ← eulerProdPow_eq_expand _ (by decide), ← hpg5]
      ring
    rw [hrew, dissect_mul_expand (by decide) (by decide), dissect_partitionGenFun_mod5, mul_zero]
  ext n
  rw [coeff_dissect_partitionGenFun, map_zero]
  have hZ := congrArg (PowerSeries.coeff n)
    (hcomp.trans (by rw [ramanujan_most_beautiful_identity_explicit ℤ, dissect_smul]))
  rw [coeff_dissect_partitionGenFun, map_smul, smul_eq_mul] at hZ
  have h5dvd : (5 : ℤ) ∣
      (dissect 5 4 ((eulerProdPow ℤ 5) ^ 5 * (partitionGenFun ℤ) ^ 6)).coeff n := by
    have hm := congrArg (PowerSeries.coeff n) hinner_mod5
    have hmap : PowerSeries.map (Int.castRingHom (ZMod 5))
        (dissect 5 4 ((eulerProdPow ℤ 5) ^ 5 * (partitionGenFun ℤ) ^ 6)) =
        dissect 5 4 ((eulerProdPow (ZMod 5) 5) ^ 5 * (partitionGenFun (ZMod 5)) ^ 6) := by
      simp [map_dissect, map_mul, map_pow, map_eulerProdPow, map_partitionGenFun]
    rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom, map_zero] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hm
  obtain ⟨k, hk⟩ := h5dvd
  have h25dvd : (25 : ℤ) ∣ (partitionCount (25 * n + 24) : ℤ) := by
    refine ⟨k, ?_⟩
    rw [hZ, hk]
    ring
  exact (ZMod.natCast_eq_zero_iff (partitionCount (25 * n + 24)) 25).mpr
    (Int.ofNat_dvd.mp h25dvd)

/-- **Ramanujan's Mod-25 Partition Congruence** (arithmetic divisibility form, MS p. 5, eq. `(3.7)`):
`25 ∣ p(25n + 24)` for all `n : ℕ`.

Catalog ID: LN_p139_eq3_7 -/
theorem partitionCount_25_mul_add_24_dvd (n : ℕ) :
    25 ∣ partitionCount (25 * n + 24) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod25
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (25 * n + 24)) 25).mp h

end Mod25Congruence

end LostNotebook.PartitionTau
