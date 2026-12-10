/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.QPochhammer
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# Ramanujan's Theta Functions and the Jacobi Triple Product

This module defines Ramanujan's classical theta functions `φ(q)`, `ψ(q)`, `χ(q)`, `f(-q)`,
the alternating sign substitution `q ↦ -q`, and proves the formal **Jacobi Triple Product**
identity in both its asymmetric and symmetric forms, together with **Jacobi's Cube Identity**
`f(-q)^3 = ∑_{n ≥ 0} (-1)^n (2n + 1) q^{n(n+1)/2}` and the product representations of `φ` and `ψ`.

## Main definitions
* `LostNotebook.negSubst R`: ring automorphism `q ↦ -q` on `R⟦X⟧`.
* `LostNotebook.ramanujanFNeg R`: `f(-q) = (q; q)_∞ = eulerProd R`.
* `LostNotebook.ramanujanPhi R`: `φ(q) = ∑_{n ∈ ℤ} q^{n²} = 1 + 2 ∑_{n ≥ 1} q^{n²}`.
* `LostNotebook.ramanujanPsi R`: `ψ(q) = ∑_{n ≥ 0} q^{n(n+1)/2}`.
* `LostNotebook.ramanujanChi R`: `χ(q) = (-q; q²)_∞`.
* `LostNotebook.jtpSeries R`: bilateral series `∑_{m ∈ ℤ} (-1)^m z^m q^{m(m+1)/2}` in
  `(LaurentPolynomial R)⟦X⟧`.
* `LostNotebook.jtpSymmSeries R`: bilateral series `∑_{m ∈ ℤ} z^m q^{m²}` in
  `(LaurentPolynomial R)⟦X⟧`.

## Main results
* `LostNotebook.euler_odd_distinct`: `(q; q²)_∞ * (-q; q)_∞ = 1`.
* `LostNotebook.jacobi_triple_product`:
  `(q; q)_∞ (z q; q)_∞ (z⁻¹; q)_∞ = ∑_{m ∈ ℤ} (-1)^m z^m q^{m(m+1)/2}`.
* `LostNotebook.jacobi_triple_product_symm`:
  `(q²; q²)_∞ (-z q; q²)_∞ (-z⁻¹ q; q²)_∞ = ∑_{m ∈ ℤ} z^m q^{m²}`.
* `LostNotebook.jacobi_cube_identity`:
  `f(-q)^3 = ∑_{n ≥ 0} (-1)^n (2n + 1) q^{n(n+1)/2}`.
* `LostNotebook.ramanujanPhi_eq_prod`: `φ(q) = f(-q²) χ(q)²`.
* `LostNotebook.negSubst_ramanujanPhi_eq_prod`: `φ(-q) = f(-q) (q; q²)_∞`.
* `LostNotebook.ramanujanPsi_mul_qPochhammerInf`: `(q; q²)_∞ ψ(q) = f(-q²)`.
* `LostNotebook.ramanujanPsi_mul_eulerProd`: `f(-q) ψ(q) = f(-q²)²`.
* `LostNotebook.ramanujanPhi_dissect_two`: `φ(q) = φ(q⁴) + 2 q ψ(q⁸)`.
-/

@[expose] public section

open Finset Function PowerSeries
open scoped Polynomial

namespace LostNotebook

/-! ### Alternating Substitution `q ↦ -q` -/

section NegSubst

variable (R : Type*) [CommRing R]

/-- The ring homomorphism `q ↦ -q` on `R⟦X⟧`, given coefficientwise by `a_n ↦ (-1)^n a_n`. -/
noncomputable def negSubst : R⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ (-1 : R) ^ n * f.coeff n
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
theorem coeff_negSubst (f : R⟦X⟧) (n : ℕ) :
    (negSubst R f).coeff n = (-1 : R) ^ n * f.coeff n := by
  simp [negSubst]

@[simp]
theorem negSubst_X : negSubst R (X : R⟦X⟧) = -X := by
  ext n
  rcases eq_or_ne n 1 with rfl | hne
  · simp
  · simp [PowerSeries.coeff_X, hne]

@[simp]
theorem negSubst_C (r : R) : negSubst R (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  cases n <;> simp

@[simp]
theorem negSubst_negSubst (f : R⟦X⟧) : negSubst R (negSubst R f) = f := by
  ext n
  simp [← mul_assoc, ← mul_pow]

theorem negSubst_qPochhammerInf (a q : R⟦X⟧) :
    negSubst R (qPochhammerInf a q) = qPochhammerInf (negSubst R a) (negSubst R q) := by
  ext n
  rw [coeff_negSubst, coeff_qPochhammerInf, coeff_qPochhammerInf,
    ← coeff_negSubst, map_qPochhammer]

theorem negSubst_expand_two_mul {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    negSubst R (f.expand (2 * k) (mul_ne_zero (by decide) hk)) =
      f.expand (2 * k) (mul_ne_zero (by decide) hk) := by
  ext n
  by_cases hdiv : 2 * k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_negSubst, show 2 * k * m = 2 * (k * m) by ring, pow_mul, neg_one_sq, one_pow,
      one_mul]
  · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd _ _ _ hdiv, mul_zero]

/-- **Euler's Odd = Distinct Identity**: `(q; q²)_∞ * (-q; q)_∞ = 1`. -/
theorem euler_odd_distinct :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X = 1 := by
  have h1 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X *
      eulerProdPow R 2 = 1 * eulerProdPow R 2 := by
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 2
        = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2) *
            qPochhammerInf (-X : R⟦X⟧) X := by ring
      _ = eulerProd R * qPochhammerInf (-X : R⟦X⟧) X := by rw [← eulerProd_split_even_odd]
      _ = eulerProdPow R 2 := eulerProd_mul_neg R
      _ = 1 * eulerProdPow R 2 := (one_mul _).symm
  exact (isUnit_eulerProdPow R (by decide)).mul_right_cancel h1

end NegSubst

/-! ### Canonical Ramanujan Theta Functions -/

section Definitions

variable (R : Type*) [CommRing R]

/-- Triangular number `n(n+1)/2`. -/
def triNat (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Bilateral triangular exponent `m(m+1)/2 ∈ ℕ` for `m ∈ ℤ`. -/
def triInt (m : ℤ) : ℕ := (m * (m + 1) / 2).toNat

/-- Ramanujan's `f(-q) = (q; q)_∞ = eulerProd R`. -/
noncomputable abbrev ramanujanFNeg : R⟦X⟧ := eulerProd R

/-- Ramanujan's `φ(q) = ∑_{n ∈ ℤ} q^{n²} = 1 + 2 ∑_{n ≥ 1} q^{n²}`. -/
noncomputable def ramanujanPhi : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else if IsSquare n then 2 else 0

open Classical in
/-- Ramanujan's `ψ(q) = ∑_{n ≥ 0} q^{n(n+1)/2}`. -/
noncomputable def ramanujanPsi : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if ∃ k : ℕ, triNat k = n then 1 else 0

/-- Ramanujan's `χ(q) = (-q; q²)_∞`. -/
noncomputable def ramanujanChi : R⟦X⟧ :=
  qPochhammerInf (-X : R⟦X⟧) (X ^ 2)

open Classical in
/-- The Jacobi cube series `∑_{n ≥ 0} (-1)^n (2n + 1) q^{n(n+1)/2}`. -/
noncomputable def jacobiCubeSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if h : ∃ k : ℕ, triNat k = n then (-1 : R) ^ h.choose * (2 * (h.choose : R) + 1) else 0

@[simp]
theorem coeff_ramanujanPhi (n : ℕ) :
    (ramanujanPhi R).coeff n = if n = 0 then 1 else if IsSquare n then 2 else 0 :=
  PowerSeries.coeff_mk n _

open Classical in
@[simp]
theorem coeff_ramanujanPsi (n : ℕ) :
    (ramanujanPsi R).coeff n = if ∃ k : ℕ, triNat k = n then 1 else 0 :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_ramanujanPhi : (ramanujanPhi R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ramanujanPhi]
  simp

@[simp]
theorem constantCoeff_ramanujanPsi : (ramanujanPsi R).constantCoeff = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ramanujanPsi]
  have h0 : ∃ k : ℕ, triNat k = 0 := ⟨0, rfl⟩
  rw [ite_eq_left h0]

@[simp]
theorem constantCoeff_ramanujanChi : (ramanujanChi R).constantCoeff = 1 :=
  constantCoeff_qPochhammerInf_eq_one (by simp)

theorem map_ramanujanPhi {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanPhi R) = ramanujanPhi S := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_ramanujanPhi]
  split_ifs <;> simp [map_ofNat]

theorem map_ramanujanPsi {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanPsi R) = ramanujanPsi S := by
  classical
  ext n
  simp only [PowerSeries.coeff_map, coeff_ramanujanPsi]
  split_ifs <;> simp

theorem map_ramanujanChi {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (ramanujanChi R) = ramanujanChi S := by
  simp [ramanujanChi, map_qPochhammerInf]

theorem map_jacobiCubeSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (jacobiCubeSeries R) = jacobiCubeSeries S := by
  classical
  ext n
  simp only [PowerSeries.coeff_map, jacobiCubeSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp [map_ofNat]

/-- `χ(-q) = (q; q²)_∞`. -/
theorem negSubst_ramanujanChi :
    negSubst R (ramanujanChi R) = qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  rw [ramanujanChi, negSubst_qPochhammerInf, map_neg, negSubst_X, neg_neg, map_pow, negSubst_X,
    neg_sq]

/-- `χ(q) * χ(-q) = (q²; q⁴)_∞`. -/
theorem ramanujanChi_mul_negSubst :
    ramanujanChi R * negSubst R (ramanujanChi R) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
  rw [negSubst_ramanujanChi, ramanujanChi, mul_comm]
  have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 2) (by simp)
  have h4 : ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by rw [← pow_mul]
  rwa [h4] at h

lemma two_mul_triNat (k : ℕ) : 2 * triNat k = k * (k + 1) := by
  unfold triNat
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- Even/odd dissection of `φ(q)`: `φ(q) = φ(q⁴) + 2 q ψ(q⁸)`. -/
theorem ramanujanPhi_dissect_two :
    ramanujanPhi R = (ramanujanPhi R).expand 4 (by decide) +
      (2 : R) • (X * (ramanujanPsi R).expand 8 (by decide)) := by
  classical
  ext n
  simp only [coeff_ramanujanPhi, map_add, map_smul, smul_eq_mul]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · rw [ite_eq_right hn0]
    by_cases hsq : IsSquare n
    · rw [ite_eq_left hsq]
      obtain ⟨k, rfl⟩ := hsq
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h4 : (m + m) * (m + m) = 4 * (m * m) := by ring
        have hm0 : m * m ≠ 0 := by
          intro h; apply hn0; rw [h4, h, mul_zero]
        rw [h4, PowerSeries.coeff_expand_mul, coeff_ramanujanPhi, ite_eq_right hm0,
          ite_eq_left ⟨m, rfl⟩]
        cases hkk : 4 * (m * m) with
        | zero => exact absurd hkk (by omega)
        | succ t =>
          rw [PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_expand_of_not_dvd 8 (by decide) _ (by omega)]
          simp
      · have h8 : (2 * m + 1) * (2 * m + 1) = 8 * triNat m + 1 := by
          have h2 := two_mul_triNat m
          nlinarith
        have hnot4 : ¬ 4 ∣ (2 * m + 1) * (2 * m + 1) := by omega
        rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ hnot4, zero_add, h8,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
        have hex : ∃ k : ℕ, triNat k = triNat m := ⟨m, rfl⟩
        rw [ite_eq_left hex, mul_one]
    · rw [ite_eq_right hsq]
      have h1 : ((ramanujanPhi R).expand 4 (by decide)).coeff n = 0 := by
        by_cases h4 : 4 ∣ n
        · obtain ⟨m, rfl⟩ := h4
          have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [h])
          have hnsq : ¬ IsSquare m := by
            rintro ⟨r, rfl⟩
            exact hsq ⟨2 * r, by ring⟩
          rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPhi, ite_eq_right hm0, ite_eq_right hnsq]
        · exact PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4
      have h2 : (X * (ramanujanPsi R).expand 8 (by decide)).coeff n = 0 := by
        cases n with
        | zero => exact absurd rfl hn0
        | succ t =>
          rw [PowerSeries.coeff_succ_X_mul]
          by_cases h8 : 8 ∣ t
          · obtain ⟨m, rfl⟩ := h8
            rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
            have hntri : ¬ ∃ k : ℕ, triNat k = m := by
              rintro ⟨k, rfl⟩
              apply hsq
              refine ⟨2 * k + 1, ?_⟩
              have h2 := two_mul_triNat k
              nlinarith
            rw [ite_eq_right hntri]
          · exact PowerSeries.coeff_expand_of_not_dvd 8 (by decide) _ h8
      rw [h1, h2, mul_zero, add_zero]

end Definitions

/-! ### Arithmetic Helpers for Triangular Numbers and Squares -/

section ArithmeticHelpers

lemma triNat_strictMono : StrictMono triNat := by
  intro a b hab
  have ha := two_mul_triNat a
  have hb := two_mul_triNat b
  nlinarith

lemma triNat_injective : Function.Injective triNat :=
  triNat_strictMono.injective

lemma two_mul_triInt (m : ℤ) : (2 : ℤ) * (triInt m : ℤ) = m * (m + 1) := by
  unfold triInt
  have hnonneg : 0 ≤ m * (m + 1) := by
    rcases le_or_gt 0 m with hm | hm
    · positivity
    · have : m + 1 ≤ 0 := by omega
      nlinarith
  have hev : (2 : ℤ) ∣ m * (m + 1) := Int.even_mul_succ_self m |>.two_dvd
  have hdiv_nonneg : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg hnonneg (by norm_num)
  rw [Int.toNat_of_nonneg hdiv_nonneg]
  exact Int.mul_ediv_cancel' hev

lemma triInt_ofNat (k : ℕ) : triInt (k : ℤ) = triNat k := by
  have h1 := two_mul_triInt (k : ℤ)
  have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_triNat k
  omega

lemma triInt_neg_succ (k : ℕ) : triInt (-(k + 1 : ℤ)) = triNat k := by
  have h1 := two_mul_triInt (-(k + 1 : ℤ))
  have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_triNat k
  have h3 : (-(k + 1 : ℤ)) * (-(k + 1 : ℤ) + 1) = (k : ℤ) * ((k : ℤ) + 1) := by ring
  omega

lemma triInt_succ_add (j M : ℕ) :
    triInt ((j + 1 : ℤ) - (M + 1)) + M = triInt ((j : ℤ) - (M + 1)) + j := by
  have h1 := two_mul_triInt ((j + 1 : ℤ) - (M + 1))
  have h2 := two_mul_triInt ((j : ℤ) - (M + 1))
  have hdiff : ((j + 1 : ℤ) - (M + 1)) * (((j + 1 : ℤ) - (M + 1)) + 1) + 2 * (M : ℤ) =
      ((j : ℤ) - (M + 1)) * (((j : ℤ) - (M + 1)) + 1) + 2 * (j : ℤ) := by ring
  omega

lemma triInt_gt_of_natAbs_gt {d : ℕ} {m : ℤ} (hm : d + 1 < m.natAbs) :
    d < triInt m := by
  have h := two_mul_triInt m
  rcases le_or_gt 0 m with h0 | h0
  · have : (d + 2 : ℤ) ≤ m := by omega
    nlinarith
  · have : m ≤ -(d + 2 : ℤ) := by omega
    nlinarith

lemma sq_natAbs_gt_of_natAbs_gt {d : ℕ} {m : ℤ} (hm : d < m.natAbs) :
    d < m.natAbs * m.natAbs := by
  nlinarith

end ArithmeticHelpers

/-! ### Formal Jacobi Triple Product (Asymmetric & Symmetric) -/

section JacobiTripleProduct

open LaurentPolynomial

variable (R : Type*) [CommRing R]

private lemma laurent_coeff_add {A : Type*} [CommRing A] (p q : LaurentPolynomial A) (m : ℤ) :
    (p + q).coeff m = p.coeff m + q.coeff m := rfl

private lemma laurent_coeff_sub {A : Type*} [CommRing A] (p q : LaurentPolynomial A) (m : ℤ) :
    (p - q).coeff m = p.coeff m - q.coeff m := rfl

private lemma laurent_coeff_smul {A : Type*} [CommRing A] (a : A) (p : LaurentPolynomial A)
    (m : ℤ) : (a • p).coeff m = a * p.coeff m := rfl

private lemma laurent_coeff_T_mul {A : Type*} [CommRing A] (n : ℤ) (p : LaurentPolynomial A)
    (m : ℤ) : (T n * p).coeff m = p.coeff (m - n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, laurent_coeff_add, laurent_coeff_add, ihp, ihq]
  | C_mul_T a k =>
    have hmul : T n * (LaurentPolynomial.C k * T a) = LaurentPolynomial.C k * T (a + n) := by
      rw [LaurentPolynomial.T_add]
      ring
    rw [hmul]
    have hc : ∀ (x : A) (r : ℤ) (s : ℤ), (LaurentPolynomial.C x * T r).coeff s =
        if r = s then x else 0 := fun x r s ↦ by
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      exact Finsupp.single_apply
    rw [hc, hc]
    by_cases h : a + n = m
    · have h' : a = m - n := by omega
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : a ≠ m - n := by omega
      rw [ite_eq_right h, ite_eq_right h']

private lemma laurent_coeff_C_mul {A : Type*} [CommRing A] (a : A) (p : LaurentPolynomial A)
    (m : ℤ) : (LaurentPolynomial.C a * p).coeff m = a * p.coeff m := by
  rw [← LaurentPolynomial.smul_eq_C_mul, laurent_coeff_smul]

private lemma laurent_coeff_sum {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial A) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private noncomputable def laurentUnitT (A : Type*) [CommRing A] : (LaurentPolynomial A)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private noncomputable def laurentMap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    LaurentPolynomial A →+* LaurentPolynomial B :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ) (laurentUnitT B)

private lemma laurentMap_T {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (n : ℤ) :
    laurentMap φ (T n) = T n := by
  simp only [laurentMap, LaurentPolynomial.eval₂_T]
  change ((laurentUnitT B) ^ n).val = T n
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simp [laurentUnitT, LaurentPolynomial.T_pow]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (T (-1 : ℤ) : LaurentPolynomial B) ^ k = T (-(k : ℤ))
    rw [LaurentPolynomial.T_pow]
    simp

private lemma laurentMap_coeff {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (p : LaurentPolynomial A) (m : ℤ) : (laurentMap φ p).coeff m = φ (p.coeff m) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | C_mul_T k a =>
    rw [map_mul, laurentMap_T]
    have hC : laurentMap φ (LaurentPolynomial.C a) = LaurentPolynomial.C (φ a) := by
      simp [laurentMap]
    rw [hC, laurent_coeff_C_mul, laurent_coeff_C_mul, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply]
    split_ifs <;> simp

open Classical in
/-- The bilateral series `∑_{m ∈ ℤ} (-1)^m z^m q^{m(m+1)/2}` in `(LaurentPolynomial R)⟦X⟧`. -/
noncomputable def jtpSeries : (LaurentPolynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if h : ∃ k : ℕ, triNat k = n then
      ((-1 : R) ^ h.choose) • (T (h.choose : ℤ) - T (-(h.choose + 1 : ℤ)))
    else 0

open Classical in
/-- The symmetric bilateral series `∑_{m ∈ ℤ} z^m q^{m²}` in `(LaurentPolynomial R)⟦X⟧`. -/
noncomputable def jtpSymmSeries : (LaurentPolynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1
    else if h : ∃ k : ℕ, k * k = n then T (h.choose : ℤ) + T (-(h.choose : ℤ))
    else 0

/-- Embed `jtpSeries R` into `HahnSeries ℤ (LaurentPolynomial R)` via `HahnSeries.ofPowerSeries`. -/
noncomputable def jtpHahnSeries : HahnSeries ℤ (LaurentPolynomial R) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial R) (jtpSeries R)

lemma coeff_jtpSeries_coeff (d : ℕ) (m : ℤ) :
    ((jtpSeries R).coeff d).coeff m =
      if triInt m = d then (m.negOnePow : R) else 0 := by
  classical
  simp only [jtpSeries, PowerSeries.coeff_mk]
  by_cases h : ∃ k : ℕ, triNat k = d
  · rw [dite_eq_left h]
    set k := h.choose
    have hk : triNat k = d := h.choose_spec
    rw [laurent_coeff_smul, laurent_coeff_sub, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    by_cases hm1 : m = (k : ℤ)
    · subst hm1
      have htri : triInt (k : ℤ) = d := by rw [triInt_ofNat, hk]
      have hne : -(k + 1 : ℤ) ≠ (k : ℤ) := by omega
      rw [ite_eq_left rfl, ite_eq_right hne, sub_zero, mul_one, ite_eq_left htri,
        Int.coe_negOnePow_natCast]
      push_cast
      rfl
    · by_cases hm2 : m = -(k + 1 : ℤ)
      · subst hm2
        have htri : triInt (-(k + 1 : ℤ)) = d := by rw [triInt_neg_succ, hk]
        have hne : (k : ℤ) ≠ -(k + 1 : ℤ) := by omega
        have hpow : ((-(k + 1 : ℤ)).negOnePow : R) = -((-1 : R) ^ k) := by
          rw [Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_one]
          simp [Int.coe_negOnePow_natCast]
        rw [ite_eq_right hne, ite_eq_left rfl, zero_sub, mul_neg_one, ite_eq_left htri, hpow]
      · have hntri : triInt m ≠ d := by
          intro heq
          have h2m := two_mul_triInt m
          have h2k := two_mul_triInt (k : ℤ)
          rw [heq, ← hk, ← triInt_ofNat] at h2m
          have hfac : (m - k) * (m + k + 1) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with h0 | h0
          · exact hm1 (by omega)
          · exact hm2 (by omega)
        have h1 : (k : ℤ) ≠ m := Ne.symm hm1
        have h2 : -(k + 1 : ℤ) ≠ m := Ne.symm hm2
        rw [ite_eq_right h1, ite_eq_right h2, sub_self, mul_zero, ite_eq_right hntri]
  · rw [dite_eq_right h]
    have hntri : triInt m ≠ d := by
      intro heq
      rcases le_or_gt 0 m with h0 | h0
      · lift m to ℕ using h0
        exact h ⟨m, by rw [← triInt_ofNat, heq]⟩
      · have hpos : 0 ≤ -m - 1 := by omega
        lift (-m - 1) to ℕ using hpos with k hk
        have hm : m = -(k + 1 : ℤ) := by omega
        exact h ⟨k, by rw [← triInt_neg_succ, ← hm, heq]⟩
    simp [hntri]

lemma coeff_jtpSymmSeries_coeff (d : ℕ) (m : ℤ) :
    ((jtpSymmSeries R).coeff d).coeff m =
      if m.natAbs * m.natAbs = d then (1 : R) else 0 := by
  classical
  simp only [jtpSymmSeries, PowerSeries.coeff_mk]
  by_cases hd0 : d = 0
  · subst hd0
    rw [ite_eq_left rfl]
    by_cases hm : m = 0
    · subst hm; simp
    · have hne : m.natAbs * m.natAbs ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr hm)
        (Int.natAbs_ne_zero.mpr hm)
      have h1 : (1 : LaurentPolynomial R).coeff m = 0 := by
        rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
        exact ite_eq_right (Ne.symm hm)
      rw [h1, ite_eq_right hne]
  · rw [ite_eq_right hd0]
    by_cases h : ∃ k : ℕ, k * k = d
    · rw [dite_eq_left h]
      set k := h.choose
      have hk : k * k = d := h.choose_spec
      have hk0 : k ≠ 0 := fun h0 ↦ hd0 (by rw [← hk, h0, zero_mul])
      rw [laurent_coeff_add, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
      by_cases hm1 : m = (k : ℤ)
      · subst hm1
        have hne : -(k : ℤ) ≠ (k : ℤ) := by omega
        rw [ite_eq_left rfl, ite_eq_right hne, add_zero, ite_eq_left (by simpa using hk)]
      · by_cases hm2 : m = -(k : ℤ)
        · subst hm2
          have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
          have habs : (-(k : ℤ)).natAbs * (-(k : ℤ)).natAbs = d := by simpa using hk
          rw [ite_eq_right hne, ite_eq_left rfl, zero_add, ite_eq_left habs]
        · have hne : m.natAbs * m.natAbs ≠ d := by
            intro heq
            have hsq : m.natAbs = k := by
              rw [← hk] at heq
              rcases lt_trichotomy m.natAbs k with hlt | he | hgt
              · exact absurd heq (Nat.ne_of_lt (Nat.mul_lt_mul'' hlt hlt))
              · exact he
              · exact absurd heq (Nat.ne_of_gt (Nat.mul_lt_mul'' hgt hgt))
            rcases Int.natAbs_eq m with hpos | hneg
            · exact hm1 (by omega)
            · exact hm2 (by omega)
          have h1 : (k : ℤ) ≠ m := Ne.symm hm1
          have h2 : -(k : ℤ) ≠ m := Ne.symm hm2
          rw [ite_eq_right h1, ite_eq_right h2, add_zero, ite_eq_right hne]
    · rw [dite_eq_right h]
      have hne : m.natAbs * m.natAbs ≠ d := fun heq ↦ h ⟨m.natAbs, heq⟩
      simp [hne]

/-- Ring homomorphism `Polynomial (ℤ⟦X⟧) →+* (LaurentPolynomial ℤ)⟦X⟧` sending `z` to `T 1`
and `f(q)` to `f(q)`. -/
private noncomputable def polyToLaurentPS : Polynomial (ℤ⟦X⟧) →+* (LaurentPolynomial ℤ)⟦X⟧ :=
  Polynomial.eval₂RingHom (PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ))
    (PowerSeries.C (T 1))

private lemma polyToLaurentPS_C (f : ℤ⟦X⟧) :
    polyToLaurentPS (Polynomial.C f) =
      PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) f := by
  simp [polyToLaurentPS]

private lemma polyToLaurentPS_X :
    polyToLaurentPS Polynomial.X = PowerSeries.C (T (1 : ℤ)) := by
  simp [polyToLaurentPS]

private lemma polyToLaurentPS_monomial (j : ℕ) (f : ℤ⟦X⟧) :
    polyToLaurentPS (Polynomial.monomial j f) =
      PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) f *
        PowerSeries.C (T (j : ℤ)) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToLaurentPS_C,
    polyToLaurentPS_X, ← map_pow, LaurentPolynomial.T_pow, mul_one]

private lemma coeff_polyToLaurentPS_coeff (P : Polynomial (ℤ⟦X⟧)) (d : ℕ) (m : ℤ) :
    ((polyToLaurentPS P).coeff d).coeff m =
      if 0 ≤ m then (P.coeff m.toNat).coeff d else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, laurent_coeff_add, ihp, ihq, Polynomial.coeff_add, map_add]
    split_ifs <;> simp
  | monomial j f =>
    rw [polyToLaurentPS_monomial, Polynomial.coeff_monomial, mul_comm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, laurent_coeff_T_mul, LaurentPolynomial.C_apply]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm]
      by_cases hmj : m = (j : ℤ)
      · subst hmj
        simp
      · have hne : j ≠ m.toNat := by omega
        have hsub : m - (j : ℤ) ≠ 0 := by omega
        simp [hne, hsub]
    · rw [ite_eq_right hm]
      have hsub : m - (j : ℤ) ≠ 0 := by omega
      simp [hsub]

private lemma coeff_comp_C_mul_X {S : Type*} [CommRing S] (P : Polynomial S) (a : S) (k : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff k = a ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial j c =>
    simp only [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkj : k = j
    · subst hkj; simp [mul_comm]
    · simp [hkj]

private lemma coeff_eq_zero_of_unit_mul_eq_zero {u f : ℤ⟦X⟧} (hu : u.constantCoeff = 1)
    {d : ℕ} (h : ∀ k ≤ d, (u * f).coeff k = 0) : ∀ k ≤ d, f.coeff k = 0 := by
  have hinv : PowerSeries.invOfUnit u 1 * u = 1 :=
    PowerSeries.invOfUnit_mul u 1 (by simpa using hu)
  have hf : f = PowerSeries.invOfUnit u 1 * (u * f) := by
    rw [← mul_assoc, hinv, one_mul]
  intro k hk
  rw [hf, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hk2 : kl.2 ≤ d :=
    (HasAntidiagonal.mem_antidiagonal.mp hkl ▸ Nat.le_add_left kl.2 kl.1).trans hk
  rw [h kl.2 hk2, mul_zero]

/-! #### Asymmetric JTP via `F_N(z)` -/

private noncomputable def jtpPoly (N : ℕ) : Polynomial (ℤ⟦X⟧) :=
  (∏ k ∈ Finset.range N, (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) *
    (∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)))

private lemma eval_jtpPoly (N : ℕ) :
    polyToLaurentPS (jtpPoly N) =
      PowerSeries.C (T (N : ℤ)) *
        qPochhammer (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X N *
        qPochhammer (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧) N := by
  unfold jtpPoly qPochhammer
  rw [map_mul, map_prod, map_prod]
  have hA : (∏ k ∈ Finset.range N,
      polyToLaurentPS (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) =
      ∏ k ∈ Finset.range N,
        (1 - PowerSeries.C (T (1 : ℤ)) * (X : (LaurentPolynomial ℤ)⟦X⟧) * X ^ k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_sub, map_one, map_mul, polyToLaurentPS_C, polyToLaurentPS_X, map_pow,
      PowerSeries.map_X, pow_succ']
    ring
  have hB : (∏ k ∈ Finset.range N,
      polyToLaurentPS (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))) =
      PowerSeries.C (T (N : ℤ)) *
        ∏ k ∈ Finset.range N,
          (1 - PowerSeries.C (T (-1 : ℤ)) * (X : (LaurentPolynomial ℤ)⟦X⟧) ^ k) := by
    have hfactor : ∀ k ∈ Finset.range N,
        polyToLaurentPS (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)) =
          PowerSeries.C (T (1 : ℤ)) *
            (1 - PowerSeries.C (T (-1 : ℤ)) * (X : (LaurentPolynomial ℤ)⟦X⟧) ^ k) := by
      intro k _
      rw [map_sub, polyToLaurentPS_X, polyToLaurentPS_C, map_pow, PowerSeries.map_X,
        mul_sub, mul_one, ← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero, map_one, one_mul]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  rw [hA, hB]
  ring

private lemma jtpPoly_functional_eq (M : ℕ) :
    (Polynomial.C ((X : ℤ⟦X⟧) ^ M) - Polynomial.X) *
      (jtpPoly (M + 1)).comp (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) =
      Polynomial.C ((X : ℤ⟦X⟧) ^ M) *
        (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (M + 2)) * Polynomial.X) * jtpPoly (M + 1) := by
  unfold jtpPoly
  rw [Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
  set A := ∏ k ∈ Finset.range (M + 1),
    (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)
  set B := ∏ k ∈ Finset.range (M + 1),
    (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))
  have hA : (1 - Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
      (∏ k ∈ Finset.range (M + 1),
        (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X).comp
          (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X)) =
      (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (M + 2)) * Polynomial.X) * A := by
    have hcomp : ∀ k ∈ Finset.range (M + 1),
        (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X).comp
          (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) =
          1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 2)) * Polynomial.X := by
      intro k _
      simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← map_mul, ← pow_succ]
    rw [Finset.prod_congr rfl hcomp]
    have h1 : (1 - Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
        (∏ k ∈ Finset.range (M + 1),
          (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 2)) * Polynomial.X)) =
        ∏ k ∈ Finset.range (M + 2),
          (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X) := by
      rw [Finset.prod_range_succ' (n := M + 1), pow_one, mul_comm]
    rw [h1, Finset.prod_range_succ, mul_comm]
  have hB : (Polynomial.C ((X : ℤ⟦X⟧) ^ M) - Polynomial.X) *
      (∏ k ∈ Finset.range (M + 1),
        (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)).comp
          (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X)) =
      Polynomial.C ((X : ℤ⟦X⟧) ^ M) * (1 - Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) * B := by
    have hcomp : ∀ k ∈ Finset.range (M + 1),
        (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)).comp
          (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) =
          Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k) := by
      intro k _
      simp [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [Finset.prod_congr rfl hcomp, Finset.prod_range_succ', pow_zero, map_one]
    have hfactor : ∀ k ∈ Finset.range M,
        Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) =
          Polynomial.C (X : ℤ⟦X⟧) * (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)) := by
      intro k _
      rw [pow_succ', map_mul, mul_sub]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← map_pow]
    have hBsplit : B = (∏ k ∈ Finset.range M,
        (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))) *
        (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ M)) :=
      Finset.prod_range_succ _ M
    rw [hBsplit]
    ring
  calc (Polynomial.C ((X : ℤ⟦X⟧) ^ M) - Polynomial.X) *
        ((∏ k ∈ Finset.range (M + 1),
            (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X).comp
              (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X)) *
          (∏ k ∈ Finset.range (M + 1),
            (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)).comp
              (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X)))
      = ((Polynomial.C ((X : ℤ⟦X⟧) ^ M) - Polynomial.X) *
          (∏ k ∈ Finset.range (M + 1),
            (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)).comp
              (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X))) *
          (∏ k ∈ Finset.range (M + 1),
            (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X).comp
              (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X)) := by ring
    _ = Polynomial.C ((X : ℤ⟦X⟧) ^ M) *
          ((1 - Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
            (∏ k ∈ Finset.range (M + 1),
              (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X).comp
                (Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X))) * B := by
        rw [hB]; ring
    _ = Polynomial.C ((X : ℤ⟦X⟧) ^ M) *
          (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (M + 2)) * Polynomial.X) * (A * B) := by
        rw [hA]; ring

private lemma coeff_jtpPoly_zero (N : ℕ) :
    (jtpPoly N).coeff 0 = (-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ (N * (N - 1) / 2) := by
  unfold jtpPoly
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_prod]
  have h1 : (∏ k ∈ Finset.range N,
      Polynomial.eval 0 (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)) = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simp
  have h2 : (∏ k ∈ Finset.range N,
      Polynomial.eval 0 (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))) =
      (-1 : ℤ⟦X⟧) ^ N * (X : ℤ⟦X⟧) ^ (N * (N - 1) / 2) := by
    have hterm : ∀ k ∈ Finset.range N,
        Polynomial.eval 0 (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)) =
          (-1 : ℤ⟦X⟧) * X ^ k := by
      intro k _
      simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
  rw [h1, one_mul, h2]

private lemma jtpPoly_coeff_formula (M : ℕ) :
    ∀ j ≤ 2 * (M + 1),
      (jtpPoly (M + 1)).coeff j * qPochhammer (X : ℤ⟦X⟧) X j *
          qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j) =
        (((j : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧) *
          (X : ℤ⟦X⟧) ^ triInt ((j : ℤ) - (M + 1)) *
          qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1)) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [coeff_jtpPoly_zero, qPochhammer_zero, mul_one, Nat.sub_zero, Nat.add_sub_cancel]
    have htri : triInt (((0 : ℕ) : ℤ) - (M + 1)) = (M + 1) * M / 2 := by
      have h := triInt_neg_succ M
      unfold triNat at h
      simpa [mul_comm] using h
    have hsign : ((((0 : ℕ) : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧) = (-1 : ℤ⟦X⟧) ^ (M + 1) := by
      rw [Nat.cast_zero, zero_sub, Int.negOnePow_neg]
      have habs : ((M : ℤ) + 1).natAbs = M + 1 := by omega
      simp [Int.coe_negOnePow, habs]
    rw [htri, hsign]
  | succ j ih =>
    intro hj
    have hrec : (X : ℤ⟦X⟧) ^ M * (1 - X ^ (j + 1)) * (jtpPoly (M + 1)).coeff (j + 1) =
        -(X ^ j * (1 - X ^ (2 * (M + 1) - j))) * (jtpPoly (M + 1)).coeff j := by
      have hfe := congrArg (fun P ↦ P.coeff (j + 1)) (jtpPoly_functional_eq M)
      simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        coeff_comp_C_mul_X] at hfe
      have hsub_rhs : (Polynomial.C ((X : ℤ⟦X⟧) ^ M) *
            (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (M + 2)) * Polynomial.X) *
            jtpPoly (M + 1)).coeff (j + 1) =
          X ^ M * (jtpPoly (M + 1)).coeff (j + 1) -
            X ^ (2 * M + 2) * (jtpPoly (M + 1)).coeff j := by
        have hrew : Polynomial.C ((X : ℤ⟦X⟧) ^ M) *
            (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (M + 2)) * Polynomial.X) * jtpPoly (M + 1) =
            Polynomial.C ((X : ℤ⟦X⟧) ^ M) * jtpPoly (M + 1) -
              Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 2)) * (Polynomial.X * jtpPoly (M + 1)) := by
          have hp : (X : ℤ⟦X⟧) ^ M * X ^ (M + 2) = X ^ (2 * M + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_sub, mul_one, sub_mul, ← mul_assoc, ← mul_assoc, ← map_mul, hp]
        rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hsub_rhs] at hfe
      have hexp : (X : ℤ⟦X⟧) ^ (2 * M + 2) = X ^ j * X ^ (2 * (M + 1) - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp] at hfe
      linear_combination -hfe
    have hmul : (X : ℤ⟦X⟧) ^ M *
        ((jtpPoly (M + 1)).coeff (j + 1) * qPochhammer (X : ℤ⟦X⟧) X (j + 1) *
          qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - (j + 1))) =
        (X : ℤ⟦X⟧) ^ M *
          ((((j + 1 : ℕ) : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧) *
            (X : ℤ⟦X⟧) ^ triInt (((j + 1 : ℕ) : ℤ) - (M + 1)) *
            qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1)) := by
      have hqp1 : qPochhammer (X : ℤ⟦X⟧) X (j + 1) =
          qPochhammer (X : ℤ⟦X⟧) X j * (1 - X ^ (j + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have hqp2 : qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j) =
          qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - (j + 1)) *
            (1 - X ^ (2 * (M + 1) - j)) := by
        have hidx : 2 * (M + 1) - j = (2 * (M + 1) - (j + 1)) + 1 := by omega
        conv_lhs => rw [hidx]
        rw [qPochhammer_succ, ← pow_succ', ← hidx]
      have hstep := ih (by omega)
      have hsign : ((((j + 1 : ℕ) : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧) =
          -((((j : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧)) := by
        have : (((j + 1 : ℕ) : ℤ) - (M + 1)) = ((j : ℤ) - (M + 1)) + 1 := by push_cast; ring
        rw [this, Int.negOnePow_add, Int.negOnePow_one]
        push_cast
        ring
      have htri : (X : ℤ⟦X⟧) ^ M * (X : ℤ⟦X⟧) ^ triInt (((j + 1 : ℕ) : ℤ) - (M + 1)) =
          (X : ℤ⟦X⟧) ^ j * (X : ℤ⟦X⟧) ^ triInt ((j : ℤ) - (M + 1)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have := triInt_succ_add j M
        push_cast
        omega
      calc (X : ℤ⟦X⟧) ^ M *
            ((jtpPoly (M + 1)).coeff (j + 1) * qPochhammer (X : ℤ⟦X⟧) X (j + 1) *
              qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - (j + 1)))
          = ((X : ℤ⟦X⟧) ^ M * (1 - X ^ (j + 1)) * (jtpPoly (M + 1)).coeff (j + 1)) *
              qPochhammer (X : ℤ⟦X⟧) X j *
              qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - (j + 1)) := by
            rw [hqp1]; ring
        _ = -(X : ℤ⟦X⟧) ^ j *
              ((jtpPoly (M + 1)).coeff j * qPochhammer (X : ℤ⟦X⟧) X j *
                qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j)) := by
            rw [hrec, hqp2]; ring
        _ = -(X : ℤ⟦X⟧) ^ j *
              ((((j : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧) *
                (X : ℤ⟦X⟧) ^ triInt ((j : ℤ) - (M + 1)) *
                qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1))) := by
            rw [hstep]
        _ = (X : ℤ⟦X⟧) ^ M *
              ((((j + 1 : ℕ) : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧) *
              (X : ℤ⟦X⟧) ^ triInt (((j + 1 : ℕ) : ℤ) - (M + 1)) *
              qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1)) := by
            rw [hsign]
            have htri' : (X : ℤ⟦X⟧) ^ j * (X : ℤ⟦X⟧) ^ triInt ((j : ℤ) - (M + 1)) =
                (X : ℤ⟦X⟧) ^ M * (X : ℤ⟦X⟧) ^ triInt (((j + 1 : ℕ) : ℤ) - (M + 1)) :=
              htri.symm
            linear_combination -((((j : ℤ) - (M + 1)).negOnePow : ℤ⟦X⟧) *
              qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1))) * htri'
    have hXne : (X : ℤ⟦X⟧) ^ M ≠ 0 := pow_ne_zero M PowerSeries.X_ne_zero
    exact mul_left_cancel₀ hXne (by simpa only [mul_assoc] using hmul)

private lemma jacobi_triple_product_int :
    eulerProd (LaurentPolynomial ℤ) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧) =
      jtpSeries ℤ := by
  ext d m
  rw [coeff_jtpSeries_coeff]
  set M := 2 * d + 2
  set N := M + 1
  have hNgt : d < N := by omega
  have hqX : (X : (LaurentPolynomial ℤ)⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hprod_stab :
      (eulerProd (LaurentPolynomial ℤ) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧)).coeff d =
      (qPochhammer (X : (LaurentPolynomial ℤ)⟦X⟧) X N *
        (qPochhammer (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X N *
          qPochhammer (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧) N)).coeff d := by
    rw [mul_assoc]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm)
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm)
        (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm))
  rw [hprod_stab]
  set Q := qPochhammer (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X N *
    qPochhammer (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧) N
  have hQ_coeff : ∀ k : ℕ, (Q.coeff k).coeff m =
      if 0 ≤ m + (N : ℤ) then ((jtpPoly N).coeff (m + (N : ℤ)).toNat).coeff k else 0 := by
    intro k
    have hev := eval_jtpPoly N
    have hshift : ((polyToLaurentPS (jtpPoly N)).coeff k).coeff (m + (N : ℤ)) =
        (Q.coeff k).coeff m := by
      rw [hev, mul_assoc, PowerSeries.coeff_C_mul, laurent_coeff_T_mul, add_sub_cancel_right]
    rw [← hshift, coeff_polyToLaurentPS_coeff]
  have hmap_qp : qPochhammer (X : (LaurentPolynomial ℤ)⟦X⟧) X N =
      PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (qPochhammer (X : ℤ⟦X⟧) X N) := by
    rw [map_qPochhammer, PowerSeries.map_X]
  have hLHS :
      ((qPochhammer (X : (LaurentPolynomial ℤ)⟦X⟧) X N * Q).coeff d).coeff m =
      (qPochhammer (X : ℤ⟦X⟧) X N *
        (if 0 ≤ m + (N : ℤ) then (jtpPoly N).coeff (m + (N : ℤ)).toNat else 0)).coeff d := by
    rw [hmap_qp, PowerSeries.coeff_mul, laurent_coeff_sum, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [PowerSeries.coeff_map, laurent_coeff_C_mul, hQ_coeff]
    split_ifs <;> simp
  rw [hLHS]
  by_cases hbound : m.natAbs ≤ d + 1
  · have hpos : 0 ≤ m + (N : ℤ) := by omega
    rw [ite_eq_left hpos]
    set j := (m + (N : ℤ)).toNat
    have hj_eq : (j : ℤ) - (M + 1) = m := by omega
    have hj_le : j ≤ 2 * (M + 1) := by omega
    have hform := jtpPoly_coeff_formula M j hj_le
    rw [hj_eq] at hform
    have hj_gt : d < j := by omega
    have h2Nj_gt : d < 2 * (M + 1) - j := by omega
    have h2N_gt : d < 2 * (M + 1) := by omega
    have hstab : ∀ K, d < K → ∀ k ≤ d,
        (qPochhammer (X : ℤ⟦X⟧) X K).coeff k = (eulerProd ℤ).coeff k :=
      fun K hK k hk ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)
    have heq_prod : ∀ k ≤ d,
        (eulerProd ℤ * ((jtpPoly N).coeff j * eulerProd ℤ -
          (m.negOnePow : ℤ⟦X⟧) * X ^ triInt m)).coeff k = 0 := by
      intro k hk
      rw [mul_sub, map_sub, sub_eq_zero]
      have hL : (eulerProd ℤ * ((jtpPoly N).coeff j * eulerProd ℤ)).coeff k =
          ((jtpPoly N).coeff j * qPochhammer (X : ℤ⟦X⟧) X j *
            qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j)).coeff k := by
        rw [show eulerProd ℤ * ((jtpPoly N).coeff j * eulerProd ℤ) =
            (jtpPoly N).coeff j * eulerProd ℤ * eulerProd ℤ by ring]
        exact coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
            (fun s hs ↦ (hstab j hj_gt s (hs.trans (ht.trans hk))).symm))
          (fun t ht ↦ (hstab (2 * (M + 1) - j) h2Nj_gt t (ht.trans hk)).symm)
      have hR : (eulerProd ℤ * ((m.negOnePow : ℤ⟦X⟧) * X ^ triInt m)).coeff k =
          ((m.negOnePow : ℤ⟦X⟧) * X ^ triInt m *
            qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1))).coeff k := by
        rw [mul_comm]
        exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
          (fun t ht ↦ (hstab (2 * (M + 1)) h2N_gt t (ht.trans hk)).symm)
      rw [hL, hR, hform]
    have hdiff := coeff_eq_zero_of_unit_mul_eq_zero (constantCoeff_eulerProd ℤ) heq_prod d le_rfl
    have hres : ((jtpPoly N).coeff j * eulerProd ℤ).coeff d =
        ((m.negOnePow : ℤ⟦X⟧) * X ^ triInt m).coeff d := by
      rw [map_sub, sub_eq_zero] at hdiff
      exact hdiff
    have hswap : (qPochhammer (X : ℤ⟦X⟧) X N * (jtpPoly N).coeff j).coeff d =
        ((jtpPoly N).coeff j * eulerProd ℤ).coeff d := by
      rw [mul_comm]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
        (fun k hk ↦ hstab N hNgt k hk)
    rw [hswap, hres]
    have hC : (m.negOnePow : ℤ⟦X⟧) = PowerSeries.C (m.negOnePow : ℤ) := by
      simp [Int.coe_negOnePow]
    rw [hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : triInt m = d
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
      rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  · push Not at hbound
    have htri_gt : d < triInt m := triInt_gt_of_natAbs_gt hbound
    rw [ite_eq_right (Nat.ne_of_gt htri_gt)]
    by_cases hpos : 0 ≤ m + (N : ℤ)
    · rw [ite_eq_left hpos]
      set j := (m + (N : ℤ)).toNat
      by_cases hj_le : j ≤ 2 * (M + 1)
      · have hj_eq : (j : ℤ) - (M + 1) = m := by omega
        have hform := jtpPoly_coeff_formula M j hj_le
        rw [hj_eq] at hform
        have hu_const : (qPochhammer (X : ℤ⟦X⟧) X j *
            qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j)).constantCoeff = 1 := by
          have h1 : ∀ k, (qPochhammer (X : ℤ⟦X⟧) X k).constantCoeff = 1 := fun k ↦ by
            simp [qPochhammer, map_prod]
          rw [map_mul, h1, h1, one_mul]
        have hzero : ∀ k ≤ d,
            ((qPochhammer (X : ℤ⟦X⟧) X j * qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j)) *
              (jtpPoly N).coeff j).coeff k = 0 := by
          intro k hk
          rw [show (qPochhammer (X : ℤ⟦X⟧) X j * qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j)) *
              (jtpPoly N).coeff j =
              (jtpPoly N).coeff j * qPochhammer (X : ℤ⟦X⟧) X j *
                qPochhammer (X : ℤ⟦X⟧) X (2 * (M + 1) - j) by ring, hform, mul_assoc,
              mul_comm ((m.negOnePow : ℤ⟦X⟧)), mul_assoc, PowerSeries.coeff_X_pow_mul']
          exact ite_eq_right (by omega)
        have hc0 := coeff_eq_zero_of_unit_mul_eq_zero hu_const hzero
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        have hk2 : kl.2 ≤ d :=
          HasAntidiagonal.mem_antidiagonal.mp hkl ▸ Nat.le_add_left kl.2 kl.1
        rw [hc0 kl.2 hk2, mul_zero]
      · have hdeg : (jtpPoly N).natDegree ≤ 2 * N := by
          unfold jtpPoly
          refine Polynomial.natDegree_mul_le.trans ?_
          have hdegA : (∏ k ∈ Finset.range N,
              (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X)).natDegree ≤ N := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            calc ∑ k ∈ Finset.range N,
                  (1 - Polynomial.C ((X : ℤ⟦X⟧) ^ (k + 1)) * Polynomial.X).natDegree
                ≤ ∑ _k ∈ Finset.range N, 1 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  refine (Polynomial.natDegree_sub_le _ _).trans ?_
                  simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
                  exact (Polynomial.natDegree_mul_le).trans (by simp)
              _ = N := by simp
          have hdegB : (∏ k ∈ Finset.range N,
              (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k))).natDegree ≤ N := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            calc ∑ k ∈ Finset.range N,
                  (Polynomial.X - Polynomial.C ((X : ℤ⟦X⟧) ^ k)).natDegree
                ≤ ∑ _k ∈ Finset.range N, 1 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
              _ = N := by simp
          omega
        have hcj : (jtpPoly N).coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcj, mul_zero, map_zero]
    · rw [ite_eq_right hpos, mul_zero, map_zero]

/-- **Jacobi Triple Product Identity** (asymmetric form) over any commutative ring `R`:
`(q; q)_∞ * (z q; q)_∞ * (z⁻¹; q)_∞ = ∑_{m ∈ ℤ} (-1)^m z^m q^{m(m+1)/2}`. -/
theorem jacobi_triple_product :
    eulerProd (LaurentPolynomial R) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial R)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1))) (X : (LaurentPolynomial R)⟦X⟧) =
      jtpSeries R := by
  let φ : LaurentPolynomial ℤ →+* LaurentPolynomial R := laurentMap (Int.castRingHom R)
  have h := congrArg (PowerSeries.map φ) jacobi_triple_product_int
  have hLHS : PowerSeries.map φ
      (eulerProd (LaurentPolynomial ℤ) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧)) =
      eulerProd (LaurentPolynomial R) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial R)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1))) (X : (LaurentPolynomial R)⟦X⟧) := by
    simp [φ, map_mul, map_eulerProd, map_qPochhammerInf, PowerSeries.map_C, PowerSeries.map_X,
      laurentMap_T]
  have hRHS : PowerSeries.map φ (jtpSeries ℤ) = jtpSeries R := by
    ext d m
    rw [PowerSeries.coeff_map, coeff_jtpSeries_coeff, laurentMap_coeff, coeff_jtpSeries_coeff]
    split_ifs <;> simp
  rw [← hLHS, ← hRHS, h]

/-! #### Symmetric JTP via `G_N(z)` -/

private noncomputable def jtpSymmPoly (N : ℕ) : Polynomial (ℤ⟦X⟧) :=
  (∏ k ∈ Finset.range N, (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X)) *
    (∏ k ∈ Finset.range N, (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))))

private lemma eval_jtpSymmPoly (N : ℕ) :
    polyToLaurentPS (jtpSymmPoly N) =
      PowerSeries.C (T (N : ℤ)) *
        qPochhammer (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) N *
        qPochhammer (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) N := by
  unfold jtpSymmPoly qPochhammer
  rw [map_mul, map_prod, map_prod]
  have hA : (∏ k ∈ Finset.range N,
      polyToLaurentPS (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X)) =
      ∏ k ∈ Finset.range N,
        (1 - -(PowerSeries.C (T (1 : ℤ)) * (X : (LaurentPolynomial ℤ)⟦X⟧)) * (X ^ 2) ^ k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_add, map_one, map_mul, polyToLaurentPS_C, polyToLaurentPS_X, map_pow,
      PowerSeries.map_X, neg_mul, sub_neg_eq_add, pow_add, pow_one, pow_mul]
    ring
  have hB : (∏ k ∈ Finset.range N,
      polyToLaurentPS (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))) =
      PowerSeries.C (T (N : ℤ)) *
        ∏ k ∈ Finset.range N,
          (1 - -(PowerSeries.C (T (-1 : ℤ)) * (X : (LaurentPolynomial ℤ)⟦X⟧)) * (X ^ 2) ^ k) := by
    have hfactor : ∀ k ∈ Finset.range N,
        polyToLaurentPS (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))) =
          PowerSeries.C (T (1 : ℤ)) *
            (1 - -(PowerSeries.C (T (-1 : ℤ)) * (X : (LaurentPolynomial ℤ)⟦X⟧)) * (X ^ 2) ^ k) := by
      intro k _
      rw [map_add, polyToLaurentPS_X, polyToLaurentPS_C, map_pow, PowerSeries.map_X,
        neg_mul, sub_neg_eq_add, mul_add, mul_one, pow_add, pow_one, pow_mul]
      have hT : PowerSeries.C (T (1 : ℤ)) * PowerSeries.C (T (-1 : ℤ)) =
          (1 : (LaurentPolynomial ℤ)⟦X⟧) := by
        rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
      calc PowerSeries.C (T (1 : ℤ)) + ((X : (LaurentPolynomial ℤ)⟦X⟧) ^ 2) ^ k * X
          = PowerSeries.C (T (1 : ℤ)) +
              (PowerSeries.C (T (1 : ℤ)) * PowerSeries.C (T (-1 : ℤ))) *
                (((X : (LaurentPolynomial ℤ)⟦X⟧) ^ 2) ^ k * X) := by rw [hT, one_mul]
        _ = PowerSeries.C (T (1 : ℤ)) +
              PowerSeries.C (T (1 : ℤ)) *
                (PowerSeries.C (T (-1 : ℤ)) * X * (X ^ 2) ^ k) := by ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  rw [hA, hB]
  ring

private lemma jtpSymmPoly_functional_eq (M : ℕ) :
    (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1))) *
      (jtpSymmPoly (M + 1)).comp (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X) =
      Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) *
        (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 3)) * Polynomial.X) * jtpSymmPoly (M + 1) := by
  unfold jtpSymmPoly
  rw [Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
  set A := ∏ k ∈ Finset.range (M + 1),
    (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X)
  set B := ∏ k ∈ Finset.range (M + 1),
    (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))
  have hA : (1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
      (∏ k ∈ Finset.range (M + 1),
        (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X).comp
          (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X)) =
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 3)) * Polynomial.X) * A := by
    have hcomp : ∀ k ∈ Finset.range (M + 1),
        (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X).comp
          (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X) =
          1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * (k + 1) + 1)) * Polynomial.X := by
      intro k _
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← map_mul, ← pow_add]
      congr 3
    rw [Finset.prod_congr rfl hcomp]
    have h1 : (1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
        (∏ k ∈ Finset.range (M + 1),
          (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * (k + 1) + 1)) * Polynomial.X)) =
        ∏ k ∈ Finset.range (M + 2),
          (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X) := by
      rw [Finset.prod_range_succ' (n := M + 1), mul_zero, zero_add, pow_one, mul_comm]
    rw [h1, Finset.prod_range_succ, mul_comm]
    have hexp : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
    rw [hexp]
  have hB : (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1))) *
      (∏ k ∈ Finset.range (M + 1),
        (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))).comp
          (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X)) =
      Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) * (1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) * B := by
    have hcomp : ∀ k ∈ Finset.range (M + 1),
        (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))).comp
          (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X) =
          Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X +
            Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) := by
      intro k _
      simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
    rw [Finset.prod_congr rfl hcomp, Finset.prod_range_succ', mul_zero, zero_add, pow_one]
    have hfactor : ∀ k ∈ Finset.range M,
        Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X +
            Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * (k + 1) + 1)) =
          Polynomial.C ((X : ℤ⟦X⟧) ^ 2) *
            (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))) := by
      intro k _
      have hexp : (X : ℤ⟦X⟧) ^ (2 * (k + 1) + 1) = X ^ 2 * X ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp, map_mul, mul_add]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← map_pow, ← pow_mul]
    have h0 : Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X + Polynomial.C (X : ℤ⟦X⟧) =
        Polynomial.C (X : ℤ⟦X⟧) * (1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) := by
      rw [sq, map_mul]; ring
    have hBsplit : B = (∏ k ∈ Finset.range M,
        (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))) *
        (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1))) :=
      Finset.prod_range_succ _ M
    have hpow : Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M)) * Polynomial.C (X : ℤ⟦X⟧) =
        Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) := by
      rw [← map_mul, pow_succ]
    rw [h0, hBsplit]
    calc (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1))) *
          (Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M)) *
            (∏ k ∈ Finset.range M, (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))) *
            (Polynomial.C (X : ℤ⟦X⟧) * (1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X)))
        = (Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M)) * Polynomial.C (X : ℤ⟦X⟧)) *
            (1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
            ((∏ k ∈ Finset.range M, (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))) *
              (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)))) := by ring
      _ = Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) *
            (1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
            ((∏ k ∈ Finset.range M, (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))) *
              (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)))) := by rw [hpow]
  calc (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1))) *
        ((∏ k ∈ Finset.range (M + 1),
            (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X).comp
              (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X)) *
          (∏ k ∈ Finset.range (M + 1),
            (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))).comp
              (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X)))
      = ((Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1))) *
          (∏ k ∈ Finset.range (M + 1),
            (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))).comp
              (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X))) *
          (∏ k ∈ Finset.range (M + 1),
            (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X).comp
              (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X)) := by ring
    _ = Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) *
          ((1 + Polynomial.C (X : ℤ⟦X⟧) * Polynomial.X) *
            (∏ k ∈ Finset.range (M + 1),
              (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X).comp
                (Polynomial.C ((X : ℤ⟦X⟧) ^ 2) * Polynomial.X))) * B := by
        rw [hB]; ring
    _ = Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) *
          (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 3)) * Polynomial.X) * (A * B) := by
        rw [hA]; ring

private lemma coeff_jtpSymmPoly_zero (N : ℕ) :
    (jtpSymmPoly N).coeff 0 = (X : ℤ⟦X⟧) ^ (N * N) := by
  unfold jtpSymmPoly
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_prod]
  have h1 : (∏ k ∈ Finset.range N,
      Polynomial.eval 0 (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X)) = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simp
  have h2 : (∏ k ∈ Finset.range N,
      Polynomial.eval 0 (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))) =
      (X : ℤ⟦X⟧) ^ (N * N) := by
    have hterm : ∀ k ∈ Finset.range N,
        Polynomial.eval 0 (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))) =
          (X : ℤ⟦X⟧) ^ (2 * k + 1) := by
      intro k _
      simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    exact hsum N
  rw [h1, one_mul, h2]

private lemma jtpSymmPoly_coeff_formula (M : ℕ) :
    ∀ j ≤ 2 * (M + 1),
      (jtpSymmPoly (M + 1)).coeff j * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j) =
        (X : ℤ⟦X⟧) ^ ((((j : ℤ) - (M + 1)).natAbs) * (((j : ℤ) - (M + 1)).natAbs)) *
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1)) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [coeff_jtpSymmPoly_zero, qPochhammer_zero, mul_one, Nat.sub_zero]
    have habs : (((0 : ℕ) : ℤ) - (M + 1)).natAbs = M + 1 := by omega
    rw [habs]
  | succ j ih =>
    intro hj
    have hrec : (X : ℤ⟦X⟧) ^ (2 * M + 1) * (1 - (X ^ 2) ^ (j + 1)) *
          (jtpSymmPoly (M + 1)).coeff (j + 1) =
        (X ^ (2 * j) * (1 - (X ^ 2) ^ (2 * (M + 1) - j))) *
          (jtpSymmPoly (M + 1)).coeff j := by
      have hfe := congrArg (fun P ↦ P.coeff (j + 1)) (jtpSymmPoly_functional_eq M)
      simp only [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        coeff_comp_C_mul_X] at hfe
      have hsub_rhs : (Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) *
            (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 3)) * Polynomial.X) *
            jtpSymmPoly (M + 1)).coeff (j + 1) =
          X ^ (2 * M + 1) * (jtpSymmPoly (M + 1)).coeff (j + 1) +
            X ^ (4 * M + 4) * (jtpSymmPoly (M + 1)).coeff j := by
        have hrew : Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) *
            (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 3)) * Polynomial.X) * jtpSymmPoly (M + 1) =
            Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * M + 1)) * jtpSymmPoly (M + 1) +
              Polynomial.C ((X : ℤ⟦X⟧) ^ (4 * M + 4)) * (Polynomial.X * jtpSymmPoly (M + 1)) := by
          have hp : (X : ℤ⟦X⟧) ^ (2 * M + 1) * X ^ (2 * M + 3) = X ^ (4 * M + 4) := by
            rw [← pow_add]; congr 1; omega
          rw [mul_add, mul_one, add_mul, ← mul_assoc, ← mul_assoc, ← map_mul, hp]
        rw [hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hsub_rhs] at hfe
      have hp1 : ((X : ℤ⟦X⟧) ^ 2) ^ j = X ^ (2 * j) := by rw [← pow_mul]
      have hp2 : (X : ℤ⟦X⟧) ^ (4 * M + 4) = X ^ (2 * j) * (X ^ 2) ^ (2 * (M + 1) - j) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hp1, hp2] at hfe
      linear_combination -hfe
    have hmul : (X : ℤ⟦X⟧) ^ (2 * M + 1) *
        ((jtpSymmPoly (M + 1)).coeff (j + 1) * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (j + 1) *
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - (j + 1))) =
        (X : ℤ⟦X⟧) ^ (2 * M + 1) *
          (X : ℤ⟦X⟧) ^ ((((j + 1 : ℕ) : ℤ) - (M + 1)).natAbs *
            (((j + 1 : ℕ) : ℤ) - (M + 1)).natAbs) *
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1)) := by
      have hqp1 : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (j + 1) =
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j * (1 - (X ^ 2) ^ (j + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have hqp2 : qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j) =
          qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - (j + 1)) *
            (1 - (X ^ 2) ^ (2 * (M + 1) - j)) := by
        have hidx : 2 * (M + 1) - j = (2 * (M + 1) - (j + 1)) + 1 := by omega
        conv_lhs => rw [hidx]
        rw [qPochhammer_succ, ← pow_succ', ← hidx]
      have hstep := ih (by omega)
      have hsq : (X : ℤ⟦X⟧) ^ (2 * M + 1) *
          (X : ℤ⟦X⟧) ^ ((((j + 1 : ℕ) : ℤ) - (M + 1)).natAbs *
            (((j + 1 : ℕ) : ℤ) - (M + 1)).natAbs) =
          (X : ℤ⟦X⟧) ^ (2 * j) *
            (X : ℤ⟦X⟧) ^ (((j : ℤ) - (M + 1)).natAbs * ((j : ℤ) - (M + 1)).natAbs) := by
        rw [← pow_add, ← pow_add]
        congr 1
        zify
        simp only [← sq, sq_abs]
        ring
      calc (X : ℤ⟦X⟧) ^ (2 * M + 1) *
            ((jtpSymmPoly (M + 1)).coeff (j + 1) * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (j + 1) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - (j + 1)))
          = ((X : ℤ⟦X⟧) ^ (2 * M + 1) * (1 - (X ^ 2) ^ (j + 1)) *
              (jtpSymmPoly (M + 1)).coeff (j + 1)) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - (j + 1)) := by
            rw [hqp1]; ring
        _ = (X : ℤ⟦X⟧) ^ (2 * j) *
              ((jtpSymmPoly (M + 1)).coeff j * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
                qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j)) := by
            rw [hrec, hqp2]; ring
        _ = (X : ℤ⟦X⟧) ^ (2 * j) *
              ((X : ℤ⟦X⟧) ^ (((j : ℤ) - (M + 1)).natAbs * ((j : ℤ) - (M + 1)).natAbs) *
                qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1))) := by
            rw [hstep]
        _ = (X : ℤ⟦X⟧) ^ (2 * M + 1) *
              (X : ℤ⟦X⟧) ^ ((((j + 1 : ℕ) : ℤ) - (M + 1)).natAbs *
                (((j + 1 : ℕ) : ℤ) - (M + 1)).natAbs) *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1)) := by
            rw [← mul_assoc, ← hsq]
    have hXne : (X : ℤ⟦X⟧) ^ (2 * M + 1) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    exact mul_left_cancel₀ hXne (by simpa only [mul_assoc] using hmul)

private lemma jacobi_triple_product_symm_int :
    eulerProdPow (LaurentPolynomial ℤ) 2 *
        qPochhammerInf (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) *
        qPochhammerInf (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) =
      jtpSymmSeries ℤ := by
  ext d m
  rw [coeff_jtpSymmSeries_coeff]
  set M := 2 * d + 2
  set N := M + 1
  have hNgt : d < N := by omega
  have hqX2 : ((X : (LaurentPolynomial ℤ)⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hqX2Z : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hprod_stab :
      (eulerProdPow (LaurentPolynomial ℤ) 2 *
        qPochhammerInf (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) *
        qPochhammerInf (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2)).coeff d =
      (qPochhammer ((X : (LaurentPolynomial ℤ)⟦X⟧) ^ 2) (X ^ 2) N *
        (qPochhammer (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) N *
          qPochhammer (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) N)).coeff d := by
    rw [mul_assoc]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX2 (by omega)).symm)
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX2 (by omega)).symm)
        (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX2 (by omega)).symm))
  rw [hprod_stab]
  set Q := qPochhammer (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) N *
    qPochhammer (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) N
  have hQ_coeff : ∀ k : ℕ, (Q.coeff k).coeff m =
      if 0 ≤ m + (N : ℤ) then ((jtpSymmPoly N).coeff (m + (N : ℤ)).toNat).coeff k else 0 := by
    intro k
    have hev := eval_jtpSymmPoly N
    have hshift : ((polyToLaurentPS (jtpSymmPoly N)).coeff k).coeff (m + (N : ℤ)) =
        (Q.coeff k).coeff m := by
      rw [hev, mul_assoc, PowerSeries.coeff_C_mul, laurent_coeff_T_mul, add_sub_cancel_right]
    rw [← hshift, coeff_polyToLaurentPS_coeff]
  have hmap_qp : qPochhammer ((X : (LaurentPolynomial ℤ)⟦X⟧) ^ 2) (X ^ 2) N =
      PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) N) := by
    rw [map_qPochhammer, map_pow, PowerSeries.map_X]
  have hLHS :
      ((qPochhammer ((X : (LaurentPolynomial ℤ)⟦X⟧) ^ 2) (X ^ 2) N * Q).coeff d).coeff m =
      (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) N *
        (if 0 ≤ m + (N : ℤ) then (jtpSymmPoly N).coeff (m + (N : ℤ)).toNat else 0)).coeff d := by
    rw [hmap_qp, PowerSeries.coeff_mul, laurent_coeff_sum, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [PowerSeries.coeff_map, laurent_coeff_C_mul, hQ_coeff]
    split_ifs <;> simp
  rw [hLHS]
  by_cases hbound : m.natAbs ≤ d
  · have hpos : 0 ≤ m + (N : ℤ) := by omega
    rw [ite_eq_left hpos]
    set j := (m + (N : ℤ)).toNat
    have hj_eq : (j : ℤ) - (M + 1) = m := by omega
    have hj_le : j ≤ 2 * (M + 1) := by omega
    have hform := jtpSymmPoly_coeff_formula M j hj_le
    rw [hj_eq] at hform
    have hj_gt : d < j := by omega
    have h2Nj_gt : d < 2 * (M + 1) - j := by omega
    have h2N_gt : d < 2 * (M + 1) := by omega
    have hstab : ∀ K, d < K → ∀ k ≤ d,
        (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) K).coeff k = (eulerProdPow ℤ 2).coeff k :=
      fun K hK k hk ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX2Z (by omega)
    have heq_prod : ∀ k ≤ d,
        (eulerProdPow ℤ 2 * ((jtpSymmPoly N).coeff j * eulerProdPow ℤ 2 -
          (X : ℤ⟦X⟧) ^ (m.natAbs * m.natAbs))).coeff k = 0 := by
      intro k hk
      rw [mul_sub, map_sub, sub_eq_zero]
      have hL : (eulerProdPow ℤ 2 * ((jtpSymmPoly N).coeff j * eulerProdPow ℤ 2)).coeff k =
          ((jtpSymmPoly N).coeff j * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
            qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j)).coeff k := by
        rw [show eulerProdPow ℤ 2 * ((jtpSymmPoly N).coeff j * eulerProdPow ℤ 2) =
            (jtpSymmPoly N).coeff j * eulerProdPow ℤ 2 * eulerProdPow ℤ 2 by ring]
        exact coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
            (fun s hs ↦ (hstab j hj_gt s (hs.trans (ht.trans hk))).symm))
          (fun t ht ↦ (hstab (2 * (M + 1) - j) h2Nj_gt t (ht.trans hk)).symm)
      have hR : (eulerProdPow ℤ 2 * (X : ℤ⟦X⟧) ^ (m.natAbs * m.natAbs)).coeff k =
          ((X : ℤ⟦X⟧) ^ (m.natAbs * m.natAbs) *
            qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1))).coeff k := by
        rw [mul_comm]
        exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
          (fun t ht ↦ (hstab (2 * (M + 1)) h2N_gt t (ht.trans hk)).symm)
      rw [hL, hR, hform]
    have hdiff := coeff_eq_zero_of_unit_mul_eq_zero
      (constantCoeff_eulerProdPow ℤ (by decide)) heq_prod d le_rfl
    have hres : ((jtpSymmPoly N).coeff j * eulerProdPow ℤ 2).coeff d =
        ((X : ℤ⟦X⟧) ^ (m.natAbs * m.natAbs)).coeff d := by
      rw [map_sub, sub_eq_zero] at hdiff
      exact hdiff
    have hswap : (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) N * (jtpSymmPoly N).coeff j).coeff d =
        ((jtpSymmPoly N).coeff j * eulerProdPow ℤ 2).coeff d := by
      rw [mul_comm]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) (fun k hk ↦ hstab N hNgt k hk)
    rw [hswap, hres, PowerSeries.coeff_X_pow]
    by_cases h : m.natAbs * m.natAbs = d
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · push Not at hbound
    have hsq_gt : d < m.natAbs * m.natAbs := sq_natAbs_gt_of_natAbs_gt hbound
    rw [ite_eq_right (Nat.ne_of_gt hsq_gt)]
    by_cases hpos : 0 ≤ m + (N : ℤ)
    · rw [ite_eq_left hpos]
      set j := (m + (N : ℤ)).toNat
      by_cases hj_le : j ≤ 2 * (M + 1)
      · have hj_eq : (j : ℤ) - (M + 1) = m := by omega
        have hform := jtpSymmPoly_coeff_formula M j hj_le
        rw [hj_eq] at hform
        have hu_const : (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
            qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j)).constantCoeff = 1 := by
          have h1 : ∀ k, (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) k).constantCoeff = 1 := fun k ↦ by
            simp [qPochhammer, map_prod]
          rw [map_mul, h1, h1, one_mul]
        have hzero : ∀ k ≤ d,
            ((qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
              qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j)) *
              (jtpSymmPoly N).coeff j).coeff k = 0 := by
          intro k hk
          rw [show (qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
                qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j)) *
              (jtpSymmPoly N).coeff j =
              (jtpSymmPoly N).coeff j * qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) j *
                qPochhammer ((X : ℤ⟦X⟧) ^ 2) (X ^ 2) (2 * (M + 1) - j) by ring,
              hform, PowerSeries.coeff_X_pow_mul']
          exact ite_eq_right (by omega)
        have hc0 := coeff_eq_zero_of_unit_mul_eq_zero hu_const hzero
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        have hk2 : kl.2 ≤ d :=
          HasAntidiagonal.mem_antidiagonal.mp hkl ▸ Nat.le_add_left kl.2 kl.1
        rw [hc0 kl.2 hk2, mul_zero]
      · have hdeg : (jtpSymmPoly N).natDegree ≤ 2 * N := by
          unfold jtpSymmPoly
          refine Polynomial.natDegree_mul_le.trans ?_
          have hdegA : (∏ k ∈ Finset.range N,
              (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X)).natDegree ≤ N := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            calc ∑ k ∈ Finset.range N,
                  (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)) * Polynomial.X).natDegree
                ≤ ∑ _k ∈ Finset.range N, 1 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  refine (Polynomial.natDegree_add_le _ _).trans ?_
                  simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
                  exact (Polynomial.natDegree_mul_le).trans (by simp)
              _ = N := by simp
          have hdegB : (∏ k ∈ Finset.range N,
              (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1)))).natDegree ≤ N := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            calc ∑ k ∈ Finset.range N,
                  (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (2 * k + 1))).natDegree
                ≤ ∑ _k ∈ Finset.range N, 1 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  exact (Polynomial.natDegree_add_le _ _).trans (by simp)
              _ = N := by simp
          omega
        have hcj : (jtpSymmPoly N).coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcj, mul_zero, map_zero]
    · rw [ite_eq_right hpos, mul_zero, map_zero]

/-- **Jacobi Triple Product Identity** (symmetric form) over any commutative ring `R`:
`(q²; q²)_∞ * (-z q; q²)_∞ * (-z⁻¹ q; q²)_∞ = ∑_{m ∈ ℤ} z^m q^{m²}`. -/
theorem jacobi_triple_product_symm :
    eulerProdPow (LaurentPolynomial R) 2 *
        qPochhammerInf (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial R)⟦X⟧))) (X ^ 2) *
        qPochhammerInf (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial R)⟦X⟧))) (X ^ 2) =
      jtpSymmSeries R := by
  let φ : LaurentPolynomial ℤ →+* LaurentPolynomial R := laurentMap (Int.castRingHom R)
  have h := congrArg (PowerSeries.map φ) jacobi_triple_product_symm_int
  have hLHS : PowerSeries.map φ
      (eulerProdPow (LaurentPolynomial ℤ) 2 *
        qPochhammerInf (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) *
        qPochhammerInf (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2)) =
      eulerProdPow (LaurentPolynomial R) 2 *
        qPochhammerInf (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial R)⟦X⟧))) (X ^ 2) *
        qPochhammerInf (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial R)⟦X⟧))) (X ^ 2) := by
    simp [φ, map_mul, map_neg, map_pow, map_eulerProdPow, map_qPochhammerInf, PowerSeries.map_C,
      PowerSeries.map_X, laurentMap_T]
  have hRHS : PowerSeries.map φ (jtpSymmSeries ℤ) = jtpSymmSeries R := by
    ext d m
    rw [PowerSeries.coeff_map, coeff_jtpSymmSeries_coeff, laurentMap_coeff,
      coeff_jtpSymmSeries_coeff]
    split_ifs <;> simp
  rw [← hLHS, ← hRHS, h]

/-! #### Classical Corollaries: Jacobi's Cube Identity and Ramanujan `φ`, `ψ`, `χ` Products -/

/-- **Jacobi's Cube Identity** over any commutative ring `R`:
`f(-q)^3 = (q; q)_∞^3 = ∑_{n ≥ 0} (-1)^n (2n + 1) q^{n(n+1)/2}`. -/
theorem jacobi_cube_identity :
    (eulerProd R) ^ 3 = jacobiCubeSeries R := by
  classical
  suffices hZ : (eulerProd ℤ) ^ 3 = jacobiCubeSeries ℤ by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_pow, map_eulerProd, map_jacobiCubeSeries] using h
  have hshift : qPochhammerInf (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧) =
      PowerSeries.C (1 - T (-1 : ℤ)) *
        qPochhammerInf (PowerSeries.C (T (-1)) * X) (X : (LaurentPolynomial ℤ)⟦X⟧) := by
    simpa [map_sub, map_one] using
      qPochhammerInf_shift (a := PowerSeries.C (T (-1 : ℤ)))
        (q := (X : (LaurentPolynomial ℤ)⟦X⟧)) PowerSeries.constantCoeff_X
  have hfac :
      PowerSeries.C (1 - T (-1 : ℤ)) *
        (eulerProd (LaurentPolynomial ℤ) *
          qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X *
          qPochhammerInf (PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X) =
      jtpSeries ℤ := by
    have h := jacobi_triple_product_int
    rw [hshift] at h
    linear_combination h
  let S : (LaurentPolynomial ℤ)⟦X⟧ :=
    PowerSeries.mk fun n ↦
      if h : ∃ k : ℕ, triNat k = n then
        ((-1 : ℤ) ^ h.choose) • ∑ j ∈ Finset.Icc (-(h.choose : ℤ)) (h.choose : ℤ), T j
      else 0
  have hS : PowerSeries.C (1 - T (-1 : ℤ)) * S = jtpSeries ℤ := by
    ext1 n
    rw [PowerSeries.coeff_C_mul]
    simp only [S, jtpSeries, PowerSeries.coeff_mk]
    split_ifs with h
    · set k := h.choose
      rw [mul_smul_comm]
      congr 1
      rw [sub_mul, one_mul, Finset.mul_sum]
      ext m
      rw [laurent_coeff_sub, laurent_coeff_sum, laurent_coeff_sum]
      simp only [laurent_coeff_T_mul, LaurentPolynomial.T_apply]
      have h1 : (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), if j = m then (1 : ℤ) else 0) =
          if -(k : ℤ) ≤ m ∧ m ≤ k then 1 else 0 := by
        simp [Finset.sum_ite_eq']
      have h2 : (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          if j = m - (-1 : ℤ) then (1 : ℤ) else 0) =
          if -(k : ℤ) ≤ m + 1 ∧ m + 1 ≤ k then 1 else 0 := by
        simp [Finset.sum_ite_eq', sub_neg_eq_add]
      rw [h1, h2, laurent_coeff_sub, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
      split_ifs <;> omega
    · simp
  have hne : (1 - T (-1 : ℤ) : LaurentPolynomial ℤ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 0) h0
    rw [laurent_coeff_sub, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply] at h1
    simp at h1
  have hcancel :
      eulerProd (LaurentPolynomial ℤ) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X = S := by
    ext1 n
    have hn := congrArg (PowerSeries.coeff n) (hfac.trans hS.symm)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
    exact mul_left_cancel₀ hne hn
  let ev1 : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
  have hevT : ∀ m : ℤ, ev1 (T m) = 1 := fun m ↦ by
    simp [ev1]
  have hev := congrArg (PowerSeries.map ev1) hcancel
  have hL : PowerSeries.map ev1
      (eulerProd (LaurentPolynomial ℤ) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X) =
      (eulerProd ℤ) ^ 3 := by
    simp only [map_mul, map_eulerProd, map_qPochhammerInf, PowerSeries.map_C, PowerSeries.map_X,
      hevT, map_one, one_mul]
    rw [show qPochhammerInf (X : ℤ⟦X⟧) X = eulerProd ℤ from rfl]
    ring
  have hR : PowerSeries.map ev1 S = jacobiCubeSeries ℤ := by
    ext n
    simp only [PowerSeries.coeff_map, S, jacobiCubeSeries, PowerSeries.coeff_mk]
    split_ifs with h
    · set k := h.choose
      rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_id, map_sum]
      simp only [hevT, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have hcard : (((k : ℤ) + 1 - -(k : ℤ)).toNat : ℤ) = 2 * (k : ℤ) + 1 := by omega
      rw [hcard]
    · simp
  rw [← hL, ← hR, hev]

/-- Product identity for Ramanujan's `ψ(q)`: `(q; q²)_∞ * ψ(q) = f(-q²)`. -/
theorem ramanujanPsi_mul_qPochhammerInf :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R = eulerProdPow R 2 := by
  classical
  suffices hZ : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * ramanujanPsi ℤ = eulerProdPow ℤ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_qPochhammerInf, map_ramanujanPsi, map_eulerProdPow] using h
  let evNeg : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
  have hevT : ∀ m : ℤ, evNeg (T m) = m.negOnePow := fun m ↦ by
    simp only [evNeg, LaurentPolynomial.eval₂_T, Int.negOnePow_def]
  have hev := congrArg (PowerSeries.map evNeg) jacobi_triple_product_int
  have hL : PowerSeries.map evNeg
      (eulerProd (LaurentPolynomial ℤ) *
        qPochhammerInf (PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧)) X *
        qPochhammerInf (PowerSeries.C (T (-1))) (X : (LaurentPolynomial ℤ)⟦X⟧)) =
      (2 : ℤ) • (eulerProd ℤ * (qPochhammerInf (-X : ℤ⟦X⟧) X) ^ 2) := by
    simp only [map_mul, map_eulerProd, map_qPochhammerInf, PowerSeries.map_C, PowerSeries.map_X,
      hevT]
    have h1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
    have h2 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
    rw [h1, h2, map_neg, map_one, neg_one_mul]
    rw [qPochhammerInf_shift (a := (-1 : ℤ⟦X⟧)) (q := X) PowerSeries.constantCoeff_X,
      sub_neg_eq_add, neg_one_mul, show (1 : ℤ⟦X⟧) + 1 = (2 : ℤ) • 1 by norm_num]
    simp [sq]
    ring
  have hR : PowerSeries.map evNeg (jtpSeries ℤ) = (2 : ℤ) • ramanujanPsi ℤ := by
    ext n
    rw [PowerSeries.coeff_map, map_smul, coeff_ramanujanPsi]
    simp only [jtpSeries, PowerSeries.coeff_mk]
    split_ifs with h
    · set k := h.choose
      rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_id, map_sub, hevT, hevT]
      have h1 : ((k : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ k := by simp [Int.coe_negOnePow_natCast]
      have h2 : ((-(k + 1 : ℤ)).negOnePow : ℤ) = -((-1 : ℤ) ^ k) := by
        rw [Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_one]
        simp [Int.coe_negOnePow_natCast]
      rw [h1, h2, sub_neg_eq_add, ← two_mul, ← mul_assoc, mul_comm ((-1 : ℤ) ^ k) 2, mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one, zsmul_eq_mul, mul_one]
      rfl
    · simp
  have h2eq : eulerProd ℤ * (qPochhammerInf (-X : ℤ⟦X⟧) X) ^ 2 = ramanujanPsi ℤ := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) (hL.symm.trans (hev.trans hR))
    rw [map_smul, map_smul, zsmul_eq_mul, zsmul_eq_mul] at hn
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hn
  calc qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * ramanujanPsi ℤ
      = qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) *
          (eulerProd ℤ * (qPochhammerInf (-X : ℤ⟦X⟧) X) ^ 2) := by rw [h2eq]
    _ = (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * qPochhammerInf (-X : ℤ⟦X⟧) X) *
          (eulerProd ℤ * qPochhammerInf (-X : ℤ⟦X⟧) X) := by ring
    _ = 1 * eulerProdPow ℤ 2 := by rw [euler_odd_distinct, eulerProd_mul_neg]
    _ = eulerProdPow ℤ 2 := one_mul _

/-- Product identity: `f(-q) * ψ(q) = f(-q²)²`. -/
theorem ramanujanPsi_mul_eulerProd :
    eulerProd R * ramanujanPsi R = (eulerProdPow R 2) ^ 2 := by
  calc eulerProd R * ramanujanPsi R
      = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2) * ramanujanPsi R := by
        rw [← eulerProd_split_even_odd]
    _ = eulerProdPow R 2 * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R) := by ring
    _ = eulerProdPow R 2 * eulerProdPow R 2 := by rw [ramanujanPsi_mul_qPochhammerInf]
    _ = (eulerProdPow R 2) ^ 2 := (sq _).symm

/-- Product representation of Ramanujan's `φ(q)`: `φ(q) = f(-q²) * χ(q)²`. -/
theorem ramanujanPhi_eq_prod :
    ramanujanPhi R = eulerProdPow R 2 * (ramanujanChi R) ^ 2 := by
  classical
  suffices hZ : ramanujanPhi ℤ = eulerProdPow ℤ 2 * (ramanujanChi ℤ) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_pow, map_ramanujanPhi, map_eulerProdPow, map_ramanujanChi] using h
  let ev1 : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
  have hevT : ∀ m : ℤ, ev1 (T m) = 1 := fun m ↦ by simp [ev1]
  have hev := congrArg (PowerSeries.map ev1) jacobi_triple_product_symm_int
  have hL : PowerSeries.map ev1
      (eulerProdPow (LaurentPolynomial ℤ) 2 *
        qPochhammerInf (-(PowerSeries.C (T 1) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2) *
        qPochhammerInf (-(PowerSeries.C (T (-1)) * (X : (LaurentPolynomial ℤ)⟦X⟧))) (X ^ 2)) =
      eulerProdPow ℤ 2 * (ramanujanChi ℤ) ^ 2 := by
    simp only [map_mul, map_neg, map_pow, map_eulerProdPow, map_qPochhammerInf, PowerSeries.map_C,
      PowerSeries.map_X, hevT, map_one, one_mul]
    rw [show qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 2) = ramanujanChi ℤ from rfl]
    ring
  have hR : PowerSeries.map ev1 (jtpSymmSeries ℤ) = ramanujanPhi ℤ := by
    ext n
    simp only [PowerSeries.coeff_map, jtpSymmSeries, PowerSeries.coeff_mk, coeff_ramanujanPhi]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [ite_eq_right hn0, ite_eq_right hn0]
      by_cases hsq : IsSquare n
      · have hex : ∃ k : ℕ, k * k = n := by
          obtain ⟨k, rfl⟩ := hsq
          exact ⟨k, rfl⟩
        rw [dite_eq_left hex, ite_eq_left hsq, map_add, hevT, hevT]
        norm_num
      · have hnex : ¬ ∃ k : ℕ, k * k = n := by
          rintro ⟨k, rfl⟩
          exact hsq ⟨k, rfl⟩
        rw [dite_eq_right hnex, ite_eq_right hsq, map_zero]
  rw [← hR, ← hev, hL]

/-- Product representation of `φ(-q)`: `φ(-q) = f(-q) * (q; q²)_∞`. -/
theorem negSubst_ramanujanPhi_eq_prod :
    negSubst R (ramanujanPhi R) = eulerProd R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  rw [ramanujanPhi_eq_prod, map_mul, map_pow, negSubst_ramanujanChi]
  have hev2 : negSubst R (eulerProdPow R 2) = eulerProdPow R 2 := by
    rw [eulerProdPow_eq_expand R (by decide)]
    simpa using negSubst_expand_two_mul R (k := 1) one_ne_zero (eulerProd R)
  rw [hev2, eulerProd_split_even_odd]
  ring

/-- Classical identity `φ(q) * φ(-q) = φ(-q²)²`. -/
theorem ramanujanPhi_mul_negSubst :
    ramanujanPhi R * negSubst R (ramanujanPhi R) =
      ((negSubst R (ramanujanPhi R)).expand 2 (by decide)) ^ 2 := by
  have hexp : (negSubst R (ramanujanPhi R)).expand 2 (by decide) =
      eulerProdPow R 2 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    rw [negSubst_ramanujanPhi_eq_prod, map_mul, ← eulerProdPow_eq_expand R (by decide),
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul]
  rw [hexp, negSubst_ramanujanPhi_eq_prod, ramanujanPhi_eq_prod, eulerProd_split_even_odd]
  have hchi : ramanujanChi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    rw [← negSubst_ramanujanChi, ramanujanChi_mul_negSubst]
  calc eulerProdPow R 2 * (ramanujanChi R) ^ 2 *
        (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 *
          qPochhammerInf (X : R⟦X⟧) (X ^ 2))
      = (eulerProdPow R 2) ^ 2 *
          (ramanujanChi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) ^ 2 := by ring
    _ = (eulerProdPow R 2 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) ^ 2 := by
        rw [hchi]; ring

end JacobiTripleProduct

end LostNotebook
