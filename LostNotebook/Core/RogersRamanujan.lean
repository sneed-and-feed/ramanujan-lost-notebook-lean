/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.RamanujanTheta

/-!
# Rogers-Ramanujan Functions and Identities

This module defines the Rogers-Ramanujan functions `G(q)` and `H(q)` in both their canonical
infinite product forms and their hypergeometric sum forms, proves the generalized Jacobi Triple
Product specialization `(q^k; q^k)_∞ (q^{k-r}; q^k)_∞ (q^r; q^k)_∞`, proves **both Rogers-Ramanujan
identities** (`rogersGSum R = rogersG R` and `rogersHSum R = rogersH R`) over any commutative ring
`R`, and establishes the foundational identities needed for Ramanujan's Forty Identities
(Lost Notebook pp. 236–237).

## Main definitions
* `LostNotebook.rogersGDenom R`: `(X; X⁵)_∞ * (X⁴; X⁵)_∞`.
* `LostNotebook.rogersHDenom R`: `(X²; X⁵)_∞ * (X³; X⁵)_∞`.
* `LostNotebook.rogersG R`: `1 / ((X; X⁵)_∞ * (X⁴; X⁵)_∞)` via `PowerSeries.invOfUnit`.
* `LostNotebook.rogersH R`: `1 / ((X²; X⁵)_∞ * (X³; X⁵)_∞)` via `PowerSeries.invOfUnit`.
* `LostNotebook.rogersGSum R`: `∑_{n ≥ 0} q^{n²} / (q; q)_n`.
* `LostNotebook.rogersHSum R`: `∑_{n ≥ 0} q^{n(n+1)} / (q; q)_n`.
* `LostNotebook.jtpPowSeries R k r`: `∑_{m ∈ ℤ} (-1)^m q^{k m(m+1)/2 - r m}`.

## Main results
* `LostNotebook.rogersG_mul_rogersH_mul_eulerProd`: `G(q) * H(q) * f(-q) = f(-q⁵)`.
* `LostNotebook.jacobi_triple_product_pow`:
  `(q^k; q^k)_∞ (q^{k-r}; q^k)_∞ (q^r; q^k)_∞ = jtpPowSeries R k r` for `0 < r < k`.
* `LostNotebook.rogersGSum_eq_rogersG`: **First Rogers-Ramanujan Identity** (`rogersGSum R = rogersG R`).
* `LostNotebook.rogersHSum_eq_rogersH`: **Second Rogers-Ramanujan Identity** (`rogersHSum R = rogersH R`).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Canonical Product Definitions of `G(q)` and `H(q)` -/

section ProductDefs

variable (R : Type*) [CommRing R]

/-- Denominator of `G(q)`: `(q; q⁵)_∞ * (q⁴; q⁵)_∞`. -/
noncomputable def rogersGDenom : R⟦X⟧ :=
  qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5)

/-- Denominator of `H(q)`: `(q²; q⁵)_∞ * (q³; q⁵)_∞`. -/
noncomputable def rogersHDenom : R⟦X⟧ :=
  qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5)

/-- The first Rogers-Ramanujan function `G(q) = 1 / ((q; q⁵)_∞ * (q⁴; q⁵)_∞)` in `R⟦X⟧`. -/
noncomputable def rogersG : R⟦X⟧ :=
  PowerSeries.invOfUnit (rogersGDenom R) 1

/-- The second Rogers-Ramanujan function `H(q) = 1 / ((q²; q⁵)_∞ * (q³; q⁵)_∞)` in `R⟦X⟧`. -/
noncomputable def rogersH : R⟦X⟧ :=
  PowerSeries.invOfUnit (rogersHDenom R) 1

@[simp]
theorem constantCoeff_rogersGDenom : (rogersGDenom R).constantCoeff = 1 := by
  simp [rogersGDenom]

@[simp]
theorem constantCoeff_rogersHDenom : (rogersHDenom R).constantCoeff = 1 := by
  simp [rogersHDenom]

theorem isUnit_rogersGDenom : IsUnit (rogersGDenom R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rogersGDenom]
  exact isUnit_one

theorem isUnit_rogersHDenom : IsUnit (rogersHDenom R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rogersHDenom]
  exact isUnit_one

@[simp]
theorem constantCoeff_rogersG : (rogersG R).constantCoeff = 1 := by
  simp [rogersG]

@[simp]
theorem constantCoeff_rogersH : (rogersH R).constantCoeff = 1 := by
  simp [rogersH]

theorem isUnit_rogersG : IsUnit (rogersG R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rogersG]
  exact isUnit_one

theorem isUnit_rogersH : IsUnit (rogersH R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rogersH]
  exact isUnit_one

@[simp]
theorem rogersG_mul_denom : rogersG R * rogersGDenom R = 1 :=
  PowerSeries.invOfUnit_mul (rogersGDenom R) 1 (by simp)

@[simp]
theorem denom_mul_rogersG : rogersGDenom R * rogersG R = 1 :=
  PowerSeries.mul_invOfUnit (rogersGDenom R) 1 (by simp)

@[simp]
theorem rogersH_mul_denom : rogersH R * rogersHDenom R = 1 :=
  PowerSeries.invOfUnit_mul (rogersHDenom R) 1 (by simp)

@[simp]
theorem denom_mul_rogersH : rogersHDenom R * rogersH R = 1 :=
  PowerSeries.mul_invOfUnit (rogersHDenom R) 1 (by simp)

theorem rogersG_eq_inv {K : Type*} [Field K] : rogersG K = (rogersGDenom K)⁻¹ := by
  have h1 : rogersGDenom K * rogersG K = 1 := denom_mul_rogersG K
  have h2 : rogersGDenom K * (rogersGDenom K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  exact (isUnit_rogersGDenom K).mul_left_cancel (h1.trans h2.symm)

theorem rogersH_eq_inv {K : Type*} [Field K] : rogersH K = (rogersHDenom K)⁻¹ := by
  have h1 : rogersHDenom K * rogersH K = 1 := denom_mul_rogersH K
  have h2 : rogersHDenom K * (rogersHDenom K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  exact (isUnit_rogersHDenom K).mul_left_cancel (h1.trans h2.symm)

theorem map_rogersGDenom {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersGDenom R) = rogersGDenom S := by
  simp [rogersGDenom, map_qPochhammerInf]

theorem map_rogersHDenom {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersHDenom R) = rogersHDenom S := by
  simp [rogersHDenom, map_qPochhammerInf]

theorem map_rogersG {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersG R) = rogersG S := by
  have h1 : PowerSeries.map φ (rogersG R) * rogersGDenom S = 1 := by
    rw [← map_rogersGDenom R φ, ← map_mul, rogersG_mul_denom, map_one]
  exact (isUnit_rogersGDenom S).mul_right_cancel (h1.trans (rogersG_mul_denom S).symm)

theorem map_rogersH {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersH R) = rogersH S := by
  have h1 : PowerSeries.map φ (rogersH R) * rogersHDenom S = 1 := by
    rw [← map_rogersHDenom R φ, ← map_mul, rogersH_mul_denom, map_one]
  exact (isUnit_rogersHDenom S).mul_right_cancel (h1.trans (rogersH_mul_denom S).symm)

/-- 5-fold multisection of Euler's product:
`((q; q⁵)_∞ (q⁴; q⁵)_∞) * ((q²; q⁵)_∞ (q³; q⁵)_∞) * (q⁵; q⁵)_∞ = (q; q)_∞`. -/
theorem rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five :
    rogersGDenom R * rogersHDenom R * eulerProdPow R 5 = eulerProd R := by
  have h5 := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 5) (by decide)
  rw [show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl, h5]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one,
    rogersGDenom, rogersHDenom, eulerProdPow]
  have h2 : (X : R⟦X⟧) * X = X ^ 2 := (sq _).symm
  have h3 : (X : R⟦X⟧) * X ^ 2 = X ^ 3 := by rw [← pow_succ']
  have h4 : (X : R⟦X⟧) * X ^ 3 = X ^ 4 := by rw [← pow_succ']
  have h5' : (X : R⟦X⟧) * X ^ 4 = X ^ 5 := by rw [← pow_succ']
  rw [h2, h3, h4, h5']
  ring

/-- **Fundamental Product Identity for the Forty Identities**:
`G(q) * H(q) * f(-q) = f(-q⁵)`. -/
theorem rogersG_mul_rogersH_mul_eulerProd :
    rogersG R * rogersH R * eulerProd R = eulerProdPow R 5 := by
  rw [← rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five R]
  calc rogersG R * rogersH R * (rogersGDenom R * rogersHDenom R * eulerProdPow R 5)
      = (rogersG R * rogersGDenom R) * (rogersH R * rogersHDenom R) * eulerProdPow R 5 := by ring
    _ = 1 * 1 * eulerProdPow R 5 := by rw [rogersG_mul_denom, rogersH_mul_denom]
    _ = eulerProdPow R 5 := by ring

/-- Denominator-free theta form for `G`: `G(q) * f(-q) = f(-q⁵) * (q²; q⁵)_∞ * (q³; q⁵)_∞`. -/
theorem rogersG_mul_eulerProd :
    rogersG R * eulerProd R = eulerProdPow R 5 * rogersHDenom R := by
  rw [← rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five R]
  calc rogersG R * (rogersGDenom R * rogersHDenom R * eulerProdPow R 5)
      = (rogersG R * rogersGDenom R) * (eulerProdPow R 5 * rogersHDenom R) := by ring
    _ = eulerProdPow R 5 * rogersHDenom R := by rw [rogersG_mul_denom, one_mul]

/-- Denominator-free theta form for `H`: `H(q) * f(-q) = f(-q⁵) * (q; q⁵)_∞ * (q⁴; q⁵)_∞`. -/
theorem rogersH_mul_eulerProd :
    rogersH R * eulerProd R = eulerProdPow R 5 * rogersGDenom R := by
  rw [← rogersGDenom_mul_rogersHDenom_mul_eulerProdPow_five R]
  calc rogersH R * (rogersGDenom R * rogersHDenom R * eulerProdPow R 5)
      = (rogersH R * rogersHDenom R) * (eulerProdPow R 5 * rogersGDenom R) := by ring
    _ = eulerProdPow R 5 * rogersGDenom R := by rw [rogersH_mul_denom, one_mul]

end ProductDefs

/-! ### Sum Forms `rogersGSum` and `rogersHSum` -/

section SumDefs

variable (R : Type*) [CommRing R]

/-- The `n`-th summand `q^{n²} / (q; q)_n` of the first Rogers-Ramanujan series. -/
noncomputable def rogersGSumTerm (n : ℕ) : R⟦X⟧ :=
  (X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1

/-- The `n`-th summand `q^{n(n+1)} / (q; q)_n` of the second Rogers-Ramanujan series. -/
noncomputable def rogersHSumTerm (n : ℕ) : R⟦X⟧ :=
  (X : R⟦X⟧) ^ (n * (n + 1)) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1

/-- Sum form of the first Rogers-Ramanujan function: `∑_{n ≥ 0} q^{n²} / (q; q)_n`. -/
noncomputable def rogersGSum : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (∑ n ∈ Finset.range (d + 1), rogersGSumTerm R n).coeff d

/-- Sum form of the second Rogers-Ramanujan function: `∑_{n ≥ 0} q^{n(n+1)} / (q; q)_n`. -/
noncomputable def rogersHSum : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (∑ n ∈ Finset.range (d + 1), rogersHSumTerm R n).coeff d

lemma coeff_rogersGSumTerm_eq_zero_of_lt {n d : ℕ} (h : d < n * n) :
    (rogersGSumTerm R n).coeff d = 0 := by
  rw [rogersGSumTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

lemma coeff_rogersHSumTerm_eq_zero_of_lt {n d : ℕ} (h : d < n * (n + 1)) :
    (rogersHSumTerm R n).coeff d = 0 := by
  rw [rogersHSumTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

theorem hasSum_rogersGSum [TopologicalSpace R] :
    HasSum (rogersGSumTerm R) (rogersGSum R) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (d + 1)) fun s hs ↦ ?_
  rw [rogersGSum, PowerSeries.coeff_mk, map_sum, map_sum]
  symm
  refine Finset.sum_subset hs fun n _ hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact coeff_rogersGSumTerm_eq_zero_of_lt R (by nlinarith)

theorem hasSum_rogersHSum [TopologicalSpace R] :
    HasSum (rogersHSumTerm R) (rogersHSum R) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (d + 1)) fun s hs ↦ ?_
  rw [rogersHSum, PowerSeries.coeff_mk, map_sum, map_sum]
  symm
  refine Finset.sum_subset hs fun n _ hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact coeff_rogersHSumTerm_eq_zero_of_lt R (by nlinarith)

private lemma constantCoeff_qPochhammer_X (n : ℕ) :
    (qPochhammer (X : R⟦X⟧) X n).constantCoeff = 1 := by
  simp [qPochhammer, map_prod]

private lemma invOfUnit_one_one {A : Type*} [Ring A] :
    PowerSeries.invOfUnit (1 : A⟦X⟧) 1 = 1 := by
  have h := PowerSeries.invOfUnit_mul (1 : A⟦X⟧) 1 (by simp)
  simpa using h

private lemma map_invOfUnit_one {S : Type*} [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hf : f.constantCoeff = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
  have hcm : (PowerSeries.map φ f).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hf, map_one]
  have h1 : PowerSeries.map φ (PowerSeries.invOfUnit f 1) * PowerSeries.map φ f = 1 := by
    rw [← map_mul, PowerSeries.invOfUnit_mul f 1 (by simpa using hf), map_one]
  have h2 : PowerSeries.invOfUnit (PowerSeries.map φ f) 1 * PowerSeries.map φ f = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simpa using hcm)
  have hu : IsUnit (PowerSeries.map φ f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcm]
    exact isUnit_one
  exact hu.mul_right_cancel (h1.trans h2.symm)

theorem map_rogersGSum {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersGSum R) = rogersGSum S := by
  ext d
  simp only [PowerSeries.coeff_map, rogersGSum, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← PowerSeries.coeff_map, rogersGSumTerm, rogersGSumTerm, map_mul, map_pow,
    PowerSeries.map_X, map_invOfUnit_one R φ (constantCoeff_qPochhammer_X R n), map_qPochhammer,
    PowerSeries.map_X]

theorem map_rogersHSum {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersHSum R) = rogersHSum S := by
  ext d
  simp only [PowerSeries.coeff_map, rogersHSum, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← PowerSeries.coeff_map, rogersHSumTerm, rogersHSumTerm, map_mul, map_pow,
    PowerSeries.map_X, map_invOfUnit_one R φ (constantCoeff_qPochhammer_X R n), map_qPochhammer,
    PowerSeries.map_X]

end SumDefs

/-! ### Generalized Jacobi Triple Product Specialization `(q^k; q^k)_∞ (q^{k-r}; q^k)_∞ (q^r; q^k)_∞` -/

section JTPPow

variable (R : Type*) [CommRing R]

/-- Exponent `k * m(m+1)/2 - r * m ∈ ℕ` for the specialized Jacobi Triple Product. -/
def jtpPowExp (k r : ℕ) (m : ℤ) : ℕ :=
  (k * (triInt m : ℤ) - r * m).toNat

/-- Formal series `∑_{m ∈ ℤ} (-1)^m q^{k m(m+1)/2 - r m}` valid for all `0 < r < k`. -/
noncomputable def jtpPowSeries (k r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦
    ∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
      if jtpPowExp k r m = d then (m.negOnePow : R) else 0

lemma jtpPowExp_nonneg {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    0 ≤ (k : ℤ) * (triInt m : ℤ) - (r : ℤ) * m := by
  have h2 := two_mul_triInt m
  have hmul : (2 : ℤ) * ((k : ℤ) * (triInt m : ℤ) - (r : ℤ) * m) =
      m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by
    calc (2 : ℤ) * ((k : ℤ) * (triInt m : ℤ) - (r : ℤ) * m)
        = (k : ℤ) * ((2 : ℤ) * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by ring
      _ = (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m := by rw [h2]
      _ = m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by ring
  have hprod : 0 ≤ m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hle : (k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ) ≤ -2 * (r : ℤ) := by nlinarith
      nlinarith
    · simp
    · have hge : 2 * (k : ℤ) - 2 * (r : ℤ) ≤ (k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ) := by nlinarith
      nlinarith
  omega

lemma jtpPowExp_cast {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    (jtpPowExp k r m : ℤ) = (k : ℤ) * (triInt m : ℤ) - (r : ℤ) * m :=
  Int.toNat_of_nonneg (jtpPowExp_nonneg hr0 hrk m)

lemma jtpPowExp_gt_of_natAbs_gt {k r d : ℕ} (hr0 : 0 < r) (hrk : r < k) {m : ℤ}
    (hm : d + 1 < m.natAbs) : d < jtpPowExp k r m := by
  have hcast := jtpPowExp_cast hr0 hrk m
  have h2 := two_mul_triInt m
  have hmul : (2 : ℤ) * (jtpPowExp k r m : ℤ) =
      m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by
    calc (2 : ℤ) * (jtpPowExp k r m : ℤ)
        = (k : ℤ) * ((2 : ℤ) * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by linarith
      _ = (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m := by rw [h2]
      _ = m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by ring
  rcases le_or_gt 0 m with h0 | h0
  · have hmge : (d + 2 : ℤ) ≤ m := by omega
    have hfac : (2 : ℤ) ≤ (k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ) := by nlinarith
    have : (2 : ℤ) * (d + 2 : ℤ) ≤ (2 : ℤ) * (jtpPowExp k r m : ℤ) := by nlinarith
    omega
  · have hmle : m ≤ -(d + 2 : ℤ) := by omega
    have hfac : (k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ) ≤ -2 := by nlinarith
    have : (2 : ℤ) * (d + 2 : ℤ) ≤ (2 : ℤ) * (jtpPowExp k r m : ℤ) := by nlinarith
    omega

theorem map_jtpPowSeries {S : Type*} [CommRing S] (φ : R →+* S) (k r : ℕ) :
    PowerSeries.map φ (jtpPowSeries R k r) = jtpPowSeries S k r := by
  ext d
  simp only [PowerSeries.coeff_map, jtpPowSeries, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> simp

private noncomputable def hahnSingleUnit (r : ℤ) : (HahnSeries ℤ ℤ)ˣ where
  val := HahnSeries.single r 1
  inv := HahnSeries.single (-r) 1
  val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

private lemma hahnSingle_pow (s : ℤ) (n : ℕ) :
    (HahnSeries.single s (1 : ℤ)) ^ n = HahnSeries.single ((n : ℤ) * s) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]
    have h1 : (n : ℤ) * s + s = ((n + 1 : ℕ) : ℤ) * s := by push_cast; ring
    rw [h1]

private lemma hahnSingleUnit_zpow (r m : ℤ) :
    ((hahnSingleUnit r) ^ m).val = HahnSeries.single (m * r) 1 := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [hahnSingleUnit]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (HahnSeries.single (-r) (1 : ℤ)) ^ n = HahnSeries.single (-(n : ℤ) * r) 1
    rw [hahnSingle_pow (-r) n]
    have h1 : (n : ℤ) * (-r) = -(n : ℤ) * r := by ring
    rw [h1]

/-- Polynomials over `LaurentPolynomial ℤ` whose `(a, m)` monomials all satisfy `m ≤ a`. -/
private def IsSlopeBounded (P : Polynomial (LaurentPolynomial ℤ)) : Prop :=
  ∀ (a : ℕ) (m : ℤ), (P.coeff a).coeff m ≠ 0 → m ≤ (a : ℤ)

private lemma isSlopeBounded_one : IsSlopeBounded 1 := by
  intro a m h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Polynomial.coeff_one, ite_eq_left rfl] at h
    have hm : m = 0 := by
      by_contra hne
      apply h
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      exact ite_eq_right (Ne.symm hne)
    omega
  · simp [Polynomial.coeff_one, ha] at h

private lemma isSlopeBounded_sub {P Q : Polynomial (LaurentPolynomial ℤ)}
    (hP : IsSlopeBounded P) (hQ : IsSlopeBounded Q) : IsSlopeBounded (P - Q) := by
  intro a m h
  rw [Polynomial.coeff_sub] at h
  change (P.coeff a).coeff m - (Q.coeff a).coeff m ≠ 0 at h
  by_cases h1 : (P.coeff a).coeff m = 0
  · exact hQ a m (by intro h2; exact h (by rw [h1, h2, sub_self]))
  · exact hP a m h1

private lemma isSlopeBounded_mul {P Q : Polynomial (LaurentPolynomial ℤ)}
    (hP : IsSlopeBounded P) (hQ : IsSlopeBounded Q) : IsSlopeBounded (P * Q) := by
  intro a m h
  rw [Polynomial.coeff_mul] at h
  have hex : ∃ kl ∈ HasAntidiagonal.antidiagonal a,
      (P.coeff kl.1 * Q.coeff kl.2).coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → LaurentPolynomial ℤ),
        (∀ x ∈ s, (f x).coeff m = 0) → (∑ x ∈ s, f x).coeff m = 0 := by
      intro s f hf
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        change (f x).coeff m + (∑ y ∈ s, f y).coeff m = 0
        rw [hf x (Finset.mem_insert_self x s), ih (fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
          add_zero]
    exact hsum _ _ hall
  obtain ⟨kl, hkl, hmul⟩ := hex
  have ha_eq : kl.1 + kl.2 = a := HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [AddMonoidAlgebra.coeff_mul] at hmul
  have hne : ∃ m₁ ∈ (P.coeff kl.1).coeff.support, ∃ m₂ ∈ (Q.coeff kl.2).coeff.support,
      m₁ + m₂ = m := by
    by_contra hno
    push Not at hno
    apply hmul
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
    exact ite_eq_right (hno m₁ hm₁ m₂ hm₂)
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := hne
  have h1 := hP kl.1 m₁ (Finsupp.mem_support_iff.mp hm₁)
  have h2 := hQ kl.2 m₂ (Finsupp.mem_support_iff.mp hm₂)
  omega

private lemma isSlopeBounded_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (LaurentPolynomial ℤ))
    (hf : ∀ i ∈ s, IsSlopeBounded (f i)) : IsSlopeBounded (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSlopeBounded_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact isSlopeBounded_mul (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSlopeBounded_C_T_mul_X_pow {n : ℤ} {j : ℕ} (h : n ≤ (j : ℤ)) :
    IsSlopeBounded (Polynomial.C (LaurentPolynomial.T n) * Polynomial.X ^ j) := by
  intro a m hm
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hm
  split_ifs at hm with haj
  · subst haj
    rw [mul_one, LaurentPolynomial.T_apply] at hm
    by_cases hnm : n = m
    · omega
    · simp [hnm] at hm
  · simp at hm

private lemma jacobi_triple_product_pow_int {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    eulerProdPow ℤ k * qPochhammerInf ((X : ℤ⟦X⟧) ^ (k - r)) (X ^ k) *
        qPochhammerInf ((X : ℤ⟦X⟧) ^ r) (X ^ k) =
      jtpPowSeries ℤ k r := by
  have hk0 : k ≠ 0 := by omega
  have hqXk : ((X : ℤ⟦X⟧) ^ k).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hk0]
  have hqX : (X : (LaurentPolynomial ℤ)⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  let ψ : LaurentPolynomial ℤ →+* HahnSeries ℤ ℤ :=
    LaurentPolynomial.eval₂ HahnSeries.C (hahnSingleUnit (-(r : ℤ)))
  have hψT : ∀ m : ℤ, ψ (LaurentPolynomial.T m) = HahnSeries.single (-(r : ℤ) * m) 1 := fun m ↦ by
    simp only [ψ, LaurentPolynomial.eval₂_T, hahnSingleUnit_zpow]
    have h1 : m * -(r : ℤ) = -(r : ℤ) * m := by ring
    rw [h1]
  have hψ_coeff : ∀ (p : LaurentPolynomial ℤ) (z : ℤ),
      (ψ p).coeff z = if (r : ℤ) ∣ z then p.coeff (-(z / (r : ℤ))) else 0 := by
    intro p z
    induction p using LaurentPolynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, HahnSeries.coeff_add, ihp, ihq]
      change (if (r : ℤ) ∣ z then p.coeff (-(z / r)) else 0) +
        (if (r : ℤ) ∣ z then q.coeff (-(z / r)) else 0) =
        if (r : ℤ) ∣ z then p.coeff (-(z / r)) + q.coeff (-(z / r)) else 0
      split_ifs <;> simp
    | C_mul_T m c =>
      rw [map_mul, hψT]
      have hC : ψ (LaurentPolynomial.C c) = HahnSeries.C c := by simp [ψ]
      rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single]
      have hc : ∀ s : ℤ, (LaurentPolynomial.C c * LaurentPolynomial.T m).coeff s =
          if m = s then c else 0 := fun s ↦ by
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        exact Finsupp.single_apply
      rw [hc]
      by_cases hzm : z = -(r : ℤ) * m
      · subst hzm
        have hdvd : (r : ℤ) ∣ -(r : ℤ) * m := ⟨-m, by ring⟩
        have hdiv : -((-(r : ℤ) * m) / (r : ℤ)) = m := by
          have : -(r : ℤ) * m = (r : ℤ) * (-m) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by omega : (r : ℤ) ≠ 0), neg_neg]
        rw [ite_eq_left rfl, smul_eq_mul, mul_one, ite_eq_left hdvd, hdiv, ite_eq_left rfl]
      · rw [ite_eq_right hzm, smul_zero]
        split_ifs with hdvd heq
        · exfalso
          apply hzm
          have hq := Int.mul_ediv_cancel' hdvd
          have hrm : (r : ℤ) * m = -z := by rw [heq, mul_neg, hq]
          have hneg : -(r : ℤ) * m = -((r : ℤ) * m) := by ring
          omega
        · rfl
        · rfl
  let Φ : Polynomial (LaurentPolynomial ℤ) →+* HahnSeries ℤ ℤ :=
    Polynomial.eval₂RingHom ψ (HahnSeries.single (k : ℤ) 1)
  have hΦ_X_pow : ∀ n : ℕ, (Φ Polynomial.X) ^ n = HahnSeries.single ((k : ℤ) * (n : ℤ)) 1 := by
    intro n
    simp only [Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hahnSingle_pow, mul_comm]
  have hΦ_coeff : ∀ (P : Polynomial (LaurentPolynomial ℤ)) (z : ℤ),
      (Φ P).coeff z = ∑ a ∈ Finset.range (P.natDegree + 1),
        (ψ (P.coeff a)).coeff (z - (k : ℤ) * (a : ℤ)) := by
    intro P z
    have hsumP : P = ∑ a ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff a) * Polynomial.X ^ a := by
      conv_lhs => rw [Polynomial.as_sum_range P]
      refine Finset.sum_congr rfl fun a _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
    conv_lhs => rw [hsumP]
    rw [map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_pow]
    have hC : Φ (Polynomial.C (P.coeff a)) = ψ (P.coeff a) := by simp [Φ]
    rw [hC, hΦ_X_pow, mul_comm, HahnSeries.coeff_single_mul, one_mul]
  ext d
  set N := d + 1
  have hLHS_stab :
      (eulerProdPow ℤ k * qPochhammerInf ((X : ℤ⟦X⟧) ^ (k - r)) (X ^ k) *
        qPochhammerInf ((X : ℤ⟦X⟧) ^ r) (X ^ k)).coeff d =
      (qPochhammer ((X : ℤ⟦X⟧) ^ k) (X ^ k) N *
        qPochhammer ((X : ℤ⟦X⟧) ^ (k - r)) (X ^ k) N *
        qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ k) N).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqXk (by omega)).symm)
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqXk (by omega)).symm))
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqXk (by omega)).symm)
  rw [hLHS_stab]
  let P_N : Polynomial (LaurentPolynomial ℤ) :=
    qPochhammer (Polynomial.X : Polynomial (LaurentPolynomial ℤ)) Polynomial.X N *
      qPochhammer (Polynomial.C (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) * Polynomial.X)
        Polynomial.X N *
      qPochhammer (Polynomial.C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ))
        Polynomial.X N
  have hpow_single : ∀ n : ℕ,
      HahnSeries.ofPowerSeries ℤ ℤ ((X : ℤ⟦X⟧) ^ n) = HahnSeries.single (n : ℤ) 1 := by
    intro n
    ext z
    rw [HahnSeries.coeff_single]
    rcases le_or_gt 0 z with hz | hz
    · lift z to ℕ using hz
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X_pow]
      by_cases hzn : z = n
      · subst hzn; simp
      · simp [hzn]
    · have hne : z ≠ (n : ℤ) := by omega
      rw [ite_eq_right hne]
      change (HahnSeries.embDomain Nat.castOrderEmbedding
        (HahnSeries.toPowerSeries.symm ((X : ℤ⟦X⟧) ^ n))).coeff z = 0
      exact HahnSeries.embDomain_of_notMem_range (by
        rintro ⟨t, ht⟩
        have : (t : ℤ) = z := ht
        omega)
  have hΦ_PN : Φ P_N = HahnSeries.ofPowerSeries ℤ ℤ
      (qPochhammer ((X : ℤ⟦X⟧) ^ k) (X ^ k) N *
        qPochhammer ((X : ℤ⟦X⟧) ^ (k - r)) (X ^ k) N *
        qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ k) N) := by
    have hA : Φ (qPochhammer (Polynomial.X : Polynomial (LaurentPolynomial ℤ)) Polynomial.X N) =
        HahnSeries.ofPowerSeries ℤ ℤ (qPochhammer ((X : ℤ⟦X⟧) ^ k) (X ^ k) N) := by
      rw [map_qPochhammer, map_qPochhammer]
      unfold qPochhammer
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← pow_succ', hΦ_X_pow, hpow_single, hahnSingle_pow, HahnSeries.single_mul_single,
        mul_one]
      have h1 : (k : ℤ) * ((j + 1 : ℕ) : ℤ) = (k : ℤ) + (j : ℤ) * (k : ℤ) := by push_cast; ring
      rw [h1]
    have hB : Φ (qPochhammer (Polynomial.C (LaurentPolynomial.T (1 : ℤ)) * Polynomial.X)
          Polynomial.X N) =
        HahnSeries.ofPowerSeries ℤ ℤ (qPochhammer ((X : ℤ⟦X⟧) ^ (k - r)) (X ^ k) N) := by
      rw [map_qPochhammer, map_qPochhammer]
      unfold qPochhammer
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_mul, show Φ (Polynomial.C (LaurentPolynomial.T (1 : ℤ))) =
          HahnSeries.single (-(r : ℤ)) 1 by simp [Φ, hψT],
        mul_assoc, ← pow_succ', hΦ_X_pow, HahnSeries.single_mul_single, one_mul,
        hpow_single, hpow_single, hahnSingle_pow, HahnSeries.single_mul_single, mul_one]
      have h1 : -(r : ℤ) + (k : ℤ) * ((j + 1 : ℕ) : ℤ) =
          ((k - r : ℕ) : ℤ) + (j : ℤ) * (k : ℤ) := by
        have hle : r ≤ k := le_of_lt hrk
        push_cast [hle]
        ring
      rw [h1]
    have hC : Φ (qPochhammer (Polynomial.C (LaurentPolynomial.T (-1 : ℤ))) Polynomial.X N) =
        HahnSeries.ofPowerSeries ℤ ℤ (qPochhammer ((X : ℤ⟦X⟧) ^ r) (X ^ k) N) := by
      rw [map_qPochhammer, map_qPochhammer]
      unfold qPochhammer
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show Φ (Polynomial.C (LaurentPolynomial.T (-1 : ℤ))) = HahnSeries.single (r : ℤ) 1 by
          simp [Φ, hψT],
        hΦ_X_pow, HahnSeries.single_mul_single, one_mul, hpow_single, hpow_single,
        hahnSingle_pow, HahnSeries.single_mul_single, mul_one]
      have h1 : (r : ℤ) + (k : ℤ) * (j : ℤ) = (r : ℤ) + (j : ℤ) * (k : ℤ) := by ring
      rw [h1]
    simp only [P_N, map_mul, hA, hB, hC]
  rw [← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := ℤ), ← hΦ_PN, hΦ_coeff]
  have hSB : IsSlopeBounded P_N := by
    refine isSlopeBounded_mul (isSlopeBounded_mul ?_ ?_) ?_
    · refine isSlopeBounded_prod _ _ fun j _ ↦ isSlopeBounded_sub isSlopeBounded_one ?_
      rw [← pow_succ']
      simpa using isSlopeBounded_C_T_mul_X_pow (n := 0) (j := j + 1) (by omega)
    · refine isSlopeBounded_prod _ _ fun j _ ↦ isSlopeBounded_sub isSlopeBounded_one ?_
      rw [mul_assoc, ← pow_succ']
      exact isSlopeBounded_C_T_mul_X_pow (n := 1) (j := j + 1) (by omega)
    · refine isSlopeBounded_prod _ _ fun j _ ↦ isSlopeBounded_sub isSlopeBounded_one ?_
      exact isSlopeBounded_C_T_mul_X_pow (n := -1) (j := j) (by omega)
  have htail : ∀ a, d < a → (ψ (P_N.coeff a)).coeff ((d : ℤ) - (k : ℤ) * (a : ℤ)) = 0 := by
    intro a ha
    rw [hψ_coeff]
    split_ifs with hdvd
    · by_contra hne
      have hle := hSB a _ hne
      have hmul : (r : ℤ) * (-(((d : ℤ) - (k : ℤ) * (a : ℤ)) / (r : ℤ))) =
          (k : ℤ) * (a : ℤ) - (d : ℤ) := by
        rw [mul_neg, Int.mul_ediv_cancel' hdvd]; ring
      have h1 : (k : ℤ) * (a : ℤ) - (d : ℤ) ≤ (r : ℤ) * (a : ℤ) := by nlinarith
      nlinarith
    · rfl
  have hmatch : ∀ a ≤ d, P_N.coeff a = (jtpSeries ℤ).coeff a := by
    intro a ha
    rw [← jacobi_triple_product]
    have htoPS : Polynomial.coeToPowerSeries.ringHom P_N =
        qPochhammer (X : (LaurentPolynomial ℤ)⟦X⟧) X N *
          qPochhammer (PowerSeries.C (LaurentPolynomial.T 1) * X) X N *
          qPochhammer (PowerSeries.C (LaurentPolynomial.T (-1))) X N := by
      simp only [P_N, map_mul, map_qPochhammer, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C]
    have hcoeff_eq : P_N.coeff a = (Polynomial.coeToPowerSeries.ringHom P_N).coeff a :=
      (Polynomial.coeff_coe P_N a).symm
    rw [hcoeff_eq, htoPS]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega))
        (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)))
      (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega))
  have hrestrict :
      (∑ a ∈ Finset.range (P_N.natDegree + 1),
        (ψ (P_N.coeff a)).coeff ((d : ℤ) - (k : ℤ) * (a : ℤ))) =
      ∑ a ∈ Finset.range (d + 1),
        (ψ ((jtpSeries ℤ).coeff a)).coeff ((d : ℤ) - (k : ℤ) * (a : ℤ)) := by
    set M := max (P_N.natDegree + 1) (d + 1)
    have h1 : (∑ a ∈ Finset.range (P_N.natDegree + 1),
          (ψ (P_N.coeff a)).coeff ((d : ℤ) - (k : ℤ) * (a : ℤ))) =
        ∑ a ∈ Finset.range M, (ψ (P_N.coeff a)).coeff ((d : ℤ) - (k : ℤ) * (a : ℤ)) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun a _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, HahnSeries.coeff_zero]
    have h2 : (∑ a ∈ Finset.range (d + 1),
          (ψ (P_N.coeff a)).coeff ((d : ℤ) - (k : ℤ) * (a : ℤ))) =
        ∑ a ∈ Finset.range M, (ψ (P_N.coeff a)).coeff ((d : ℤ) - (k : ℤ) * (a : ℤ)) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun a _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      exact htail a (by omega)
    rw [h1, ← h2]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hmatch a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  rw [hrestrict]
  simp only [jtpPowSeries, PowerSeries.coeff_mk, hψ_coeff, Int.cast_id]
  have hRHS_eq :
      (∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
        if jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0) =
      ∑ a ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
          if triInt m = a ∧ jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmd : jtpPowExp k r m = d
    · have htri_le : triInt m ≤ d := by
        have hc := jtpPowExp_cast hr0 hrk m
        have h2 := two_mul_triInt m
        have hdiff : (2 : ℤ) * ((jtpPowExp k r m : ℤ) - (triInt m : ℤ)) =
            m * (((k : ℤ) - 1) * m + ((k : ℤ) - 1) - 2 * (r : ℤ)) := by
          calc (2 : ℤ) * ((jtpPowExp k r m : ℤ) - (triInt m : ℤ))
              = ((k : ℤ) - 1) * ((2 : ℤ) * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by linarith
            _ = ((k : ℤ) - 1) * (m * (m + 1)) - 2 * (r : ℤ) * m := by rw [h2]
            _ = m * (((k : ℤ) - 1) * m + ((k : ℤ) - 1) - 2 * (r : ℤ)) := by ring
        have hnn : 0 ≤ m * (((k : ℤ) - 1) * m + ((k : ℤ) - 1) - 2 * (r : ℤ)) := by
          rcases lt_trichotomy m 0 with hm | rfl | hm
          · have : ((k : ℤ) - 1) * m + ((k : ℤ) - 1) - 2 * (r : ℤ) ≤ -2 * (r : ℤ) := by nlinarith
            nlinarith
          · simp
          · have : 0 ≤ ((k : ℤ) - 1) * m + ((k : ℤ) - 1) - 2 * (r : ℤ) := by nlinarith
            nlinarith
        omega
      rw [ite_eq_left hmd]
      rw [Finset.sum_eq_single (triInt m)]
      · simp [hmd]
      · intro a _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hmd]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      simp [hmd]
  have hRHS_eq' :
      (∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
        if jtpPowExp k r m = d then ((m.negOnePow : ℤ) : ℤ) else 0) =
      ∑ a ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
          if triInt m = a ∧ jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0 := hRHS_eq
  rw [hRHS_eq']
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  split_ifs with hdvd
  · set m₀ := -(((d : ℤ) - (k : ℤ) * (a : ℤ)) / (r : ℤ))
    have hm₀_eq : (r : ℤ) * m₀ = (k : ℤ) * (a : ℤ) - (d : ℤ) := by
      simp only [m₀, mul_neg, Int.mul_ediv_cancel' hdvd]
      ring
    rw [coeff_jtpSeries_coeff]
    by_cases htri : triInt m₀ = a
    · rw [ite_eq_left htri]
      have hjtp : jtpPowExp k r m₀ = d := by
        have hc := jtpPowExp_cast hr0 hrk m₀
        rw [htri, hm₀_eq] at hc
        omega
      have hm₀_mem : m₀ ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) := by
        rw [Finset.mem_Icc]
        by_contra hnot
        have hgt : d + 1 < m₀.natAbs := by omega
        have := jtpPowExp_gt_of_natAbs_gt hr0 hrk hgt
        omega
      rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left ⟨htri, hjtp⟩]
        rcases Int.eq_nat_or_neg m₀ with ⟨t, ht | ht⟩
        · rw [ht]; simp [Int.coe_negOnePow_natCast]
        · rw [ht]; simp [Int.negOnePow_neg, Int.coe_negOnePow_natCast]
      · intro m _ hne
        have hcond : ¬ (triInt m = a ∧ jtpPowExp k r m = d) := by
          rintro ⟨h1, h2⟩
          have hc := jtpPowExp_cast hr0 hrk m
          rw [h1, h2] at hc
          have hrm : (r : ℤ) * m = (r : ℤ) * m₀ := by linarith
          exact hne (mul_left_cancel₀ (by omega : (r : ℤ) ≠ 0) hrm)
        rw [ite_eq_right hcond]
      · intro hnot
        exact absurd hm₀_mem hnot
    · rw [ite_eq_right htri]
      refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
      have hcond : ¬ (triInt m = a ∧ jtpPowExp k r m = d) := by
        rintro ⟨h1, h2⟩
        have hc := jtpPowExp_cast hr0 hrk m
        rw [h1, h2] at hc
        have hrm : (r : ℤ) * m = (r : ℤ) * m₀ := by linarith
        have heq : m = m₀ := mul_left_cancel₀ (by omega : (r : ℤ) ≠ 0) hrm
        exact htri (heq ▸ h1)
      rw [ite_eq_right hcond]
  · refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    have hcond : ¬ (triInt m = a ∧ jtpPowExp k r m = d) := by
      rintro ⟨h1, h2⟩
      have hc := jtpPowExp_cast hr0 hrk m
      rw [h1, h2] at hc
      apply hdvd
      refine ⟨-m, ?_⟩
      linarith
    rw [ite_eq_right hcond]

/-- **Generalized Jacobi Triple Product Specialization** over any commutative ring `R`:
for `0 < r < k`,
`(q^k; q^k)_∞ * (q^{k-r}; q^k)_∞ * (q^r; q^k)_∞ = ∑_{m ∈ ℤ} (-1)^m q^{k m(m+1)/2 - r m}`. -/
theorem jacobi_triple_product_pow {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    eulerProdPow R k * qPochhammerInf ((X : R⟦X⟧) ^ (k - r)) (X ^ k) *
        qPochhammerInf ((X : R⟦X⟧) ^ r) (X ^ k) =
      jtpPowSeries R k r := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) (jacobi_triple_product_pow_int hr0 hrk)
  simpa [map_mul, map_eulerProdPow, map_qPochhammerInf, map_jtpPowSeries] using h

/-- Theta series expansion of `G(q) * f(-q)`:
`G(q) * f(-q) = ∑_{m ∈ ℤ} (-1)^m q^{5 m(m+1)/2 - 2 m}`. -/
theorem rogersG_mul_eulerProd_eq_theta :
    rogersG R * eulerProd R = jtpPowSeries R 5 2 := by
  rw [rogersG_mul_eulerProd, rogersHDenom]
  have h := jacobi_triple_product_pow R (k := 5) (r := 2) (by decide) (by decide)
  rw [show 5 - 2 = 3 by decide] at h
  calc eulerProdPow R 5 * (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) *
          qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5))
      = eulerProdPow R 5 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) *
          qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) := by ring
    _ = jtpPowSeries R 5 2 := h

/-- Theta series expansion of `H(q) * f(-q)`:
`H(q) * f(-q) = ∑_{m ∈ ℤ} (-1)^m q^{5 m(m+1)/2 - m}`. -/
theorem rogersH_mul_eulerProd_eq_theta :
    rogersH R * eulerProd R = jtpPowSeries R 5 1 := by
  rw [rogersH_mul_eulerProd, rogersGDenom]
  have h := jacobi_triple_product_pow R (k := 5) (r := 1) (by decide) (by decide)
  rw [show 5 - 1 = 4 by decide, pow_one] at h
  calc eulerProdPow R 5 * (qPochhammerInf (X : R⟦X⟧) (X ^ 5) *
          qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5))
      = eulerProdPow R 5 * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) *
          qPochhammerInf (X : R⟦X⟧) (X ^ 5) := by ring
    _ = jtpPowSeries R 5 1 := h

end JTPPow

/-! ### Proof of Both Rogers-Ramanujan Identities via Ramanujan's Auxiliary Series `H(a)` -/

section RogersRamanujanProof

private abbrev QZ := PowerSeries ℤ
private abbrev QZA := PowerSeries QZ

private noncomputable def qVar : QZ := PowerSeries.X
private noncomputable def aVar : QZA := PowerSeries.X

private noncomputable def scaleQ (r : ℕ) : QZA →+* QZA where
  toFun F := PowerSeries.mk fun m ↦ qVar ^ (r * m) * F.coeff m
  map_one' := by
    ext1 m
    cases m <;> simp
  map_mul' F G := by
    ext1 m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = m := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [← hadd, mul_add, pow_add]
    ring
  map_zero' := by ext1 m; simp
  map_add' F G := by ext1 m; simp [mul_add]

private lemma coeff_scaleQ (r : ℕ) (F : QZA) (m : ℕ) :
    (scaleQ r F).coeff m = qVar ^ (r * m) * F.coeff m := by
  simp [scaleQ]

private lemma scaleQ_C (r : ℕ) (f : QZ) : scaleQ r (PowerSeries.C f) = PowerSeries.C f := by
  ext1 m
  cases m <;> simp [coeff_scaleQ]

private lemma scaleQ_aVar (r : ℕ) : scaleQ r aVar = PowerSeries.C (qVar ^ r) * aVar := by
  ext1 m
  rcases eq_or_ne m 1 with rfl | hne
  · simp [coeff_scaleQ, aVar]
  · rw [coeff_scaleQ, aVar, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hne,
      mul_zero, mul_zero]

private lemma scaleQ_qPochhammer (r n : ℕ) :
    scaleQ r (qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) n) =
      qPochhammer (PowerSeries.C (qVar ^ (r + 1)) * aVar) (PowerSeries.C qVar) n := by
  rw [map_qPochhammer, map_mul, scaleQ_C, scaleQ_aVar, ← mul_assoc, ← map_mul, ← pow_succ']

private lemma qPochhammer_shift_C_qVar (s n : ℕ) :
    (1 - PowerSeries.C (qVar ^ s) * aVar) *
        qPochhammer (PowerSeries.C (qVar ^ (s + 1)) * aVar) (PowerSeries.C qVar) n =
      qPochhammer (PowerSeries.C (qVar ^ s) * aVar) (PowerSeries.C qVar) (n + 1) := by
  rw [qPochhammer_succ']
  congr 2
  rw [mul_right_comm, ← map_mul, ← pow_succ]

private lemma qPochhammer_qVar_inv_mul (n : ℕ) :
    PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1 * qPochhammer qVar qVar n = 1 :=
  PowerSeries.invOfUnit_mul _ 1 (by simp [qVar, constantCoeff_qPochhammer_X])

private lemma qPochhammer_qVar_mul_inv (n : ℕ) :
    qPochhammer qVar qVar n * PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [qVar, constantCoeff_qPochhammer_X])

private lemma isUnit_qPochhammer_qVar (n : ℕ) : IsUnit (qPochhammer qVar qVar n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [qVar, constantCoeff_qPochhammer_X]

/-- `G(a) = ∑_{n ≥ 0} a^n q^{n²} / (q; q)_n ∈ (ℤ⟦q⟧)⟦a⟧`. -/
private noncomputable def rrGAux : QZA :=
  PowerSeries.mk fun n ↦ qVar ^ (n * n) * PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1

private lemma rrGAux_funcEq :
    rrGAux - scaleQ 1 rrGAux = PowerSeries.C qVar * aVar * scaleQ 2 rrGAux := by
  ext1 n
  cases n with
  | zero =>
    rw [map_sub, coeff_scaleQ, mul_zero, pow_zero, one_mul, sub_self, mul_assoc,
      PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_zero_X_mul, mul_zero]
  | succ n =>
    rw [map_sub, coeff_scaleQ, mul_assoc, PowerSeries.coeff_C_mul, aVar,
      PowerSeries.coeff_succ_X_mul, coeff_scaleQ]
    simp only [rrGAux, PowerSeries.coeff_mk, one_mul]
    have hmul : qPochhammer qVar qVar (n + 1) *
        (qVar ^ ((n + 1) * (n + 1)) * PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1 -
          qVar ^ (n + 1) *
            (qVar ^ ((n + 1) * (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1)) =
        qPochhammer qVar qVar (n + 1) *
          (qVar * (qVar ^ (2 * n) *
            (qVar ^ (n * n) * PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1))) := by
      have hsucc : qPochhammer qVar qVar (n + 1) =
          qPochhammer qVar qVar n * (1 - qVar ^ (n + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have hL : qPochhammer qVar qVar (n + 1) *
          (qVar ^ ((n + 1) * (n + 1)) * PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1 -
            qVar ^ (n + 1) *
              (qVar ^ ((n + 1) * (n + 1)) *
                PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1)) =
          qVar ^ ((n + 1) * (n + 1)) * (1 - qVar ^ (n + 1)) := by
        calc _ = (qPochhammer qVar qVar (n + 1) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) *
              (qVar ^ ((n + 1) * (n + 1)) * (1 - qVar ^ (n + 1))) := by ring
          _ = qVar ^ ((n + 1) * (n + 1)) * (1 - qVar ^ (n + 1)) := by
              rw [qPochhammer_qVar_mul_inv, one_mul]
      have hR : qPochhammer qVar qVar (n + 1) *
          (qVar * (qVar ^ (2 * n) *
            (qVar ^ (n * n) * PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1))) =
          qVar ^ ((n + 1) * (n + 1)) * (1 - qVar ^ (n + 1)) := by
        rw [hsucc]
        have hexp : qVar * (qVar ^ (2 * n) * qVar ^ (n * n)) = qVar ^ ((n + 1) * (n + 1)) := by
          rw [← pow_add, ← pow_succ']
          congr 1; ring
        calc _ = (qPochhammer qVar qVar n * PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1) *
              (qVar * (qVar ^ (2 * n) * qVar ^ (n * n))) * (1 - qVar ^ (n + 1)) := by ring
          _ = qVar ^ ((n + 1) * (n + 1)) * (1 - qVar ^ (n + 1)) := by
              rw [qPochhammer_qVar_mul_inv, one_mul, hexp]
      rw [hL, hR]
    exact (isUnit_qPochhammer_qVar (n + 1)).mul_left_cancel hmul

private lemma rrGAux_unique {F : QZA} (h0 : F.coeff 0 = 1)
    (hfe : F - scaleQ 1 F = PowerSeries.C qVar * aVar * scaleQ 2 F) : F = rrGAux := by
  ext1 n
  induction n with
  | zero =>
    rw [h0]
    simp [rrGAux, invOfUnit_one_one]
  | succ n ih =>
    have h1 := congrArg (PowerSeries.coeff (n + 1)) hfe
    have h2 := congrArg (PowerSeries.coeff (n + 1)) rrGAux_funcEq
    rw [map_sub, coeff_scaleQ, mul_assoc, PowerSeries.coeff_C_mul, aVar,
      PowerSeries.coeff_succ_X_mul, coeff_scaleQ, one_mul] at h1 h2
    rw [ih] at h1
    have heq : (1 - qVar ^ (n + 1)) * F.coeff (n + 1) =
        (1 - qVar ^ (n + 1)) * rrGAux.coeff (n + 1) := by
      linear_combination h1 - h2
    have hu : IsUnit (1 - qVar ^ (n + 1)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [qVar]
    exact hu.mul_left_cancel heq

/-- Euler's q-exponential `(a q; q)_∞ = ∑_{n ≥ 0} (-1)^n q^{n(n+1)/2} / (q; q)_n * a^n ∈ (ℤ⟦q⟧)⟦a⟧`. -/
private noncomputable def rrEulerInf : QZA :=
  PowerSeries.mk fun n ↦
    (-1 : QZ) ^ n * qVar ^ (triNat n) * PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1

private lemma constantCoeff_rrEulerInf : rrEulerInf.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [rrEulerInf, triNat, invOfUnit_one_one]

private lemma isUnit_rrEulerInf : IsUnit rrEulerInf := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rrEulerInf]
  exact isUnit_one

private lemma rrEulerInf_funcEq :
    rrEulerInf = (1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrEulerInf := by
  ext1 n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, aVar,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, coeff_scaleQ, mul_zero, pow_zero, one_mul]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, aVar,
      PowerSeries.coeff_succ_X_mul, coeff_scaleQ, coeff_scaleQ, one_mul, one_mul]
    simp only [rrEulerInf, PowerSeries.coeff_mk]
    have hmul : qPochhammer qVar qVar (n + 1) *
        ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) *
          PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) =
        qPochhammer qVar qVar (n + 1) *
          (qVar ^ (n + 1) * ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) -
            qVar * (qVar ^ n * ((-1 : QZ) ^ n * qVar ^ triNat n *
              PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1))) := by
      have hsucc : qPochhammer qVar qVar (n + 1) =
          qPochhammer qVar qVar n * (1 - qVar ^ (n + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have htri : triNat (n + 1) = triNat n + (n + 1) := by
        have h1 := two_mul_triNat (n + 1)
        have h2 := two_mul_triNat n
        nlinarith
      have hL : qPochhammer qVar qVar (n + 1) *
          ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) =
          (-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) := by
        calc _ = (qPochhammer qVar qVar (n + 1) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) *
              ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1)) := by ring
          _ = (-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) := by
              rw [qPochhammer_qVar_mul_inv, one_mul]
      have hR : qPochhammer qVar qVar (n + 1) *
          (qVar ^ (n + 1) * ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) -
            qVar * (qVar ^ n * ((-1 : QZ) ^ n * qVar ^ triNat n *
              PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1))) =
          (-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) := by
        rw [mul_sub]
        have hR1 : qPochhammer qVar qVar (n + 1) *
            (qVar ^ (n + 1) * ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1)) =
            qVar ^ (n + 1) * ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1)) := by
          calc _ = (qPochhammer qVar qVar (n + 1) *
                PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) *
                (qVar ^ (n + 1) * ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1))) := by ring
            _ = _ := by rw [qPochhammer_qVar_mul_inv, one_mul]
        have hR2 : qPochhammer qVar qVar (n + 1) *
            (qVar * (qVar ^ n * ((-1 : QZ) ^ n * qVar ^ triNat n *
              PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1))) =
            -(1 - qVar ^ (n + 1)) * ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1)) := by
          have hpow : qVar * qVar ^ n = qVar ^ (n + 1) := (pow_succ' qVar n).symm
          have hqtri : qVar ^ triNat (n + 1) = qVar ^ triNat n * qVar ^ (n + 1) := by
            rw [htri, pow_add]
          have hsign : (-1 : QZ) ^ (n + 1) = (-1 : QZ) ^ n * (-1) := pow_succ (-1 : QZ) n
          calc qPochhammer qVar qVar (n + 1) *
                (qVar * (qVar ^ n * ((-1 : QZ) ^ n * qVar ^ triNat n *
                  PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1)))
              = (qPochhammer qVar qVar n * PowerSeries.invOfUnit (qPochhammer qVar qVar n) 1) *
                  ((1 - qVar ^ (n + 1)) * ((qVar * qVar ^ n) * ((-1 : QZ) ^ n * qVar ^ triNat n))) := by
                rw [hsucc]; ring
            _ = (1 - qVar ^ (n + 1)) * (qVar ^ (n + 1) * ((-1 : QZ) ^ n * qVar ^ triNat n)) := by
                rw [qPochhammer_qVar_mul_inv, one_mul, hpow]
            _ = -(1 - qVar ^ (n + 1)) * ((-1 : QZ) ^ (n + 1) * qVar ^ triNat (n + 1)) := by
                rw [hqtri, hsign]; ring
        rw [hR1, hR2]
        ring
      rw [hL, hR]
    exact (isUnit_qPochhammer_qVar (n + 1)).mul_left_cancel hmul

/-- Ramanujan's auxiliary summands `U_k(a)` in `(ℤ⟦q⟧)⟦a⟧`. -/
private noncomputable def rrTerm : ℕ → QZA
  | 0 => 1
  | k + 1 =>
    PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ ((k + 1) * (5 * k + 4) / 2) *
        PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1) *
      aVar ^ (2 * (k + 1)) *
      (1 - PowerSeries.C (qVar ^ (2 * (k + 1))) * aVar) *
      qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) k

private noncomputable def rrPartial (N : ℕ) : QZA :=
  ∑ k ∈ Finset.range (N + 1), rrTerm k

private noncomputable def rrRem (N : ℕ) : QZA :=
  PowerSeries.C ((-1 : QZ) ^ N * qVar ^ ((N + 1) * (5 * N + 2) / 2) *
      PowerSeries.invOfUnit (qPochhammer qVar qVar N) 1) *
    aVar ^ (2 * N + 1) *
    qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) N

private lemma two_mul_rrRemExp (k : ℕ) :
    2 * ((k + 1) * (5 * k + 2) / 2) = (k + 1) * (5 * k + 2) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨(m + m + 1) * (5 * m + 1), by ring⟩
  · exact ⟨(m + 1) * (5 * (2 * m + 1) + 2), by ring⟩

private lemma two_mul_rrTermExp (k : ℕ) :
    2 * ((k + 1) * (5 * k + 4) / 2) = (k + 1) * (5 * k + 4) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨(m + m + 1) * (5 * m + 2), by ring⟩
  · exact ⟨(m + 1) * (5 * (2 * m + 1) + 4), by ring⟩

private lemma two_mul_rrTermExpH (k : ℕ) :
    2 * ((k + 1) * (5 * k + 8) / 2) = (k + 1) * (5 * k + 8) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨(m + m + 1) * (5 * m + 4), by ring⟩
  · exact ⟨(m + 1) * (5 * (2 * m + 1) + 8), by ring⟩

private lemma rrRemExp_succ (k : ℕ) :
    (k + 1 + 1) * (5 * (k + 1) + 2) / 2 = (k + 1) * (5 * k + 2) / 2 + (5 * k + 6) := by
  have h1 := two_mul_rrRemExp (k + 1)
  have h2 := two_mul_rrRemExp k
  nlinarith

private lemma rrTermExp_eq_remExp_add (k : ℕ) :
    (k + 1) * (5 * k + 4) / 2 = (k + 1) * (5 * k + 2) / 2 + (k + 1) := by
  have h1 := two_mul_rrTermExp k
  have h2 := two_mul_rrRemExp k
  nlinarith

private lemma rrTermExpH_eq (k : ℕ) :
    (k + 1) * (5 * k + 4) / 2 + 2 * (k + 1) = (k + 1) * (5 * k + 8) / 2 := by
  have h1 := two_mul_rrTermExp k
  have h2 := two_mul_rrTermExpH k
  nlinarith

private lemma rrTelescope_step (k : ℕ) :
    rrRem (k + 1) - rrRem k =
      rrTerm (k + 1) -
        (1 - PowerSeries.C qVar * aVar) * scaleQ 1 (rrTerm (k + 1)) -
        PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
          (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 (rrTerm k) := by
  have hunit : IsUnit (PowerSeries.C (qPochhammer qVar qVar (k + 1)) : QZA) :=
    (isUnit_qPochhammer_qVar (k + 1)).map PowerSeries.C
  apply hunit.mul_left_cancel
  have hqp_succ : qPochhammer qVar qVar (k + 1) =
      qPochhammer qVar qVar k * (1 - qVar ^ (k + 1)) := by
    rw [qPochhammer_succ, ← pow_succ']
  let Q : QZA := PowerSeries.C (qVar ^ (k + 1))
  let E : ℕ := (k + 1) * (5 * k + 2) / 2
  let P : QZA := qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) k
  let F : QZA := PowerSeries.C ((-1 : QZ) ^ k * qVar ^ E) * aVar ^ (2 * k + 1) * P
  have hP1 : qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) (k + 1) =
      P * (1 - Q * aVar) := by
    change qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) (k + 1) =
      qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) k *
        (1 - PowerSeries.C (qVar ^ (k + 1)) * aVar)
    rw [qPochhammer_succ]
    congr 2
    rw [← map_pow, mul_right_comm, ← map_mul, ← pow_succ']
  have hC_k : PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
      PowerSeries.C ((-1 : QZ) ^ k * qVar ^ E *
        PowerSeries.invOfUnit (qPochhammer qVar qVar k) 1) =
      PowerSeries.C ((-1 : QZ) ^ k * qVar ^ E) * (1 - Q) := by
    rw [← map_mul]
    have hinner : qPochhammer qVar qVar (k + 1) *
        ((-1 : QZ) ^ k * qVar ^ E * PowerSeries.invOfUnit (qPochhammer qVar qVar k) 1) =
        ((-1 : QZ) ^ k * qVar ^ E) * (1 - qVar ^ (k + 1)) := by
      calc _ = (qPochhammer qVar qVar k * PowerSeries.invOfUnit (qPochhammer qVar qVar k) 1) *
            (((-1 : QZ) ^ k * qVar ^ E) * (1 - qVar ^ (k + 1))) := by rw [hqp_succ]; ring
        _ = _ := by rw [qPochhammer_qVar_mul_inv, one_mul]
    rw [hinner, map_mul, map_sub, map_one]
  have hC_k1 : ∀ (m : ℕ),
      PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
        PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ (E + m) *
          PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1) =
      -PowerSeries.C ((-1 : QZ) ^ k * qVar ^ E) * PowerSeries.C (qVar ^ m) := by
    intro m
    rw [← map_mul]
    have hinner : qPochhammer qVar qVar (k + 1) *
        ((-1 : QZ) ^ (k + 1) * qVar ^ (E + m) *
          PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1) =
        -(((-1 : QZ) ^ k * qVar ^ E) * qVar ^ m) := by
      have hsign : (-1 : QZ) ^ (k + 1) = (-1 : QZ) ^ k * (-1) := pow_succ (-1 : QZ) k
      have hpow : qVar ^ (E + m) = qVar ^ E * qVar ^ m := pow_add qVar E m
      calc _ = (qPochhammer qVar qVar (k + 1) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1) *
            (-(((-1 : QZ) ^ k * qVar ^ E) * qVar ^ m)) := by rw [hsign, hpow]; ring
        _ = _ := by rw [qPochhammer_qVar_mul_inv, one_mul]
    rw [hinner, map_neg, map_mul, neg_mul]
  have hRemK : PowerSeries.C (qPochhammer qVar qVar (k + 1)) * rrRem k = F * (1 - Q) := by
    unfold rrRem
    calc _ = (PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
          PowerSeries.C ((-1 : QZ) ^ k * qVar ^ E *
            PowerSeries.invOfUnit (qPochhammer qVar qVar k) 1)) *
          aVar ^ (2 * k + 1) * P := by ring
      _ = F * (1 - Q) := by rw [hC_k]; ring
  have hRemK1 : PowerSeries.C (qPochhammer qVar qVar (k + 1)) * rrRem (k + 1) =
      F * (-aVar ^ 2 * PowerSeries.C qVar * Q ^ 5 * (1 - Q * aVar)) := by
    unfold rrRem
    rw [rrRemExp_succ k, hP1]
    have hqpow : PowerSeries.C (qVar ^ (5 * k + 6)) = PowerSeries.C qVar * Q ^ 5 := by
      change PowerSeries.C (qVar ^ (5 * k + 6)) = PowerSeries.C qVar * PowerSeries.C (qVar ^ (k + 1)) ^ 5
      rw [← map_pow, ← map_mul, ← pow_mul, ← pow_succ']
      congr 2; ring
    have haexp : aVar ^ (2 * (k + 1) + 1) = aVar ^ (2 * k + 1) * aVar ^ 2 := by
      rw [← pow_add]; congr 1
    calc _ = (PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
          PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ (E + (5 * k + 6)) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1)) *
          (aVar ^ (2 * k + 1) * aVar ^ 2) * (P * (1 - Q * aVar)) := by rw [haexp]; ring
      _ = F * (-aVar ^ 2 * PowerSeries.C qVar * Q ^ 5 * (1 - Q * aVar)) := by
          rw [hC_k1 (5 * k + 6), hqpow]; ring
  have hU1 : PowerSeries.C (qPochhammer qVar qVar (k + 1)) * rrTerm (k + 1) =
      F * (-aVar * Q * (1 - Q ^ 2 * aVar)) := by
    dsimp only [rrTerm]
    rw [rrTermExp_eq_remExp_add k]
    have hQ2 : PowerSeries.C (qVar ^ (2 * (k + 1))) = Q ^ 2 := by
      change PowerSeries.C (qVar ^ (2 * (k + 1))) = PowerSeries.C (qVar ^ (k + 1)) ^ 2
      rw [← map_pow, ← pow_mul, mul_comm]
    have haexp : aVar ^ (2 * (k + 1)) = aVar ^ (2 * k + 1) * aVar := by
      rw [← pow_succ]; congr 1
    calc _ = (PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
          PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ (E + (k + 1)) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1)) *
          (aVar ^ (2 * k + 1) * aVar) * (1 - Q ^ 2 * aVar) * P := by rw [hQ2, haexp]; ring
      _ = F * (-aVar * Q * (1 - Q ^ 2 * aVar)) := by rw [hC_k1 (k + 1)]; ring
  have hU1q : PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
      ((1 - PowerSeries.C qVar * aVar) * scaleQ 1 (rrTerm (k + 1))) =
      F * (-aVar * Q ^ 3 * (1 - PowerSeries.C qVar * Q ^ 2 * aVar) * (1 - Q * aVar)) := by
    have hsc : scaleQ 1 (rrTerm (k + 1)) =
        PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ (E + (k + 1)) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1) *
          (PowerSeries.C qVar * aVar) ^ (2 * (k + 1)) *
          (1 - PowerSeries.C (qVar ^ (2 * (k + 1))) * (PowerSeries.C qVar * aVar)) *
          qPochhammer (PowerSeries.C (qVar ^ 2) * aVar) (PowerSeries.C qVar) k := by
      dsimp only [rrTerm]
      rw [rrTermExp_eq_remExp_add k]
      simp only [map_mul, map_sub, map_one, map_pow, scaleQ_C, scaleQ_aVar, scaleQ_qPochhammer,
        pow_one]
      rfl
    rw [hsc]
    have hshiftP : (1 - PowerSeries.C qVar * aVar) *
        qPochhammer (PowerSeries.C (qVar ^ 2) * aVar) (PowerSeries.C qVar) k =
        P * (1 - Q * aVar) := by
      rw [← hP1]
      simpa [pow_one] using qPochhammer_shift_C_qVar 1 k
    have hq2k : PowerSeries.C qVar ^ (2 * (k + 1)) = Q ^ 2 := by
      change PowerSeries.C qVar ^ (2 * (k + 1)) = PowerSeries.C (qVar ^ (k + 1)) ^ 2
      rw [← map_pow, ← map_pow, ← pow_mul, mul_comm]
    have hQ2q : PowerSeries.C (qVar ^ (2 * (k + 1))) * PowerSeries.C qVar =
        PowerSeries.C qVar * Q ^ 2 := by
      change PowerSeries.C (qVar ^ (2 * (k + 1))) * PowerSeries.C qVar =
        PowerSeries.C qVar * PowerSeries.C (qVar ^ (k + 1)) ^ 2
      rw [← map_pow, ← pow_mul, mul_comm (k + 1) 2, mul_comm]
    have haexp : aVar ^ (2 * (k + 1)) = aVar ^ (2 * k + 1) * aVar := by
      rw [← pow_succ]; congr 1
    calc _ = (PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
          PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ (E + (k + 1)) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1)) *
          PowerSeries.C qVar ^ (2 * (k + 1)) * aVar ^ (2 * (k + 1)) *
          (1 - PowerSeries.C (qVar ^ (2 * (k + 1))) * PowerSeries.C qVar * aVar) *
          ((1 - PowerSeries.C qVar * aVar) *
            qPochhammer (PowerSeries.C (qVar ^ 2) * aVar) (PowerSeries.C qVar) k) := by
          rw [mul_pow]; ring
      _ = F * (-aVar * Q ^ 3 * (1 - PowerSeries.C qVar * Q ^ 2 * aVar) * (1 - Q * aVar)) := by
          rw [hC_k1 (k + 1), hq2k, haexp, hQ2q, hshiftP]; ring
  have hUkq2 : PowerSeries.C (qPochhammer qVar qVar (k + 1)) *
      (PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
        (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 (rrTerm k)) =
      F * ((1 - Q ^ 2 * aVar) * (1 - Q * aVar) * (1 - Q)) := by
    cases k with
    | zero =>
      change PowerSeries.C (qPochhammer qVar qVar 1) *
        (PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
          (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 1) =
        PowerSeries.C ((-1 : QZ) ^ 0 * qVar ^ ((0 + 1) * (5 * 0 + 2) / 2)) * aVar ^ 1 * 1 *
          ((1 - PowerSeries.C (qVar ^ 1) ^ 2 * aVar) *
            (1 - PowerSeries.C (qVar ^ 1) * aVar) * (1 - PowerSeries.C (qVar ^ 1)))
      simp only [map_one, mul_one, qPochhammer_one, pow_zero, pow_one, one_mul, map_sub,
        ← map_pow, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv]
      ring
    | succ m =>
      have hsc : scaleQ 2 (rrTerm (m + 1)) =
          PowerSeries.C ((-1 : QZ) ^ (m + 1) * qVar ^ ((m + 1) * (5 * m + 4) / 2) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (m + 1)) 1) *
            (PowerSeries.C (qVar ^ 2) * aVar) ^ (2 * (m + 1)) *
            (1 - PowerSeries.C (qVar ^ (2 * (m + 1))) * (PowerSeries.C (qVar ^ 2) * aVar)) *
            qPochhammer (PowerSeries.C (qVar ^ 3) * aVar) (PowerSeries.C qVar) m := by
        unfold rrTerm
        simp only [map_mul, map_sub, map_one, map_pow, scaleQ_C, scaleQ_aVar, scaleQ_qPochhammer]
      rw [hsc]
      have hexp : 1 + 4 * (m + 1) + (m + 1) * (5 * m + 4) / 2 = E := by
        have h1 := two_mul_rrTermExp m
        have h2 := two_mul_rrRemExp (m + 1)
        have : E = (m + 1 + 1) * (5 * (m + 1) + 2) / 2 := rfl
        nlinarith
      have hshiftP2 : (1 - PowerSeries.C qVar * aVar) * (1 - PowerSeries.C (qVar ^ 2) * aVar) *
          qPochhammer (PowerSeries.C (qVar ^ 3) * aVar) (PowerSeries.C qVar) m =
          P * (1 - Q * aVar) := by
        rw [← hP1, mul_assoc, show (1 - PowerSeries.C (qVar ^ 2) * aVar) *
            qPochhammer (PowerSeries.C (qVar ^ 3) * aVar) (PowerSeries.C qVar) m =
            qPochhammer (PowerSeries.C (qVar ^ 2) * aVar) (PowerSeries.C qVar) (m + 1) from
          qPochhammer_shift_C_qVar 2 m]
        simpa [pow_one] using qPochhammer_shift_C_qVar 1 (m + 1)
      have hq4 : PowerSeries.C qVar * PowerSeries.C (qVar ^ 2) ^ (2 * (m + 1)) =
          PowerSeries.C (qVar ^ (1 + 4 * (m + 1))) := by
        rw [← map_pow, ← pow_mul, ← map_mul, ← pow_succ']
        congr 2; ring
      have hC1 : PowerSeries.C (qPochhammer qVar qVar (m + 2)) *
          PowerSeries.C ((-1 : QZ) ^ (m + 1) * qVar ^ ((m + 1) * (5 * m + 4) / 2) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (m + 1)) 1) *
          PowerSeries.C (qVar ^ (1 + 4 * (m + 1))) =
          PowerSeries.C ((-1 : QZ) ^ (m + 1) * qVar ^ E) * (1 - Q) := by
        rw [← map_mul, ← map_mul]
        have hqps : qPochhammer qVar qVar (m + 2) =
            qPochhammer qVar qVar (m + 1) * (1 - qVar ^ (m + 2)) := by
          rw [qPochhammer_succ, ← pow_succ']
        have hinner : qPochhammer qVar qVar (m + 2) *
            ((-1 : QZ) ^ (m + 1) * qVar ^ ((m + 1) * (5 * m + 4) / 2) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (m + 1)) 1) *
            qVar ^ (1 + 4 * (m + 1)) =
            ((-1 : QZ) ^ (m + 1) * qVar ^ E) * (1 - qVar ^ (m + 2)) := by
          rw [← hexp, pow_add qVar, hqps]
          calc _ = (qPochhammer qVar qVar (m + 1) *
                PowerSeries.invOfUnit (qPochhammer qVar qVar (m + 1)) 1) *
                (((-1 : QZ) ^ (m + 1) *
                  (qVar ^ (1 + 4 * (m + 1)) * qVar ^ ((m + 1) * (5 * m + 4) / 2))) *
                  (1 - qVar ^ (m + 2))) := by ring
            _ = _ := by rw [qPochhammer_qVar_mul_inv, one_mul, ← pow_add]
        rw [hinner, map_mul, map_sub, map_one]
      have hQ2 : PowerSeries.C (qVar ^ (2 * (m + 1))) * PowerSeries.C (qVar ^ 2) = Q ^ 2 := by
        change PowerSeries.C (qVar ^ (2 * (m + 1))) * PowerSeries.C (qVar ^ 2) =
          PowerSeries.C (qVar ^ (m + 1 + 1)) ^ 2
        rw [← map_mul, ← pow_add, ← map_pow, ← pow_mul]
        congr 2; ring
      have haexp : aVar * aVar ^ (2 * (m + 1)) = aVar ^ (2 * (m + 1) + 1) := by
        rw [← pow_succ']
      calc _ = (PowerSeries.C (qPochhammer qVar qVar (m + 2)) *
            PowerSeries.C ((-1 : QZ) ^ (m + 1) * qVar ^ ((m + 1) * (5 * m + 4) / 2) *
              PowerSeries.invOfUnit (qPochhammer qVar qVar (m + 1)) 1) *
            (PowerSeries.C qVar * PowerSeries.C (qVar ^ 2) ^ (2 * (m + 1)))) *
            (aVar * aVar ^ (2 * (m + 1))) *
            (1 - (PowerSeries.C (qVar ^ (2 * (m + 1))) * PowerSeries.C (qVar ^ 2)) * aVar) *
            ((1 - PowerSeries.C qVar * aVar) * (1 - PowerSeries.C (qVar ^ 2) * aVar) *
              qPochhammer (PowerSeries.C (qVar ^ 3) * aVar) (PowerSeries.C qVar) m) := by
            rw [mul_pow]; ring
        _ = F * ((1 - Q ^ 2 * aVar) * (1 - Q * aVar) * (1 - Q)) := by
            rw [hq4, hC1, haexp, hQ2, hshiftP2]; ring
  rw [mul_sub, mul_sub, mul_sub, hRemK1, hRemK, hU1, hU1q, hUkq2]
  ring

private lemma rrTelescope (N : ℕ) :
    rrPartial N - (1 - PowerSeries.C qVar * aVar) * scaleQ 1 (rrPartial N) -
        PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
          (1 - PowerSeries.C (qVar ^ 2) * aVar) *
          scaleQ 2 (if N = 0 then 0 else rrPartial (N - 1)) =
      rrRem N := by
  induction N with
  | zero =>
    rw [ite_eq_left rfl, map_zero, mul_zero, sub_zero]
    simp only [rrPartial, Finset.range_one, Finset.sum_singleton, rrTerm, map_one, mul_one,
      rrRem, pow_zero, one_mul, mul_zero, zero_add, Nat.reduceDiv, qPochhammer_zero, pow_one,
      invOfUnit_one_one]
    ring
  | succ k ih =>
    have hP_succ : rrPartial (k + 1) = rrPartial k + rrTerm (k + 1) := by
      simp [rrPartial, Finset.sum_range_succ]
    have hprev : (if k + 1 = 0 then (0 : QZA) else rrPartial (k + 1 - 1)) =
        (if k = 0 then 0 else rrPartial (k - 1)) + rrTerm k := by
      cases k with
      | zero => simp [rrPartial]
      | succ m => simp [rrPartial, Finset.sum_range_succ]
    rw [hP_succ, hprev, map_add, map_add]
    have hstep := rrTelescope_step k
    linear_combination ih - hstep

private lemma coeff_rrTerm_eq_zero_of_lt (k m : ℕ) (h : m < 2 * k) :
    (rrTerm k).coeff m = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    change (PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ ((k + 1) * (5 * k + 4) / 2) *
          PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1) *
        aVar ^ (2 * (k + 1)) *
        (1 - PowerSeries.C (qVar ^ (2 * (k + 1))) * aVar) *
        qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) k).coeff m = 0
    have hfac : ∀ (c d e : QZA), c * aVar ^ (2 * (k + 1)) * d * e =
        aVar ^ (2 * (k + 1)) * (c * d * e) := fun _ _ _ ↦ by ring
    rw [hfac, aVar, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

private lemma coeff_rrRem_eq_zero_of_le (N m : ℕ) (h : m ≤ 2 * N) :
    (rrRem N).coeff m = 0 := by
  unfold rrRem
  have hfac : ∀ (c e : QZA), c * aVar ^ (2 * N + 1) * e =
      aVar ^ (2 * N + 1) * (c * e) := fun _ _ ↦ by ring
  rw [hfac, aVar, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Ramanujan's auxiliary series `H(a) = ∑_{k ≥ 0} U_k(a) ∈ (ℤ⟦q⟧)⟦a⟧`. -/
private noncomputable def rrHAux : QZA :=
  PowerSeries.mk fun m ↦ (rrPartial m).coeff m

private lemma coeff_rrPartial_eq_rrHAux {m N : ℕ} (h : m ≤ N) :
    (rrPartial N).coeff m = rrHAux.coeff m := by
  rw [rrHAux, PowerSeries.coeff_mk, rrPartial, rrPartial, map_sum, map_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  exact coeff_rrTerm_eq_zero_of_lt k m (by omega)

private lemma rrHAux_coeff_zero : rrHAux.coeff 0 = 1 := by
  simp [rrHAux, rrPartial, rrTerm]

private lemma rrHAux_funcEq :
    rrHAux - (1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrHAux =
      PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
        (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 rrHAux := by
  ext1 m
  have htel := congrArg (PowerSeries.coeff m) (rrTelescope (m + 1))
  rw [coeff_rrRem_eq_zero_of_le (m + 1) m (by omega), map_sub, sub_eq_zero] at htel
  have hstab1 : ∀ j ≤ m, (rrPartial (m + 1)).coeff j = rrHAux.coeff j :=
    fun j hj ↦ coeff_rrPartial_eq_rrHAux (by omega)
  have hstab2 : ∀ j ≤ m, (if m + 1 = 0 then (0 : QZA) else rrPartial (m + 1 - 1)).coeff j =
      rrHAux.coeff j := fun j hj ↦ by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact coeff_rrPartial_eq_rrHAux hj
  have hL : (rrPartial (m + 1) - (1 - PowerSeries.C qVar * aVar) *
      scaleQ 1 (rrPartial (m + 1))).coeff m =
      (rrHAux - (1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrHAux).coeff m := by
    rw [map_sub, map_sub, hstab1 m le_rfl]
    congr 1
    exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ by
      rw [coeff_scaleQ, coeff_scaleQ, hstab1 j hj]
  have hR : (PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
      (1 - PowerSeries.C (qVar ^ 2) * aVar) *
      scaleQ 2 (if m + 1 = 0 then (0 : QZA) else rrPartial (m + 1 - 1))).coeff m =
      (PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
        (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 rrHAux).coeff m :=
    coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ by
      rw [coeff_scaleQ, coeff_scaleQ, hstab2 j hj]
  rw [← hL, ← hR, htel]

/-- **Master Rogers-Ramanujan Identity** in `(ℤ⟦q⟧)⟦a⟧`:
`(a q; q)_∞ * G(a) = H(a)`. -/
private lemma rrEulerInf_mul_rrGAux_eq_rrHAux :
    rrEulerInf * rrGAux = rrHAux := by
  set F : QZA := PowerSeries.invOfUnit rrEulerInf 1 * rrHAux
  have hEF : rrEulerInf * F = rrHAux := by
    change rrEulerInf * (PowerSeries.invOfUnit rrEulerInf 1 * rrHAux) = rrHAux
    rw [← mul_assoc, PowerSeries.mul_invOfUnit rrEulerInf 1 (by simpa using constantCoeff_rrEulerInf),
      one_mul]
  have hF0 : F.coeff 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hEF
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_rrEulerInf, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, rrHAux_coeff_zero] at h0
    exact h0
  have hE1 : (1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrEulerInf = rrEulerInf :=
    rrEulerInf_funcEq.symm
  have hE2 : (1 - PowerSeries.C qVar * aVar) * (1 - PowerSeries.C (qVar ^ 2) * aVar) *
      scaleQ 2 rrEulerInf = rrEulerInf := by
    have hs1 := congrArg (scaleQ 1) rrEulerInf_funcEq
    rw [map_mul, map_sub, map_one, map_mul, scaleQ_C, scaleQ_aVar, pow_one] at hs1
    have hs12 : scaleQ 1 (scaleQ 1 rrEulerInf) = scaleQ 2 rrEulerInf := by
      ext1 m
      simp only [coeff_scaleQ, ← mul_assoc, ← pow_add]
      congr 2; ring
    rw [hs12, ← mul_assoc, ← map_mul, ← sq] at hs1
    calc (1 - PowerSeries.C qVar * aVar) * (1 - PowerSeries.C (qVar ^ 2) * aVar) *
          scaleQ 2 rrEulerInf
        = (1 - PowerSeries.C qVar * aVar) *
            ((1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 rrEulerInf) := by ring
      _ = (1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrEulerInf := by rw [← hs1]
      _ = rrEulerInf := hE1
  have hF_fe : F - scaleQ 1 F = PowerSeries.C qVar * aVar * scaleQ 2 F := by
    apply isUnit_rrEulerInf.mul_left_cancel
    have h1 : rrEulerInf * scaleQ 1 F = (1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrHAux := by
      calc rrEulerInf * scaleQ 1 F
          = ((1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrEulerInf) * scaleQ 1 F := by rw [hE1]
        _ = (1 - PowerSeries.C qVar * aVar) * scaleQ 1 (rrEulerInf * F) := by
            rw [mul_assoc, ← map_mul]
        _ = (1 - PowerSeries.C qVar * aVar) * scaleQ 1 rrHAux := by rw [hEF]
    have h2 : rrEulerInf * (PowerSeries.C qVar * aVar * scaleQ 2 F) =
        PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
          (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 rrHAux := by
      calc rrEulerInf * (PowerSeries.C qVar * aVar * scaleQ 2 F)
          = ((1 - PowerSeries.C qVar * aVar) * (1 - PowerSeries.C (qVar ^ 2) * aVar) *
              scaleQ 2 rrEulerInf) * (PowerSeries.C qVar * aVar * scaleQ 2 F) := by rw [hE2]
        _ = PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
              (1 - PowerSeries.C (qVar ^ 2) * aVar) *
              (scaleQ 2 rrEulerInf * scaleQ 2 F) := by ring
        _ = PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
              (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 (rrEulerInf * F) := by
            rw [← map_mul]
        _ = PowerSeries.C qVar * aVar * (1 - PowerSeries.C qVar * aVar) *
              (1 - PowerSeries.C (qVar ^ 2) * aVar) * scaleQ 2 rrHAux := by rw [hEF]
    rw [mul_sub, hEF, h1, h2, rrHAux_funcEq]
  have hFeq : F = rrGAux := rrGAux_unique hF0 hF_fe
  rw [← hFeq, hEF]

/-! #### Evaluating `(a q; q)_∞ * G(a) = H(a)` at `a = 1` and `a = q` -/

/-- A series `F ∈ (ℤ⟦q⟧)⟦a⟧` is `a`-graded-vanishing if `(F.coeff m)` has `q`-order `≥ m`. -/
private def HasOrderGeIdx (F : QZA) : Prop :=
  ∀ (m j : ℕ), j < m → (F.coeff m).coeff j = 0

/-- Evaluate a `HasOrderGeIdx` series at `a = 1` in `ℤ⟦q⟧`. -/
private noncomputable def evalA1 (F : QZA) : QZ :=
  PowerSeries.mk fun d ↦ (∑ m ∈ Finset.range (d + 1), F.coeff m).coeff d

private lemma coeff_evalA1_eq_sum {F : QZA} (hF : HasOrderGeIdx F) {d N : ℕ} (hN : d ≤ N) :
    (evalA1 F).coeff d = (∑ m ∈ Finset.range (N + 1), F.coeff m).coeff d := by
  rw [evalA1, PowerSeries.coeff_mk, map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun m _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  exact hF m d (by omega)

private lemma hasOrderGeIdx_mul {F G : QZA} (hF : HasOrderGeIdx F) (hG : HasOrderGeIdx G) :
    HasOrderGeIdx (F * G) := by
  intro m j hjm
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have h1 : kl.1 + kl.2 = m := HasAntidiagonal.mem_antidiagonal.mp hkl
  have h2 : pq.1 + pq.2 = j := HasAntidiagonal.mem_antidiagonal.mp hpq
  by_cases hp : pq.1 < kl.1
  · rw [hF kl.1 pq.1 hp, zero_mul]
  · rw [hG kl.2 pq.2 (by omega), mul_zero]

private lemma hasOrderGeIdx_scaleQ {F : QZA} (hF : HasOrderGeIdx F) (r : ℕ) :
    HasOrderGeIdx (scaleQ r F) := by
  intro m j hjm
  rw [coeff_scaleQ, qVar, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact hF m (j - r * m) (by omega)
  · rfl

private lemma evalA1_mul {F G : QZA} (hF : HasOrderGeIdx F) (hG : HasOrderGeIdx G) :
    evalA1 (F * G) = evalA1 F * evalA1 G := by
  ext d
  rw [evalA1, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hL : (∑ m ∈ Finset.range (d + 1), (F * G).coeff m).coeff d =
      ∑ p ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
        (F.coeff p * G.coeff r).coeff d := by
    have hL1 : (∑ m ∈ Finset.range (d + 1), (F * G).coeff m).coeff d =
        ∑ m ∈ Finset.range (d + 1), ∑ x ∈ HasAntidiagonal.antidiagonal m,
          (F.coeff x.1 * G.coeff x.2).coeff d := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_mul, map_sum]
    rw [hL1]
    have hzero : ∀ p r, d < p + r → (F.coeff p * G.coeff r).coeff d = 0 := by
      intro p r hpr
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have h2 : pq.1 + pq.2 = d := HasAntidiagonal.mem_antidiagonal.mp hpq
      by_cases h1 : pq.1 < p
      · rw [hF p pq.1 h1, zero_mul]
      · rw [hG r pq.2 (by omega), mul_zero]
    symm
    rw [← Finset.sum_product']
    have hsub : (Finset.range (d + 1)).biUnion (fun m ↦ HasAntidiagonal.antidiagonal m) ⊆
        Finset.range (d + 1) ×ˢ Finset.range (d + 1) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
      have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hxsum : x.1 + x.2 = m := HasAntidiagonal.mem_antidiagonal.mp hxm
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_biUnion]
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((HasAntidiagonal.mem_antidiagonal.mp hx1).symm.trans
        (HasAntidiagonal.mem_antidiagonal.mp hx2))
    · intro x _ hnot
      apply hzero x.1 x.2
      by_contra hle
      push Not at hle
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨x.1 + x.2, Finset.mem_range.mpr (by omega),
        HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  rw [hL]
  have hR : (∑ x ∈ HasAntidiagonal.antidiagonal d, (evalA1 F).coeff x.1 * (evalA1 G).coeff x.2) =
      ((∑ p ∈ Finset.range (d + 1), F.coeff p) * (∑ r ∈ Finset.range (d + 1), G.coeff r)).coeff d := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x.1 ≤ d := HasAntidiagonal.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2
    have hx2 : x.2 ≤ d := HasAntidiagonal.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1
    rw [coeff_evalA1_eq_sum hF hx1, coeff_evalA1_eq_sum hG hx2]
  rw [hR, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum]

private lemma hasOrderGeIdx_rrEulerInf : HasOrderGeIdx rrEulerInf := by
  intro m j hjm
  simp only [rrEulerInf, PowerSeries.coeff_mk]
  rw [mul_assoc, mul_comm ((-1 : QZ) ^ m), mul_assoc, qVar, PowerSeries.coeff_X_pow_mul']
  have htri : m ≤ triNat m := by
    have := two_mul_triNat m
    nlinarith
  exact ite_eq_right (by omega)

private lemma hasOrderGeIdx_rrGAux : HasOrderGeIdx rrGAux := by
  intro m j hjm
  simp only [rrGAux, PowerSeries.coeff_mk, qVar, PowerSeries.coeff_X_pow_mul']
  have hsq : m ≤ m * m := Nat.le_mul_self m
  exact ite_eq_right (by omega)

private lemma hasOrderGeIdx_one_sub_C_qPow_mul_a (s : ℕ) (hs : 1 ≤ s) :
    HasOrderGeIdx (1 - PowerSeries.C (qVar ^ s) * aVar) := by
  intro m j hjm
  rw [map_sub, PowerSeries.coeff_C_mul]
  cases m with
  | zero => omega
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_sub, aVar,
      PowerSeries.coeff_X]
    split_ifs with hm
    · have hj0 : j = 0 := by omega
      rw [mul_one, map_neg, qVar, PowerSeries.coeff_X_pow, ite_eq_right (by omega), neg_zero]
    · simp

private lemma hasOrderGeIdx_qPochhammer_qPow (s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    HasOrderGeIdx (qPochhammer (PowerSeries.C (qVar ^ s) * aVar) (PowerSeries.C qVar) m) := by
  induction m with
  | zero =>
    intro r j hj
    cases r with
    | zero => omega
    | succ r => simp
  | succ n ih =>
    rw [qPochhammer_succ]
    refine hasOrderGeIdx_mul ih ?_
    have hrew : (1 : QZA) - PowerSeries.C (qVar ^ s) * aVar * PowerSeries.C qVar ^ n =
        1 - PowerSeries.C (qVar ^ (s + n)) * aVar := by
      rw [← map_pow, mul_right_comm, ← map_mul, ← pow_add]
    rw [hrew]
    exact hasOrderGeIdx_one_sub_C_qPow_mul_a (s + n) (by omega)

private lemma evalA1_C_mul_aVar_pow (f : QZ) (r : ℕ) (hfr : ∀ j < r, f.coeff j = 0) :
    evalA1 (PowerSeries.C f * aVar ^ r) = f := by
  ext d
  by_cases hdr : d < r
  · rw [hfr d hdr, evalA1, PowerSeries.coeff_mk, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_X_pow]
    have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [ite_eq_right (by omega), mul_zero, map_zero]
  · rw [evalA1, PowerSeries.coeff_mk, map_sum, Finset.sum_eq_single r]
    · rw [PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro m _ hne
      rw [PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero,
        map_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma evalA1_one_sub_C_qPow_mul_a (s : ℕ) (hs : 1 ≤ s) :
    evalA1 (1 - PowerSeries.C (qVar ^ s) * aVar) = 1 - (X : ℤ⟦X⟧) ^ s := by
  ext d
  rw [coeff_evalA1_eq_sum (hasOrderGeIdx_one_sub_C_qPow_mul_a s hs) (N := d + 1) (by omega),
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ m ∈ Finset.range d,
      (1 - PowerSeries.C (qVar ^ s) * aVar).coeff (m + 2) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), zero_sub,
      PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_X, ite_eq_right (by omega),
      mul_zero, neg_zero]
  rw [hrest, zero_add]
  simp [qVar, aVar, sub_eq_add_neg, add_comm]

private lemma evalA1_qPochhammer_qPow (s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    evalA1 (qPochhammer (PowerSeries.C (qVar ^ s) * aVar) (PowerSeries.C qVar) m) =
      qPochhammer ((X : ℤ⟦X⟧) ^ s) X m := by
  induction m with
  | zero =>
    ext d
    rw [qPochhammer_zero, qPochhammer_zero, evalA1, PowerSeries.coeff_mk, map_sum,
      Finset.sum_range_succ']
    have h0 : ∑ i ∈ Finset.range d, ((1 : QZA).coeff (i + 1)).coeff d = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_; simp
    rw [h0, zero_add]
    simp
  | succ m ih =>
    rw [qPochhammer_succ, qPochhammer_succ]
    have hrew : (1 : QZA) - PowerSeries.C (qVar ^ s) * aVar * PowerSeries.C qVar ^ m =
        1 - PowerSeries.C (qVar ^ (s + m)) * aVar := by
      rw [← map_pow, mul_right_comm, ← map_mul, ← pow_add]
    rw [hrew, evalA1_mul (hasOrderGeIdx_qPochhammer_qPow s hs m)
      (hasOrderGeIdx_one_sub_C_qPow_mul_a (s + m) (by omega)),
      ih, evalA1_one_sub_C_qPow_mul_a (s + m) (by omega), pow_add]

private lemma hasOrderGeIdx_rrTerm (k : ℕ) : HasOrderGeIdx (rrTerm k) := by
  cases k with
  | zero =>
    intro m j hjm
    cases m with
    | zero => omega
    | succ m => simp [rrTerm]
  | succ k =>
    unfold rrTerm
    have h1 : HasOrderGeIdx
        (PowerSeries.C ((-1 : QZ) ^ (k + 1) * qVar ^ ((k + 1) * (5 * k + 4) / 2) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (k + 1)) 1) *
          aVar ^ (2 * (k + 1))) := by
      intro m j hjm
      rw [PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_X_pow]
      split_ifs with hm
      · subst hm
        rw [mul_one, mul_assoc, mul_comm ((-1 : QZ) ^ (k + 1)), mul_assoc, qVar,
          PowerSeries.coeff_X_pow_mul']
        have hexp : 2 * (k + 1) ≤ (k + 1) * (5 * k + 4) / 2 := by
          have h2 := two_mul_rrTermExp k
          nlinarith
        exact ite_eq_right (by omega)
      · simp
    have h2 := hasOrderGeIdx_one_sub_C_qPow_mul_a (2 * (k + 1)) (by omega)
    have h3 : HasOrderGeIdx (qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) k) := by
      simpa [pow_one] using hasOrderGeIdx_qPochhammer_qPow 1 le_rfl k
    exact hasOrderGeIdx_mul (hasOrderGeIdx_mul h1 h2) h3

private lemma evalA1_rrEulerInf_scale (s : ℕ) :
    evalA1 (scaleQ s rrEulerInf) = qPochhammerInf ((X : ℤ⟦X⟧) ^ (s + 1)) X := by
  have hstep : ∀ t : ℕ, evalA1 (scaleQ t rrEulerInf) =
      (1 - (X : ℤ⟦X⟧) ^ (t + 1)) * evalA1 (scaleQ (t + 1) rrEulerInf) := by
    intro t
    have hs := congrArg (scaleQ t) rrEulerInf_funcEq
    rw [map_mul, map_sub, map_one, map_mul, scaleQ_C, scaleQ_aVar] at hs
    have hcomp : scaleQ t (scaleQ 1 rrEulerInf) = scaleQ (t + 1) rrEulerInf := by
      ext1 m
      simp only [coeff_scaleQ, ← mul_assoc, ← pow_add]
      congr 2; ring
    rw [hcomp, ← mul_assoc, ← map_mul, ← pow_succ'] at hs
    have hA1 := congrArg evalA1 hs
    rw [evalA1_mul (hasOrderGeIdx_one_sub_C_qPow_mul_a (t + 1) (by omega))
      (hasOrderGeIdx_scaleQ hasOrderGeIdx_rrEulerInf (t + 1)),
      evalA1_one_sub_C_qPow_mul_a (t + 1) (by omega)] at hA1
    exact hA1
  have hind : ∀ N : ℕ, evalA1 (scaleQ s rrEulerInf) =
      qPochhammer ((X : ℤ⟦X⟧) ^ (s + 1)) X N * evalA1 (scaleQ (s + N) rrEulerInf) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, hstep (s + N), qPochhammer_succ, mul_assoc]
      congr 2
      rw [← pow_add]
      congr 1; ring
  ext d
  rw [hind (d + 1), ← coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X
    (N := d + 1) (by omega)]
  have hone : ∀ j ≤ d, (evalA1 (scaleQ (s + (d + 1)) rrEulerInf)).coeff j = (1 : ℤ⟦X⟧).coeff j := by
    intro j hj
    rw [evalA1, PowerSeries.coeff_mk, map_sum, Finset.sum_range_succ']
    have htail : ∑ m ∈ Finset.range j,
        ((scaleQ (s + (d + 1)) rrEulerInf).coeff (m + 1)).coeff j = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [coeff_scaleQ, qVar, PowerSeries.coeff_X_pow_mul']
      have hgt : j < (s + (d + 1)) * (m + 1) := by nlinarith
      exact ite_eq_right (not_le.mpr hgt)
    rw [htail, zero_add, coeff_scaleQ, mul_zero, pow_zero, one_mul]
    simp [rrEulerInf, triNat, invOfUnit_one_one]
  rw [coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) hone, mul_one]

private lemma evalA1_rrGAux : evalA1 rrGAux = rogersGSum ℤ := by
  ext d
  simp only [evalA1, rogersGSum, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [rrGAux, rogersGSumTerm, qVar]

private lemma evalA1_scale1_rrGAux : evalA1 (scaleQ 1 rrGAux) = rogersHSum ℤ := by
  ext d
  simp only [evalA1, rogersHSum, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_scaleQ, one_mul]
  simp only [rrGAux, PowerSeries.coeff_mk, rogersHSumTerm, qVar, ← mul_assoc, ← pow_add]
  congr 3
  ring

private lemma evalA1_rrTerm_eq (k : ℕ) :
    evalA1 (rrTerm k) =
      if k = 0 then 1
      else (-1 : ℤ⟦X⟧) ^ k * X ^ (k * (5 * k - 1) / 2) * (1 + X ^ k) := by
  cases k with
  | zero =>
    ext d
    rw [ite_eq_left rfl, evalA1, PowerSeries.coeff_mk, map_sum, Finset.sum_range_succ']
    have h0 : ∑ m ∈ Finset.range d, ((rrTerm 0).coeff (m + 1)).coeff d = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [rrTerm]
    rw [h0, zero_add]
    simp [rrTerm]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    unfold rrTerm
    set c : QZ := (-1 : QZ) ^ (n + 1) * qVar ^ ((n + 1) * (5 * n + 4) / 2) *
      PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1
    have hc_ord : ∀ j < 2 * (n + 1), c.coeff j = 0 := by
      intro j hj
      simp only [c]
      rw [mul_assoc, mul_comm ((-1 : QZ) ^ (n + 1)), mul_assoc, qVar, PowerSeries.coeff_X_pow_mul']
      have hexp : 2 * (n + 1) ≤ (n + 1) * (5 * n + 4) / 2 := by
        have h2 := two_mul_rrTermExp n
        nlinarith
      exact ite_eq_right (by omega)
    have h1 : HasOrderGeIdx (PowerSeries.C c * aVar ^ (2 * (n + 1))) := by
      intro m j hjm
      rw [PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_X_pow]
      split_ifs with hm
      · subst hm; rw [mul_one]; exact hc_ord j hjm
      · simp
    have h2 := hasOrderGeIdx_one_sub_C_qPow_mul_a (2 * (n + 1)) (by omega)
    have h3 : HasOrderGeIdx (qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) n) := by
      simpa [pow_one] using hasOrderGeIdx_qPochhammer_qPow 1 le_rfl n
    have hev3 : evalA1 (qPochhammer (PowerSeries.C qVar * aVar) (PowerSeries.C qVar) n) =
        qPochhammer (X : ℤ⟦X⟧) X n := by
      simpa [pow_one] using evalA1_qPochhammer_qPow 1 le_rfl n
    rw [evalA1_mul (hasOrderGeIdx_mul h1 h2) h3, evalA1_mul h1 h2,
      evalA1_C_mul_aVar_pow c (2 * (n + 1)) hc_ord,
      evalA1_one_sub_C_qPow_mul_a (2 * (n + 1)) (by omega), hev3]
    have hdiff : (1 : ℤ⟦X⟧) - X ^ (2 * (n + 1)) = (1 - X ^ (n + 1)) * (1 + X ^ (n + 1)) := by
      rw [mul_comm 2 (n + 1), pow_mul]
      ring
    have hqps : qPochhammer (X : ℤ⟦X⟧) X (n + 1) =
        qPochhammer (X : ℤ⟦X⟧) X n * (1 - X ^ (n + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hinv : PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1 *
        qPochhammer (X : ℤ⟦X⟧) X (n + 1) = 1 := qPochhammer_qVar_inv_mul (n + 1)
    have hexp_eq : (n + 1) * (5 * n + 4) / 2 = (n + 1) * (5 * (n + 1) - 1) / 2 := rfl
    rw [hdiff, ← hexp_eq]
    calc c * ((1 - X ^ (n + 1)) * (1 + X ^ (n + 1))) * qPochhammer (X : ℤ⟦X⟧) X n
        = (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (5 * n + 4) / 2) * (1 + X ^ (n + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1 *
              (qPochhammer (X : ℤ⟦X⟧) X n * (1 - X ^ (n + 1)))) := by
          simp only [c, qVar]; ring
      _ = (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (5 * n + 4) / 2) * (1 + X ^ (n + 1)) := by
          rw [← hqps, hinv, mul_one]

private lemma evalA1_scale1_rrTerm_eq (k : ℕ) :
    (1 - (X : ℤ⟦X⟧)) * evalA1 (scaleQ 1 (rrTerm k)) =
      if k = 0 then 1 - X
      else (-1 : ℤ⟦X⟧) ^ k * X ^ (k * (5 * k + 3) / 2) * (1 - X ^ (2 * k + 1)) := by
  cases k with
  | zero =>
    rw [ite_eq_left rfl]
    have h1 : evalA1 (scaleQ 1 (rrTerm 0)) = 1 := by
      ext d
      rw [evalA1, PowerSeries.coeff_mk, map_sum, Finset.sum_range_succ']
      have h0 : ∑ m ∈ Finset.range d, ((scaleQ 1 (rrTerm 0)).coeff (m + 1)).coeff d = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp [rrTerm]
      rw [h0, zero_add]
      simp [rrTerm]
    rw [h1, mul_one]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    have hsc : scaleQ 1 (rrTerm (n + 1)) =
        PowerSeries.C ((-1 : QZ) ^ (n + 1) * qVar ^ ((n + 1) * (5 * n + 8) / 2) *
            PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1) *
          aVar ^ (2 * (n + 1)) *
          (1 - PowerSeries.C (qVar ^ (2 * (n + 1) + 1)) * aVar) *
          qPochhammer (PowerSeries.C (qVar ^ 2) * aVar) (PowerSeries.C qVar) n := by
      dsimp only [rrTerm]
      simp only [map_mul, map_sub, map_one, map_pow, scaleQ_C, scaleQ_aVar, scaleQ_qPochhammer,
        pow_one, mul_pow]
      rw [← rrTermExpH_eq n, pow_add (PowerSeries.C qVar), pow_succ (PowerSeries.C qVar)]
      ring
    rw [hsc]
    set c : QZ := (-1 : QZ) ^ (n + 1) * qVar ^ ((n + 1) * (5 * n + 8) / 2) *
      PowerSeries.invOfUnit (qPochhammer qVar qVar (n + 1)) 1
    have hc_ord : ∀ j < 2 * (n + 1), c.coeff j = 0 := by
      intro j hj
      simp only [c]
      rw [mul_assoc, mul_comm ((-1 : QZ) ^ (n + 1)), mul_assoc, qVar, PowerSeries.coeff_X_pow_mul']
      have hexp : 2 * (n + 1) ≤ (n + 1) * (5 * n + 8) / 2 := by
        have h2 := two_mul_rrTermExpH n
        nlinarith
      exact ite_eq_right (by omega)
    have h1 : HasOrderGeIdx (PowerSeries.C c * aVar ^ (2 * (n + 1))) := by
      intro m j hjm
      rw [PowerSeries.coeff_C_mul, aVar, PowerSeries.coeff_X_pow]
      split_ifs with hm
      · subst hm; rw [mul_one]; exact hc_ord j hjm
      · simp
    have h2 := hasOrderGeIdx_one_sub_C_qPow_mul_a (2 * (n + 1) + 1) (by omega)
    have h3 := hasOrderGeIdx_qPochhammer_qPow 2 (by omega) n
    rw [evalA1_mul (hasOrderGeIdx_mul h1 h2) h3, evalA1_mul h1 h2,
      evalA1_C_mul_aVar_pow c (2 * (n + 1)) hc_ord,
      evalA1_one_sub_C_qPow_mul_a (2 * (n + 1) + 1) (by omega),
      evalA1_qPochhammer_qPow 2 (by omega) n]
    have hqps : (1 - (X : ℤ⟦X⟧)) * qPochhammer ((X : ℤ⟦X⟧) ^ 2) X n =
        qPochhammer (X : ℤ⟦X⟧) X (n + 1) := by
      rw [qPochhammer_succ', sq]
    have hinv : PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1 *
        qPochhammer (X : ℤ⟦X⟧) X (n + 1) = 1 := qPochhammer_qVar_inv_mul (n + 1)
    have hexp_eq : (n + 1) * (5 * n + 8) / 2 = (n + 1) * (5 * (n + 1) + 3) / 2 := rfl
    rw [← hexp_eq]
    calc (1 - (X : ℤ⟦X⟧)) *
          (c * (1 - X ^ (2 * (n + 1) + 1)) * qPochhammer ((X : ℤ⟦X⟧) ^ 2) X n)
        = (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (5 * n + 8) / 2) *
            (1 - X ^ (2 * (n + 1) + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : ℤ⟦X⟧) X (n + 1)) 1 *
              ((1 - (X : ℤ⟦X⟧)) * qPochhammer ((X : ℤ⟦X⟧) ^ 2) X n)) := by
          simp only [c, qVar]; ring
      _ = (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (5 * n + 8) / 2) *
            (1 - X ^ (2 * (n + 1) + 1)) := by
          rw [hqps, hinv, mul_one]

private lemma evalA1_rrHAux_eq_jtp52 : evalA1 rrHAux = jtpPowSeries ℤ 5 2 := by
  ext d
  have hswap : (evalA1 rrHAux).coeff d =
      ∑ k ∈ Finset.range (d + 2), (evalA1 (rrTerm k)).coeff d := by
    rw [evalA1, PowerSeries.coeff_mk, map_sum]
    have h1 : ∀ m ∈ Finset.range (d + 1),
        (rrHAux.coeff m).coeff d = ((rrPartial (d + 1)).coeff m).coeff d := fun m hm ↦ by
      rw [coeff_rrPartial_eq_rrHAux (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
    rw [Finset.sum_congr rfl h1]
    simp only [rrPartial, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalA1, PowerSeries.coeff_mk, map_sum]
  rw [hswap]
  simp_rw [evalA1_rrTerm_eq]
  rw [Finset.sum_range_succ', ite_eq_left rfl]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  simp only [jtpPowSeries, PowerSeries.coeff_mk, Int.cast_id]
  have hIcc : Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) =
      insert (0 : ℤ) ((Finset.range (d + 1)).image (fun n : ℕ ↦ (n + 1 : ℤ)) ∪
        (Finset.range (d + 1)).image (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · right; right
        refine ⟨(-m - 1).toNat, by omega, by omega⟩
      · left; rfl
      · right; left
        refine ⟨(m - 1).toNat, by omega, by omega⟩
    · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
  have h0_not : (0 : ℤ) ∉ (Finset.range (d + 1)).image (fun n : ℕ ↦ (n + 1 : ℤ)) ∪
      (Finset.range (d + 1)).image (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro (⟨n, _, h⟩ | ⟨n, _, h⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (d + 1)).image (fun n : ℕ ↦ (n + 1 : ℤ)))
      ((Finset.range (d + 1)).image (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    omega
  rw [hIcc, Finset.sum_insert h0_not, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have h0_eq : (1 : ℤ⟦X⟧).coeff d =
      if jtpPowExp 5 2 0 = d then ((0 : ℤ).negOnePow : ℤ) else 0 := by
    rw [PowerSeries.coeff_one]
    have h0e : jtpPowExp 5 2 0 = 0 := by decide
    rw [h0e]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd)]
  rw [h0_eq, add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have he_neg : jtpPowExp 5 2 (-((n + 1 : ℕ) : ℤ)) = (n + 1) * (5 * (n + 1) - 1) / 2 := by
    have hc := jtpPowExp_cast (k := 5) (r := 2) (by decide) (by decide) (-((n + 1 : ℕ) : ℤ))
    change (jtpPowExp 5 2 (-((n + 1 : ℕ) : ℤ)) : ℤ) =
      5 * (triInt (-((n + 1 : ℕ) : ℤ)) : ℤ) - 2 * -((n + 1 : ℕ) : ℤ) at hc
    have htri := two_mul_triInt (-((n + 1 : ℕ) : ℤ))
    have h2z : (2 : ℤ) * (((n + 1) * (5 * n + 4) / 2 : ℕ) : ℤ) =
        ((n + 1 : ℕ) : ℤ) * (5 * (n : ℤ) + 4) := by exact_mod_cast two_mul_rrTermExp n
    have hpoly : (5 : ℤ) * (-((n + 1 : ℕ) : ℤ) * (-((n + 1 : ℕ) : ℤ) + 1)) -
        4 * -((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) * (5 * (n : ℤ) + 4) := by
      push_cast; ring
    have h2eq : (2 : ℤ) * (jtpPowExp 5 2 (-((n + 1 : ℕ) : ℤ)) : ℤ) =
        (2 : ℤ) * (((n + 1) * (5 * n + 4) / 2 : ℕ) : ℤ) := by linarith
    have heq : 5 * (n + 1) - 1 = 5 * n + 4 := by omega
    rw [heq]; omega
  have he_pos : jtpPowExp 5 2 (n + 1 : ℤ) = (n + 1) * (5 * (n + 1) - 1) / 2 + (n + 1) := by
    have hc := jtpPowExp_cast (k := 5) (r := 2) (by decide) (by decide) (n + 1 : ℤ)
    norm_num at hc
    have htri := two_mul_triInt (n + 1 : ℤ)
    have h2z : (2 : ℤ) * (((n + 1) * (5 * n + 4) / 2 : ℕ) : ℤ) =
        ((n : ℤ) + 1) * (5 * (n : ℤ) + 4) := by exact_mod_cast two_mul_rrTermExp n
    have hpoly : (5 : ℤ) * (((n : ℤ) + 1) * ((n : ℤ) + 1 + 1)) - 4 * ((n : ℤ) + 1) =
        ((n : ℤ) + 1) * (5 * (n : ℤ) + 4) + 2 * ((n : ℤ) + 1) := by ring
    have h2eq : (2 : ℤ) * (jtpPowExp 5 2 (n + 1 : ℤ) : ℤ) =
        (2 : ℤ) * ((((n + 1) * (5 * n + 4) / 2 + (n + 1) : ℕ)) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
    have heq : 5 * (n + 1) - 1 = 5 * n + 4 := by omega
    rw [heq]; omega
  have hsign1 : (((n + 1 : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ (n + 1) := by
    norm_cast
  have hsign2 : ((-((n + 1 : ℕ) : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ (n + 1) := by
    rw [Int.negOnePow_neg]
    exact Int.coe_negOnePow_natCast (n + 1)
  have hterm : ((-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (5 * (n + 1) - 1) / 2) *
      (1 + X ^ (n + 1))).coeff d =
      ((-1 : ℤ) ^ (n + 1)) * (if d = (n + 1) * (5 * (n + 1) - 1) / 2 then 1 else 0) +
      ((-1 : ℤ) ^ (n + 1)) * (if d = (n + 1) * (5 * (n + 1) - 1) / 2 + (n + 1) then 1 else 0) := by
    have hC : (-1 : ℤ⟦X⟧) ^ (n + 1) = PowerSeries.C ((-1 : ℤ) ^ (n + 1)) := by simp
    rw [mul_add, mul_one, mul_assoc, ← pow_add, map_add, hC, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  rw [hterm, he_pos, he_neg, hsign1, hsign2, add_comm]
  congr 1
  · by_cases h : (n + 1) * (5 * (n + 1) - 1) / 2 + (n + 1) = d
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  · by_cases h : (n + 1) * (5 * (n + 1) - 1) / 2 = d
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

private lemma one_sub_X_mul_evalA1_scale1_rrHAux_eq_jtp51 :
    (1 - (X : ℤ⟦X⟧)) * evalA1 (scaleQ 1 rrHAux) = jtpPowSeries ℤ 5 1 := by
  ext d
  have hswap : ((1 - (X : ℤ⟦X⟧)) * evalA1 (scaleQ 1 rrHAux)).coeff d =
      ∑ k ∈ Finset.range (d + 2), ((1 - (X : ℤ⟦X⟧)) * evalA1 (scaleQ 1 (rrTerm k))).coeff d := by
    have h1 : ∀ j ≤ d, (evalA1 (scaleQ 1 rrHAux)).coeff j =
        (∑ k ∈ Finset.range (d + 2), evalA1 (scaleQ 1 (rrTerm k))).coeff j := by
      intro j hj
      rw [evalA1, PowerSeries.coeff_mk, map_sum]
      have h2 : ∀ m ∈ Finset.range (j + 1),
          ((scaleQ 1 rrHAux).coeff m).coeff j = ((scaleQ 1 (rrPartial (d + 1))).coeff m).coeff j := by
        intro m hm
        rw [coeff_scaleQ, coeff_scaleQ,
          coeff_rrPartial_eq_rrHAux (by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega)]
      rw [Finset.sum_congr rfl h2]
      simp only [rrPartial, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [evalA1, PowerSeries.coeff_mk, map_sum]
    rw [coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h1, Finset.mul_sum, map_sum]
  rw [hswap]
  simp_rw [evalA1_scale1_rrTerm_eq]
  rw [Finset.sum_range_succ', ite_eq_left rfl]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  simp only [jtpPowSeries, PowerSeries.coeff_mk, Int.cast_id]
  have hIcc : Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) =
      insert (0 : ℤ) (insert (-1 : ℤ)
        ((Finset.range (d + 1)).image (fun n : ℕ ↦ (n + 1 : ℤ)) ∪
          (Finset.range d).image (fun n : ℕ ↦ -((n + 2 : ℕ) : ℤ)))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hm0 : m = 0
      · left; exact hm0
      · by_cases hm1 : m = -1
        · right; left; exact hm1
        · right; right
          rcases lt_or_gt_of_ne hm0 with hlt | hgt
          · right; refine ⟨(-m - 2).toNat, by omega, by omega⟩
          · left; refine ⟨(m - 1).toNat, by omega, by omega⟩
    · rintro (rfl | rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
  have h0_not : (0 : ℤ) ∉ insert (-1 : ℤ)
      ((Finset.range (d + 1)).image (fun n : ℕ ↦ (n + 1 : ℤ)) ∪
        (Finset.range d).image (fun n : ℕ ↦ -((n + 2 : ℕ) : ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro (h | ⟨n, _, h⟩ | ⟨n, _, h⟩) <;> omega
  have hm1_not : (-1 : ℤ) ∉
      ((Finset.range (d + 1)).image (fun n : ℕ ↦ (n + 1 : ℤ)) ∪
        (Finset.range d).image (fun n : ℕ ↦ -((n + 2 : ℕ) : ℤ))) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro (⟨n, _, h⟩ | ⟨n, _, h⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (d + 1)).image (fun n : ℕ ↦ (n + 1 : ℤ)))
      ((Finset.range d).image (fun n : ℕ ↦ -((n + 2 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    omega
  rw [hIcc, Finset.sum_insert h0_not, Finset.sum_insert hm1_not, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hext_neg :
      (∑ n ∈ Finset.range d,
        if jtpPowExp 5 1 (-((n + 2 : ℕ) : ℤ)) = d then (((-((n + 2 : ℕ) : ℤ)).negOnePow : ℤ) : ℤ) else 0) =
      ∑ n ∈ Finset.range (d + 1),
        if jtpPowExp 5 1 (-((n + 2 : ℕ) : ℤ)) = d then (((-((n + 2 : ℕ) : ℤ)).negOnePow : ℤ) : ℤ) else 0 := by
    rw [Finset.sum_range_succ]
    have hgt : d < jtpPowExp 5 1 (-((d + 2 : ℕ) : ℤ)) :=
      jtpPowExp_gt_of_natAbs_gt (k := 5) (r := 1) (by decide) (by decide) (by omega)
    rw [ite_eq_right (Nat.ne_of_gt hgt), add_zero]
  rw [hext_neg, ← add_assoc, add_comm ((if jtpPowExp 5 1 0 = d then _ else _) + _),
    ← Finset.sum_add_distrib]
  have h01 : (1 - (X : ℤ⟦X⟧)).coeff d =
      (if jtpPowExp 5 1 0 = d then (((0 : ℤ).negOnePow : ℤ) : ℤ) else 0) +
        (if jtpPowExp 5 1 (-1) = d then (((-1 : ℤ).negOnePow : ℤ) : ℤ) else 0) := by
    have he0 : jtpPowExp 5 1 0 = 0 := by decide
    have he1 : jtpPowExp 5 1 (-1) = 1 := by decide
    rw [he0, he1, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rcases eq_or_ne d 1 with rfl | hd1
      · simp
      · rw [ite_eq_right hd0, ite_eq_right hd1, ite_eq_right (Ne.symm hd0),
          ite_eq_right (Ne.symm hd1)]
        simp
  rw [h01]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have he_pos : jtpPowExp 5 1 (n + 1 : ℤ) = (n + 1) * (5 * (n + 1) + 3) / 2 := by
    have hc := jtpPowExp_cast (k := 5) (r := 1) (by decide) (by decide) (n + 1 : ℤ)
    norm_num at hc
    have htri := two_mul_triInt (n + 1 : ℤ)
    have h2z : (2 : ℤ) * (((n + 1) * (5 * n + 8) / 2 : ℕ) : ℤ) =
        ((n : ℤ) + 1) * (5 * (n : ℤ) + 8) := by exact_mod_cast two_mul_rrTermExpH n
    have hpoly : (5 : ℤ) * (((n : ℤ) + 1) * ((n : ℤ) + 1 + 1)) - 2 * ((n : ℤ) + 1) =
        ((n : ℤ) + 1) * (5 * (n : ℤ) + 8) := by ring
    have h2eq : (2 : ℤ) * (jtpPowExp 5 1 (n + 1 : ℤ) : ℤ) =
        (2 : ℤ) * (((n + 1) * (5 * n + 8) / 2 : ℕ) : ℤ) := by linarith
    have heq : 5 * (n + 1) + 3 = 5 * n + 8 := by omega
    rw [heq]; omega
  have he_neg : jtpPowExp 5 1 (-((n + 2 : ℕ) : ℤ)) =
      (n + 1) * (5 * (n + 1) + 3) / 2 + (2 * (n + 1) + 1) := by
    have hc := jtpPowExp_cast (k := 5) (r := 1) (by decide) (by decide) (-((n + 2 : ℕ) : ℤ))
    change (jtpPowExp 5 1 (-((n + 2 : ℕ) : ℤ)) : ℤ) =
      5 * (triInt (-((n + 2 : ℕ) : ℤ)) : ℤ) - 1 * -((n + 2 : ℕ) : ℤ) at hc
    have htri := two_mul_triInt (-((n + 2 : ℕ) : ℤ))
    have h2z : (2 : ℤ) * (((n + 1) * (5 * n + 8) / 2 : ℕ) : ℤ) =
        ((n : ℤ) + 1) * (5 * (n : ℤ) + 8) := by exact_mod_cast two_mul_rrTermExpH n
    have hpoly : (5 : ℤ) * (-((n + 2 : ℕ) : ℤ) * (-((n + 2 : ℕ) : ℤ) + 1)) -
        2 * -((n + 2 : ℕ) : ℤ) =
        ((n : ℤ) + 1) * (5 * (n : ℤ) + 8) + 2 * (2 * ((n : ℤ) + 1) + 1) := by
      push_cast; ring
    have hterm_z : ((2 * (n + 1) + 1 : ℕ) : ℤ) = 2 * ((n : ℤ) + 1) + 1 := by push_cast; ring
    have h2eq : (2 : ℤ) * (jtpPowExp 5 1 (-((n + 2 : ℕ) : ℤ)) : ℤ) =
        (2 : ℤ) * ((((n + 1) * (5 * n + 8) / 2 + (2 * (n + 1) + 1) : ℕ)) : ℤ) := by
      rw [Nat.cast_add ((n + 1) * (5 * n + 8) / 2), hterm_z]
      linarith
    have heq : 5 * (n + 1) + 3 = 5 * n + 8 := by omega
    rw [heq]; omega
  have hsign1 : (((n + 1 : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ (n + 1) := by
    norm_cast
  have hsign2 : ((-((n + 2 : ℕ) : ℤ)).negOnePow : ℤ) = -((-1 : ℤ) ^ (n + 1)) := by
    rw [Int.negOnePow_neg, Int.coe_negOnePow_natCast, pow_succ]
    ring
  have hterm : ((-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (5 * (n + 1) + 3) / 2) *
      (1 - X ^ (2 * (n + 1) + 1))).coeff d =
      ((-1 : ℤ) ^ (n + 1)) * (if d = (n + 1) * (5 * (n + 1) + 3) / 2 then 1 else 0) +
      (-((-1 : ℤ) ^ (n + 1))) *
        (if d = (n + 1) * (5 * (n + 1) + 3) / 2 + (2 * (n + 1) + 1) then 1 else 0) := by
    have hC : (-1 : ℤ⟦X⟧) ^ (n + 1) = PowerSeries.C ((-1 : ℤ) ^ (n + 1)) := by simp
    rw [mul_sub, mul_one, mul_assoc, ← pow_add, map_sub, hC, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    ring
  rw [hterm, he_pos, he_neg, hsign1, hsign2]
  congr 1
  · by_cases h : (n + 1) * (5 * (n + 1) + 3) / 2 = d
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  · by_cases h : (n + 1) * (5 * (n + 1) + 3) / 2 + (2 * (n + 1) + 1) = d
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

/-- **First Rogers-Ramanujan Identity** over any commutative ring `R`:
`∑_{n ≥ 0} q^{n²} / (q; q)_n = 1 / ((q; q⁵)_∞ (q⁴; q⁵)_∞)`. -/
theorem rogersGSum_eq_rogersG (R : Type*) [CommRing R] :
    rogersGSum R = rogersG R := by
  suffices hZ : rogersGSum ℤ = rogersG ℤ by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_rogersGSum, map_rogersG] using h
  have h1 := congrArg evalA1 rrEulerInf_mul_rrGAux_eq_rrHAux
  rw [evalA1_mul hasOrderGeIdx_rrEulerInf hasOrderGeIdx_rrGAux, evalA1_rrGAux,
    evalA1_rrHAux_eq_jtp52, ← rogersG_mul_eulerProd_eq_theta ℤ] at h1
  have hE : evalA1 rrEulerInf = eulerProd ℤ := by
    have h0 := evalA1_rrEulerInf_scale 0
    have hs0 : scaleQ 0 rrEulerInf = rrEulerInf := by
      ext1 m; simp [coeff_scaleQ]
    simpa [hs0, eulerProd] using h0
  rw [hE, mul_comm (rogersG ℤ)] at h1
  exact (isUnit_eulerProd ℤ).mul_left_cancel h1

/-- **Second Rogers-Ramanujan Identity** over any commutative ring `R`:
`∑_{n ≥ 0} q^{n(n+1)} / (q; q)_n = 1 / ((q²; q⁵)_∞ (q³; q⁵)_∞)`. -/
theorem rogersHSum_eq_rogersH (R : Type*) [CommRing R] :
    rogersHSum R = rogersH R := by
  suffices hZ : rogersHSum ℤ = rogersH ℤ by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_rogersHSum, map_rogersH] using h
  have h1 := congrArg (fun F ↦ (1 - (X : ℤ⟦X⟧)) * evalA1 (scaleQ 1 F))
    rrEulerInf_mul_rrGAux_eq_rrHAux
  rw [map_mul, evalA1_mul (hasOrderGeIdx_scaleQ hasOrderGeIdx_rrEulerInf 1)
    (hasOrderGeIdx_scaleQ hasOrderGeIdx_rrGAux 1), ← mul_assoc, evalA1_rrEulerInf_scale 1,
    evalA1_scale1_rrGAux, one_sub_X_mul_evalA1_scale1_rrHAux_eq_jtp51,
    ← rogersH_mul_eulerProd_eq_theta ℤ] at h1
  have hE : (1 - (X : ℤ⟦X⟧)) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) X = eulerProd ℤ := by
    conv_rhs => rw [eulerProd, qPochhammerInf_shift PowerSeries.constantCoeff_X, ← sq]
  rw [hE, mul_comm (rogersH ℤ)] at h1
  exact (isUnit_eulerProd ℤ).mul_left_cancel h1

end RogersRamanujanProof

end LostNotebook
