/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Shared Infrastructure and Watson Algebraic Identities for Ramanujan's Forty Identities

This module provides:
1. Product and substitution identities for `ramanujanChi`, `eulerProd`, `ramanujanPhi`,
   `ramanujanPsi`, `rogersG`, and `rogersH`.
2. Contraction / strong-induction uniqueness lemmas for formal power series.
3. A unified `finsum`-based 2D bilateral theta-series engine (`theta1D`, coset splitting,
   involution cancellation, and sublattice bijections) that eliminates bounding-box bookkeeping
   when proving Ramanujan's Forty Identities.
4. Formal proofs of the `watson_algebraic` cluster from Book pp. 236–237.
-/

@[expose] public section

open Finset Function PowerSeries
open scoped Polynomial

namespace LostNotebook

/-! ### Part 1: `expand`, `negSubst`, `ramanujanChi`, `ramanujanPhi`, `ramanujanPsi` Helpers -/

section CoreHelpers

variable (R : Type*) [CommRing R]

@[simp]
theorem isUnit_ramanujanChi : IsUnit (ramanujanChi R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ramanujanChi]
  exact isUnit_one

@[simp]
theorem constantCoeff_negSubst (f : R⟦X⟧) :
    (negSubst R f).constantCoeff = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem isUnit_negSubst_iff {f : R⟦X⟧} : IsUnit (negSubst R f) ↔ IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
    constantCoeff_negSubst]

@[simp]
theorem isUnit_expand_iff {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧} :
    IsUnit (f.expand k hk) ↔ IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.constantCoeff_expand]

@[simp]
theorem isUnit_ramanujanPhi : IsUnit (ramanujanPhi R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ramanujanPhi]
  exact isUnit_one

@[simp]
theorem isUnit_ramanujanPsi : IsUnit (ramanujanPsi R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_ramanujanPsi]
  exact isUnit_one

theorem expand_expand_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (f : R⟦X⟧) :
    (f.expand m hm).expand n hn = f.expand (m * n) (mul_ne_zero hm hn) := by
  ext d
  by_cases hmn : m * n ∣ d
  · obtain ⟨k, rfl⟩ := hmn
    have h1 : m * n * k = n * (m * k) := by ring
    rw [h1, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← h1,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (m * n) (mul_ne_zero hm hn) f hmn]
    by_cases hn' : n ∣ d
    · obtain ⟨t, rfl⟩ := hn'
      rw [PowerSeries.coeff_expand_mul]
      apply PowerSeries.coeff_expand_of_not_dvd
      intro hm'
      obtain ⟨k, rfl⟩ := hm'
      exact hmn ⟨k, by ring⟩
    · exact PowerSeries.coeff_expand_of_not_dvd n hn _ hn'

theorem expand_eulerProdPow {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (eulerProdPow R m).expand n hn = eulerProdPow R (m * n) := by
  rw [eulerProdPow_eq_expand R hm, eulerProdPow_eq_expand R (mul_ne_zero hm hn),
    expand_expand_eq]

theorem negSubst_expand_even {k : ℕ} (hk : k ≠ 0) (heven : Even k) (f : R⟦X⟧) :
    negSubst R (f.expand k hk) = f.expand k hk := by
  obtain ⟨m, rfl⟩ := heven
  have hm : m ≠ 0 := fun h ↦ hk (by omega)
  have h2m : m + m = 2 * m := by ring
  simpa [h2m] using negSubst_expand_two_mul R hm f

theorem negSubst_expand_odd {k : ℕ} (hk : k ≠ 0) (hodd : Odd k) (f : R⟦X⟧) :
    negSubst R (f.expand k hk) = (negSubst R f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_negSubst, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      coeff_negSubst]
    obtain ⟨t, rfl⟩ := hodd
    have hpow : (-1 : R) ^ ((2 * t + 1) * m) = (-1 : R) ^ m := by
      rw [show (2 * t + 1) * m = 2 * (t * m) + m by ring, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [hpow]
  · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv,
      PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, mul_zero]

theorem map_negSubst {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) := by
  ext n
  simp [PowerSeries.coeff_map, coeff_negSubst]

theorem map_expand {S : Type*} [CommRing S] (φ : R →+* S) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

/-- `χ(-q) * f(-q²) = f(-q)`. -/
theorem negSubst_ramanujanChi_mul_eulerProdPow_two :
    negSubst R (ramanujanChi R) * eulerProdPow R 2 = eulerProd R := by
  rw [negSubst_ramanujanChi, ← eulerProd_split_even_odd]

/-- `χ(q) * f(-q) * f(-q⁴) = f(-q²)²`. -/
theorem ramanujanChi_mul_eulerProd_mul_eulerProdPow_four :
    ramanujanChi R * eulerProd R * eulerProdPow R 4 = (eulerProdPow R 2) ^ 2 := by
  have h1 : ramanujanChi R * negSubst R (ramanujanChi R) * eulerProdPow R 4 =
      eulerProdPow R 2 := by
    rw [ramanujanChi_mul_negSubst]
    have h := (eulerProd_split_even_odd R).symm
    have h2 := congrArg (PowerSeries.expand 2 (by decide)) h
    rw [map_mul, ← eulerProdPow_eq_expand R (by decide), expand_eulerProdPow R (by decide) (by decide),
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul] at h2
    simpa using h2
  calc ramanujanChi R * eulerProd R * eulerProdPow R 4
      = ramanujanChi R * (negSubst R (ramanujanChi R) * eulerProdPow R 2) * eulerProdPow R 4 := by
          rw [negSubst_ramanujanChi_mul_eulerProdPow_two]
    _ = (ramanujanChi R * negSubst R (ramanujanChi R) * eulerProdPow R 4) * eulerProdPow R 2 := by
          ring
    _ = eulerProdPow R 2 * eulerProdPow R 2 := by rw [h1]
    _ = (eulerProdPow R 2) ^ 2 := (sq _).symm

/-- `f(q) = (-q; -q)_∞ = χ(q) * f(-q²)`. -/
theorem negSubst_eulerProd_eq :
    negSubst R (eulerProd R) = ramanujanChi R * eulerProdPow R 2 := by
  have h := congrArg (negSubst R) (negSubst_ramanujanChi_mul_eulerProdPow_two R)
  rw [map_mul, negSubst_negSubst, eulerProdPow_eq_expand R (by decide),
    negSubst_expand_even R (by decide) ⟨1, rfl⟩, ← eulerProdPow_eq_expand R (by decide)] at h
  exact h.symm

/-- `f(-q) * f(q) * f(-q⁴) = f(-q²)³`. -/
theorem eulerProd_mul_negSubst_eulerProd :
    eulerProd R * negSubst R (eulerProd R) * eulerProdPow R 4 = (eulerProdPow R 2) ^ 3 := by
  rw [negSubst_eulerProd_eq]
  calc eulerProd R * (ramanujanChi R * eulerProdPow R 2) * eulerProdPow R 4
      = (ramanujanChi R * eulerProd R * eulerProdPow R 4) * eulerProdPow R 2 := by ring
    _ = (eulerProdPow R 2) ^ 2 * eulerProdPow R 2 := by
          rw [ramanujanChi_mul_eulerProd_mul_eulerProdPow_four]
    _ = (eulerProdPow R 2) ^ 3 := by ring

/-- `φ(-q) * f(-q²) = f(-q)²`. -/
theorem negSubst_ramanujanPhi_mul_eulerProdPow_two :
    negSubst R (ramanujanPhi R) * eulerProdPow R 2 = (eulerProd R) ^ 2 := by
  rw [negSubst_ramanujanPhi_eq_prod, ← negSubst_ramanujanChi]
  calc eulerProd R * negSubst R (ramanujanChi R) * eulerProdPow R 2
      = eulerProd R * (negSubst R (ramanujanChi R) * eulerProdPow R 2) := by ring
    _ = eulerProd R * eulerProd R := by rw [negSubst_ramanujanChi_mul_eulerProdPow_two]
    _ = (eulerProd R) ^ 2 := (sq _).symm

/-- `ψ(-q) * f(-q²) = f(-q) * f(-q⁴)`. -/
theorem negSubst_ramanujanPsi_mul_eulerProdPow_two :
    negSubst R (ramanujanPsi R) * eulerProdPow R 2 = eulerProd R * eulerProdPow R 4 := by
  have h1 := congrArg (negSubst R) (ramanujanPsi_mul_eulerProd R)
  rw [map_mul, map_pow, eulerProdPow_eq_expand R (by decide),
    negSubst_expand_even R (by decide) ⟨1, rfl⟩, ← eulerProdPow_eq_expand R (by decide),
    negSubst_eulerProd_eq] at h1
  -- h1 : (χ(q) * f(-q²)) * ψ(-q) = f(-q²)²
  have h2 : ramanujanChi R * (negSubst R (ramanujanPsi R) * eulerProdPow R 2) =
      ramanujanChi R * (eulerProd R * eulerProdPow R 4) := by
    calc ramanujanChi R * (negSubst R (ramanujanPsi R) * eulerProdPow R 2)
        = ramanujanChi R * eulerProdPow R 2 * negSubst R (ramanujanPsi R) := by ring
      _ = (eulerProdPow R 2) ^ 2 := h1
      _ = ramanujanChi R * eulerProd R * eulerProdPow R 4 :=
            (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four R).symm
      _ = ramanujanChi R * (eulerProd R * eulerProdPow R 4) := by ring
  exact (isUnit_ramanujanChi R).mul_left_cancel h2

/-- `ψ(-q) = (q⁴; q⁴)_∞ * (q³; q⁴)_∞ * (q; q⁴)_∞ = jtpPowSeries R 4 1`. -/
theorem negSubst_ramanujanPsi_eq_jtpPowSeries :
    negSubst R (ramanujanPsi R) = jtpPowSeries R 4 1 := by
  have h1 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 =
      jtpPowSeries R 4 1 := by
    have hsplit := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp)
    have h4 : ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by rw [← pow_mul]
    have h3 : (X : R⟦X⟧) * X ^ 2 = X ^ 3 := by rw [← pow_succ']
    rw [h4, h3] at hsplit
    have hjtp := jacobi_triple_product_pow R (k := 4) (r := 1) (by decide) (by decide)
    rw [show 4 - 1 = 3 by decide, pow_one] at hjtp
    rw [hsplit]
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 4) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 4) *
            eulerProdPow R 4
        = eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 4) *
            qPochhammerInf (X : R⟦X⟧) (X ^ 4) := by ring
      _ = jtpPowSeries R 4 1 := hjtp
  have h2 : negSubst R (ramanujanPsi R) * eulerProdPow R 2 =
      jtpPowSeries R 4 1 * eulerProdPow R 2 := by
    rw [negSubst_ramanujanPsi_mul_eulerProdPow_two, eulerProd_split_even_odd]
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 * eulerProdPow R 4
        = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4) * eulerProdPow R 2 := by ring
      _ = jtpPowSeries R 4 1 * eulerProdPow R 2 := by rw [h1]
  exact (isUnit_eulerProdPow R (by decide)).mul_right_cancel h2

/-- `ψ(q) * φ(-q²) = f(-q) * f(-q⁴) * χ(q)²` (key link for `LN_p236_id02`). -/
theorem ramanujanPsi_mul_negSubst_ramanujanPhi_expand_two :
    ramanujanPsi R * (negSubst R (ramanujanPhi R)).expand 2 (by decide) =
      eulerProd R * eulerProdPow R 4 * (ramanujanChi R) ^ 2 := by
  have hphi2 : (negSubst R (ramanujanPhi R)).expand 2 (by decide) * eulerProdPow R 4 =
      (eulerProdPow R 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide))
      (negSubst_ramanujanPhi_mul_eulerProdPow_two R)
    rw [map_mul, map_pow, expand_eulerProdPow R (by decide) (by decide),
      ← eulerProdPow_eq_expand R (by decide)] at h
    exact h
  have hmul : eulerProd R * eulerProdPow R 4 *
      (ramanujanPsi R * (negSubst R (ramanujanPhi R)).expand 2 (by decide)) =
      eulerProd R * eulerProdPow R 4 *
        (eulerProd R * eulerProdPow R 4 * (ramanujanChi R) ^ 2) := by
    calc eulerProd R * eulerProdPow R 4 *
          (ramanujanPsi R * (negSubst R (ramanujanPhi R)).expand 2 (by decide))
        = (eulerProd R * ramanujanPsi R) *
            ((negSubst R (ramanujanPhi R)).expand 2 (by decide) * eulerProdPow R 4) := by ring
      _ = (eulerProdPow R 2) ^ 2 * (eulerProdPow R 2) ^ 2 := by
            rw [ramanujanPsi_mul_eulerProd, hphi2]
      _ = (ramanujanChi R * eulerProd R * eulerProdPow R 4) ^ 2 := by
            rw [ramanujanChi_mul_eulerProd_mul_eulerProdPow_four]; ring
      _ = eulerProd R * eulerProdPow R 4 *
            (eulerProd R * eulerProdPow R 4 * (ramanujanChi R) ^ 2) := by ring
  exact ((isUnit_eulerProd R).mul (isUnit_eulerProdPow R (by decide))).mul_left_cancel hmul

/-- Helper: `χ(-q)² * ψ(q) = f(-q)`. -/
theorem negSubst_ramanujanChi_sq_mul_ramanujanPsi :
    (negSubst R (ramanujanChi R)) ^ 2 * ramanujanPsi R = eulerProd R := by
  rw [negSubst_ramanujanChi]
  calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * ramanujanPsi R
      = qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R) := by ring
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by
          rw [ramanujanPsi_mul_qPochhammerInf]
    _ = eulerProd R := (eulerProd_split_even_odd R).symm

/-- Helper over a field: `a = b * c⁻¹` when `a * c = b` and `c` is a unit. -/
theorem eq_mul_inv_of_mul_eq {K : Type*} [Field K] {a b c : K⟦X⟧} (hc : IsUnit c) (h : a * c = b) :
    a = b * c⁻¹ := by
  have hinv : c * c⁻¹ = 1 := PowerSeries.mul_inv_cancel c (by
    rw [PowerSeries.isUnit_iff_constantCoeff] at hc
    exact hc.ne_zero)
  calc a = a * (c * c⁻¹) := by rw [hinv, mul_one]
    _ = (a * c) * c⁻¹ := by ring
    _ = b * c⁻¹ := by rw [h]

end CoreHelpers

/-! ### Part 2: Contraction Uniqueness Lemmas -/

section Contraction

variable {R : Type*} [CommRing R]

/-- If `u(0) = 1` and `u(X) * u(X^k) = 1` for `k ≥ 2`, then `u = 1`. -/
theorem eq_one_of_mul_expand_eq_one {k : ℕ} (hk : 2 ≤ k) {u : R⟦X⟧}
    (hu0 : u.constantCoeff = 1) (hmul : u * u.expand k (by omega) = 1) : u = 1 := by
  have hcoeff : ∀ n : ℕ, u.coeff n = (1 : R⟦X⟧).coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hu0
      · rw [PowerSeries.coeff_one, ite_eq_right hn0]
        have h1 := congrArg (PowerSeries.coeff n) hmul
        rw [PowerSeries.coeff_one, ite_eq_right hn0, PowerSeries.coeff_mul] at h1
        have hsum : ∑ p ∈ HasAntidiagonal.antidiagonal n, u.coeff p.1 * (u.expand k (by omega)).coeff p.2 =
            u.coeff n * (u.expand k (by omega)).coeff 0 +
            u.coeff 0 * (u.expand k (by omega)).coeff n := by
          have hsub : ({(n, 0), (0, n)} : Finset (ℕ × ℕ)) ⊆ HasAntidiagonal.antidiagonal n := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> simp
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by intro h; exact hn0 (Prod.mk.inj h).1)]
          · intro p hp hnot
            rw [HasAntidiagonal.mem_antidiagonal] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hp1_lt : p.1 < n := by
              have hne : p.1 ≠ n := fun h ↦ hnot.1 (Prod.ext h (by omega))
              omega
            have hp1_ne0 : p.1 ≠ 0 := fun h ↦ hnot.2 (Prod.ext h (by omega))
            rw [ih p.1 hp1_lt, PowerSeries.coeff_one, ite_eq_right hp1_ne0, zero_mul]
        rw [hsum] at h1
        have h0u : u.coeff 0 = 1 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hu0
        have h0e : (u.expand k (by omega)).coeff 0 = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand, hu0]
        have hen : (u.expand k (by omega)).coeff n = 0 := by
          by_cases hdiv : k ∣ n
          · obtain ⟨m, rfl⟩ := hdiv
            have hm_ne0 : m ≠ 0 := fun h ↦ hn0 (by simp [h])
            have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne0
            have hm_lt : m < k * m := by nlinarith
            rw [PowerSeries.coeff_expand_mul, ih m hm_lt, PowerSeries.coeff_one,
              ite_eq_right hm_ne0]
          · exact PowerSeries.coeff_expand_of_not_dvd k (by omega) u hdiv
        rw [h0u, h0e, hen, mul_one, mul_zero, add_zero] at h1
        exact h1
  ext n
  exact hcoeff n

/-- If `f = X^s * f(X^k)` with `k ≥ 2` and `s ≥ 1`, then `f = 0`. -/
theorem eq_zero_of_eq_X_pow_mul_expand {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k) {f : R⟦X⟧}
    (hf : f = X ^ s * f.expand k (by omega)) : f = 0 := by
  have hcoeff : ∀ n : ℕ, f.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [hf, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · by_cases hdiv : k ∣ (n - s)
        · obtain ⟨m, hm⟩ := hdiv
          rw [hm, PowerSeries.coeff_expand_mul]
          have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
          exact ih m (by omega)
        · exact PowerSeries.coeff_expand_of_not_dvd k (by omega) f hdiv
      · rfl
  ext n
  simpa using hcoeff n

/-- Coupled contraction: if `f = X^s₁ * g(X^k)` and `g = X^s₂ * f(X^k)` with `s₁, s₂ ≥ 1`
and `k ≥ 2`, then `f = 0` and `g = 0`. -/
theorem eq_zero_of_coupled_expand {s₁ s₂ k : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hk : 2 ≤ k)
    {f g : R⟦X⟧}
    (hf : f = X ^ s₁ * g.expand k (by omega))
    (hg : g = X ^ s₂ * f.expand k (by omega)) : f = 0 ∧ g = 0 := by
  have hboth : ∀ n : ℕ, f.coeff n = 0 ∧ g.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      constructor
      · rw [hf, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · by_cases hdiv : k ∣ (n - s₁)
          · obtain ⟨m, hm⟩ := hdiv
            rw [hm, PowerSeries.coeff_expand_mul]
            have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
            exact (ih m (by omega)).2
          · exact PowerSeries.coeff_expand_of_not_dvd k (by omega) g hdiv
        · rfl
      · rw [hg, PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · by_cases hdiv : k ∣ (n - s₂)
          · obtain ⟨m, hm⟩ := hdiv
            rw [hm, PowerSeries.coeff_expand_mul]
            have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
            exact (ih m (by omega)).1
          · exact PowerSeries.coeff_expand_of_not_dvd k (by omega) f hdiv
        · rfl
  exact ⟨by ext n; simpa using (hboth n).1, by ext n; simpa using (hboth n).2⟩

/-- Contraction with a unit multiplier: if `u * f = c * X^s * f(X^k)` with `IsUnit u`,
`s ≥ 1`, `k ≥ 2`, then `f = 0`. -/
theorem eq_zero_of_unit_mul_eq_mul_X_pow_mul_expand {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    {u c f : R⟦X⟧} (hu : IsUnit u)
    (h : u * f = c * X ^ s * f.expand k (by omega)) : f = 0 := by
  obtain ⟨u', hu'⟩ := hu
  have hcoeff : ∀ n : ℕ, f.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hf : f = ((↑u'⁻¹ : R⟦X⟧)) * (c * X ^ s * f.expand k (by omega)) := by
        rw [← h, ← hu', ← mul_assoc, Units.inv_mul, one_mul]
      rw [hf, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp2_le : p.2 ≤ n := (HasAntidiagonal.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
      have hzero : (c * X ^ s * f.expand k (by omega)).coeff p.2 = 0 := by
        rw [mul_assoc, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hq2_le : q.2 ≤ p.2 := (HasAntidiagonal.mem_antidiagonal.mp hq) ▸ Nat.le_add_left q.2 q.1
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · by_cases hdiv : k ∣ (q.2 - s)
          · obtain ⟨m, hm⟩ := hdiv
            have h2m : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
            rw [hm, PowerSeries.coeff_expand_mul, ih m (by omega), mul_zero]
          · rw [PowerSeries.coeff_expand_of_not_dvd k (by omega) f hdiv, mul_zero]
        · rw [mul_zero]
      rw [hzero, mul_zero]
  ext n
  simpa using hcoeff n

end Contraction

/-! ### Part 3: Unified `finsum`-Based 2D Bilateral Theta Engine -/

section ThetaEngine

/-- A 1D bilateral theta series `∑_{m ∈ ℤ} s(m) X^{Q(m)} ∈ ℤ⟦X⟧` defined via stabilization
valid whenever `∀ m : ℤ, m.natAbs ≤ Q m + 1`. -/
noncomputable def theta1D (Q : ℤ → ℕ) (s : ℤ → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun d ↦
    ∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ), if Q m = d then s m else 0

lemma theta1D_support_subset {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1) (s : ℤ → ℤ) (d : ℕ) :
    (Function.support fun m : ℤ ↦ if Q m = d then s m else 0) ⊆
      ↑(Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)) := by
  intro m hm
  simp only [Function.mem_support, ne_eq] at hm
  have hQm : Q m = d := by
    by_contra hne
    exact hm (ite_eq_right hne)
  have habs := hQ m
  rw [hQm] at habs
  simp only [Finset.coe_Icc, Set.mem_Icc]
  omega

lemma theta1D_support_finite {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1) (s : ℤ → ℤ) (d : ℕ) :
    (Function.support fun m : ℤ ↦ if Q m = d then s m else 0).Finite :=
  (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)).finite_toSet.subset (theta1D_support_subset hQ s d)

theorem coeff_theta1D_eq_finsum {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1)
    (s : ℤ → ℤ) (d : ℕ) :
    (theta1D Q s).coeff d = ∑ᶠ m : ℤ, if Q m = d then s m else 0 := by
  rw [theta1D, PowerSeries.coeff_mk, finsum_eq_sum_of_support_subset _ (theta1D_support_subset hQ s d)]

theorem expand_theta1D {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1) (s : ℤ → ℤ)
    {k : ℕ} (hk : k ≠ 0) :
    (theta1D Q s).expand k hk = theta1D (fun m ↦ k * Q m) s := by
  have hQk : ∀ m : ℤ, m.natAbs ≤ k * Q m + 1 := fun m ↦ by
    have := hQ m
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    nlinarith
  ext d
  rw [coeff_theta1D_eq_finsum hQk]
  by_cases hdiv : k ∣ d
  · obtain ⟨t, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, coeff_theta1D_eq_finsum hQ]
    congr 1; ext m
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    simp [Nat.mul_right_inj hkpos.ne']
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    exact ite_eq_right fun h ↦ hdiv ⟨Q m, h.symm⟩

theorem negSubst_theta1D (Q : ℤ → ℕ) (s : ℤ → ℤ) :
    negSubst ℤ (theta1D Q s) = theta1D Q (fun m ↦ (-1 : ℤ) ^ Q m * s m) := by
  ext d
  rw [coeff_negSubst, theta1D, theta1D, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with h
  · rw [h]
  · simp

lemma theta2D_support_subset {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1)
    (f : ℤ × ℤ → ℤ) (c d : ℕ) :
    (Function.support fun p : ℤ × ℤ ↦ if Q₁ p.1 + Q₂ p.2 + c = d then f p else 0) ⊆
      ↑((Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)) ×ˢ (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ))) := by
  intro p hp
  simp only [Function.mem_support, ne_eq] at hp
  have hQ : Q₁ p.1 + Q₂ p.2 + c = d := by
    by_contra hne
    exact hp (ite_eq_right hne)
  have h1 := hQ₁ p.1
  have h2 := hQ₂ p.2
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  omega

lemma theta2D_support_finite {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1)
    (f : ℤ × ℤ → ℤ) (c d : ℕ) :
    (Function.support fun p : ℤ × ℤ ↦ if Q₁ p.1 + Q₂ p.2 + c = d then f p else 0).Finite :=
  ((Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)) ×ˢ
    (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ))).finite_toSet.subset
    (theta2D_support_subset hQ₁ hQ₂ f c d)

theorem coeff_theta1D_mul_eq_finsum {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1)
    (s₁ s₂ : ℤ → ℤ) (d : ℕ) :
    (theta1D Q₁ s₁ * theta1D Q₂ s₂).coeff d =
      ∑ᶠ p : ℤ × ℤ, if Q₁ p.1 + Q₂ p.2 = d then s₁ p.1 * s₂ p.2 else 0 := by
  set I := Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)
  have hsub := theta2D_support_subset hQ₁ hQ₂ (fun p ↦ s₁ p.1 * s₂ p.2) 0 d
  simp only [add_zero] at hsub
  rw [finsum_eq_sum_of_support_subset _ hsub, PowerSeries.coeff_mul]
  have h1 : ∀ k ≤ d, (theta1D Q₁ s₁).coeff k = ∑ m ∈ I, if Q₁ m = k then s₁ m else 0 := by
    intro k hk
    rw [coeff_theta1D_eq_finsum hQ₁]
    refine finsum_eq_sum_of_support_subset _ ?_
    exact (theta1D_support_subset hQ₁ s₁ k).trans (by
      intro m hm
      simp only [Finset.coe_Icc, Set.mem_Icc, I] at hm ⊢
      omega)
  have h2 : ∀ k ≤ d, (theta1D Q₂ s₂).coeff k = ∑ n ∈ I, if Q₂ n = k then s₂ n else 0 := by
    intro k hk
    rw [coeff_theta1D_eq_finsum hQ₂]
    refine finsum_eq_sum_of_support_subset _ ?_
    exact (theta1D_support_subset hQ₂ s₂ k).trans (by
      intro n hn
      simp only [Finset.coe_Icc, Set.mem_Icc, I] at hn ⊢
      omega)
  calc ∑ kl ∈ HasAntidiagonal.antidiagonal d, (theta1D Q₁ s₁).coeff kl.1 * (theta1D Q₂ s₂).coeff kl.2
      = ∑ kl ∈ HasAntidiagonal.antidiagonal d,
          (∑ m ∈ I, if Q₁ m = kl.1 then s₁ m else 0) *
            (∑ n ∈ I, if Q₂ n = kl.2 then s₂ n else 0) := by
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hkl
          rw [h1 kl.1 (by omega), h2 kl.2 (by omega)]
    _ = ∑ kl ∈ HasAntidiagonal.antidiagonal d,
          ∑ p ∈ I ×ˢ I, if Q₁ p.1 = kl.1 ∧ Q₂ p.2 = kl.2 then s₁ p.1 * s₂ p.2 else 0 := by
          refine Finset.sum_congr rfl fun kl _ ↦ ?_
          rw [Finset.sum_mul_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          split_ifs <;> simp_all
    _ = ∑ p ∈ I ×ˢ I,
          ∑ kl ∈ HasAntidiagonal.antidiagonal d,
            if Q₁ p.1 = kl.1 ∧ Q₂ p.2 = kl.2 then s₁ p.1 * s₂ p.2 else 0 := Finset.sum_comm
    _ = ∑ p ∈ I ×ˢ I, if Q₁ p.1 + Q₂ p.2 = d then s₁ p.1 * s₂ p.2 else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hsum : Q₁ p.1 + Q₂ p.2 = d
          · rw [ite_eq_left hsum]
            rw [Finset.sum_eq_single (Q₁ p.1, Q₂ p.2)]
            · simp
            · intro kl _ hne
              refine ite_eq_right fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
            · intro hnot
              exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hsum) hnot
          · rw [ite_eq_right hsum]
            refine Finset.sum_eq_zero fun kl hkl ↦ ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hkl
            refine ite_eq_right fun h ↦ hsum (by omega)

theorem coeff_X_pow_mul_theta1D_mul_eq_finsum {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1)
    (s₁ s₂ : ℤ → ℤ) (c d : ℕ) :
    (X ^ c * (theta1D Q₁ s₁ * theta1D Q₂ s₂)).coeff d =
      ∑ᶠ p : ℤ × ℤ, if Q₁ p.1 + Q₂ p.2 + c = d then s₁ p.1 * s₂ p.2 else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_theta1D_mul_eq_finsum hQ₁ hQ₂]
    congr 1; ext p
    have : Q₁ p.1 + Q₂ p.2 = d - c ↔ Q₁ p.1 + Q₂ p.2 + c = d := by omega
    simp [this]
  · symm
    refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
    exact ite_eq_right (by omega)

/-- **Involution Cancellation Lemma**: if `ι` is an involution on `α` negating `F`, then
`∑ᶠ x, F x = 0`. -/
theorem finsum_eq_zero_of_involutive {α : Type*} {F : α → ℤ} {ι : α → α}
    (hinv : Function.Involutive ι) (hneg : ∀ x, F (ι x) = -F x) :
    ∑ᶠ x, F x = 0 := by
  have heq : ∑ᶠ x, F x = ∑ᶠ x, F (ι x) := (finsum_comp_equiv hinv.toPerm).symm
  have h2 : ∑ᶠ x, F (ι x) = -(∑ᶠ x, F x) := by
    simp_rw [hneg]
    exact finsum_neg_distrib F
  omega

/-- **Sublattice Bijection Lemma**: if `f : α → β` and `g : β → α` form a bijection between
all of `α` and `{y : β | R y}`, then summing `F` over `α` equals summing `y ↦ F (g y)`
restricted to `R`. -/
theorem finsum_eq_finsum_pred {α β : Type*} {R : β → Prop} [DecidablePred R]
    (f : α → β) (g : β → α)
    (hfR : ∀ x, R (f x))
    (hleft : ∀ x, g (f x) = x)
    (hright : ∀ y, R y → f (g y) = y)
    (F : α → ℤ) (G : β → ℤ)
    (hFG : ∀ x, G (f x) = F x) :
    (∑ᶠ x : α, F x) = ∑ᶠ y : β, if R y then G y else 0 := by
  let e : α ≃ {y : β // R y} :=
    { toFun := fun x ↦ ⟨f x, hfR x⟩
      invFun := fun y ↦ g y.1
      left_inv := hleft
      right_inv := fun y ↦ Subtype.ext (hright y.1 y.2) }
  calc ∑ᶠ x : α, F x
      = ∑ᶠ x : α, G (f x) := by simp_rw [hFG]
    _ = ∑ᶠ y : {y : β // R y}, G y.1 := finsum_comp_equiv e (f := fun y : {y : β // R y} ↦ G y.1)
    _ = ∑ᶠ y : β, if R y then G y else 0 := by
        rw [finsum_subtype_eq_finsum_cond]
        congr 1; ext y
        by_cases hy : R y <;> simp [hy]

/-- **Coset Partition Lemma** (modulo `m`): split a finitely-supported `finsum` into `m`
residue classes via `r : α → Fin m`. -/
theorem finsum_split_fin {α : Type*} {m : ℕ} (r : α → Fin m) {F : α → ℤ}
    (hfin : F.support.Finite) :
    (∑ᶠ x : α, F x) = ∑ c : Fin m, ∑ᶠ x : α, if r x = c then F x else 0 := by
  classical
  have hsub : ∀ c : Fin m, (Function.support fun x ↦ if r x = c then F x else 0) ⊆ hfin.toFinset := by
    intro c x hx
    simp only [Function.mem_support, ne_eq] at hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h0; exact hx (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ (by intro x hx; exact hfin.mem_toFinset.mpr hx)]
  simp_rw [fun c ↦ finsum_eq_sum_of_support_subset _ (hsub c)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (r x)]
  · simp
  · intro c _ hne; exact ite_eq_right (Ne.symm hne)
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Predicate Split Lemma**: split a finitely-supported `finsum` into `P` and `¬P`. -/
theorem finsum_split_pred {α : Type*} (P : α → Prop) [DecidablePred P] {F : α → ℤ}
    (hfin : F.support.Finite) :
    (∑ᶠ x : α, F x) =
      (∑ᶠ x : α, if P x then F x else 0) + (∑ᶠ x : α, if ¬ P x then F x else 0) := by
  have h1 : (Function.support fun x ↦ if P x then F x else 0).Finite :=
    hfin.subset fun x hx ↦ by simp only [Function.mem_support] at hx ⊢; intro h; exact hx (by simp [h])
  have h2 : (Function.support fun x ↦ if ¬ P x then F x else 0).Finite :=
    hfin.subset fun x hx ↦ by simp only [Function.mem_support] at hx ⊢; intro h; exact hx (by simp [h])
  rw [← finsum_add_distrib h1 h2]
  congr 1; ext x
  by_cases hx : P x <;> simp [hx]

/-- **Partial Sublattice Bijection Lemma**: bijection between `{x : α | P x}` and `{y : β | R y}`. -/
theorem finsum_pred_eq_finsum_pred {α β : Type*}
    {P : α → Prop} [DecidablePred P] {R : β → Prop} [DecidablePred R]
    (f : α → β) (g : β → α)
    (hfR : ∀ x, P x → R (f x))
    (hgP : ∀ y, R y → P (g y))
    (hleft : ∀ x, P x → g (f x) = x)
    (hright : ∀ y, R y → f (g y) = y)
    (F : α → ℤ) (G : β → ℤ)
    (hFG : ∀ x, P x → G (f x) = F x) :
    (∑ᶠ x : α, if P x then F x else 0) = ∑ᶠ y : β, if R y then G y else 0 := by
  let e : {x : α // P x} ≃ {y : β // R y} :=
    { toFun := fun x ↦ ⟨f x.1, hfR x.1 x.2⟩
      invFun := fun y ↦ ⟨g y.1, hgP y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.1 x.2)
      right_inv := fun y ↦ Subtype.ext (hright y.1 y.2) }
  have h1 : (∑ᶠ x : α, if P x then F x else 0) = ∑ᶠ x : {x : α // P x}, F x.1 := by
    rw [finsum_subtype_eq_finsum_cond]
    congr 1; ext x; by_cases hx : P x <;> simp [hx]
  have h2 : (∑ᶠ y : β, if R y then G y else 0) = ∑ᶠ y : {y : β // R y}, G y.1 := by
    rw [finsum_subtype_eq_finsum_cond]
    congr 1; ext y; by_cases hy : R y <;> simp [hy]
  rw [h1, h2]
  calc ∑ᶠ x : {x : α // P x}, F x.1
      = ∑ᶠ x : {x : α // P x}, G (e x).1 := by
          congr 1; ext x; exact (hFG x.1 x.2).symm
    _ = ∑ᶠ y : {y : β // R y}, G y.1 := finsum_comp_equiv e (f := fun y : {y : β // R y} ↦ G y.1)

end ThetaEngine

/-! ### Part 4: Canonical `theta1D` Representations of `A, B, f, φ, ψ` -/

section CanonicalThetas

/-- Exponent `m(5m+1)/2` of `A(q) = G(q) f(-q)`. -/
def qA (m : ℤ) : ℕ := (m * (5 * m + 1) / 2).toNat

/-- Exponent `m(5m+3)/2` of `B(q) = H(q) f(-q)`. -/
def qB (m : ℤ) : ℕ := (m * (5 * m + 3) / 2).toNat

/-- Exponent `m(3m-1)/2` of `f(-q)`. -/
def qPent (m : ℤ) : ℕ := (m * (3 * m - 1) / 2).toNat

/-- Exponent `m²` of `φ(±q)`. -/
def qSq (m : ℤ) : ℕ := m.natAbs * m.natAbs

/-- Exponent `m(m+1)/2` of `2 ψ(q)`. -/
def qTri (m : ℤ) : ℕ := triInt m

/-- Exponent `m(2m+1)` of `ψ(-q)`. -/
def qPsiNeg (m : ℤ) : ℕ := (m * (2 * m + 1)).toNat

/-- Alternating sign `(-1)^m : ℤ`. -/
def sAlt (m : ℤ) : ℤ := (m.negOnePow : ℤ)

/-- Sign of `A(-q) = G(-q) f(q)`: `(-1)^m * (-1)^{m(5m+1)/2}`. -/
def sANeg (m : ℤ) : ℤ := (-1 : ℤ) ^ qA m * sAlt m

/-- Sign of `B(-q) = H(-q) f(q)`: `(-1)^m * (-1)^{m(5m+3)/2}`. -/
def sBNeg (m : ℤ) : ℤ := (-1 : ℤ) ^ qB m * sAlt m

lemma two_mul_qA (m : ℤ) : (2 : ℤ) * (qA m : ℤ) = m * (5 * m + 1) := by
  unfold qA
  have hnn : 0 ≤ m * (5 * m + 1) := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : 5 * m + 1 ≤ -4 := by omega
      nlinarith
  have hev : (2 : ℤ) ∣ m * (5 * m + 1) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (5 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (5 * k + 3), by ring⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  exact Int.mul_ediv_cancel' hev

lemma two_mul_qB (m : ℤ) : (2 : ℤ) * (qB m : ℤ) = m * (5 * m + 3) := by
  unfold qB
  have hnn : 0 ≤ m * (5 * m + 3) := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : 5 * m + 3 ≤ -2 := by omega
      nlinarith
  have hev : (2 : ℤ) ∣ m * (5 * m + 3) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (5 * (k + k) + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (5 * k + 4), by ring⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  exact Int.mul_ediv_cancel' hev

lemma two_mul_qPent (m : ℤ) : (2 : ℤ) * (qPent m : ℤ) = m * (3 * m - 1) := by
  unfold qPent
  have hnn : 0 ≤ m * (3 * m - 1) := by
    rcases le_or_gt 0 m with hm | hm
    · rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have : 1 ≤ m := by omega
        nlinarith
    · nlinarith
  have hev : (2 : ℤ) ∣ m * (3 * m - 1) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) - 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  exact Int.mul_ediv_cancel' hev

lemma qSq_cast (m : ℤ) : (qSq m : ℤ) = m * m := by
  unfold qSq
  exact Int.natAbs_mul_self

lemma two_mul_qTri (m : ℤ) : (2 : ℤ) * (qTri m : ℤ) = m * (m + 1) :=
  two_mul_triInt m

lemma qPsiNeg_cast (m : ℤ) : (qPsiNeg m : ℤ) = m * (2 * m + 1) := by
  unfold qPsiNeg
  have hnn : 0 ≤ m * (2 * m + 1) := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : 2 * m + 1 ≤ -1 := by omega
      nlinarith
  exact Int.toNat_of_nonneg hnn

lemma bound_qA (m : ℤ) : m.natAbs ≤ qA m + 1 := by
  have h := two_mul_qA m
  zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qB (m : ℤ) : m.natAbs ≤ qB m + 1 := by
  have h := two_mul_qB m
  zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qPent (m : ℤ) : m.natAbs ≤ qPent m + 1 := by
  have h := two_mul_qPent m
  zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qSq (m : ℤ) : m.natAbs ≤ qSq m + 1 := by
  unfold qSq
  nlinarith

lemma bound_qTri (m : ℤ) : m.natAbs ≤ qTri m + 1 := by
  have h := two_mul_qTri m
  zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qPsiNeg (m : ℤ) : m.natAbs ≤ qPsiNeg m + 1 := by
  have h := qPsiNeg_cast m
  zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_mul {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℤ, m.natAbs ≤ k * Q m + 1 := fun m ↦ by
  have := hQ m
  nlinarith

lemma sAlt_add (a b : ℤ) : sAlt (a + b) = sAlt a * sAlt b := by
  simp [sAlt, Int.negOnePow_add]

lemma sAlt_sub (a b : ℤ) : sAlt (a - b) = sAlt a * sAlt b := by
  simp [sAlt, Int.negOnePow_sub]

lemma sAlt_neg (a : ℤ) : sAlt (-a) = sAlt a := by
  simp [sAlt, Int.negOnePow_neg]

lemma sAlt_two_mul (a : ℤ) : sAlt (2 * a) = 1 := by
  unfold sAlt
  rw [Int.negOnePow_def, zpow_mul]
  have h2 : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
  rw [h2, one_zpow]
  rfl

lemma sAlt_one : sAlt 1 = -1 := by decide
lemma sAlt_zero : sAlt 0 = 1 := by decide

lemma sAlt_eq_of_mod_two {a b : ℤ} (h : a % 2 = b % 2) : sAlt a = sAlt b := by
  have hdvd : (2 : ℤ) ∣ (a - b) := by omega
  obtain ⟨k, hk⟩ := hdvd
  have ha : a = b + 2 * k := by omega
  rw [ha, sAlt_add, sAlt_two_mul, mul_one]

lemma sAlt_eq_neg_of_mod_two {a b : ℤ} (h : (a - b) % 2 = 1) : sAlt a = -sAlt b := by
  have ha : a = b + 1 + 2 * ((a - b - 1) / 2) := by omega
  rw [ha, sAlt_add, sAlt_add, sAlt_two_mul, mul_one, sAlt_one, mul_neg_one]

/-- `G(q) * f(-q) = theta1D qA sAlt` in `ℤ⟦X⟧`. -/
theorem rogersG_mul_eulerProd_eq_theta1D :
    rogersG ℤ * eulerProd ℤ = theta1D qA sAlt := by
  rw [rogersG_mul_eulerProd_eq_theta]
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 := jtpPowExp_cast (k := 5) (r := 2) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := two_mul_qA m
  have heq : jtpPowExp 5 2 m = qA m := by
    have hcast : (2 : ℤ) * (jtpPowExp 5 2 m : ℤ) = (2 : ℤ) * (qA m : ℤ) := by
      have hpoly : (5 : ℤ) * (m * (m + 1)) - 4 * m = m * (5 * m + 1) := by ring
      norm_num at h1
      linarith
    omega
  rw [heq]
  simp only [Int.cast_id]

/-- `H(q) * f(-q) = theta1D qB sAlt` in `ℤ⟦X⟧`. -/
theorem rogersH_mul_eulerProd_eq_theta1D :
    rogersH ℤ * eulerProd ℤ = theta1D qB sAlt := by
  rw [rogersH_mul_eulerProd_eq_theta]
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 := jtpPowExp_cast (k := 5) (r := 1) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := two_mul_qB m
  have heq : jtpPowExp 5 1 m = qB m := by
    have hcast : (2 : ℤ) * (jtpPowExp 5 1 m : ℤ) = (2 : ℤ) * (qB m : ℤ) := by
      have hpoly : (5 : ℤ) * (m * (m + 1)) - 2 * m = m * (5 * m + 3) := by ring
      norm_num at h1
      linarith
    omega
  rw [heq]
  simp only [Int.cast_id]

/-- `G(-q) * f(q) = theta1D qA sANeg` in `ℤ⟦X⟧`. -/
theorem negSubst_rogersG_mul_eulerProd_eq_theta1D :
    negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ) = theta1D qA sANeg := by
  rw [← map_mul, rogersG_mul_eulerProd_eq_theta1D, negSubst_theta1D]
  rfl

/-- `H(-q) * f(q) = theta1D qB sBNeg` in `ℤ⟦X⟧`. -/
theorem negSubst_rogersH_mul_eulerProd_eq_theta1D :
    negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ) = theta1D qB sBNeg := by
  rw [← map_mul, rogersH_mul_eulerProd_eq_theta1D, negSubst_theta1D]
  rfl

/-- `f(-q) = theta1D qPent sAlt` in `ℤ⟦X⟧` (from `jacobi_triple_product_pow` with `k=3, r=1`). -/
theorem eulerProd_eq_theta1D : eulerProd ℤ = theta1D qPent sAlt := by
  have hjtp := jacobi_triple_product_pow ℤ (k := 3) (r := 1) (by decide) (by decide)
  rw [show 3 - 1 = 2 by decide, pow_one] at hjtp
  have h3 : eulerProd ℤ = jtpPowSeries ℤ 3 1 := by
    have hm := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧)) (q := X)
      PowerSeries.constantCoeff_X (m := 3) (by decide)
    rw [show eulerProd ℤ = qPochhammerInf (X : ℤ⟦X⟧) X from rfl, hm]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
    have h2 : (X : ℤ⟦X⟧) * X = X ^ 2 := (sq _).symm
    have h3' : (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 := by rw [← pow_succ']
    rw [h2, h3']
    rw [← hjtp, show eulerProdPow ℤ 3 = qPochhammerInf ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) from rfl]
    ring
  rw [h3]
  ext d
  rw [coeff_theta1D_eq_finsum bound_qPent]
  have hsub : (Function.support fun m : ℤ ↦ if jtpPowExp 3 1 m = d then (m.negOnePow : ℤ) else 0) ⊆
      ↑(Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)) := by
    intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    have hjm : jtpPowExp 3 1 m = d := by
      by_contra hne; exact hm (ite_eq_right hne)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hnot
    have hgt : d + 1 < m.natAbs := by omega
    have := jtpPowExp_gt_of_natAbs_gt (k := 3) (r := 1) (by decide) (by decide) hgt
    omega
  rw [jtpPowSeries, PowerSeries.coeff_mk]
  simp only [Int.cast_id]
  rw [← finsum_eq_sum_of_support_subset _ hsub]
  -- Change of variable m ↦ -m turns jtpPowExp 3 1 m = m(3m+1)/2 into qPent (-m) = (-m)(3(-m)-1)/2
  let e : ℤ ≃ ℤ := Equiv.neg ℤ
  rw [← finsum_comp_equiv e]
  congr 1; ext m
  have h1 := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (-m)
  have h2 := two_mul_triInt (-m)
  have h3' := two_mul_qPent m
  have heq : jtpPowExp 3 1 (-m) = qPent m := by
    have : (2 : ℤ) * (jtpPowExp 3 1 (-m) : ℤ) = (2 : ℤ) * (qPent m : ℤ) := by
      have : (3 : ℤ) * ((-m) * ((-m) + 1)) - 2 * (-m) = m * (3 * m - 1) := by ring
      norm_num at h1
      linarith
    omega
  simp [e, heq, sAlt, Int.negOnePow_neg]

/-- `φ(q) = theta1D qSq (fun _ ↦ 1)` in `ℤ⟦X⟧`. -/
theorem ramanujanPhi_eq_theta1D : ramanujanPhi ℤ = theta1D qSq (fun _ ↦ 1) := by
  ext d
  rw [coeff_ramanujanPhi, coeff_theta1D_eq_finsum bound_qSq]
  by_cases hd0 : d = 0
  · subst hd0
    rw [ite_eq_left rfl, finsum_eq_single _ 0]
    · simp [qSq]
    · intro m hm
      exact ite_eq_right (by unfold qSq; exact mul_ne_zero (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hm))
  · rw [ite_eq_right hd0]
    by_cases hsq : IsSquare d
    · rw [ite_eq_left hsq]
      obtain ⟨k, rfl⟩ := hsq
      have hk0 : k ≠ 0 := fun h ↦ hd0 (by simp [h])
      have hsub : (Function.support fun m : ℤ ↦ if qSq m = k * k then (1 : ℤ) else 0) ⊆
          ↑({(k : ℤ), -(k : ℤ)} : Finset ℤ) := by
        intro m hm
        simp only [Function.mem_support, ne_eq] at hm
        have hqm : qSq m = k * k := by by_contra hne; exact hm (ite_eq_right hne)
        have habs : m.natAbs = k := by
          unfold qSq at hqm
          rcases lt_trichotomy m.natAbs k with hlt | heq | hgt
          · exact absurd hqm (Nat.ne_of_lt (Nat.mul_lt_mul'' hlt hlt))
          · exact heq
          · exact absurd hqm (Nat.ne_of_gt (Nat.mul_lt_mul'' hgt hgt))
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      rw [finsum_eq_sum_of_support_subset _ hsub,
        Finset.sum_pair (by omega : (k : ℤ) ≠ -(k : ℤ))]
      have h1 : qSq (k : ℤ) = k * k := by simp [qSq]
      have h2 : qSq (-(k : ℤ)) = k * k := by simp [qSq]
      rw [ite_eq_left h1, ite_eq_left h2]
      norm_num
    · rw [ite_eq_right hsq]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
      exact ite_eq_right fun h ↦ hsq ⟨m.natAbs, h.symm⟩

/-- `φ(-q) = theta1D qSq sAlt` in `ℤ⟦X⟧`. -/
theorem negSubst_ramanujanPhi_eq_theta1D :
    negSubst ℤ (ramanujanPhi ℤ) = theta1D qSq sAlt := by
  rw [ramanujanPhi_eq_theta1D, negSubst_theta1D]
  congr 1; ext m
  rw [mul_one]
  have h1 : (-1 : ℤ) ^ qSq m = (-1 : ℤ) ^ m.natAbs := by
    unfold qSq
    rcases Nat.even_or_odd m.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show (k + k) * (k + k) = 2 * (2 * k * k) by ring,
        show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, pow_mul, neg_one_sq, one_pow]
    · rw [hk, show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by ring,
        pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow]
  rw [h1, sAlt]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simp [Int.coe_negOnePow_natCast]
  · simp [Int.negOnePow_neg, Int.coe_negOnePow_natCast]

/-- `2 * ψ(q) = theta1D qTri (fun _ ↦ 1)` in `ℤ⟦X⟧`. -/
theorem two_mul_ramanujanPsi_eq_theta1D :
    (2 : ℤ⟦X⟧) * ramanujanPsi ℤ = theta1D qTri (fun _ ↦ 1) := by
  classical
  ext d
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, coeff_ramanujanPsi,
    coeff_theta1D_eq_finsum bound_qTri]
  by_cases h : ∃ k : ℕ, triNat k = d
  · rw [ite_eq_left h, mul_one]
    obtain ⟨k, rfl⟩ := h
    have hsub : (Function.support fun m : ℤ ↦ if qTri m = triNat k then (1 : ℤ) else 0) ⊆
        ↑({(k : ℤ), -(k + 1 : ℤ)} : Finset ℤ) := by
      intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      have hqm : qTri m = triNat k := by by_contra hne; exact hm (ite_eq_right hne)
      have h2m := two_mul_qTri m
      have h2k : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
        exact_mod_cast two_mul_triNat k
      have hfac : (m - k) * (m + k + 1) = 0 := by linarith
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp hfac with h1 | h1 <;> omega
    rw [finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_pair (by omega : (k : ℤ) ≠ -(k + 1 : ℤ))]
    have h1 : qTri (k : ℤ) = triNat k := triInt_ofNat k
    have h2 : qTri (-(k + 1 : ℤ)) = triNat k := triInt_neg_succ k
    rw [ite_eq_left h1, ite_eq_left h2]
    norm_num
  · rw [ite_eq_right h, mul_zero]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    refine ite_eq_right fun hm ↦ ?_
    rcases le_or_gt 0 m with h0 | h0
    · lift m to ℕ using h0
      exact h ⟨m, by rw [← triInt_ofNat, ← hm]; rfl⟩
    · have hpos : 0 ≤ -m - 1 := by omega
      lift (-m - 1) to ℕ using hpos with k hk
      have hmeq : m = -(k + 1 : ℤ) := by omega
      exact h ⟨k, by rw [← triInt_neg_succ, ← hmeq, ← hm]; rfl⟩

/-- `ψ(-q) = theta1D qPsiNeg sAlt` in `ℤ⟦X⟧`. -/
theorem negSubst_ramanujanPsi_eq_theta1D :
    negSubst ℤ (ramanujanPsi ℤ) = theta1D qPsiNeg sAlt := by
  rw [negSubst_ramanujanPsi_eq_jtpPowSeries]
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 := jtpPowExp_cast (k := 4) (r := 1) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := qPsiNeg_cast m
  have heq : jtpPowExp 4 1 m = qPsiNeg m := by
    have : (2 : ℤ) * (jtpPowExp 4 1 m : ℤ) = (2 : ℤ) * (qPsiNeg m : ℤ) := by
      have : (4 : ℤ) * (m * (m + 1)) - 2 * m = 2 * (m * (2 * m + 1)) := by ring
      norm_num at h1
      linarith
    omega
  rw [heq]
  simp only [Int.cast_id]

end CanonicalThetas

/-! ### Part 5: First Batch of Watson Algebraic Identities (Book pp. 236–237) -/

section WatsonBatch1

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p236_id03
`χ(x)² = φ(x) / f(-x²)` (cleared-denominator form over any commutative ring `R`:
`f(-x²) * χ(x)² = φ(x)`). -/
theorem LN_p236_id03_cleared :
    eulerProdPow R 2 * (ramanujanChi R) ^ 2 = ramanujanPhi R :=
  (ramanujanPhi_eq_prod R).symm

/-- Catalog ID: LN_p236_id03
`χ(x)² = φ(x) / f(-x²)` over any field `K` (written with `⁻¹` in `K⟦X⟧`). -/
theorem LN_p236_id03 {K : Type*} [Field K] :
    (ramanujanChi K) ^ 2 = ramanujanPhi K * (eulerProdPow K 2)⁻¹ :=
  eq_mul_inv_of_mul_eq (isUnit_eulerProdPow K (by decide)) (by
    rw [mul_comm]; exact LN_p236_id03_cleared K)

/-- Catalog ID: LN_p237_id02
`2 / χ(-x²)² = 2 ψ(x²) / f(-x²)` (cleared-denominator form over any commutative ring `R`:
`2 * χ(-x²)² * ψ(x²) = 2 * f(-x²)`). -/
theorem LN_p237_id02_cleared :
    (2 : R⟦X⟧) * ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2 *
      (ramanujanPsi R).expand 2 (by decide) = (2 : R⟦X⟧) * eulerProdPow R 2 := by
  have h := congrArg (PowerSeries.expand 2 (by decide))
    (negSubst_ramanujanChi_sq_mul_ramanujanPsi R)
  rw [map_mul, map_pow, ← eulerProdPow_eq_expand R (by decide)] at h
  calc (2 : R⟦X⟧) * ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2 *
          (ramanujanPsi R).expand 2 (by decide)
      = (2 : R⟦X⟧) * (((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2 *
          (ramanujanPsi R).expand 2 (by decide)) := by ring
    _ = (2 : R⟦X⟧) * eulerProdPow R 2 := by rw [h]

/-- Catalog ID: LN_p237_id02
`2 / χ(-x²)² = 2 ψ(x²) / f(-x²)` over any field `K`. -/
theorem LN_p237_id02 {K : Type*} [Field K] :
    (2 : K⟦X⟧) * (((negSubst K (ramanujanChi K)).expand 2 (by decide)) ^ 2)⁻¹ =
      (2 : K⟦X⟧) * (ramanujanPsi K).expand 2 (by decide) * (eulerProdPow K 2)⁻¹ := by
  have hchi2 : IsUnit (((negSubst K (ramanujanChi K)).expand 2 (by decide)) ^ 2) :=
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))).pow 2
  have hf2 : IsUnit (eulerProdPow K 2) := isUnit_eulerProdPow K (by decide)
  have hf2_inv : eulerProdPow K 2 * (eulerProdPow K 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hf2; exact hf2.ne_zero)
  have h1 := eq_mul_inv_of_mul_eq hchi2 (a := (2 : K⟦X⟧) * (ramanujanPsi K).expand 2 (by decide) *
      (eulerProdPow K 2)⁻¹) (b := (2 : K⟦X⟧)) (by
    calc (2 : K⟦X⟧) * (ramanujanPsi K).expand 2 (by decide) * (eulerProdPow K 2)⁻¹ *
            ((negSubst K (ramanujanChi K)).expand 2 (by decide)) ^ 2
        = ((2 : K⟦X⟧) * ((negSubst K (ramanujanChi K)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi K).expand 2 (by decide)) * (eulerProdPow K 2)⁻¹ := by ring
      _ = ((2 : K⟦X⟧) * eulerProdPow K 2) * (eulerProdPow K 2)⁻¹ := by
            rw [LN_p237_id02_cleared K]
      _ = 2 * (eulerProdPow K 2 * (eulerProdPow K 2)⁻¹) := by ring
      _ = 2 := by rw [hf2_inv, mul_one])
  exact h1.symm

/-- Core `ℤ`-level lattice theorem for `LN_p236_id02`:
`A(q) A(q⁴) + q B(q) B(q⁴) = ψ(q) φ(-q²)`. -/
private theorem id02_theta_int :
    (rogersG ℤ * eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ).expand 4 (by decide) +
      X * ((rogersH ℤ * eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ).expand 4 (by decide)) =
    ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) := by
  -- Multiply both sides by 2 and compare coefficients via `finsum`!
  suffices h2 : (2 : ℤ⟦X⟧) * ((rogersG ℤ * eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ).expand 4 (by decide) +
      X * ((rogersH ℤ * eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ).expand 4 (by decide))) =
    (2 : ℤ⟦X⟧) * ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) by
    ext d
    have hd := congrArg (PowerSeries.coeff d) h2
    rw [show (2 : ℤ⟦X⟧) * ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
        (2 : ℤ⟦X⟧) * (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide)) by ring] at hd
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hd
  rw [rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D,
    two_mul_ramanujanPsi_eq_theta1D, negSubst_ramanujanPhi_eq_theta1D,
    expand_theta1D bound_qA, expand_theta1D bound_qB, expand_theta1D bound_qSq]
  have hQ4A := bound_mul bound_qA (k := 4) (by decide)
  have hQ4B := bound_mul bound_qB (k := 4) (by decide)
  have hQ2S := bound_mul bound_qSq (k := 2) (by decide)
  ext d
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_add,
    coeff_theta1D_mul_eq_finsum bound_qA hQ4A,
    show (X : ℤ⟦X⟧) * (theta1D qB sAlt * theta1D (fun m ↦ 4 * qB m) sAlt) =
      X ^ 1 * (theta1D qB sAlt * theta1D (fun m ↦ 4 * qB m) sAlt) by rw [pow_one],
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qB hQ4B,
    coeff_theta1D_mul_eq_finsum bound_qTri hQ2S]
  set G : ℤ × ℤ → ℤ := fun uv ↦ if qTri uv.1 + 2 * qSq uv.2 = d then 1 * sAlt uv.2 else 0
  have hGfin : G.support.Finite := by
    have h := theta2D_support_finite bound_qTri hQ2S (fun uv ↦ (1 : ℤ) * sAlt uv.2) 0 d
    simpa [G] using h
  -- Split RHS into 5 cosets by (u - v) mod 5:
  let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 - uv.2) % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
  -- Coset 0: (u, v) = (m + 4n, m - n) ↔ u - v ≡ 0 (mod 5)
  have hc0 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0) =
      ∑ᶠ p : ℤ × ℤ, if qA p.1 + 4 * qA p.2 = d then sAlt p.1 * sAlt p.2 else 0 := by
    symm
    refine finsum_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ (p.1 + 4 * p.2, p.1 - p.2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 + 4 * uv.2) / 5, (uv.1 - uv.2) / 5))
      (fun p ↦ by simp [r5]; omega)
      (fun p ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hmod : (uv.1 - uv.2) % 5 = 0 := by
          have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      _ _ fun p ↦ ?_
    dsimp [G]
    have h1 := two_mul_qA p.1
    have h2 := two_mul_qA p.2
    have h3 := two_mul_qTri (p.1 + 4 * p.2)
    have h4 := qSq_cast (p.1 - p.2)
    have hq : qTri (p.1 + 4 * p.2) + 2 * qSq (p.1 - p.2) = qA p.1 + 4 * qA p.2 := by
      have hpoly : (p.1 + 4 * p.2) * (p.1 + 4 * p.2 + 1) + 4 * ((p.1 - p.2) * (p.1 - p.2)) =
          p.1 * (5 * p.1 + 1) + 4 * (p.2 * (5 * p.2 + 1)) := by ring
      have : (2 : ℤ) * ((qTri (p.1 + 4 * p.2) : ℤ) + 2 * (qSq (p.1 - p.2) : ℤ)) =
          (2 : ℤ) * ((qA p.1 : ℤ) + 4 * (qA p.2 : ℤ)) := by linarith
      omega
    rw [hq, one_mul, sAlt_sub]
  -- Coset 1: (u, v) = (m + 4n + 1, m - n) ↔ u - v ≡ 1 (mod 5)
  have hc1 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0) =
      ∑ᶠ p : ℤ × ℤ, if qB p.1 + 4 * qB p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 := by
    symm
    refine finsum_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ (p.1 + 4 * p.2 + 1, p.1 - p.2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 1 + 4 * uv.2) / 5, (uv.1 - 1 - uv.2) / 5))
      (fun p ↦ by simp [r5]; omega)
      (fun p ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hmod : (uv.1 - uv.2) % 5 = 1 := by
          have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      _ _ fun p ↦ ?_
    dsimp [G]
    have h1 := two_mul_qB p.1
    have h2 := two_mul_qB p.2
    have h3 := two_mul_qTri (p.1 + 4 * p.2 + 1)
    have h4 := qSq_cast (p.1 - p.2)
    have hq : qTri (p.1 + 4 * p.2 + 1) + 2 * qSq (p.1 - p.2) = qB p.1 + 4 * qB p.2 + 1 := by
      have hpoly : (p.1 + 4 * p.2 + 1) * (p.1 + 4 * p.2 + 2) + 4 * ((p.1 - p.2) * (p.1 - p.2)) =
          p.1 * (5 * p.1 + 3) + 4 * (p.2 * (5 * p.2 + 3)) + 2 := by ring
      have : (2 : ℤ) * ((qTri (p.1 + 4 * p.2 + 1) : ℤ) + 2 * (qSq (p.1 - p.2) : ℤ)) =
          (2 : ℤ) * ((qB p.1 : ℤ) + 4 * (qB p.2 : ℤ) + 1) := by linarith
      omega
    rw [hq, one_mul, sAlt_sub]
  -- Symmetry (u, v) ↦ (-1 - u, -v) preserves G and swaps 0 ↔ 4 and 1 ↔ 3:
  have hsym : ∀ uv : ℤ × ℤ, G (-1 - uv.1, -uv.2) = G uv := fun uv ↦ by
    dsimp [G]
    have h1 := two_mul_qTri (-1 - uv.1)
    have h2 := two_mul_qTri uv.1
    have h3 := qSq_cast (-uv.2)
    have h4 := qSq_cast uv.2
    have htri : qTri (-1 - uv.1) = qTri uv.1 := by
      have : (-1 - uv.1) * (-1 - uv.1 + 1) = uv.1 * (uv.1 + 1) := by ring
      omega
    have hsq : qSq (-uv.2) = qSq uv.2 := by nlinarith
    rw [htri, hsq, sAlt_neg]
  have hc4 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      G G (fun uv _ ↦ hsym uv)
  have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      G G (fun uv _ ↦ hsym uv)
  -- Coset 2 vanishes via involution (u, v) = (m + 4n + 1, m - n - 1) and m ↦ 1 - m!
  -- Explicitly on (u, v) with u - v ≡ 2 (mod 5):
  -- m = (u + 4v + 3)/5, n = (u - v - 2)/5; sending m ↦ 1 - m gives:
  -- u' = (1 - m) + 4n + 1 = u + 1 - 2m = (3u - 8v - 1)/5,
  -- v' = (1 - m) - n - 1 = v + 1 - 2m = (-2u - 3v - 1)/5!
  have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) = 0 := by
    refine finsum_eq_zero_of_involutive
      (ι := fun uv : ℤ × ℤ ↦
        if r5 uv = 2 then ((3 * uv.1 - 8 * uv.2 - 1) / 5, (-2 * uv.1 - 3 * uv.2 - 1) / 5) else uv)
      ?_ ?_
    · intro uv
      dsimp only
      by_cases h : r5 uv = 2
      · have hmod : (uv.1 - uv.2) % 5 = 2 := by
          have := congrArg Fin.val h; dsimp [r5] at this; omega
        have h' : r5 ((3 * uv.1 - 8 * uv.2 - 1) / 5, (-2 * uv.1 - 3 * uv.2 - 1) / 5) = 2 := by
          apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h']
        ext <;> dsimp <;> omega
      · rw [ite_eq_right h, ite_eq_right h]
    · intro uv
      by_cases h : r5 uv = 2
      · have hmod : (uv.1 - uv.2) % 5 = 2 := by
          have := congrArg Fin.val h; dsimp [r5] at this; omega
        set u' := (3 * uv.1 - 8 * uv.2 - 1) / 5
        set v' := (-2 * uv.1 - 3 * uv.2 - 1) / 5
        have h5u : 5 * u' = 3 * uv.1 - 8 * uv.2 - 1 := by omega
        have h5v : 5 * v' = -2 * uv.1 - 3 * uv.2 - 1 := by omega
        have h' : r5 (u', v') = 2 := by apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
        dsimp [G]
        have h1 := two_mul_qTri u'
        have h2 := two_mul_qTri uv.1
        have h3 := qSq_cast v'
        have h4 := qSq_cast uv.2
        have hq : qTri u' + 2 * qSq v' = qTri uv.1 + 2 * qSq uv.2 := by
          have hpoly : (5 * u') * (5 * u' + 5) + 4 * ((5 * v') * (5 * v')) =
              25 * (uv.1 * (uv.1 + 1) + 4 * (uv.2 * uv.2)) := by
            rw [h5u, h5v]; ring
          nlinarith
        rw [hq, one_mul, one_mul]
        have hpar : (v' - uv.2) % 2 = 1 := by omega
        rw [sAlt_eq_neg_of_mod_two hpar]
        split_ifs <;> ring
      · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  rw [hc4, hc3, hc2, hc0, hc1]
  ring

/-- Catalog ID: LN_p236_id02
`G(x) G(x⁴) + x H(x) H(x⁴) = χ(x)²` over any commutative ring `R`. -/
theorem LN_p236_id02 :
    rogersG R * (rogersG R).expand 4 (by decide) +
      X * (rogersH R * (rogersH R).expand 4 (by decide)) =
    (ramanujanChi R) ^ 2 := by
  suffices hZ : rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide)) = (ramanujanChi ℤ) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X, map_expand, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have h := id02_theta_int
  rw [ramanujanPsi_mul_negSubst_ramanujanPhi_expand_two ℤ] at h
  have hfac : eulerProd ℤ * eulerProdPow ℤ 4 *
      (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
        X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) =
      eulerProd ℤ * eulerProdPow ℤ 4 * (ramanujanChi ℤ) ^ 2 := by
    rw [← h, eulerProdPow_eq_expand ℤ (by decide), map_mul, map_mul]
    ring
  exact ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel hfac

/-- Core `ℤ`-level lattice theorem for `LN_p237_id04`:
`A(-q) A(-q⁴) + q B(-q) B(-q⁴) = ψ(q) φ(-q⁸)`. -/
private theorem p237_id04_theta_int :
    (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)) *
        (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 4 (by decide) +
      X * ((negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)) *
        (negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 4 (by decide)) =
    ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 8 (by decide) := by
  suffices h2 : (2 : ℤ⟦X⟧) * ((negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)) *
        (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 4 (by decide) +
      X * ((negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)) *
        (negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 4 (by decide))) =
    (2 : ℤ⟦X⟧) * ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 8 (by decide) by
    ext d
    have hd := congrArg (PowerSeries.coeff d) h2
    rw [show (2 : ℤ⟦X⟧) * ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 8 (by decide) =
        (2 : ℤ⟦X⟧) * (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 8 (by decide)) by ring] at hd
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hd
  rw [negSubst_rogersG_mul_eulerProd_eq_theta1D, negSubst_rogersH_mul_eulerProd_eq_theta1D,
    two_mul_ramanujanPsi_eq_theta1D, negSubst_ramanujanPhi_eq_theta1D,
    expand_theta1D bound_qA, expand_theta1D bound_qB, expand_theta1D bound_qSq]
  have hQ4A := bound_mul bound_qA (k := 4) (by decide)
  have hQ4B := bound_mul bound_qB (k := 4) (by decide)
  have hQ8S := bound_mul bound_qSq (k := 8) (by decide)
  have hQ2S := bound_mul bound_qSq (k := 2) (by decide)
  ext d
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_add,
    coeff_theta1D_mul_eq_finsum bound_qA hQ4A,
    show (X : ℤ⟦X⟧) * (theta1D qB sBNeg * theta1D (fun m ↦ 4 * qB m) sBNeg) =
      X ^ 1 * (theta1D qB sBNeg * theta1D (fun m ↦ 4 * qB m) sBNeg) by rw [pow_one],
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qB hQ4B,
    coeff_theta1D_mul_eq_finsum bound_qTri hQ8S]
  -- Define the K=1 lifted 2D sum G(u, v) = (-1)^{u*v + v(v+1)/2} at q^{u(u+1)/2 + 2v^2}:
  let sgnUV : ℤ × ℤ → ℤ := fun uv ↦ sAlt (uv.1 * uv.2 + (qTri uv.2 : ℤ))
  set G : ℤ × ℤ → ℤ := fun uv ↦ if qTri uv.1 + 2 * qSq uv.2 = d then sgnUV uv else 0
  have hGfin : G.support.Finite := by
    have h := theta2D_support_finite bound_qTri hQ2S sgnUV 0 d
    simpa [G] using h
  -- Step 1: Show ∑ᶠ uv, G uv = ∑ᶠ uv, if qTri uv.1 + 8 * qSq uv.2 = d then 1 * sAlt uv.2 else 0
  -- by splitting v into even (v = 2k) and odd (v = 2k + 1)!
  have hG_eq_RHS : (∑ᶠ uv : ℤ × ℤ, G uv) =
      ∑ᶠ uv : ℤ × ℤ, if qTri uv.1 + 8 * qSq uv.2 = d then 1 * sAlt uv.2 else 0 := by
    rw [finsum_split_pred (fun uv : ℤ × ℤ ↦ uv.2 % 2 = 0) hGfin]
    have hodd : (∑ᶠ uv : ℤ × ℤ, if ¬ uv.2 % 2 = 0 then G uv else 0) = 0 := by
      refine finsum_eq_zero_of_involutive (ι := fun uv : ℤ × ℤ ↦ (-1 - uv.1, uv.2))
        (fun uv ↦ Prod.ext (by dsimp; omega) rfl) fun uv ↦ ?_
      by_cases hv : uv.2 % 2 = 0
      · simp [hv]
      · rw [ite_eq_left hv, ite_eq_left hv]
        dsimp [G, sgnUV]
        have h1 := two_mul_qTri (-1 - uv.1)
        have h2 := two_mul_qTri uv.1
        have htri : qTri (-1 - uv.1) = qTri uv.1 := by
          have : (-1 - uv.1) * (-1 - uv.1 + 1) = uv.1 * (uv.1 + 1) := by ring
          omega
        rw [htri]
        have hpar : ((-1 - uv.1) * uv.2 + (qTri uv.2 : ℤ) - (uv.1 * uv.2 + (qTri uv.2 : ℤ))) % 2 = 1 := by
          have hdiff : (-1 - uv.1) * uv.2 + (qTri uv.2 : ℤ) - (uv.1 * uv.2 + (qTri uv.2 : ℤ)) =
              -2 * (uv.1 * uv.2) - uv.2 := by ring
          rw [hdiff]
          omega
        rw [sAlt_eq_neg_of_mod_two hpar]
        split_ifs <;> ring
    have heven : (∑ᶠ uv : ℤ × ℤ, if uv.2 % 2 = 0 then G uv else 0) =
        ∑ᶠ uk : ℤ × ℤ, if qTri uk.1 + 8 * qSq uk.2 = d then 1 * sAlt uk.2 else 0 := by
      symm
      refine finsum_eq_finsum_pred
        (f := fun uk : ℤ × ℤ ↦ (uk.1, 2 * uk.2))
        (g := fun uv : ℤ × ℤ ↦ (uv.1, uv.2 / 2))
        (fun uk ↦ by dsimp; omega)
        (fun uk ↦ Prod.ext rfl (by dsimp; omega))
        (fun uv hv ↦ Prod.ext rfl (by dsimp; omega))
        _ _ fun uk ↦ ?_
      dsimp [G, sgnUV]
      have hsq1 := qSq_cast (2 * uk.2)
      have hsq2 := qSq_cast uk.2
      have h8 : 2 * qSq (2 * uk.2) = 8 * qSq uk.2 := by nlinarith
      have htri2 := two_mul_qTri (2 * uk.2)
      have hpar : (uk.1 * (2 * uk.2) + (qTri (2 * uk.2) : ℤ)) % 2 = uk.2 % 2 := by
        have : (qTri (2 * uk.2) : ℤ) = uk.2 * (2 * uk.2 + 1) := by linarith
        rw [this]
        have : uk.1 * (2 * uk.2) + uk.2 * (2 * uk.2 + 1) = 2 * (uk.1 * uk.2 + uk.2 * uk.2) + uk.2 := by ring
        omega
      rw [h8, one_mul, sAlt_eq_of_mod_two hpar]
    rw [heven, hodd, add_zero]
  rw [← hG_eq_RHS]
  -- Step 2: Split G into 5 cosets by (u - v) mod 5, just like id02!
  let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 - uv.2) % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
  have hsgn_A : ∀ m n : ℤ, sANeg m * sANeg n = sgnUV (m + 4 * n, m - n) := fun m n ↦ by
    dsimp [sANeg, sgnUV]
    have hq1 := two_mul_qA m
    have hq2 := two_mul_qA n
    have hqt := two_mul_qTri (m - n)
    have hpow1 : (-1 : ℤ) ^ qA m = sAlt (qA m : ℤ) := by
      simp [sAlt, Int.coe_negOnePow_natCast]
    have hpow2 : (-1 : ℤ) ^ qA n = sAlt (qA n : ℤ) := by
      simp [sAlt, Int.coe_negOnePow_natCast]
    rw [hpow1, hpow2]
    have hmul : sAlt (qA m : ℤ) * sAlt m * (sAlt (qA n : ℤ) * sAlt n) =
        sAlt ((qA m : ℤ) + m + (qA n : ℤ) + n) := by
      rw [sAlt_add, sAlt_add, sAlt_add]; ring
    rw [hmul]
    apply sAlt_eq_of_mod_two
    have hpoly : 2 * (((qA m : ℤ) + m + (qA n : ℤ) + n) -
        ((m + 4 * n) * (m - n) + (qTri (m - n) : ℤ))) =
        2 * (m * (m + 1)) + 4 * (3 * n * n - m * n + n) := by
      have hring : m * (5 * m + 1) + n * (5 * n + 1) + 2 * m + 2 * n -
          2 * ((m + 4 * n) * (m - n)) - (m - n) * (m - n + 1) =
          2 * (m * (m + 1)) + 4 * (3 * n * n - m * n + n) := by ring
      linarith
    have hmev : (2 : ℤ) ∣ m * (m + 1) := (Int.even_mul_succ_self m).two_dvd
    obtain ⟨t, ht⟩ := hmev
    omega
  have hsgn_B : ∀ m n : ℤ, sBNeg m * sBNeg n = sgnUV (m + 4 * n + 1, m - n) := fun m n ↦ by
    dsimp [sBNeg, sgnUV]
    have hq1 := two_mul_qB m
    have hq2 := two_mul_qB n
    have hqt := two_mul_qTri (m - n)
    have hpow1 : (-1 : ℤ) ^ qB m = sAlt (qB m : ℤ) := by
      simp [sAlt, Int.coe_negOnePow_natCast]
    have hpow2 : (-1 : ℤ) ^ qB n = sAlt (qB n : ℤ) := by
      simp [sAlt, Int.coe_negOnePow_natCast]
    rw [hpow1, hpow2]
    have hmul : sAlt (qB m : ℤ) * sAlt m * (sAlt (qB n : ℤ) * sAlt n) =
        sAlt ((qB m : ℤ) + m + (qB n : ℤ) + n) := by
      rw [sAlt_add, sAlt_add, sAlt_add]; ring
    rw [hmul]
    apply sAlt_eq_of_mod_two
    have hpoly : 2 * (((qB m : ℤ) + m + (qB n : ℤ) + n) -
        ((m + 4 * n + 1) * (m - n) + (qTri (m - n) : ℤ))) =
        2 * (m * (m + 1)) + 4 * (3 * n * n - m * n + 2 * n) := by
      have hring : m * (5 * m + 3) + n * (5 * n + 3) + 2 * m + 2 * n -
          2 * ((m + 4 * n + 1) * (m - n)) - (m - n) * (m - n + 1) =
          2 * (m * (m + 1)) + 4 * (3 * n * n - m * n + 2 * n) := by ring
      linarith
    have hmev : (2 : ℤ) ∣ m * (m + 1) := (Int.even_mul_succ_self m).two_dvd
    obtain ⟨t, ht⟩ := hmev
    omega
  have hc0 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0) =
      ∑ᶠ p : ℤ × ℤ, if qA p.1 + 4 * qA p.2 = d then sANeg p.1 * sANeg p.2 else 0 := by
    symm
    refine finsum_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ (p.1 + 4 * p.2, p.1 - p.2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 + 4 * uv.2) / 5, (uv.1 - uv.2) / 5))
      (fun p ↦ by simp [r5]; omega)
      (fun p ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hmod : (uv.1 - uv.2) % 5 = 0 := by
          have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      _ _ fun p ↦ ?_
    dsimp [G]
    have h1 := two_mul_qA p.1
    have h2 := two_mul_qA p.2
    have h3 := two_mul_qTri (p.1 + 4 * p.2)
    have h4 := qSq_cast (p.1 - p.2)
    have hq : qTri (p.1 + 4 * p.2) + 2 * qSq (p.1 - p.2) = qA p.1 + 4 * qA p.2 := by
      have hpoly : (p.1 + 4 * p.2) * (p.1 + 4 * p.2 + 1) + 4 * ((p.1 - p.2) * (p.1 - p.2)) =
          p.1 * (5 * p.1 + 1) + 4 * (p.2 * (5 * p.2 + 1)) := by ring
      have : (2 : ℤ) * ((qTri (p.1 + 4 * p.2) : ℤ) + 2 * (qSq (p.1 - p.2) : ℤ)) =
          (2 : ℤ) * ((qA p.1 : ℤ) + 4 * (qA p.2 : ℤ)) := by linarith
      omega
    rw [hq, hsgn_A]
  have hc1 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0) =
      ∑ᶠ p : ℤ × ℤ, if qB p.1 + 4 * qB p.2 + 1 = d then sBNeg p.1 * sBNeg p.2 else 0 := by
    symm
    refine finsum_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ (p.1 + 4 * p.2 + 1, p.1 - p.2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 1 + 4 * uv.2) / 5, (uv.1 - 1 - uv.2) / 5))
      (fun p ↦ by simp [r5]; omega)
      (fun p ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hmod : (uv.1 - uv.2) % 5 = 1 := by
          have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      _ _ fun p ↦ ?_
    dsimp [G]
    have h1 := two_mul_qB p.1
    have h2 := two_mul_qB p.2
    have h3 := two_mul_qTri (p.1 + 4 * p.2 + 1)
    have h4 := qSq_cast (p.1 - p.2)
    have hq : qTri (p.1 + 4 * p.2 + 1) + 2 * qSq (p.1 - p.2) = qB p.1 + 4 * qB p.2 + 1 := by
      have hpoly : (p.1 + 4 * p.2 + 1) * (p.1 + 4 * p.2 + 2) + 4 * ((p.1 - p.2) * (p.1 - p.2)) =
          p.1 * (5 * p.1 + 3) + 4 * (p.2 * (5 * p.2 + 3)) + 2 := by ring
      have : (2 : ℤ) * ((qTri (p.1 + 4 * p.2 + 1) : ℤ) + 2 * (qSq (p.1 - p.2) : ℤ)) =
          (2 : ℤ) * ((qB p.1 : ℤ) + 4 * (qB p.2 : ℤ) + 1) := by linarith
      omega
    rw [hq, hsgn_B]
  have hsym : ∀ uv : ℤ × ℤ, G (-1 - uv.1, -uv.2) = G uv := fun uv ↦ by
    dsimp [G, sgnUV]
    have h1 := two_mul_qTri (-1 - uv.1)
    have h2 := two_mul_qTri uv.1
    have h3 := qSq_cast (-uv.2)
    have h4 := qSq_cast uv.2
    have h5 := two_mul_qTri (-uv.2)
    have h6 := two_mul_qTri uv.2
    have htri : qTri (-1 - uv.1) = qTri uv.1 := by
      have : (-1 - uv.1) * (-1 - uv.1 + 1) = uv.1 * (uv.1 + 1) := by ring
      omega
    have hsq : qSq (-uv.2) = qSq uv.2 := by nlinarith
    have hpar : ((-1 - uv.1) * (-uv.2) + (qTri (-uv.2) : ℤ)) % 2 =
        (uv.1 * uv.2 + (qTri uv.2 : ℤ)) % 2 := by
      have hring : 2 * ((-1 - uv.1) * (-uv.2)) + (-uv.2) * (-uv.2 + 1) -
          (2 * (uv.1 * uv.2) + uv.2 * (uv.2 + 1)) = 0 := by ring
      have : 2 * (((-1 - uv.1) * (-uv.2) + (qTri (-uv.2) : ℤ)) -
          (uv.1 * uv.2 + (qTri uv.2 : ℤ))) = 0 := by linarith
      omega
    rw [htri, hsq, sAlt_eq_of_mod_two hpar]
  have hc4 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      G G (fun uv _ ↦ hsym uv)
  have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv h ↦ by
        have := congrArg Fin.val h; simp only [r5] at this ⊢; apply Fin.ext; dsimp; omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      G G (fun uv _ ↦ hsym uv)
  have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) = 0 := by
    refine finsum_eq_zero_of_involutive
      (ι := fun uv : ℤ × ℤ ↦
        if r5 uv = 2 then ((3 * uv.1 - 8 * uv.2 - 1) / 5, (-2 * uv.1 - 3 * uv.2 - 1) / 5) else uv)
      ?_ ?_
    · intro uv
      dsimp only
      by_cases h : r5 uv = 2
      · have hmod : (uv.1 - uv.2) % 5 = 2 := by
          have := congrArg Fin.val h; dsimp [r5] at this; omega
        have h' : r5 ((3 * uv.1 - 8 * uv.2 - 1) / 5, (-2 * uv.1 - 3 * uv.2 - 1) / 5) = 2 := by
          apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h']
        ext <;> dsimp <;> omega
      · rw [ite_eq_right h, ite_eq_right h]
    · intro uv
      by_cases h : r5 uv = 2
      · have hmod : (uv.1 - uv.2) % 5 = 2 := by
          have := congrArg Fin.val h; dsimp [r5] at this; omega
        set u' := (3 * uv.1 - 8 * uv.2 - 1) / 5
        set v' := (-2 * uv.1 - 3 * uv.2 - 1) / 5
        have h5u : 5 * u' = 3 * uv.1 - 8 * uv.2 - 1 := by omega
        have h5v : 5 * v' = -2 * uv.1 - 3 * uv.2 - 1 := by omega
        have h' : r5 (u', v') = 2 := by apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
        dsimp [G, sgnUV]
        have h1 := two_mul_qTri u'
        have h2 := two_mul_qTri uv.1
        have h3 := qSq_cast v'
        have h4 := qSq_cast uv.2
        have h5 := two_mul_qTri v'
        have h6 := two_mul_qTri uv.2
        have hq : qTri u' + 2 * qSq v' = qTri uv.1 + 2 * qSq uv.2 := by
          have hpoly : (5 * u') * (5 * u' + 5) + 4 * ((5 * v') * (5 * v')) =
              25 * (uv.1 * (uv.1 + 1) + 4 * (uv.2 * uv.2)) := by
            rw [h5u, h5v]; ring
          nlinarith
        rw [hq]
        have hpar : ((u' * v' + (qTri v' : ℤ)) - (uv.1 * uv.2 + (qTri uv.2 : ℤ))) % 2 = 1 := by
          -- Express in terms of m = (u + 4v + 3)/5, n = (u - v - 2)/5!
          set m := (uv.1 + 4 * uv.2 + 3) / 5
          set n := (uv.1 - uv.2 - 2) / 5
          have hu : uv.1 = m + 4 * n + 1 := by omega
          have hv : uv.2 = m - n - 1 := by omega
          have hu' : u' = -m + 4 * n + 2 := by omega
          have hv' : v' = -m - n := by omega
          have hpoly : 2 * ((u' * v' + (qTri v' : ℤ)) - (uv.1 * uv.2 + (qTri uv.2 : ℤ))) =
              2 * (-4 * m * n - 2 * m + 2 * n + 1) := by
            have hlin : 2 * ((u' * v' + (qTri v' : ℤ)) - (uv.1 * uv.2 + (qTri uv.2 : ℤ))) =
                2 * (u' * v') + v' * (v' + 1) - 2 * (uv.1 * uv.2) - uv.2 * (uv.2 + 1) := by linarith
            rw [hlin, hu, hv, hu', hv']
            ring
          have hdiv : u' * v' + (qTri v' : ℤ) - (uv.1 * uv.2 + (qTri uv.2 : ℤ)) =
              2 * (-2 * m * n - m + n) + 1 := by linarith
          rw [hdiv]
          omega
        rw [sAlt_eq_neg_of_mod_two hpar]
        split_ifs <;> ring
      · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  rw [hc4, hc3, hc2, hc0, hc1]
  ring

/-- Helper: `ψ(q) * φ(-q⁸) = f(q) * f(q⁴) * χ(q²)`. -/
theorem ramanujanPsi_mul_negSubst_ramanujanPhi_expand_eight :
    ramanujanPsi R * (negSubst R (ramanujanPhi R)).expand 8 (by decide) =
      negSubst R (eulerProd R) * (negSubst R (eulerProd R)).expand 4 (by decide) *
        (ramanujanChi R).expand 2 (by decide) := by
  have hphi8 : (negSubst R (ramanujanPhi R)).expand 8 (by decide) * eulerProdPow R 16 =
      (eulerProdPow R 8) ^ 2 := by
    have h := congrArg (PowerSeries.expand 8 (by decide))
      (negSubst_ramanujanPhi_mul_eulerProdPow_two R)
    rw [map_mul, map_pow, expand_eulerProdPow R (by decide) (by decide),
      ← eulerProdPow_eq_expand R (by decide)] at h
    exact h
  have hchi2 : (ramanujanChi R).expand 2 (by decide) * eulerProdPow R 2 * eulerProdPow R 8 =
      (eulerProdPow R 4) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide))
      (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four R)
    rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand R (by decide),
      expand_eulerProdPow R (by decide) (by decide),
      expand_eulerProdPow R (by decide) (by decide)] at h
    exact h
  have hchi4 : (ramanujanChi R).expand 4 (by decide) * eulerProdPow R 4 * eulerProdPow R 16 =
      (eulerProdPow R 8) ^ 2 := by
    have h := congrArg (PowerSeries.expand 4 (by decide))
      (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four R)
    rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand R (by decide),
      expand_eulerProdPow R (by decide) (by decide),
      expand_eulerProdPow R (by decide) (by decide)] at h
    exact h
  have hf4 : (negSubst R (eulerProd R)).expand 4 (by decide) =
      (ramanujanChi R).expand 4 (by decide) * eulerProdPow R 8 := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) (negSubst_eulerProd_eq R)
    rw [map_mul, expand_eulerProdPow R (by decide) (by decide)] at h
    exact h
  have hmul : eulerProd R * eulerProdPow R 4 * eulerProdPow R 16 *
      (ramanujanPsi R * (negSubst R (ramanujanPhi R)).expand 8 (by decide)) =
      eulerProd R * eulerProdPow R 4 * eulerProdPow R 16 *
        (negSubst R (eulerProd R) * (negSubst R (eulerProd R)).expand 4 (by decide) *
          (ramanujanChi R).expand 2 (by decide)) := by
    rw [hf4, negSubst_eulerProd_eq]
    calc eulerProd R * eulerProdPow R 4 * eulerProdPow R 16 *
          (ramanujanPsi R * (negSubst R (ramanujanPhi R)).expand 8 (by decide))
        = (eulerProd R * ramanujanPsi R) * eulerProdPow R 4 *
            ((negSubst R (ramanujanPhi R)).expand 8 (by decide) * eulerProdPow R 16) := by ring
      _ = (eulerProdPow R 2) ^ 2 * eulerProdPow R 4 * (eulerProdPow R 8) ^ 2 := by
            rw [ramanujanPsi_mul_eulerProd, hphi8]
      _ = (ramanujanChi R * eulerProd R * eulerProdPow R 4) * eulerProdPow R 4 *
            ((ramanujanChi R).expand 4 (by decide) * eulerProdPow R 4 * eulerProdPow R 16) := by
            rw [← ramanujanChi_mul_eulerProd_mul_eulerProdPow_four, ← hchi4]
      _ = ramanujanChi R * eulerProd R * (eulerProdPow R 4) ^ 2 * eulerProdPow R 4 *
            (ramanujanChi R).expand 4 (by decide) * eulerProdPow R 16 := by ring
      _ = ramanujanChi R * eulerProd R *
            ((ramanujanChi R).expand 2 (by decide) * eulerProdPow R 2 * eulerProdPow R 8) *
            eulerProdPow R 4 * (ramanujanChi R).expand 4 (by decide) * eulerProdPow R 16 := by
            rw [← hchi2]
      _ = eulerProd R * eulerProdPow R 4 * eulerProdPow R 16 *
            (ramanujanChi R * eulerProdPow R 2 *
              ((ramanujanChi R).expand 4 (by decide) * eulerProdPow R 8) *
              (ramanujanChi R).expand 2 (by decide)) := by ring
  have hu : IsUnit (eulerProd R * eulerProdPow R 4 * eulerProdPow R 16) :=
    ((isUnit_eulerProd R).mul (isUnit_eulerProdPow R (by decide))).mul
      (isUnit_eulerProdPow R (by decide))
  exact hu.mul_left_cancel hmul

/-- Catalog ID: LN_p237_id04
`G(-x) G(-x⁴) + x H(-x) H(-x⁴) = χ(x²)` over any commutative ring `R`. -/
theorem LN_p237_id04 :
    negSubst R (rogersG R) * (negSubst R (rogersG R)).expand 4 (by decide) +
      X * (negSubst R (rogersH R) * (negSubst R (rogersH R)).expand 4 (by decide)) =
    (ramanujanChi R).expand 2 (by decide) := by
  suffices hZ : negSubst ℤ (rogersG ℤ) * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) +
      X * (negSubst ℤ (rogersH ℤ) * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide)) =
      (ramanujanChi ℤ).expand 2 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have h := p237_id04_theta_int
  rw [ramanujanPsi_mul_negSubst_ramanujanPhi_expand_eight ℤ] at h
  have hfac : negSubst ℤ (eulerProd ℤ) * (negSubst ℤ (eulerProd ℤ)).expand 4 (by decide) *
      (negSubst ℤ (rogersG ℤ) * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) +
        X * (negSubst ℤ (rogersH ℤ) * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide))) =
      negSubst ℤ (eulerProd ℤ) * (negSubst ℤ (eulerProd ℤ)).expand 4 (by decide) *
        (ramanujanChi ℤ).expand 2 (by decide) := by
    rw [← h, map_mul, map_mul]
    ring
  have hu : IsUnit (negSubst ℤ (eulerProd ℤ) * (negSubst ℤ (eulerProd ℤ)).expand 4 (by decide)) :=
    ((isUnit_negSubst_iff ℤ).mpr (isUnit_eulerProd ℤ)).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_eulerProd ℤ)))
  exact hu.mul_left_cancel hfac

/-- Catalog ID: LN_p237_id01
`G(x) H(-x) + G(-x) H(x) = 2 / χ(-x²)²` (cleared-denominator form over any commutative ring `R`:
`χ(-x²)² * (G(x) H(-x) + G(-x) H(x)) = 2`). -/
theorem LN_p237_id01_cleared :
    ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2 *
      (rogersG R * negSubst R (rogersH R) + negSubst R (rogersG R) * rogersH R) = 2 := by
  suffices hZ : ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
      (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) = 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, map_ofNat, map_expand, map_negSubst, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  -- Cramer's rule on LN_p236_id02 (and its negSubst) + LN_p237_id04 (and its negSubst)!
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set G4 := G1.expand 4 (by decide)
  set H4 := H1.expand 4 (by decide)
  set Gm4 := Gm.expand 4 (by decide)
  set Hm4 := Hm.expand 4 (by decide)
  set Rp := G1 * Hm + Gm * H1
  set chi2 := (ramanujanChi ℤ).expand 2 (by decide)
  set f2 := eulerProdPow ℤ 2
  set phi1 := ramanujanPhi ℤ
  set phim := negSubst ℤ (ramanujanPhi ℤ)
  -- Equation 1: f2 * (G1 * G4 + X * H1 * H4) = phi1
  have eq1 : f2 * (G1 * G4 + X * H1 * H4) = phi1 := by
    have h := LN_p236_id02 ℤ
    rw [show G1 * G4 + X * H1 * H4 = G1 * G4 + X * (H1 * H4) by ring, h, LN_p236_id03_cleared]
  -- Equation 2 (negSubst of eq1): f2 * (Gm * G4 - X * Hm * H4) = phim
  have eq2 : f2 * (Gm * G4 - X * Hm * H4) = phim := by
    have h := congrArg (negSubst ℤ) eq1
    have hf2 : negSubst ℤ f2 = f2 := by
      dsimp [f2]; rw [eulerProdPow_eq_expand ℤ (by decide)]
      exact negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    have hG4 : negSubst ℤ G4 = G4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hH4 : negSubst ℤ H4 = H4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    rw [map_mul, map_add, map_mul, map_mul, map_mul, hf2, hG4, hH4, negSubst_X] at h
    convert h using 2
    ring
  -- Equation 3 (LN_p237_id04): Gm * Gm4 + X * Hm * Hm4 = chi2
  have eq3 : Gm * Gm4 + X * Hm * Hm4 = chi2 := by
    have h := LN_p237_id04 ℤ
    simpa [mul_assoc] using h
  -- Equation 4 (negSubst of eq3): G1 * Gm4 - X * H1 * Hm4 = chi2
  have eq4 : G1 * Gm4 - X * H1 * Hm4 = chi2 := by
    have h := congrArg (negSubst ℤ) eq3
    have hGm4 : negSubst ℤ Gm4 = Gm4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hHm4 : negSubst ℤ Hm4 = Hm4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hchi2 : negSubst ℤ chi2 = chi2 := negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    rw [map_add, map_mul, map_mul, map_mul, negSubst_negSubst, negSubst_negSubst,
      hGm4, hHm4, hchi2, negSubst_X] at h
    convert h using 1
    ring
  -- Solve 2x2 systems via Cramer's rule!
  have cramer1 : f2 * (Rp * G4) = Hm * phi1 + H1 * phim := by
    rw [← eq1, ← eq2]
    dsimp [Rp]; ring
  have cramer2 : f2 * (Rp * (X * H4)) = Gm * phi1 - G1 * phim := by
    rw [← eq1, ← eq2]
    dsimp [Rp]; ring
  have cramer3 : Rp * Gm4 = (H1 + Hm) * chi2 := by
    calc Rp * Gm4 = H1 * (Gm * Gm4 + X * Hm * Hm4) + Hm * (G1 * Gm4 - X * H1 * Hm4) := by
            dsimp [Rp]; ring
      _ = (H1 + Hm) * chi2 := by rw [eq3, eq4]; ring
  have cramer4 : Rp * (X * Hm4) = (G1 - Gm) * chi2 := by
    calc Rp * (X * Hm4) = G1 * (Gm * Gm4 + X * Hm * Hm4) - Gm * (G1 * Gm4 - X * H1 * Hm4) := by
            dsimp [Rp]; ring
      _ = (G1 - Gm) * chi2 := by rw [eq3, eq4]; ring
  -- Combine: f2 * Rp^2 * X * Rp(X^4) = chi2 * Rp * (phi1 - phim)!
  have hcomb : f2 * (Rp ^ 2 * (X * Rp.expand 4 (by decide))) =
      chi2 * Rp * (phi1 - phim) := by
    have hRp4 : Rp.expand 4 (by decide) = G4 * Hm4 + Gm4 * H4 := by
      simp [Rp, G4, H4, Gm4, Hm4]
    rw [hRp4]
    calc f2 * (Rp ^ 2 * (X * (G4 * Hm4 + Gm4 * H4)))
        = (f2 * (Rp * G4)) * (Rp * (X * Hm4)) + (Rp * Gm4) * (f2 * (Rp * (X * H4))) := by ring
      _ = (Hm * phi1 + H1 * phim) * ((G1 - Gm) * chi2) +
            ((H1 + Hm) * chi2) * (Gm * phi1 - G1 * phim) := by
            rw [cramer1, cramer2, cramer3, cramer4]
      _ = chi2 * Rp * (phi1 - phim) := by dsimp [Rp]; ring
  -- phi1 - phim = 4 * X * psi(X^8)
  have hphidiff : phi1 - phim = 4 * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
    have h : ramanujanPhi ℤ = (ramanujanPhi ℤ).expand 4 (by decide) +
        (2 : ℤ⟦X⟧) * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
      have h0 := ramanujanPhi_dissect_two ℤ
      conv_lhs => rw [h0]
      congr 1
      ext d
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_smul,
        smul_eq_mul]
    have hneg := congrArg (negSubst ℤ) h
    have hphi4 : negSubst ℤ ((ramanujanPhi ℤ).expand 4 (by decide)) =
        (ramanujanPhi ℤ).expand 4 (by decide) := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hpsi8 : negSubst ℤ ((ramanujanPsi ℤ).expand 8 (by decide)) =
        (ramanujanPsi ℤ).expand 8 (by decide) := negSubst_expand_even ℤ (by decide) ⟨4, rfl⟩ _
    rw [map_add, hphi4, map_mul, map_ofNat, map_mul, negSubst_X, hpsi8] at hneg
    dsimp [phi1, phim]
    linear_combination h - hneg
  rw [hphidiff] at hcomb
  -- Cancel X and Rp (Rp has constant coeff 2, so work via u = χ(-q^2)^2 * Rp / 2!):
  -- Wait: in ℤ⟦X⟧, Rp has even coefficients because Rp is symmetric under q ↦ -q?
  -- No, better: set w = χ(-q^2)^2 * Rp; show w * w(q^4) = 4, and w(0) = 2,
  -- OR divide by 2 using that Rp(q) = G(q)H(-q) + G(-q)H(q) has even coefficients?
  -- Wait: EVERY coefficient of G(q)H(-q) + G(-q)H(q) IS EVEN (because negSubst preserves it and adds it to itself!)!
  have hRp_even : ∃ Rhalf : ℤ⟦X⟧, Rp = 2 * Rhalf := by
    refine ⟨PowerSeries.mk fun n ↦ if Even n then (G1 * Hm).coeff n else 0, ?_⟩
    ext n
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hswap : (Gm * H1).coeff n = (-1 : ℤ) ^ n * (G1 * Hm).coeff n := by
      have : Gm * H1 = negSubst ℤ (G1 * Hm) := by
        simp [Gm, Hm, G1, H1, map_mul, negSubst_negSubst]
      rw [this, coeff_negSubst]
    dsimp [Rp]
    rw [map_add, hswap]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ite_eq_left ⟨k, rfl⟩, show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, one_mul]
      ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
      ring
  obtain ⟨Rhalf, hRhalf⟩ := hRp_even
  have hRhalf0 : Rhalf.constantCoeff = 1 := by
    have h0 := congrArg PowerSeries.constantCoeff hRhalf
    have hRp0 : Rp.constantCoeff = 2 := by
      dsimp [Rp, G1, H1, Gm, Hm]
      simp [constantCoeff_rogersG, constantCoeff_rogersH]
    rw [hRp0, map_mul, map_ofNat] at h0
    omega
  have hRhalf_unit : IsUnit Rhalf := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hRhalf0]
    exact isUnit_one
  -- Substitute Rp = 2 * Rhalf into hcomb and cancel 8 * X * Rhalf!
  have hcomb2 : f2 * (Rhalf * Rhalf.expand 4 (by decide)) =
      chi2 * (ramanujanPsi ℤ).expand 8 (by decide) := by
    rw [hRhalf, map_mul, map_ofNat] at hcomb
    have hcancel_X : ∀ a b : ℤ⟦X⟧, (8 : ℤ⟦X⟧) * (X * (Rhalf * a)) =
        (8 : ℤ⟦X⟧) * (X * (Rhalf * b)) → a = b := by
      intro a b hab
      have h1 : X * (Rhalf * a) = X * (Rhalf * b) := by
        ext n
        have hn := congrArg (PowerSeries.coeff n) hab
        rw [show (8 : ℤ⟦X⟧) = PowerSeries.C 8 from rfl, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_C_mul] at hn
        exact Int.eq_of_mul_eq_mul_left (by decide : (8 : ℤ) ≠ 0) hn
      have h2 : Rhalf * a = Rhalf * b := by
        ext n
        have hn := congrArg (PowerSeries.coeff (n + 1)) h1
        simpa [PowerSeries.coeff_succ_X_mul] using hn
      exact hRhalf_unit.mul_left_cancel h2
    refine hcancel_X _ _ ?_
    calc (8 : ℤ⟦X⟧) * (X * (Rhalf * (f2 * (Rhalf * Rhalf.expand 4 (by decide)))))
        = f2 * ((2 * Rhalf) ^ 2 * (X * (2 * Rhalf.expand 4 (by decide)))) := by ring
      _ = chi2 * (2 * Rhalf) * (4 * (X * (ramanujanPsi ℤ).expand 8 (by decide))) := hcomb
      _ = (8 : ℤ⟦X⟧) * (X * (Rhalf * (chi2 * (ramanujanPsi ℤ).expand 8 (by decide)))) := by ring
  -- Now set u = χ(-q²)² * Rhalf; show u(0) = 1 and u * u(q⁴) = 1!
  set chim2 := (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)
  set u := chim2 ^ 2 * Rhalf
  have hu0 : u.constantCoeff = 1 := by
    simp [u, chim2, hRhalf0, constantCoeff_ramanujanChi]
  have hchim2_f4 : chim2 * eulerProdPow ℤ 4 = f2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide))
      (negSubst_ramanujanChi_mul_eulerProdPow_two ℤ)
    rw [map_mul, expand_eulerProdPow ℤ (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (by decide)] at h
    exact h
  have hchim8_f16 : chim2.expand 4 (by decide) * eulerProdPow ℤ 16 = eulerProdPow ℤ 8 := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) hchim2_f4
    rw [map_mul, expand_eulerProdPow ℤ (by decide) (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide)] at h
    exact h
  have hchi2_rel : chi2 * f2 * eulerProdPow ℤ 8 = (eulerProdPow ℤ 4) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide))
      (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ)
    rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide)] at h
    exact h
  have hpsi8_rel : eulerProdPow ℤ 8 * (ramanujanPsi ℤ).expand 8 (by decide) =
      (eulerProdPow ℤ 16) ^ 2 := by
    have h := congrArg (PowerSeries.expand 8 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide)] at h
    exact h
  have hprod_rhs : (chim2 * chim2.expand 4 (by decide)) ^ 2 *
      (chi2 * (ramanujanPsi ℤ).expand 8 (by decide)) = f2 := by
    have hmul : f2 * (eulerProdPow ℤ 8) ^ 2 *
        ((chim2 * chim2.expand 4 (by decide)) ^ 2 *
          (chi2 * (ramanujanPsi ℤ).expand 8 (by decide))) =
        f2 * (eulerProdPow ℤ 8) ^ 2 * f2 := by
      calc f2 * (eulerProdPow ℤ 8) ^ 2 *
            ((chim2 * chim2.expand 4 (by decide)) ^ 2 *
              (chi2 * (ramanujanPsi ℤ).expand 8 (by decide)))
          = (chi2 * f2 * eulerProdPow ℤ 8) *
              (eulerProdPow ℤ 8 * (ramanujanPsi ℤ).expand 8 (by decide)) *
              chim2 ^ 2 * (chim2.expand 4 (by decide)) ^ 2 := by ring
        _ = (eulerProdPow ℤ 4) ^ 2 * (eulerProdPow ℤ 16) ^ 2 *
              chim2 ^ 2 * (chim2.expand 4 (by decide)) ^ 2 := by
              rw [hchi2_rel, hpsi8_rel]
        _ = (chim2 * eulerProdPow ℤ 4) ^ 2 *
              (chim2.expand 4 (by decide) * eulerProdPow ℤ 16) ^ 2 := by ring
        _ = f2 ^ 2 * (eulerProdPow ℤ 8) ^ 2 := by rw [hchim2_f4, hchim8_f16]
        _ = f2 * (eulerProdPow ℤ 8) ^ 2 * f2 := by ring
    exact ((isUnit_eulerProdPow ℤ (by decide)).mul
      ((isUnit_eulerProdPow ℤ (by decide)).pow 2)).mul_left_cancel hmul
  have hu_mul : u * u.expand 4 (by decide) = 1 := by
    have hmul : f2 * (u * u.expand 4 (by decide)) = f2 * 1 := by
      calc f2 * (u * u.expand 4 (by decide))
          = (chim2 * chim2.expand 4 (by decide)) ^ 2 *
              (f2 * (Rhalf * Rhalf.expand 4 (by decide))) := by
              simp only [u, map_mul, map_pow]; ring
        _ = (chim2 * chim2.expand 4 (by decide)) ^ 2 *
              (chi2 * (ramanujanPsi ℤ).expand 8 (by decide)) := by rw [hcomb2]
        _ = f2 := hprod_rhs
        _ = f2 * 1 := (mul_one _).symm
    exact (isUnit_eulerProdPow ℤ (by decide)).mul_left_cancel hmul
  have hu1 : u = 1 := eq_one_of_mul_expand_eq_one (by decide) hu0 hu_mul
  calc chim2 ^ 2 * Rp = 2 * u := by rw [hRhalf]; dsimp [u]; ring
    _ = 2 := by rw [hu1, mul_one]

/-- Catalog ID: LN_p237_id01
`G(x) H(-x) + G(-x) H(x) = 2 / χ(-x²)²` over any field `K`. -/
theorem LN_p237_id01 {K : Type*} [Field K] :
    rogersG K * negSubst K (rogersH K) + negSubst K (rogersG K) * rogersH K =
      (2 : K⟦X⟧) * (((negSubst K (ramanujanChi K)).expand 2 (by decide)) ^ 2)⁻¹ :=
  eq_mul_inv_of_mul_eq
    (((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))).pow 2)
    (by rw [mul_comm]; exact LN_p237_id01_cleared K)

/-- **Key Level-5 Theta Identity**:
`q ψ(q¹⁰) φ(q) + f(-q) f(-q⁵) = ψ(q²) φ(q⁵)` over any commutative ring `R`. -/
theorem theta_psi2_phi5_identity :
    X * (ramanujanPsi R).expand 10 (by decide) * ramanujanPhi R +
      eulerProd R * eulerProdPow R 5 =
    (ramanujanPsi R).expand 2 (by decide) * (ramanujanPhi R).expand 5 (by decide) := by
  suffices hZ : X * (ramanujanPsi ℤ).expand 10 (by decide) * ramanujanPhi ℤ +
      eulerProd ℤ * eulerProdPow ℤ 5 =
      (ramanujanPsi ℤ).expand 2 (by decide) * (ramanujanPhi ℤ).expand 5 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, PowerSeries.map_X, map_expand, map_ramanujanPsi, map_ramanujanPhi,
      map_eulerProd, map_eulerProdPow] using h
  -- Multiply by 2 and compare coefficients via 3-coset decomposition!
  suffices h2 : (2 : ℤ⟦X⟧) * (X * (ramanujanPsi ℤ).expand 10 (by decide) * ramanujanPhi ℤ +
      eulerProd ℤ * eulerProdPow ℤ 5) =
      (2 : ℤ⟦X⟧) * ((ramanujanPsi ℤ).expand 2 (by decide) * (ramanujanPhi ℤ).expand 5 (by decide)) by
    ext d
    have hd := congrArg (PowerSeries.coeff d) h2
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hd
  have hL : (2 : ℤ⟦X⟧) * (X * (ramanujanPsi ℤ).expand 10 (by decide) * ramanujanPhi ℤ) =
      X ^ 1 * (theta1D (fun m ↦ 10 * qTri m) (fun _ ↦ 1) * theta1D qSq (fun _ ↦ 1)) := by
    have h10 : ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ).expand 10 (by decide) =
        theta1D (fun m ↦ 10 * qTri m) (fun _ ↦ 1) := by
      rw [two_mul_ramanujanPsi_eq_theta1D, expand_theta1D bound_qTri]
    rw [map_mul, map_ofNat] at h10
    rw [pow_one, ← h10, ← ramanujanPhi_eq_theta1D]
    ring
  have hR : (2 : ℤ⟦X⟧) * ((ramanujanPsi ℤ).expand 2 (by decide) * (ramanujanPhi ℤ).expand 5 (by decide)) =
      theta1D (fun m ↦ 2 * qTri m) (fun _ ↦ 1) * theta1D (fun m ↦ 5 * qSq m) (fun _ ↦ 1) := by
    have h2' : ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ).expand 2 (by decide) =
        theta1D (fun m ↦ 2 * qTri m) (fun _ ↦ 1) := by
      rw [two_mul_ramanujanPsi_eq_theta1D, expand_theta1D bound_qTri]
    rw [map_mul, map_ofNat] at h2'
    rw [← h2', ramanujanPhi_eq_theta1D, expand_theta1D bound_qSq]
    ring
  have hF : eulerProd ℤ * eulerProdPow ℤ 5 =
      theta1D qPent sAlt * theta1D (fun m ↦ 5 * qPent m) sAlt := by
    rw [eulerProdPow_eq_expand ℤ (by decide), eulerProd_eq_theta1D, expand_theta1D bound_qPent]
  rw [mul_add, hL, hR, hF]
  have hQ10T := bound_mul bound_qTri (k := 10) (by decide)
  have hQ2T := bound_mul bound_qTri (k := 2) (by decide)
  have hQ5S := bound_mul bound_qSq (k := 5) (by decide)
  have hQ5P := bound_mul bound_qPent (k := 5) (by decide)
  ext d
  rw [map_add, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    coeff_X_pow_mul_theta1D_mul_eq_finsum hQ10T bound_qSq,
    coeff_theta1D_mul_eq_finsum bound_qPent hQ5P,
    coeff_theta1D_mul_eq_finsum hQ2T hQ5S]
  set F1 : ℤ × ℤ → ℤ := fun uv ↦ if 10 * qTri uv.1 + qSq uv.2 + 1 = d then 1 else 0
  set F2 : ℤ × ℤ → ℤ := fun uv ↦ if 2 * qTri uv.1 + 5 * qSq uv.2 = d then 1 else 0
  set FF : ℤ × ℤ → ℤ := fun rs ↦ if qPent rs.1 + 5 * qPent rs.2 = d then sAlt rs.1 * sAlt rs.2 else 0
  have hF1fin : F1.support.Finite := by
    simpa [F1] using theta2D_support_finite hQ10T bound_qSq (fun _ ↦ 1) 1 d
  have hF2fin : F2.support.Finite := by
    simpa [F2] using theta2D_support_finite hQ2T hQ5S (fun _ ↦ 1) 0 d
  have hFFfin : FF.support.Finite := by
    simpa [FF] using theta2D_support_finite bound_qPent hQ5P (fun rs ↦ sAlt rs.1 * sAlt rs.2) 0 d
  simp only [mul_one]
  -- Split FF by parity of (r - s):
  rw [finsum_split_pred (fun rs : ℤ × ℤ ↦ (rs.1 - rs.2) % 2 = 0) hFFfin]
  -- Split F1 by r3(u, v) = (2u + 1 + 2v) % 3, and F2 by r3'(u, v) = (2u + 1 - v) % 3:
  let r3a : ℤ × ℤ → Fin 3 := fun uv ↦ ⟨((2 * uv.1 + 1 + 2 * uv.2) % 3).toNat, by omega⟩
  let r3b : ℤ × ℤ → Fin 3 := fun uv ↦ ⟨((2 * uv.1 + 1 - uv.2) % 3).toNat, by omega⟩
  rw [finsum_split_fin r3a hF1fin, finsum_split_fin r3b hF2fin, Fin.sum_univ_three, Fin.sum_univ_three]
  -- 1. F2 coset 2 ↔ FF even (r - s even, sign = +1):
  have h2_c2 : (∑ᶠ uv : ℤ × ℤ, if r3b uv = 2 then F2 uv else 0) =
      ∑ᶠ rs : ℤ × ℤ, if (rs.1 - rs.2) % 2 = 0 then FF rs else 0 := by
    symm
    refine finsum_pred_eq_finsum_pred
      (f := fun rs : ℤ × ℤ ↦ ((rs.1 + 5 * rs.2 - 2) / 2, (rs.2 - rs.1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 + 1 - 5 * uv.2) / 3, (uv.1 + 1 + uv.2) / 3))
      (fun rs hrs ↦ by apply Fin.ext; dsimp [r3b]; omega)
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 - uv.2) % 3 = 2 := by
          have := congrArg Fin.val huv; dsimp [r3b] at this; omega
        dsimp; omega)
      (fun rs hrs ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 - uv.2) % 3 = 2 := by
          have := congrArg Fin.val huv; dsimp [r3b] at this; omega
        ext <;> dsimp <;> omega)
      FF F2 fun rs hrs ↦ ?_
    dsimp [FF, F2]
    set u := (rs.1 + 5 * rs.2 - 2) / 2
    set v := (rs.2 - rs.1) / 2
    have h2u : 2 * u = rs.1 + 5 * rs.2 - 2 := by omega
    have h2v : 2 * v = rs.2 - rs.1 := by omega
    have h1 := two_mul_qTri u
    have h2 := qSq_cast v
    have h3 := two_mul_qPent rs.1
    have h4 := two_mul_qPent rs.2
    have hq : 2 * qTri u + 5 * qSq v = qPent rs.1 + 5 * qPent rs.2 := by
      have hpoly : (2 * u) * (2 * u + 2) + 5 * ((2 * v) * (2 * v)) =
          2 * (rs.1 * (3 * rs.1 - 1) + 5 * (rs.2 * (3 * rs.2 - 1))) := by
        rw [h2u, h2v]; ring
      nlinarith
    have hsgn : sAlt rs.1 * sAlt rs.2 = 1 := by
      rw [← sAlt_sub]
      have : (rs.1 - rs.2) % 2 = (0 : ℤ) % 2 := hrs
      rw [sAlt_eq_of_mod_two this, sAlt_zero]
    rw [hq, hsgn]
  -- 2. F2 coset 1 ↔ F2 coset 2 via (u, v) ↦ (-1 - u, -v):
  have h2_c1 : (∑ᶠ uv : ℤ × ℤ, if r3b uv = 1 then F2 uv else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r3b uv = 2 then F2 uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (fun uv h ↦ by
        have := congrArg Fin.val h; apply Fin.ext; dsimp [r3b] at this ⊢; omega)
      (fun uv h ↦ by
        have := congrArg Fin.val h; apply Fin.ext; dsimp [r3b] at this ⊢; omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      F2 F2 fun uv _ ↦ ?_
    dsimp [F2]
    have h1 := two_mul_qTri (-1 - uv.1)
    have h2 := two_mul_qTri uv.1
    have h3 := qSq_cast (-uv.2)
    have h4 := qSq_cast uv.2
    have htri : qTri (-1 - uv.1) = qTri uv.1 := by
      have : (-1 - uv.1) * (-1 - uv.1 + 1) = uv.1 * (uv.1 + 1) := by ring
      omega
    have hsq : qSq (-uv.2) = qSq uv.2 := by nlinarith
    rw [htri, hsq]
  -- 3. F1 coset 2 ↔ -(FF odd) (r - s odd, sign = -1):
  have h1_c2 : (∑ᶠ uv : ℤ × ℤ, if r3a uv = 2 then F1 uv else 0) =
      -(∑ᶠ rs : ℤ × ℤ, if ¬ (rs.1 - rs.2) % 2 = 0 then FF rs else 0) := by
    rw [← finsum_neg_distrib]
    symm
    have hneg_ite : (fun rs : ℤ × ℤ ↦ -(if ¬ (rs.1 - rs.2) % 2 = 0 then FF rs else 0)) =
        (fun rs : ℤ × ℤ ↦ if ¬ (rs.1 - rs.2) % 2 = 0 then -FF rs else 0) := by
      ext rs; split_ifs <;> simp
    rw [hneg_ite]
    refine finsum_pred_eq_finsum_pred
      (f := fun rs : ℤ × ℤ ↦ ((rs.2 - rs.1 - 1) / 2, (rs.1 + 5 * rs.2 - 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.2 - 5 * uv.1 - 2) / 3, (uv.2 + uv.1 + 1) / 3))
      (fun rs hrs ↦ by apply Fin.ext; dsimp [r3a]; omega)
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 + 2 * uv.2) % 3 = 2 := by
          have := congrArg Fin.val huv; dsimp [r3a] at this; omega
        dsimp; omega)
      (fun rs hrs ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 + 2 * uv.2) % 3 = 2 := by
          have := congrArg Fin.val huv; dsimp [r3a] at this; omega
        ext <;> dsimp <;> omega)
      (fun rs ↦ -FF rs) F1 fun rs hrs ↦ ?_
    dsimp [FF, F1]
    set u := (rs.2 - rs.1 - 1) / 2
    set v := (rs.1 + 5 * rs.2 - 1) / 2
    have h2u : 2 * u = rs.2 - rs.1 - 1 := by omega
    have h2v : 2 * v = rs.1 + 5 * rs.2 - 1 := by omega
    have h1 := two_mul_qTri u
    have h2 := qSq_cast v
    have h3 := two_mul_qPent rs.1
    have h4 := two_mul_qPent rs.2
    have hq : 10 * qTri u + qSq v + 1 = qPent rs.1 + 5 * qPent rs.2 := by
      have hpoly : 5 * ((2 * u) * (2 * u + 2)) + (2 * v) * (2 * v) + 4 =
          2 * (rs.1 * (3 * rs.1 - 1) + 5 * (rs.2 * (3 * rs.2 - 1))) := by
        rw [h2u, h2v]; ring
      nlinarith
    have hsgn : sAlt rs.1 * sAlt rs.2 = -1 := by
      rw [← sAlt_sub]
      have : (rs.1 - rs.2) % 2 = (1 : ℤ) % 2 := by omega
      rw [sAlt_eq_of_mod_two this, sAlt_one]
    rw [hq, hsgn]
    split_ifs <;> ring
  -- 4. F1 coset 1 ↔ F1 coset 2 via (u, v) ↦ (-1 - u, -v):
  have h1_c1 : (∑ᶠ uv : ℤ × ℤ, if r3a uv = 1 then F1 uv else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r3a uv = 2 then F1 uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
      (fun uv h ↦ by
        have := congrArg Fin.val h; apply Fin.ext; dsimp [r3a] at this ⊢; omega)
      (fun uv h ↦ by
        have := congrArg Fin.val h; apply Fin.ext; dsimp [r3a] at this ⊢; omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      (fun uv _ ↦ by ext <;> dsimp <;> omega)
      F1 F1 fun uv _ ↦ ?_
    dsimp [F1]
    have h1 := two_mul_qTri (-1 - uv.1)
    have h2 := two_mul_qTri uv.1
    have h3 := qSq_cast (-uv.2)
    have h4 := qSq_cast uv.2
    have htri : qTri (-1 - uv.1) = qTri uv.1 := by
      have : (-1 - uv.1) * (-1 - uv.1 + 1) = uv.1 * (uv.1 + 1) := by ring
      omega
    have hsq : qSq (-uv.2) = qSq uv.2 := by nlinarith
    rw [htri, hsq]
  -- 5. F2 coset 0 ↔ F1 coset 0 via (u, v) ↦ ((u - 2v - 1)/3, (2u + 1 + 5v)/3):
  have h0_eq : (∑ᶠ uv : ℤ × ℤ, if r3b uv = 0 then F2 uv else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r3a uv = 0 then F1 uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun uv : ℤ × ℤ ↦ ((uv.1 - 2 * uv.2 - 1) / 3, (2 * uv.1 + 1 + 5 * uv.2) / 3))
      (g := fun uv : ℤ × ℤ ↦ ((5 * uv.1 + 2 * uv.2 + 1) / 3, (-2 * uv.1 + uv.2 - 1) / 3))
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 - uv.2) % 3 = 0 := by
          have := congrArg Fin.val huv; dsimp [r3b] at this; omega
        apply Fin.ext; dsimp [r3a]; omega)
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 + 2 * uv.2) % 3 = 0 := by
          have := congrArg Fin.val huv; dsimp [r3a] at this; omega
        apply Fin.ext; dsimp [r3b]; omega)
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 - uv.2) % 3 = 0 := by
          have := congrArg Fin.val huv; dsimp [r3b] at this; omega
        ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (2 * uv.1 + 1 + 2 * uv.2) % 3 = 0 := by
          have := congrArg Fin.val huv; dsimp [r3a] at this; omega
        ext <;> dsimp <;> omega)
      F2 F1 fun uv huv ↦ ?_
    have hm : (2 * uv.1 + 1 - uv.2) % 3 = 0 := by
      have := congrArg Fin.val huv; dsimp [r3b] at this; omega
    dsimp [F1, F2]
    set u' := (uv.1 - 2 * uv.2 - 1) / 3
    set v' := (2 * uv.1 + 1 + 5 * uv.2) / 3
    have h3u : 3 * u' = uv.1 - 2 * uv.2 - 1 := by omega
    have h3v : 3 * v' = 2 * uv.1 + 1 + 5 * uv.2 := by omega
    have h1 := two_mul_qTri u'
    have h2 := qSq_cast v'
    have h3 := two_mul_qTri uv.1
    have h4 := qSq_cast uv.2
    have hq : 10 * qTri u' + qSq v' + 1 = 2 * qTri uv.1 + 5 * qSq uv.2 := by
      have hpoly : 5 * ((3 * u') * (3 * u' + 3)) + (3 * v') * (3 * v') + 9 =
          9 * (uv.1 * (uv.1 + 1) + 5 * (uv.2 * uv.2)) := by
        rw [h3u, h3v]; ring
      nlinarith
    rw [hq]
  rw [h1_c1, h2_c1, h1_c2, h2_c2, h0_eq]
  ring

/-- Catalog ID: LN_p237_id03
`G(x) H(-x) - G(-x) H(x) = 2 x ψ(x¹⁰) / f(-x²)` (cleared-denominator form over any commutative
ring `R`: `f(-x²) * (G(x) H(-x) - G(-x) H(x)) = 2 x ψ(x¹⁰)`). -/
theorem LN_p237_id03_cleared :
    eulerProdPow R 2 *
      (rogersG R * negSubst R (rogersH R) - negSubst R (rogersG R) * rogersH R) =
    (2 : R⟦X⟧) * (X * (ramanujanPsi R).expand 10 (by decide)) := by
  suffices hZ : eulerProdPow ℤ 2 *
      (rogersG ℤ * negSubst ℤ (rogersH ℤ) - negSubst ℤ (rogersG ℤ) * rogersH ℤ) =
      (2 : ℤ⟦X⟧) * (X * (ramanujanPsi ℤ).expand 10 (by decide)) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
      map_eulerProdPow, map_rogersG, map_rogersH, map_ramanujanPsi] using h
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set G4 := G1.expand 4 (by decide)
  set H4 := H1.expand 4 (by decide)
  set Gm4 := Gm.expand 4 (by decide)
  set Hm4 := Hm.expand 4 (by decide)
  set Rp := G1 * Hm + Gm * H1
  set Rm := G1 * Hm - Gm * H1
  set chi2 := (ramanujanChi ℤ).expand 2 (by decide)
  set f2 := eulerProdPow ℤ 2
  set phi1 := ramanujanPhi ℤ
  set phim := negSubst ℤ (ramanujanPhi ℤ)
  have eq1 : f2 * (G1 * G4 + X * H1 * H4) = phi1 := by
    have h := LN_p236_id02 ℤ
    rw [show G1 * G4 + X * H1 * H4 = G1 * G4 + X * (H1 * H4) by ring, h, LN_p236_id03_cleared]
  have eq2 : f2 * (Gm * G4 - X * Hm * H4) = phim := by
    have h := congrArg (negSubst ℤ) eq1
    have hf2 : negSubst ℤ f2 = f2 := by
      dsimp [f2]; rw [eulerProdPow_eq_expand ℤ (by decide)]
      exact negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    have hG4 : negSubst ℤ G4 = G4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hH4 : negSubst ℤ H4 = H4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    rw [map_mul, map_add, map_mul, map_mul, map_mul, hf2, hG4, hH4, negSubst_X] at h
    convert h using 2; ring
  have eq3 : Gm * Gm4 + X * Hm * Hm4 = chi2 := by
    simpa [mul_assoc] using LN_p237_id04 ℤ
  have eq4 : G1 * Gm4 - X * H1 * Hm4 = chi2 := by
    have h := congrArg (negSubst ℤ) eq3
    have hGm4 : negSubst ℤ Gm4 = Gm4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hHm4 : negSubst ℤ Hm4 = Hm4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hchi2 : negSubst ℤ chi2 = chi2 := negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    rw [map_add, map_mul, map_mul, map_mul, negSubst_negSubst, negSubst_negSubst,
      hGm4, hHm4, hchi2, negSubst_X] at h
    convert h using 1; ring
  have cramer1 : f2 * (Rp * G4) = Hm * phi1 + H1 * phim := by rw [← eq1, ← eq2]; dsimp [Rp]; ring
  have cramer2 : f2 * (Rp * (X * H4)) = Gm * phi1 - G1 * phim := by rw [← eq1, ← eq2]; dsimp [Rp]; ring
  have cramer3 : Rp * Gm4 = (H1 + Hm) * chi2 := by
    calc Rp * Gm4 = H1 * (Gm * Gm4 + X * Hm * Hm4) + Hm * (G1 * Gm4 - X * H1 * Hm4) := by
            dsimp [Rp]; ring
      _ = (H1 + Hm) * chi2 := by rw [eq3, eq4]; ring
  have cramer4 : Rp * (X * Hm4) = (G1 - Gm) * chi2 := by
    calc Rp * (X * Hm4) = G1 * (Gm * Gm4 + X * Hm * Hm4) - Gm * (G1 * Gm4 - X * H1 * Hm4) := by
            dsimp [Rp]; ring
      _ = (G1 - Gm) * chi2 := by rw [eq3, eq4]; ring
  -- Subtract the two Cramer products to get the linear contraction for Rm!
  have hsub : f2 * (Rp ^ 2 * (X * Rm.expand 4 (by decide))) =
      chi2 * (Rm * (phi1 + phim) + 2 * (G1 * H1 * phim - Gm * Hm * phi1)) := by
    have hRm4 : Rm.expand 4 (by decide) = G4 * Hm4 - Gm4 * H4 := by
      simp [Rm, G4, H4, Gm4, Hm4]
    rw [hRm4]
    calc f2 * (Rp ^ 2 * (X * (G4 * Hm4 - Gm4 * H4)))
        = (f2 * (Rp * G4)) * (Rp * (X * Hm4)) - (Rp * Gm4) * (f2 * (Rp * (X * H4))) := by ring
      _ = (Hm * phi1 + H1 * phim) * ((G1 - Gm) * chi2) -
            ((H1 + Hm) * chi2) * (Gm * phi1 - G1 * phim) := by
            rw [cramer1, cramer2, cramer3, cramer4]
      _ = chi2 * (Rm * (phi1 + phim) + 2 * (G1 * H1 * phim - Gm * Hm * phi1)) := by
            dsimp [Rm]; ring
  -- Rewrite Rp = 2 * ψ(q²) / f(-q²), i.e., f2 * Rp = 2 * ψ(q²):
  have hRp_psi2 : f2 * Rp = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have h1 := LN_p237_id01_cleared ℤ
    have h2 := LN_p237_id02_cleared ℤ
    have hchi2_u : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hchi2_u.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * (f2 * Rp)
        = f2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * Rp) := by ring
      _ = f2 * 2 := by rw [h1]
      _ = (2 : ℤ⟦X⟧) * f2 := by ring
      _ = (2 : ℤ⟦X⟧) * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := h2.symm
      _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (2 * (ramanujanPsi ℤ).expand 2 (by decide)) := by ring
  -- Rewrite phi1 + phim = 2 * φ(q⁴):
  have hphisum : phi1 + phim = 2 * (ramanujanPhi ℤ).expand 4 (by decide) := by
    have h : ramanujanPhi ℤ = (ramanujanPhi ℤ).expand 4 (by decide) +
        (2 : ℤ⟦X⟧) * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
      have h0 := ramanujanPhi_dissect_two ℤ
      conv_lhs => rw [h0]
      congr 1; ext d
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_smul, smul_eq_mul]
    have hneg := congrArg (negSubst ℤ) h
    have hphi4 : negSubst ℤ ((ramanujanPhi ℤ).expand 4 (by decide)) =
        (ramanujanPhi ℤ).expand 4 (by decide) := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hpsi8 : negSubst ℤ ((ramanujanPsi ℤ).expand 8 (by decide)) =
        (ramanujanPsi ℤ).expand 8 (by decide) := negSubst_expand_even ℤ (by decide) ⟨4, rfl⟩ _
    rw [map_add, hphi4, map_mul, map_ofNat, map_mul, negSubst_X, hpsi8] at hneg
    dsimp [phi1, phim]
    linear_combination h + hneg
  -- Rewrite f2 * (G1 * H1 * phim) = f(-q) * f(-q⁵) and f2 * (Gm * Hm * phi1) = f(q) * f(q⁵):
  have hGH1 : f2 * (G1 * H1 * phim) = eulerProd ℤ * eulerProdPow ℤ 5 := by
    have hmul : eulerProd ℤ * (f2 * (G1 * H1 * phim)) =
        eulerProd ℤ * (eulerProd ℤ * eulerProdPow ℤ 5) := by
      calc eulerProd ℤ * (f2 * (G1 * H1 * phim))
          = (G1 * H1 * eulerProd ℤ) * (phim * f2) := by ring
        _ = eulerProdPow ℤ 5 * (eulerProd ℤ) ^ 2 := by
              rw [rogersG_mul_rogersH_mul_eulerProd, negSubst_ramanujanPhi_mul_eulerProdPow_two]
        _ = eulerProd ℤ * (eulerProd ℤ * eulerProdPow ℤ 5) := by ring
    exact (isUnit_eulerProd ℤ).mul_left_cancel hmul
  have hGHm : f2 * (Gm * Hm * phi1) =
      negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5) := by
    have h := congrArg (negSubst ℤ) hGH1
    have hf2 : negSubst ℤ f2 = f2 := by
      dsimp [f2]; rw [eulerProdPow_eq_expand ℤ (by decide)]
      exact negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    rw [map_mul, map_mul, map_mul, map_mul, hf2, negSubst_negSubst] at h
    exact h
  -- Rewrite target T = 2 * X * ψ(q¹⁰) and show D = f2 * Rm - T satisfies the homogeneous contraction!
  set T : ℤ⟦X⟧ := 2 * (X * (ramanujanPsi ℤ).expand 10 (by decide))
  set D : ℤ⟦X⟧ := f2 * Rm - T
  -- First show the inhomogeneous identity from theta_psi2_phi5_identity minus its negSubst!
  have hinhom : T * (ramanujanPhi ℤ).expand 4 (by decide) +
      (eulerProd ℤ * eulerProdPow ℤ 5 -
        negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5)) =
      4 * (X ^ 5 * ((ramanujanPsi ℤ).expand 2 (by decide) *
        (ramanujanPsi ℤ).expand 40 (by decide))) := by
    have ht := theta_psi2_phi5_identity ℤ
    have htneg := congrArg (negSubst ℤ) ht
    have hpsi10 : negSubst ℤ ((ramanujanPsi ℤ).expand 10 (by decide)) =
        (ramanujanPsi ℤ).expand 10 (by decide) := negSubst_expand_even ℤ (by decide) ⟨5, rfl⟩ _
    have hpsi2 : negSubst ℤ ((ramanujanPsi ℤ).expand 2 (by decide)) =
        (ramanujanPsi ℤ).expand 2 (by decide) := negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    rw [map_add, map_mul, map_mul, map_mul, map_mul, negSubst_X, hpsi10, hpsi2] at htneg
    have hphi5diff : (ramanujanPhi ℤ).expand 5 (by decide) -
        negSubst ℤ ((ramanujanPhi ℤ).expand 5 (by decide)) =
        4 * (X ^ 5 * (ramanujanPsi ℤ).expand 40 (by decide)) := by
      have h : ramanujanPhi ℤ - negSubst ℤ (ramanujanPhi ℤ) =
          4 * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
        have h0 : ramanujanPhi ℤ = (ramanujanPhi ℤ).expand 4 (by decide) +
            (2 : ℤ⟦X⟧) * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
          conv_lhs => rw [ramanujanPhi_dissect_two ℤ]
          congr 1; ext d
          rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_smul, smul_eq_mul]
        have hneg := congrArg (negSubst ℤ) h0
        have hphi4 : negSubst ℤ ((ramanujanPhi ℤ).expand 4 (by decide)) =
            (ramanujanPhi ℤ).expand 4 (by decide) := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
        have hpsi8 : negSubst ℤ ((ramanujanPsi ℤ).expand 8 (by decide)) =
            (ramanujanPsi ℤ).expand 8 (by decide) := negSubst_expand_even ℤ (by decide) ⟨4, rfl⟩ _
        rw [map_add, hphi4, map_mul, map_ofNat, map_mul, negSubst_X, hpsi8] at hneg
        linear_combination h0 - hneg
      have h5 := congrArg (PowerSeries.expand 5 (by decide)) h
      rw [map_sub, map_mul, map_ofNat, map_mul, PowerSeries.expand_X,
        expand_expand_eq ℤ (m := 8) (n := 5) (by decide) (by decide),
        ← negSubst_expand_odd ℤ (k := 5) (by decide) ⟨2, rfl⟩] at h5
      simpa using h5
    have hdiff := congrArg₂ (· - ·) ht htneg
    calc T * (ramanujanPhi ℤ).expand 4 (by decide) +
          (eulerProd ℤ * eulerProdPow ℤ 5 -
            negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5))
        = X * (ramanujanPsi ℤ).expand 10 (by decide) * (phi1 + phim) +
            (eulerProd ℤ * eulerProdPow ℤ 5 -
              negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5)) := by
            rw [hphisum]; dsimp [T]; ring
      _ = (X * (ramanujanPsi ℤ).expand 10 (by decide) * ramanujanPhi ℤ +
            eulerProd ℤ * eulerProdPow ℤ 5) -
            (-X * (ramanujanPsi ℤ).expand 10 (by decide) * negSubst ℤ (ramanujanPhi ℤ) +
              negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5)) := by
            dsimp [phi1, phim]; ring
      _ = (ramanujanPsi ℤ).expand 2 (by decide) * (ramanujanPhi ℤ).expand 5 (by decide) -
            (ramanujanPsi ℤ).expand 2 (by decide) *
              negSubst ℤ ((ramanujanPhi ℤ).expand 5 (by decide)) := hdiff
      _ = (ramanujanPsi ℤ).expand 2 (by decide) *
            ((ramanujanPhi ℤ).expand 5 (by decide) -
              negSubst ℤ ((ramanujanPhi ℤ).expand 5 (by decide))) := by ring
      _ = 4 * (X ^ 5 * ((ramanujanPsi ℤ).expand 2 (by decide) *
            (ramanujanPsi ℤ).expand 40 (by decide))) := by rw [hphi5diff]; ring
  -- Also relate chi2 * f(-q⁸) = ψ(q²) and T.expand 4 = 2 * X^4 * ψ(q^40):
  have hchi2_f8 : chi2 * eulerProdPow ℤ 8 = (ramanujanPsi ℤ).expand 2 (by decide) := by
    have h1 : chi2 * f2 * eulerProdPow ℤ 8 = (eulerProdPow ℤ 4) ^ 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide))
        (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ)
      rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
        expand_eulerProdPow ℤ (by decide) (by decide),
        expand_eulerProdPow ℤ (by decide) (by decide)] at h
      exact h
    have h2 : f2 * (ramanujanPsi ℤ).expand 2 (by decide) = (eulerProdPow ℤ 4) ^ 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
      rw [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
        expand_eulerProdPow ℤ (by decide) (by decide)] at h
      exact h
    exact (isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul_left_cancel (by
      calc f2 * (chi2 * eulerProdPow ℤ 8) = chi2 * f2 * eulerProdPow ℤ 8 := by ring
        _ = (eulerProdPow ℤ 4) ^ 2 := h1
        _ = f2 * (ramanujanPsi ℤ).expand 2 (by decide) := h2.symm)
  have hT4 : T.expand 4 (by decide) = 2 * (X ^ 4 * (ramanujanPsi ℤ).expand 40 (by decide)) := by
    dsimp [T]
    rw [map_mul, map_ofNat, map_mul, PowerSeries.expand_X,
      expand_expand_eq ℤ (m := 10) (n := 4) (by decide) (by decide)]
  -- Now assemble the exact contraction for D = f2 * Rm - T!
  have hD_contr : (chi2 * eulerProdPow ℤ 8 * (ramanujanPhi ℤ).expand 4 (by decide)) * D =
      (((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 * 2) * X ^ 1 * D.expand 4 (by decide) := by
    -- Multiply hsub by f2^2 * f8!
    have h1 : eulerProdPow ℤ 8 * (f2 * Rp) ^ 2 * (X * Rm.expand 4 (by decide)) =
        chi2 * eulerProdPow ℤ 8 *
          (2 * (f2 * Rm * (ramanujanPhi ℤ).expand 4 (by decide) +
            (eulerProd ℤ * eulerProdPow ℤ 5 -
              negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5)))) := by
      calc eulerProdPow ℤ 8 * (f2 * Rp) ^ 2 * (X * Rm.expand 4 (by decide))
          = f2 * eulerProdPow ℤ 8 * (f2 * (Rp ^ 2 * (X * Rm.expand 4 (by decide)))) := by ring
        _ = f2 * eulerProdPow ℤ 8 *
              (chi2 * (Rm * (phi1 + phim) + 2 * (G1 * H1 * phim - Gm * Hm * phi1))) := by
              rw [hsub]
        _ = chi2 * eulerProdPow ℤ 8 *
              (f2 * Rm * (2 * (ramanujanPhi ℤ).expand 4 (by decide)) +
                2 * (f2 * (G1 * H1 * phim) - f2 * (Gm * Hm * phi1))) := by
              rw [hphisum]; ring
        _ = chi2 * eulerProdPow ℤ 8 *
              (2 * (f2 * Rm * (ramanujanPhi ℤ).expand 4 (by decide) +
                (eulerProd ℤ * eulerProdPow ℤ 5 -
                  negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5)))) := by
              rw [hGH1, hGHm]; ring
    have hD4 : D.expand 4 (by decide) = eulerProdPow ℤ 8 * Rm.expand 4 (by decide) -
        T.expand 4 (by decide) := by
      dsimp [D, f2]
      rw [map_sub, map_mul, expand_eulerProdPow ℤ (by decide) (by decide)]
    have h2eq : (2 : ℤ⟦X⟧) * ((chi2 * eulerProdPow ℤ 8 * (ramanujanPhi ℤ).expand 4 (by decide)) * D) =
        (2 : ℤ⟦X⟧) * ((((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 * 2) * X ^ 1 *
          D.expand 4 (by decide)) := by
      calc (2 : ℤ⟦X⟧) * ((chi2 * eulerProdPow ℤ 8 * (ramanujanPhi ℤ).expand 4 (by decide)) * D)
          = chi2 * eulerProdPow ℤ 8 *
              (2 * (f2 * Rm * (ramanujanPhi ℤ).expand 4 (by decide) +
                (eulerProd ℤ * eulerProdPow ℤ 5 -
                  negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5)))) -
              2 * (chi2 * eulerProdPow ℤ 8) *
                (T * (ramanujanPhi ℤ).expand 4 (by decide) +
                  (eulerProd ℤ * eulerProdPow ℤ 5 -
                    negSubst ℤ (eulerProd ℤ) * negSubst ℤ (eulerProdPow ℤ 5))) := by
              dsimp [D]; ring
        _ = eulerProdPow ℤ 8 * (f2 * Rp) ^ 2 * (X * Rm.expand 4 (by decide)) -
              2 * (ramanujanPsi ℤ).expand 2 (by decide) *
                (4 * (X ^ 5 * ((ramanujanPsi ℤ).expand 2 (by decide) *
                  (ramanujanPsi ℤ).expand 40 (by decide)))) := by
              rw [← h1, hchi2_f8, hinhom]
        _ = eulerProdPow ℤ 8 * (2 * (ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 *
              (X * Rm.expand 4 (by decide)) -
              4 * ((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 *
                (X * (2 * (X ^ 4 * (ramanujanPsi ℤ).expand 40 (by decide)))) := by
              rw [hRp_psi2]; ring
        _ = (2 : ℤ⟦X⟧) * ((((ramanujanPsi ℤ).expand 2 (by decide)) ^ 2 * 2) * X ^ 1 *
              D.expand 4 (by decide)) := by
              rw [hD4, hT4, pow_one]; ring
    ext n
    have hn := congrArg (PowerSeries.coeff n) h2eq
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hn
  have hu : IsUnit (chi2 * eulerProdPow ℤ 8 * (ramanujanPhi ℤ).expand 4 (by decide)) :=
    (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_ramanujanChi ℤ)).mul
      (isUnit_eulerProdPow ℤ (by decide))).mul
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_ramanujanPhi ℤ))
  have hD0 : D = 0 :=
    eq_zero_of_unit_mul_eq_mul_X_pow_mul_expand (by decide) (by decide) hu hD_contr
  exact sub_eq_zero.mp hD0

/-- Catalog ID: LN_p237_id03
`G(x) H(-x) - G(-x) H(x) = 2 x ψ(x¹⁰) / f(-x²)` over any field `K`. -/
theorem LN_p237_id03 {K : Type*} [Field K] :
    rogersG K * negSubst K (rogersH K) - negSubst K (rogersG K) * rogersH K =
      (2 : K⟦X⟧) * (X * (ramanujanPsi K).expand 10 (by decide)) * (eulerProdPow K 2)⁻¹ :=
  eq_mul_inv_of_mul_eq (isUnit_eulerProdPow K (by decide)) (by
    rw [mul_comm]; exact LN_p237_id03_cleared K)

/-- Catalog ID: LN_p236_id04
`G(x) G(x⁴) - x H(x) H(x⁴) = φ(x⁵) / f(-x²)` (cleared-denominator form over any commutative
ring `R`: `f(-x²) * (G(x) G(x⁴) - x H(x) H(x⁴)) = φ(x⁵)`). -/
theorem LN_p236_id04_cleared :
    eulerProdPow R 2 *
      (rogersG R * (rogersG R).expand 4 (by decide) -
        X * (rogersH R * (rogersH R).expand 4 (by decide))) =
    (ramanujanPhi R).expand 5 (by decide) := by
  suffices hZ : eulerProdPow ℤ 2 *
      (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) -
        X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) =
      (ramanujanPhi ℤ).expand 5 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_expand, map_eulerProdPow, map_rogersG,
      map_rogersH, map_ramanujanPhi] using h
  -- Direct Cramer identity from LN_p236_id02, LN_p237_id01, LN_p237_id03, and theta_psi2_phi5_identity!
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set G4 := G1.expand 4 (by decide)
  set H4 := H1.expand 4 (by decide)
  set Rp := G1 * Hm + Gm * H1
  set Rm := G1 * Hm - Gm * H1
  set f2 := eulerProdPow ℤ 2
  set phi1 := ramanujanPhi ℤ
  set phim := negSubst ℤ (ramanujanPhi ℤ)
  have eq1 : f2 * (G1 * G4 + X * H1 * H4) = phi1 := by
    have h := LN_p236_id02 ℤ
    rw [show G1 * G4 + X * H1 * H4 = G1 * G4 + X * (H1 * H4) by ring, h, LN_p236_id03_cleared]
  have eq2 : f2 * (Gm * G4 - X * Hm * H4) = phim := by
    have h := congrArg (negSubst ℤ) eq1
    have hf2 : negSubst ℤ f2 = f2 := by
      dsimp [f2]; rw [eulerProdPow_eq_expand ℤ (by decide)]
      exact negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩ _
    have hG4 : negSubst ℤ G4 = G4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    have hH4 : negSubst ℤ H4 = H4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
    rw [map_mul, map_add, map_mul, map_mul, map_mul, hf2, hG4, hH4, negSubst_X] at h
    convert h using 2; ring
  have hcramer : f2 * (Rp * (G1 * G4 - X * (H1 * H4))) =
      Rm * phi1 + 2 * (G1 * H1 * phim) := by
    calc f2 * (Rp * (G1 * G4 - X * (H1 * H4)))
        = Rm * (f2 * (G1 * G4 + X * H1 * H4)) + 2 * G1 * H1 * (f2 * (Gm * G4 - X * Hm * H4)) := by
            dsimp [Rp, Rm]; ring
      _ = Rm * phi1 + 2 * (G1 * H1 * phim) := by rw [eq1, eq2]; ring
  have hRp_psi2 : f2 * Rp = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have h1 := LN_p237_id01_cleared ℤ
    have h2 := LN_p237_id02_cleared ℤ
    have hchi2_u : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hchi2_u.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * (f2 * Rp)
        = f2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * Rp) := by ring
      _ = f2 * 2 := by rw [h1]
      _ = (2 : ℤ⟦X⟧) * f2 := by ring
      _ = (2 : ℤ⟦X⟧) * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := h2.symm
      _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (2 * (ramanujanPsi ℤ).expand 2 (by decide)) := by ring
  have hGH1 : f2 * (G1 * H1 * phim) = eulerProd ℤ * eulerProdPow ℤ 5 := by
    have hmul : eulerProd ℤ * (f2 * (G1 * H1 * phim)) =
        eulerProd ℤ * (eulerProd ℤ * eulerProdPow ℤ 5) := by
      calc eulerProd ℤ * (f2 * (G1 * H1 * phim))
          = (G1 * H1 * eulerProd ℤ) * (phim * f2) := by ring
        _ = eulerProdPow ℤ 5 * (eulerProd ℤ) ^ 2 := by
              rw [rogersG_mul_rogersH_mul_eulerProd, negSubst_ramanujanPhi_mul_eulerProdPow_two]
        _ = eulerProd ℤ * (eulerProd ℤ * eulerProdPow ℤ 5) := by ring
    exact (isUnit_eulerProd ℤ).mul_left_cancel hmul
  have h2eq : (2 : ℤ⟦X⟧) * ((ramanujanPsi ℤ).expand 2 (by decide) *
      (f2 * (G1 * G4 - X * (H1 * H4)))) =
      (2 : ℤ⟦X⟧) * ((ramanujanPsi ℤ).expand 2 (by decide) * (ramanujanPhi ℤ).expand 5 (by decide)) := by
    calc (2 : ℤ⟦X⟧) * ((ramanujanPsi ℤ).expand 2 (by decide) * (f2 * (G1 * G4 - X * (H1 * H4))))
        = (2 * (ramanujanPsi ℤ).expand 2 (by decide)) * (f2 * (G1 * G4 - X * (H1 * H4))) := by ring
      _ = f2 * (f2 * (Rp * (G1 * G4 - X * (H1 * H4)))) := by rw [← hRp_psi2]; ring
      _ = f2 * (Rm * phi1 + 2 * (G1 * H1 * phim)) := by rw [hcramer]
      _ = (f2 * Rm) * phi1 + 2 * (f2 * (G1 * H1 * phim)) := by ring
      _ = (2 * (X * (ramanujanPsi ℤ).expand 10 (by decide))) * phi1 +
            2 * (eulerProd ℤ * eulerProdPow ℤ 5) := by rw [LN_p237_id03_cleared ℤ, hGH1]
      _ = 2 * (X * (ramanujanPsi ℤ).expand 10 (by decide) * ramanujanPhi ℤ +
            eulerProd ℤ * eulerProdPow ℤ 5) := by dsimp [phi1]; ring
      _ = (2 : ℤ⟦X⟧) * ((ramanujanPsi ℤ).expand 2 (by decide) *
            (ramanujanPhi ℤ).expand 5 (by decide)) := by rw [theta_psi2_phi5_identity ℤ]
  have hcancel2 : (ramanujanPsi ℤ).expand 2 (by decide) * (f2 * (G1 * G4 - X * (H1 * H4))) =
      (ramanujanPsi ℤ).expand 2 (by decide) * (ramanujanPhi ℤ).expand 5 (by decide) := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) h2eq
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hn
  exact ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_ramanujanPsi ℤ)).mul_left_cancel hcancel2

/-- Catalog ID: LN_p236_id04
`G(x) G(x⁴) - x H(x) H(x⁴) = φ(x⁵) / f(-x²)` over any field `K`. -/
theorem LN_p236_id04 {K : Type*} [Field K] :
    rogersG K * (rogersG K).expand 4 (by decide) -
      X * (rogersH K * (rogersH K).expand 4 (by decide)) =
    (ramanujanPhi K).expand 5 (by decide) * (eulerProdPow K 2)⁻¹ :=
  eq_mul_inv_of_mul_eq (isUnit_eulerProdPow K (by decide)) (by
    rw [mul_comm]; exact LN_p236_id04_cleared K)

end WatsonBatch1

/-! ### Part 6: 5-Dissection of `f(-q)` and `LN_p236_id01` -/

section WatsonId01

/-- Helper exponents for the 5-dissection of `f(-q)`. -/
private def qD50_0 (k : ℤ) : ℕ := (k * (15 * k - 1) / 2).toNat
private def qD50_1 (k : ℤ) : ℕ := ((15 * k * k + 11 * k + 2) / 2).toNat
private def qD52_0 (k : ℤ) : ℕ := ((15 * k * k - 7 * k) / 2).toNat
private def qD52_1 (k : ℤ) : ℕ := ((15 * k * k + 17 * k + 4) / 2).toNat

private lemma two_mul_qD50_0 (k : ℤ) : (2 : ℤ) * (qD50_0 k : ℤ) = k * (15 * k - 1) := by
  unfold qD50_0
  have hnn : 0 ≤ k * (15 * k - 1) := by
    rcases le_or_gt 0 k with hk | hk
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have : 1 ≤ k := by omega
        nlinarith
    · nlinarith
  have hev : (2 : ℤ) ∣ k * (15 * k - 1) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (15 * (t + t) - 1), by ring⟩
    · exact ⟨(2 * t + 1) * (15 * t + 7), by ring⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  exact Int.mul_ediv_cancel' hev

private lemma two_mul_qD50_1 (k : ℤ) : (2 : ℤ) * (qD50_1 k : ℤ) = 15 * k * k + 11 * k + 2 := by
  unfold qD50_1
  have hnn : 0 ≤ 15 * k * k + 11 * k + 2 := by
    rcases le_or_gt 0 k with hk | hk
    · nlinarith
    · have : k ≤ -1 := by omega
      nlinarith
  have hev : (2 : ℤ) ∣ (15 * k * k + 11 * k + 2) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨30 * t * t + 11 * t + 1, by ring⟩
    · exact ⟨30 * t * t + 41 * t + 14, by ring⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  exact Int.mul_ediv_cancel' hev

private lemma two_mul_qD52_0 (k : ℤ) : (2 : ℤ) * (qD52_0 k : ℤ) = 15 * k * k - 7 * k := by
  unfold qD52_0
  have hnn : 0 ≤ 15 * k * k - 7 * k := by
    rcases le_or_gt 0 k with hk | hk
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have : 1 ≤ k := by omega
        nlinarith
    · nlinarith
  have hev : (2 : ℤ) ∣ (15 * k * k - 7 * k) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨30 * t * t - 7 * t, by ring⟩
    · exact ⟨30 * t * t + 23 * t + 4, by ring⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  exact Int.mul_ediv_cancel' hev

private lemma two_mul_qD52_1 (k : ℤ) : (2 : ℤ) * (qD52_1 k : ℤ) = 15 * k * k + 17 * k + 4 := by
  unfold qD52_1
  have hnn : 0 ≤ 15 * k * k + 17 * k + 4 := by
    rcases le_or_gt 0 k with hk | hk
    · nlinarith
    · have : k ≤ -1 := by omega
      nlinarith
  have hev : (2 : ℤ) ∣ (15 * k * k + 17 * k + 4) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨30 * t * t + 17 * t + 2, by ring⟩
    · exact ⟨30 * t * t + 47 * t + 18, by ring⟩
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num))]
  exact Int.mul_ediv_cancel' hev

private lemma bound_qD50_0 (k : ℤ) : k.natAbs ≤ qD50_0 k + 1 := by
  have h := two_mul_qD50_0 k; zify
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]; nlinarith
  · rw [abs_of_neg hk]; nlinarith

private lemma bound_qD50_1 (k : ℤ) : k.natAbs ≤ qD50_1 k + 1 := by
  have h := two_mul_qD50_1 k; zify
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]; nlinarith
  · rw [abs_of_neg hk]; nlinarith

private lemma bound_qD52_0 (k : ℤ) : k.natAbs ≤ qD52_0 k + 1 := by
  have h := two_mul_qD52_0 k; zify
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]; nlinarith
  · rw [abs_of_neg hk]; nlinarith

private lemma bound_qD52_1 (k : ℤ) : k.natAbs ≤ qD52_1 k + 1 := by
  have h := two_mul_qD52_1 k; zify
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]; nlinarith
  · rw [abs_of_neg hk]; nlinarith

private lemma dissect5_eulerProd_zero :
    dissect 5 0 (eulerProd ℤ) = theta1D qD50_0 sAlt + theta1D qD50_1 sAlt := by
  rw [eulerProd_eq_theta1D]
  ext d
  rw [coeff_dissect, map_add, coeff_theta1D_eq_finsum bound_qPent,
    coeff_theta1D_eq_finsum bound_qD50_0, coeff_theta1D_eq_finsum bound_qD50_1]
  set F : ℤ → ℤ := fun m ↦ if qPent m = 5 * d + 0 then sAlt m else 0
  have hFfin : F.support.Finite := theta1D_support_finite bound_qPent sAlt (5 * d + 0)
  let r5 : ℤ → Fin 5 := fun m ↦ ⟨(m % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hFfin, Fin.sum_univ_five]
  have hc0 : (∑ᶠ m : ℤ, if r5 m = 0 then F m else 0) =
      ∑ᶠ k : ℤ, if qD50_0 k = d then sAlt k else 0 := by
    symm
    refine finsum_eq_finsum_pred (f := fun k : ℤ ↦ 5 * k) (g := fun m : ℤ ↦ m / 5)
      (fun k ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun k ↦ by omega)
      (fun m hm ↦ by have := congrArg Fin.val hm; dsimp [r5] at this; omega)
      _ _ fun k ↦ ?_
    dsimp [F]
    have h1 := two_mul_qPent (5 * k)
    have h2 := two_mul_qD50_0 k
    have hq : qPent (5 * k) = 5 * qD50_0 k := by
      have : (5 * k) * (3 * (5 * k) - 1) = 5 * (k * (15 * k - 1)) := by ring
      omega
    have hs : sAlt (5 * k) = sAlt k := sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]; simp
  have hc2 : (∑ᶠ m : ℤ, if r5 m = 2 then F m else 0) =
      ∑ᶠ k : ℤ, if qD50_1 k = d then sAlt k else 0 := by
    symm
    refine finsum_eq_finsum_pred (f := fun k : ℤ ↦ 5 * k + 2) (g := fun m : ℤ ↦ (m - 2) / 5)
      (fun k ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun k ↦ by omega)
      (fun m hm ↦ by have := congrArg Fin.val hm; dsimp [r5] at this; omega)
      _ _ fun k ↦ ?_
    dsimp [F]
    have h1 := two_mul_qPent (5 * k + 2)
    have h2 := two_mul_qD50_1 k
    have hq : qPent (5 * k + 2) = 5 * qD50_1 k := by
      have : (5 * k + 2) * (3 * (5 * k + 2) - 1) = 5 * (15 * k * k + 11 * k + 2) := by ring
      omega
    have hs : sAlt (5 * k + 2) = sAlt k := sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]; simp
  have hc_zero : ∀ c : Fin 5, c = 1 ∨ c = 3 ∨ c = 4 →
      (∑ᶠ m : ℤ, if r5 m = c then F m else 0) = 0 := by
    intro c hc
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    by_cases hm : r5 m = c
    · rw [ite_eq_left hm]; dsimp [F]
      refine ite_eq_right fun hq ↦ ?_
      have h1 := two_mul_qPent m
      have hm5 : m % 5 = 1 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
        have := congrArg Fin.val hm; dsimp [r5] at this
        rcases hc with rfl | rfl | rfl <;> dsimp at this <;> omega
      have hmod : (m * (3 * m - 1)) % 5 ≠ 0 := by
        set r := m % 5
        have hm_eq : m = 5 * (m / 5) + r := by omega
        have hpoly : m * (3 * m - 1) = r * (3 * r - 1) + 5 * ((m / 5) * (15 * (m / 5) + 6 * r - 1)) := by
          conv_lhs => rw [hm_eq]
          ring
        rw [hpoly, Int.add_mul_emod_self_left]
        rcases hm5 with h | h | h <;> rw [h] <;> norm_num
      omega
    · exact ite_eq_right hm
  rw [hc0, hc2, hc_zero 1 (Or.inl rfl), hc_zero 3 (Or.inr (Or.inl rfl)),
    hc_zero 4 (Or.inr (Or.inr rfl))]
  ring

private lemma dissect5_eulerProd_one :
    dissect 5 1 (eulerProd ℤ) = -eulerProdPow ℤ 5 := by
  rw [eulerProdPow_eq_expand ℤ (by decide), eulerProd_eq_theta1D, expand_theta1D bound_qPent]
  have hQ5P := bound_mul bound_qPent (k := 5) (by decide)
  ext d
  rw [coeff_dissect, map_neg, coeff_theta1D_eq_finsum bound_qPent,
    coeff_theta1D_eq_finsum hQ5P, ← finsum_neg_distrib]
  set F : ℤ → ℤ := fun m ↦ if qPent m = 5 * d + 1 then sAlt m else 0
  have hFfin : F.support.Finite := theta1D_support_finite bound_qPent sAlt (5 * d + 1)
  let r5 : ℤ → Fin 5 := fun m ↦ ⟨(m % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hFfin, Fin.sum_univ_five]
  have hc1 : (∑ᶠ m : ℤ, if r5 m = 1 then F m else 0) =
      ∑ᶠ k : ℤ, -(if 5 * qPent k = d then sAlt k else 0) := by
    symm
    refine finsum_eq_finsum_pred (f := fun k : ℤ ↦ -5 * k + 1) (g := fun m : ℤ ↦ (1 - m) / 5)
      (fun k ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun k ↦ by omega)
      (fun m hm ↦ by have := congrArg Fin.val hm; dsimp [r5] at this; omega)
      _ _ fun k ↦ ?_
    dsimp [F]
    have h1 := two_mul_qPent (-5 * k + 1)
    have h2 := two_mul_qPent k
    have hq : qPent (-5 * k + 1) = 25 * qPent k + 1 := by
      have : (-5 * k + 1) * (3 * (-5 * k + 1) - 1) = 25 * (k * (3 * k - 1)) + 2 := by ring
      omega
    have hs : sAlt (-5 * k + 1) = -sAlt k := sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    by_cases hcond : 5 * qPent k = d
    · rw [ite_eq_left (by omega : 25 * qPent k + 1 = 5 * d + 1), ite_eq_left hcond]
    · rw [ite_eq_right (by omega : 25 * qPent k + 1 ≠ 5 * d + 1), ite_eq_right hcond, neg_zero]
  have hc_zero : ∀ c : Fin 5, c ≠ 1 →
      (∑ᶠ m : ℤ, if r5 m = c then F m else 0) = 0 := by
    intro c hc
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    by_cases hm : r5 m = c
    · rw [ite_eq_left hm]; dsimp [F]
      refine ite_eq_right fun hq ↦ ?_
      have h1 := two_mul_qPent m
      have hm5 : m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
        have := congrArg Fin.val hm; dsimp [r5] at this
        have hne : c.val ≠ 1 := fun h ↦ hc (Fin.ext h)
        omega
      have hmod : (m * (3 * m - 1)) % 5 ≠ 2 := by
        set r := m % 5
        have hm_eq : m = 5 * (m / 5) + r := by omega
        have hpoly : m * (3 * m - 1) = r * (3 * r - 1) + 5 * ((m / 5) * (15 * (m / 5) + 6 * r - 1)) := by
          conv_lhs => rw [hm_eq]
          ring
        rw [hpoly, Int.add_mul_emod_self_left]
        rcases hm5 with h | h | h | h <;> rw [h] <;> norm_num
      omega
    · exact ite_eq_right hm
  rw [hc1, hc_zero 0 (by decide), hc_zero 2 (by decide), hc_zero 3 (by decide), hc_zero 4 (by decide)]
  ring

private lemma dissect5_eulerProd_two :
    dissect 5 2 (eulerProd ℤ) = -(theta1D qD52_0 sAlt + theta1D qD52_1 sAlt) := by
  rw [eulerProd_eq_theta1D]
  ext d
  rw [coeff_dissect, map_neg, map_add, coeff_theta1D_eq_finsum bound_qPent,
    coeff_theta1D_eq_finsum bound_qD52_0, coeff_theta1D_eq_finsum bound_qD52_1]
  set F : ℤ → ℤ := fun m ↦ if qPent m = 5 * d + 2 then sAlt m else 0
  have hFfin : F.support.Finite := theta1D_support_finite bound_qPent sAlt (5 * d + 2)
  let r5 : ℤ → Fin 5 := fun m ↦ ⟨(m % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hFfin, Fin.sum_univ_five]
  have hc4 : (∑ᶠ m : ℤ, if r5 m = 4 then F m else 0) =
      -(∑ᶠ k : ℤ, if qD52_0 k = d then sAlt k else 0) := by
    rw [← finsum_neg_distrib]
    symm
    refine finsum_eq_finsum_pred (f := fun k : ℤ ↦ 5 * k - 1) (g := fun m : ℤ ↦ (m + 1) / 5)
      (fun k ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun k ↦ by omega)
      (fun m hm ↦ by have := congrArg Fin.val hm; dsimp [r5] at this; omega)
      _ _ fun k ↦ ?_
    dsimp [F]
    have h1 := two_mul_qPent (5 * k - 1)
    have h2 := two_mul_qD52_0 k
    have hq : qPent (5 * k - 1) = 5 * qD52_0 k + 2 := by
      have : (5 * k - 1) * (3 * (5 * k - 1) - 1) = 5 * (15 * k * k - 7 * k) + 4 := by ring
      omega
    have hs : sAlt (5 * k - 1) = -sAlt k := sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    by_cases hcond : qD52_0 k = d
    · rw [ite_eq_left (by omega : 5 * qD52_0 k + 2 = 5 * d + 2), ite_eq_left hcond]
    · rw [ite_eq_right (by omega : 5 * qD52_0 k + 2 ≠ 5 * d + 2), ite_eq_right hcond, neg_zero]
  have hc3 : (∑ᶠ m : ℤ, if r5 m = 3 then F m else 0) =
      -(∑ᶠ k : ℤ, if qD52_1 k = d then sAlt k else 0) := by
    rw [← finsum_neg_distrib]
    symm
    refine finsum_eq_finsum_pred (f := fun k : ℤ ↦ 5 * k + 3) (g := fun m : ℤ ↦ (m - 3) / 5)
      (fun k ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun k ↦ by omega)
      (fun m hm ↦ by have := congrArg Fin.val hm; dsimp [r5] at this; omega)
      _ _ fun k ↦ ?_
    dsimp [F]
    have h1 := two_mul_qPent (5 * k + 3)
    have h2 := two_mul_qD52_1 k
    have hq : qPent (5 * k + 3) = 5 * qD52_1 k + 2 := by
      have : (5 * k + 3) * (3 * (5 * k + 3) - 1) = 5 * (15 * k * k + 17 * k + 4) + 4 := by ring
      omega
    have hs : sAlt (5 * k + 3) = -sAlt k := sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    by_cases hcond : qD52_1 k = d
    · rw [ite_eq_left (by omega : 5 * qD52_1 k + 2 = 5 * d + 2), ite_eq_left hcond]
    · rw [ite_eq_right (by omega : 5 * qD52_1 k + 2 ≠ 5 * d + 2), ite_eq_right hcond, neg_zero]
  have hc_zero : ∀ c : Fin 5, c = 0 ∨ c = 1 ∨ c = 2 →
      (∑ᶠ m : ℤ, if r5 m = c then F m else 0) = 0 := by
    intro c hc
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    by_cases hm : r5 m = c
    · rw [ite_eq_left hm]; dsimp [F]
      refine ite_eq_right fun hq ↦ ?_
      have h1 := two_mul_qPent m
      have hm5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 := by
        have := congrArg Fin.val hm; dsimp [r5] at this
        rcases hc with rfl | rfl | rfl <;> dsimp at this <;> omega
      have hmod : (m * (3 * m - 1)) % 5 ≠ 4 := by
        set r := m % 5
        have hm_eq : m = 5 * (m / 5) + r := by omega
        have hpoly : m * (3 * m - 1) = r * (3 * r - 1) + 5 * ((m / 5) * (15 * (m / 5) + 6 * r - 1)) := by
          conv_lhs => rw [hm_eq]
          ring
        rw [hpoly, Int.add_mul_emod_self_left]
        rcases hm5 with h | h | h <;> rw [h] <;> norm_num
      omega
    · exact ite_eq_right hm
  rw [hc4, hc3, hc_zero 0 (Or.inl rfl), hc_zero 1 (Or.inr (Or.inl rfl)),
    hc_zero 2 (Or.inr (Or.inr rfl))]
  ring

private lemma dissect5_eulerProd_three_four (r : ℕ) (hr : r = 3 ∨ r = 4) :
    dissect 5 r (eulerProd ℤ) = 0 := by
  rw [eulerProd_eq_theta1D]
  ext d
  rw [coeff_dissect, map_zero, coeff_theta1D_eq_finsum bound_qPent]
  refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
  refine ite_eq_right fun hq ↦ ?_
  have h1 := two_mul_qPent m
  have hmod : (m * (3 * m - 1)) % 5 = 0 ∨ (m * (3 * m - 1)) % 5 = 2 ∨ (m * (3 * m - 1)) % 5 = 4 := by
    set s := m % 5
    have hm_eq : m = 5 * (m / 5) + s := by omega
    have hpoly : m * (3 * m - 1) = s * (3 * s - 1) + 5 * ((m / 5) * (15 * (m / 5) + 6 * s - 1)) := by
      conv_lhs => rw [hm_eq]
      ring
    rw [hpoly, Int.add_mul_emod_self_left]
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases this with h | h | h | h | h <;> rw [h] <;> norm_num
  rcases hr with rfl | rfl <;> omega

private lemma dissect5_zero_mul_rogersH :
    dissect 5 0 (eulerProd ℤ) * rogersH ℤ = eulerProdPow ℤ 5 * rogersG ℤ := by
  suffices h : dissect 5 0 (eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ) =
      eulerProdPow ℤ 5 * (rogersG ℤ * eulerProd ℤ) by
    exact (isUnit_eulerProd ℤ).mul_right_cancel (by
      calc dissect 5 0 (eulerProd ℤ) * rogersH ℤ * eulerProd ℤ
          = dissect 5 0 (eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ) := by ring
        _ = eulerProdPow ℤ 5 * (rogersG ℤ * eulerProd ℤ) := h
        _ = eulerProdPow ℤ 5 * rogersG ℤ * eulerProd ℤ := by ring)
  rw [dissect5_eulerProd_zero, rogersH_mul_eulerProd_eq_theta1D, rogersG_mul_eulerProd_eq_theta1D,
    eulerProdPow_eq_expand ℤ (by decide), eulerProd_eq_theta1D, expand_theta1D bound_qPent,
    add_mul]
  have hQ5P := bound_mul bound_qPent (k := 5) (by decide)
  ext d
  rw [map_add, coeff_theta1D_mul_eq_finsum bound_qD50_0 bound_qB,
    coeff_theta1D_mul_eq_finsum bound_qD50_1 bound_qB,
    coeff_theta1D_mul_eq_finsum hQ5P bound_qA]
  set F0 : ℤ × ℤ → ℤ := fun p ↦ if qD50_0 p.1 + qB p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set F1 : ℤ × ℤ → ℤ := fun p ↦ if qD50_1 p.1 + qB p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set FR : ℤ × ℤ → ℤ := fun uv ↦ if 5 * qPent uv.1 + qA uv.2 = d then sAlt uv.1 * sAlt uv.2 else 0
  have hF0fin : F0.support.Finite := by
    simpa [F0] using theta2D_support_finite bound_qD50_0 bound_qB (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hF1fin : F1.support.Finite := by
    simpa [F1] using theta2D_support_finite bound_qD50_1 bound_qB (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hFRfin : FR.support.Finite := by
    simpa [FR] using theta2D_support_finite hQ5P bound_qA (fun uv ↦ sAlt uv.1 * sAlt uv.2) 0 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hF0fin,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hF1fin,
    finsum_split_pred (fun uv : ℤ × ℤ ↦ (uv.1 - uv.2) % 2 = 0) hFRfin]
  -- 1. F0 even ↔ FR even via ((k-n)/2, (3k+n)/2):
  have hev : (∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if (uv.1 - uv.2) % 2 = 0 then FR uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((p.1 - p.2) / 2, (3 * p.1 + p.2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 + uv.2) / 2, (-3 * uv.1 + uv.2) / 2))
      (fun p hp ↦ by dsimp; omega)
      (fun uv huv ↦ by dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by ext <;> dsimp <;> omega)
      F0 FR fun p hp ↦ ?_
    dsimp [F0, FR]
    set u := (p.1 - p.2) / 2
    set v := (3 * p.1 + p.2) / 2
    have h2u : 2 * u = p.1 - p.2 := by omega
    have h2v : 2 * v = 3 * p.1 + p.2 := by omega
    have h1 := two_mul_qD50_0 p.1; have h2 := two_mul_qB p.2
    have h3 := two_mul_qPent u; have h4 := two_mul_qA v
    have hq : 5 * qPent u + qA v = qD50_0 p.1 + qB p.2 := by
      have hpoly : 5 * ((2 * u) * (3 * (2 * u) - 2)) + (2 * v) * (5 * (2 * v) + 2) =
          4 * (p.1 * (15 * p.1 - 1) + p.2 * (5 * p.2 + 3)) := by rw [h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  -- 2. F1 odd ↔ FR odd via ((k+n+1)/2, (-3k+n-1)/2):
  have hodd : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if ¬ (uv.1 - uv.2) % 2 = 0 then FR uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((p.1 + p.2 + 1) / 2, (-3 * p.1 + p.2 - 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 - uv.2 - 1) / 2, (3 * uv.1 + uv.2 - 1) / 2))
      (fun p hp ↦ by dsimp; omega)
      (fun uv huv ↦ by dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by ext <;> dsimp <;> omega)
      F1 FR fun p hp ↦ ?_
    dsimp [F1, FR]
    set u := (p.1 + p.2 + 1) / 2
    set v := (-3 * p.1 + p.2 - 1) / 2
    have h2u : 2 * u = p.1 + p.2 + 1 := by omega
    have h2v : 2 * v = -3 * p.1 + p.2 - 1 := by omega
    have h1 := two_mul_qD50_1 p.1; have h2 := two_mul_qB p.2
    have h3 := two_mul_qPent u; have h4 := two_mul_qA v
    have hq : 5 * qPent u + qA v = qD50_1 p.1 + qB p.2 := by
      have hpoly : 5 * ((2 * u) * (3 * (2 * u) - 2)) + (2 * v) * (5 * (2 * v) + 2) =
          4 * (15 * p.1 * p.1 + 11 * p.1 + 2 + p.2 * (5 * p.2 + 3)) := by rw [h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  -- 3. F0 odd + F1 even = 0 via ((-k-n-1)/2, (3k-n-1)/2):
  have hcancel : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then F0 p else 0) =
      -(∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then F1 p else 0) := by
    rw [← finsum_neg_distrib]
    have hneg_ite : (fun p : ℤ × ℤ ↦ -(if (p.1 - p.2) % 2 = 0 then F1 p else 0)) =
        (fun p : ℤ × ℤ ↦ if (p.1 - p.2) % 2 = 0 then -F1 p else 0) := by
      ext p; split_ifs <;> simp
    rw [hneg_ite]
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-p.1 - p.2 - 1) / 2, (3 * p.1 - p.2 - 1) / 2))
      (g := fun p : ℤ × ℤ ↦ ((-p.1 + p.2) / 2, (-3 * p.1 - p.2 - 2) / 2))
      (fun p hp ↦ by dsimp; omega)
      (fun p hp ↦ by dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      F0 (fun p ↦ -F1 p) fun p hp ↦ ?_
    dsimp [F0, F1]
    set k' := (-p.1 - p.2 - 1) / 2
    set n' := (3 * p.1 - p.2 - 1) / 2
    have h2k : 2 * k' = -p.1 - p.2 - 1 := by omega
    have h2n : 2 * n' = 3 * p.1 - p.2 - 1 := by omega
    have h1 := two_mul_qD50_0 p.1; have h2 := two_mul_qB p.2
    have h3 := two_mul_qD50_1 k'; have h4 := two_mul_qB n'
    have hq : qD50_1 k' + qB n' = qD50_0 p.1 + qB p.2 := by
      have hpoly : 15 * (2 * k') * (2 * k') + 22 * (2 * k') + 8 + (2 * n') * (5 * (2 * n') + 6) =
          4 * (p.1 * (15 * p.1 - 1) + p.2 * (5 * p.2 + 3)) := by rw [h2k, h2n]; ring
      nlinarith
    have hs : sAlt k' * sAlt n' = -(sAlt p.1 * sAlt p.2) := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    split_ifs <;> ring
  rw [hev, hodd, hcancel]
  ring

private lemma dissect5_two_mul_rogersG :
    dissect 5 2 (eulerProd ℤ) * rogersG ℤ = -(eulerProdPow ℤ 5 * rogersH ℤ) := by
  suffices h : dissect 5 2 (eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ) =
      -(eulerProdPow ℤ 5 * (rogersH ℤ * eulerProd ℤ)) by
    exact (isUnit_eulerProd ℤ).mul_right_cancel (by
      calc dissect 5 2 (eulerProd ℤ) * rogersG ℤ * eulerProd ℤ
          = dissect 5 2 (eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ) := by ring
        _ = -(eulerProdPow ℤ 5 * (rogersH ℤ * eulerProd ℤ)) := h
        _ = -(eulerProdPow ℤ 5 * rogersH ℤ) * eulerProd ℤ := by ring)
  rw [dissect5_eulerProd_two, rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D,
    eulerProdPow_eq_expand ℤ (by decide), eulerProd_eq_theta1D, expand_theta1D bound_qPent,
    neg_mul, neg_inj, add_mul]
  have hQ5P := bound_mul bound_qPent (k := 5) (by decide)
  ext d
  rw [map_add, coeff_theta1D_mul_eq_finsum bound_qD52_0 bound_qA,
    coeff_theta1D_mul_eq_finsum bound_qD52_1 bound_qA,
    coeff_theta1D_mul_eq_finsum hQ5P bound_qB]
  set F0 : ℤ × ℤ → ℤ := fun p ↦ if qD52_0 p.1 + qA p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set F1 : ℤ × ℤ → ℤ := fun p ↦ if qD52_1 p.1 + qA p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set FR : ℤ × ℤ → ℤ := fun uv ↦ if 5 * qPent uv.1 + qB uv.2 = d then sAlt uv.1 * sAlt uv.2 else 0
  have hF0fin : F0.support.Finite := by
    simpa [F0] using theta2D_support_finite bound_qD52_0 bound_qA (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hF1fin : F1.support.Finite := by
    simpa [F1] using theta2D_support_finite bound_qD52_1 bound_qA (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hFRfin : FR.support.Finite := by
    simpa [FR] using theta2D_support_finite hQ5P bound_qB (fun uv ↦ sAlt uv.1 * sAlt uv.2) 0 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hF0fin,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hF1fin,
    finsum_split_pred (fun uv : ℤ × ℤ ↦ (uv.1 - uv.2) % 2 = 0) hFRfin]
  -- 1. F0 even ↔ FR even via ((k-n)/2, (-3k-n)/2):
  have hev : (∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if (uv.1 - uv.2) % 2 = 0 then FR uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((p.1 - p.2) / 2, (-3 * p.1 - p.2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 - uv.2) / 2, (-3 * uv.1 - uv.2) / 2))
      (fun p hp ↦ by dsimp; omega)
      (fun uv huv ↦ by dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by ext <;> dsimp <;> omega)
      F0 FR fun p hp ↦ ?_
    dsimp [F0, FR]
    set u := (p.1 - p.2) / 2
    set v := (-3 * p.1 - p.2) / 2
    have h2u : 2 * u = p.1 - p.2 := by omega
    have h2v : 2 * v = -3 * p.1 - p.2 := by omega
    have h1 := two_mul_qD52_0 p.1; have h2 := two_mul_qA p.2
    have h3 := two_mul_qPent u; have h4 := two_mul_qB v
    have hq : 5 * qPent u + qB v = qD52_0 p.1 + qA p.2 := by
      have hpoly : 5 * ((2 * u) * (3 * (2 * u) - 2)) + (2 * v) * (5 * (2 * v) + 6) =
          4 * (15 * p.1 * p.1 - 7 * p.1 + p.2 * (5 * p.2 + 1)) := by rw [h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  -- 2. F1 odd ↔ FR odd via ((k+n+1)/2, (3k-n+1)/2):
  have hodd : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if ¬ (uv.1 - uv.2) % 2 = 0 then FR uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((p.1 + p.2 + 1) / 2, (3 * p.1 - p.2 + 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 + uv.2 - 1) / 2, (3 * uv.1 - uv.2 - 1) / 2))
      (fun p hp ↦ by dsimp; omega)
      (fun uv huv ↦ by dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by ext <;> dsimp <;> omega)
      F1 FR fun p hp ↦ ?_
    dsimp [F1, FR]
    set u := (p.1 + p.2 + 1) / 2
    set v := (3 * p.1 - p.2 + 1) / 2
    have h2u : 2 * u = p.1 + p.2 + 1 := by omega
    have h2v : 2 * v = 3 * p.1 - p.2 + 1 := by omega
    have h1 := two_mul_qD52_1 p.1; have h2 := two_mul_qA p.2
    have h3 := two_mul_qPent u; have h4 := two_mul_qB v
    have hq : 5 * qPent u + qB v = qD52_1 p.1 + qA p.2 := by
      have hpoly : 5 * ((2 * u) * (3 * (2 * u) - 2)) + (2 * v) * (5 * (2 * v) + 6) =
          4 * (15 * p.1 * p.1 + 17 * p.1 + 4 + p.2 * (5 * p.2 + 1)) := by rw [h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  -- 3. F0 odd + F1 even = 0 via ((-k-n-1)/2, (3k-n-1)/2):
  have hcancel : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then F0 p else 0) =
      -(∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then F1 p else 0) := by
    rw [← finsum_neg_distrib]
    have hneg_ite : (fun p : ℤ × ℤ ↦ -(if (p.1 - p.2) % 2 = 0 then F1 p else 0)) =
        (fun p : ℤ × ℤ ↦ if (p.1 - p.2) % 2 = 0 then -F1 p else 0) := by
      ext p; split_ifs <;> simp
    rw [hneg_ite]
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-p.1 - p.2 - 1) / 2, (3 * p.1 - p.2 - 1) / 2))
      (g := fun p : ℤ × ℤ ↦ ((-p.1 + p.2) / 2, (-3 * p.1 - p.2 - 2) / 2))
      (fun p hp ↦ by dsimp; omega)
      (fun p hp ↦ by dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      F0 (fun p ↦ -F1 p) fun p hp ↦ ?_
    dsimp [F0, F1]
    set k' := (-p.1 - p.2 - 1) / 2
    set n' := (3 * p.1 - p.2 - 1) / 2
    have h2k : 2 * k' = -p.1 - p.2 - 1 := by omega
    have h2n : 2 * n' = 3 * p.1 - p.2 - 1 := by omega
    have h1 := two_mul_qD52_0 p.1; have h2 := two_mul_qA p.2
    have h3 := two_mul_qD52_1 k'; have h4 := two_mul_qA n'
    have hq : qD52_1 k' + qA n' = qD52_0 p.1 + qA p.2 := by
      have hpoly : 15 * (2 * k') * (2 * k') + 34 * (2 * k') + 16 + (2 * n') * (5 * (2 * n') + 2) =
          4 * (15 * p.1 * p.1 - 7 * p.1 + p.2 * (5 * p.2 + 1)) := by rw [h2k, h2n]; ring
      nlinarith
    have hs : sAlt k' * sAlt n' = -(sAlt p.1 * sAlt p.2) := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    split_ifs <;> ring
  rw [hev, hodd, hcancel]
  ring

/-- **Watson's 5-Dissection of Euler's Product** over any commutative ring `R`:
`f(-q) * G(q⁵) * H(q⁵) = f(-q²⁵) * (G(q⁵)² - q * G(q⁵) * H(q⁵) - q² * H(q⁵)²)`. -/
theorem eulerProd_dissect_five (R : Type*) [CommRing R] :
    eulerProd R * (rogersG R).expand 5 (by decide) * (rogersH R).expand 5 (by decide) =
      eulerProdPow R 25 *
        ((rogersG R).expand 5 (by decide) ^ 2 -
          X * (rogersG R).expand 5 (by decide) * (rogersH R).expand 5 (by decide) -
          X ^ 2 * (rogersH R).expand 5 (by decide) ^ 2) := by
  suffices hZ : eulerProd ℤ * (rogersG ℤ).expand 5 (by decide) * (rogersH ℤ).expand 5 (by decide) =
      eulerProdPow ℤ 25 *
        ((rogersG ℤ).expand 5 (by decide) ^ 2 -
          X * (rogersG ℤ).expand 5 (by decide) * (rogersH ℤ).expand 5 (by decide) -
          X ^ 2 * (rogersH ℤ).expand 5 (by decide) ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_eulerProd,
      map_eulerProdPow, map_rogersG, map_rogersH] using h
  have hsum := sum_dissect_expand (m := 5) (by decide) (eulerProd ℤ)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    dissect5_eulerProd_three_four 3 (Or.inl rfl), dissect5_eulerProd_three_four 4 (Or.inr rfl),
    map_zero, mul_zero, add_zero, dissect5_eulerProd_one, map_neg,
    expand_eulerProdPow ℤ (m := 5) (n := 5) (by decide) (by decide)] at hsum
  have h0 : (dissect 5 0 (eulerProd ℤ)).expand 5 (by decide) * (rogersH ℤ).expand 5 (by decide) =
      eulerProdPow ℤ 25 * (rogersG ℤ).expand 5 (by decide) := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) dissect5_zero_mul_rogersH
    rw [map_mul, map_mul, expand_eulerProdPow ℤ (m := 5) (n := 5) (by decide) (by decide)] at h
    exact h
  have h2 : (dissect 5 2 (eulerProd ℤ)).expand 5 (by decide) * (rogersG ℤ).expand 5 (by decide) =
      -(eulerProdPow ℤ 25 * (rogersH ℤ).expand 5 (by decide)) := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) dissect5_two_mul_rogersG
    rw [map_mul, map_neg, map_mul, expand_eulerProdPow ℤ (m := 5) (n := 5) (by decide) (by decide)] at h
    exact h
  rw [hsum]
  calc ((dissect 5 0 (eulerProd ℤ)).expand 5 (by decide) +
          X * -eulerProdPow ℤ 25 +
          X ^ 2 * (dissect 5 2 (eulerProd ℤ)).expand 5 (by decide)) *
        (rogersG ℤ).expand 5 (by decide) * (rogersH ℤ).expand 5 (by decide)
      = ((dissect 5 0 (eulerProd ℤ)).expand 5 (by decide) * (rogersH ℤ).expand 5 (by decide)) *
          (rogersG ℤ).expand 5 (by decide) -
        X * eulerProdPow ℤ 25 * (rogersG ℤ).expand 5 (by decide) * (rogersH ℤ).expand 5 (by decide) +
        X ^ 2 * ((dissect 5 2 (eulerProd ℤ)).expand 5 (by decide) * (rogersG ℤ).expand 5 (by decide)) *
          (rogersH ℤ).expand 5 (by decide) := by ring
    _ = eulerProdPow ℤ 25 *
          ((rogersG ℤ).expand 5 (by decide) ^ 2 -
            X * (rogersG ℤ).expand 5 (by decide) * (rogersH ℤ).expand 5 (by decide) -
            X ^ 2 * (rogersH ℤ).expand 5 (by decide) ^ 2) := by
        rw [h0, h2]; ring

/-- Scaling endomorphism `q ↦ c * q` on `R⟦X⟧`. -/
private noncomputable def scalePS {R : Type*} [CommRing R] (c : R) : R⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ c ^ n * f.coeff n
  map_one' := by ext n; cases n <;> simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]; ring
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]

@[simp]
private lemma coeff_scalePS {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) (n : ℕ) :
    (scalePS c f).coeff n = c ^ n * f.coeff n := by
  simp [scalePS]

@[simp]
private lemma scalePS_X {R : Type*} [CommRing R] (c : R) :
    scalePS c (X : R⟦X⟧) = PowerSeries.C c * X := by
  ext n
  rw [coeff_scalePS, PowerSeries.coeff_C_mul]
  rcases eq_or_ne n 1 with rfl | hne
  · simp
  · simp [PowerSeries.coeff_X, hne]

private lemma scalePS_expand_of_pow_eq_one {R : Type*} [CommRing R] {c : R} {k : ℕ} (hk : k ≠ 0)
    (hc : c ^ k = 1) (f : R⟦X⟧) :
    scalePS c (f.expand k hk) = f.expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_scalePS, pow_mul, hc, one_pow, one_mul]
  · rw [coeff_scalePS, PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, mul_zero]

private lemma prod_one_sub_zeta_mul {S : Type*} [CommRing S] {ζ : S}
    (h5 : ζ ^ 5 = 1) (hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (y : S) :
    ∏ j ∈ Finset.range 5, (1 - ζ ^ j * y) = 1 - y ^ 5 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
  set s₁ := ζ + ζ ^ 4
  set s₂ := ζ ^ 2 + ζ ^ 3
  have hs_add : s₁ + s₂ = -1 := by dsimp [s₁, s₂]; linear_combination hsum
  have hs_mul : s₁ * s₂ = -1 := by
    have h6 : ζ ^ 6 = ζ := by rw [pow_succ, h5, one_mul]
    have h7 : ζ ^ 7 = ζ ^ 2 := by rw [pow_succ, h6, sq]
    have hexp : s₁ * s₂ = ζ ^ 3 + ζ ^ 4 + ζ ^ 6 + ζ ^ 7 := by dsimp [s₁, s₂]; ring
    rw [hexp, h6, h7]
    linear_combination hsum
  have hp14 : (1 - ζ * y) * (1 - ζ ^ 4 * y) = 1 - s₁ * y + y ^ 2 := by
    dsimp [s₁]; linear_combination y ^ 2 * h5
  have hp23 : (1 - ζ ^ 2 * y) * (1 - ζ ^ 3 * y) = 1 - s₂ * y + y ^ 2 := by
    dsimp [s₂]; linear_combination y ^ 2 * h5
  calc (1 - y) * (1 - ζ * y) * (1 - ζ ^ 2 * y) * (1 - ζ ^ 3 * y) * (1 - ζ ^ 4 * y)
      = (1 - y) * ((1 - ζ * y) * (1 - ζ ^ 4 * y)) * ((1 - ζ ^ 2 * y) * (1 - ζ ^ 3 * y)) := by ring
    _ = (1 - y) * (1 - s₁ * y + y ^ 2) * (1 - s₂ * y + y ^ 2) := by rw [hp14, hp23]
    _ = (1 - y) * (1 - (s₁ + s₂) * y + (2 + s₁ * s₂) * y ^ 2 - (s₁ + s₂) * y ^ 3 + y ^ 4) := by ring
    _ = 1 - y ^ 5 := by rw [hs_add, hs_mul]; ring

/-- Norm identity for the Rogers-Ramanujan 5-dissection trinomial:
when `a * c = b²` and `ζ⁵ = 1`, `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`,
`∏_{j=0}^4 (a - ζ^j b - ζ^{2j} c) = a⁵ - 11 b⁵ - c⁵`. -/
private lemma prod_trinomial_zeta5 {S : Type*} [CommRing S] {ζ a b c : S}
    (h5 : ζ ^ 5 = 1) (hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hac : a * c = b ^ 2) :
    ∏ j ∈ Finset.range 5, (a - ζ ^ j * b - ζ ^ (2 * j) * c) = a ^ 5 - 11 * b ^ 5 - c ^ 5 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, pow_zero,
    mul_one, pow_one]
  set s₁ := ζ + ζ ^ 4
  set s₂ := ζ ^ 2 + ζ ^ 3
  have h6 : ζ ^ 6 = ζ := by rw [pow_succ, h5, one_mul]
  have h7 : ζ ^ 7 = ζ ^ 2 := by rw [pow_succ, h6, sq]
  have h8 : ζ ^ 8 = ζ ^ 3 := by rw [pow_succ, h7]; ring
  have hs_add : s₁ + s₂ = -1 := by dsimp [s₁, s₂]; linear_combination hsum
  have hs_mul : s₁ * s₂ = -1 := by
    have hexp : s₁ * s₂ = ζ ^ 3 + ζ ^ 4 + ζ ^ 6 + ζ ^ 7 := by dsimp [s₁, s₂]; ring
    rw [hexp, h6, h7]
    linear_combination hsum
  have hs_sq : s₁ ^ 2 + s₂ ^ 2 = 3 := by
    have : s₁ ^ 2 + s₂ ^ 2 = (s₁ + s₂) ^ 2 - 2 * (s₁ * s₂) := by ring
    rw [this, hs_add, hs_mul]; ring
  set P := a ^ 2 + b ^ 2 + c ^ 2
  set Q := -a * b + b * c
  set R_ := -b ^ 2
  have hp14 : (a - ζ * b - ζ ^ (2 * 1) * c) * (a - ζ ^ 4 * b - ζ ^ (2 * 4) * c) =
      P + s₁ * Q + s₂ * R_ := by
    rw [show 2 * 1 = 2 by decide, show 2 * 4 = 8 by decide, h8]
    dsimp [P, Q, R_, s₁, s₂]
    have h1 : (a - ζ * b - ζ ^ 2 * c) * (a - ζ ^ 4 * b - ζ ^ 3 * c) =
        a ^ 2 - (ζ + ζ ^ 4) * a * b - (ζ ^ 2 + ζ ^ 3) * (a * c) + ζ ^ 5 * b ^ 2 +
          (ζ ^ 4 + ζ ^ 6) * b * c + ζ ^ 5 * c ^ 2 := by ring
    rw [h1, h5, h6, hac]
    ring
  have hp23 : (a - ζ ^ 2 * b - ζ ^ (2 * 2) * c) * (a - ζ ^ 3 * b - ζ ^ (2 * 3) * c) =
      P + s₂ * Q + s₁ * R_ := by
    rw [show 2 * 2 = 4 by decide, show 2 * 3 = 6 by decide, h6]
    dsimp [P, Q, R_, s₁, s₂]
    have h1 : (a - ζ ^ 2 * b - ζ ^ 4 * c) * (a - ζ ^ 3 * b - ζ * c) =
        a ^ 2 - (ζ ^ 2 + ζ ^ 3) * a * b - (ζ + ζ ^ 4) * (a * c) + ζ ^ 5 * b ^ 2 +
          (ζ ^ 3 + ζ ^ 7) * b * c + ζ ^ 5 * c ^ 2 := by ring
    rw [h1, h5, h7, hac]
    ring
  have hp1234 : (P + s₁ * Q + s₂ * R_) * (P + s₂ * Q + s₁ * R_) =
      P ^ 2 - P * (Q + R_) - Q ^ 2 - R_ ^ 2 + 3 * Q * R_ := by
    calc (P + s₁ * Q + s₂ * R_) * (P + s₂ * Q + s₁ * R_)
        = P ^ 2 + (s₁ + s₂) * P * (Q + R_) + (s₁ * s₂) * (Q ^ 2 + R_ ^ 2) +
            (s₁ ^ 2 + s₂ ^ 2) * Q * R_ := by ring
      _ = P ^ 2 - P * (Q + R_) - Q ^ 2 - R_ ^ 2 + 3 * Q * R_ := by
            rw [hs_add, hs_mul, hs_sq]; ring
  calc (a - b - c) * (a - ζ * b - ζ ^ (2 * 1) * c) * (a - ζ ^ 2 * b - ζ ^ (2 * 2) * c) *
        (a - ζ ^ 3 * b - ζ ^ (2 * 3) * c) * (a - ζ ^ 4 * b - ζ ^ (2 * 4) * c)
      = (a - b - c) *
          ((a - ζ * b - ζ ^ (2 * 1) * c) * (a - ζ ^ 4 * b - ζ ^ (2 * 4) * c)) *
          ((a - ζ ^ 2 * b - ζ ^ (2 * 2) * c) * (a - ζ ^ 3 * b - ζ ^ (2 * 3) * c)) := by ring
    _ = (a - b - c) * ((P + s₁ * Q + s₂ * R_) * (P + s₂ * Q + s₁ * R_)) := by
          rw [hp14, hp23]; ring
    _ = (a - b - c) * (P ^ 2 - P * (Q + R_) - Q ^ 2 - R_ ^ 2 + 3 * Q * R_) := by rw [hp1234]
    _ = a ^ 5 - 11 * b ^ 5 - c ^ 5 := by
          dsimp [P, Q, R_]
          linear_combination
            (-a ^ 3 - 2 * a ^ 2 * b + 2 * a ^ 2 * c + 3 * a * b ^ 2 - 2 * a * c ^ 2 -
              10 * b ^ 3 - 3 * b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3) * hac

/-- Product of `scalePS (ζ^j) (eulerProd S)` over `j = 0..4`:
`(∏ j < 5, f(-ζ^j q)) * f(-q²⁵) = f(-q⁵)⁶`. -/
private lemma prod_scalePS_eulerProd {S : Type*} [CommRing S] {ζ : S}
    (h5 : ζ ^ 5 = 1) (hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (∏ j ∈ Finset.range 5, scalePS (ζ ^ j) (eulerProd S)) * eulerProdPow S 25 =
      (eulerProdPow S 5) ^ 6 := by
  have hpow : ∀ (k : ℕ), ¬ 5 ∣ k →
      ∏ j ∈ Finset.range 5, ((1 : S⟦X⟧) - PowerSeries.C ((ζ ^ j) ^ k) * X ^ k) =
        1 - X ^ (5 * k) := by
    intro k hk
    have hζk5 : (ζ ^ k) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h5, one_pow]
    have hζksum : 1 + ζ ^ k + (ζ ^ k) ^ 2 + (ζ ^ k) ^ 3 + (ζ ^ k) ^ 4 = 0 := by
      have hm : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      have hmod : ∀ t : ℕ, ζ ^ t = ζ ^ (t % 5) := fun t ↦ by
        conv_lhs => rw [← Nat.div_add_mod t 5, pow_add, pow_mul, h5, one_pow, one_mul]
      rw [← pow_mul, ← pow_mul, ← pow_mul, hmod k, hmod (k * 2), hmod (k * 3), hmod (k * 4)]
      have h2 : (k * 2) % 5 = (k % 5 * 2) % 5 := by omega
      have h3 : (k * 3) % 5 = (k % 5 * 3) % 5 := by omega
      have h4 : (k * 4) % 5 = (k % 5 * 4) % 5 := by omega
      rw [h2, h3, h4]
      rcases hm with h | h | h | h <;> rw [h] <;> norm_num <;> linear_combination hsum
    have hC5 : (PowerSeries.C (ζ ^ k) : S⟦X⟧) ^ 5 = 1 := by rw [← map_pow, hζk5, map_one]
    have hCsum : (1 : S⟦X⟧) + PowerSeries.C (ζ ^ k) + (PowerSeries.C (ζ ^ k)) ^ 2 +
        (PowerSeries.C (ζ ^ k)) ^ 3 + (PowerSeries.C (ζ ^ k)) ^ 4 = 0 := by
      rw [← map_one PowerSeries.C, ← map_pow, ← map_pow, ← map_pow,
        ← map_add, ← map_add, ← map_add, ← map_add, hζksum, map_zero]
    have hprod := prod_one_sub_zeta_mul hC5 hCsum (X ^ k : S⟦X⟧)
    rw [← pow_mul, mul_comm k 5] at hprod
    rw [← hprod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_pow, ← pow_mul, mul_comm j k, pow_mul]
  -- Now prove coefficientwise at degree d via finite qPochhammer of length N = 5 * (d + 1)!
  ext d
  set M := d + 1
  set N := 5 * M
  have hqX : (X : S⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hqX5 : ((X : S⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hqX25 : ((X : S⟦X⟧) ^ 25).constantCoeff = 0 := by simp
  -- Stabilize LHS:
  have hL : ((∏ j ∈ Finset.range 5, scalePS (ζ ^ j) (eulerProd S)) * eulerProdPow S 25).coeff d =
      ((∏ j ∈ Finset.range 5, scalePS (ζ ^ j) (qPochhammer (X : S⟦X⟧) X N)) *
        qPochhammer ((X : S⟦X⟧) ^ 25) (X ^ 25) M).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq ?_ ?_
    · intro k hk
      refine coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun j _ t ht ↦ ?_
      rw [coeff_scalePS, coeff_scalePS]
      congr 1
      exact (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm
    · intro k hk
      exact (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX25 (by omega)).symm
  -- Stabilize RHS:
  have hR : ((eulerProdPow S 5) ^ 6).coeff d =
      (qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) N *
        (qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) M) ^ 5).coeff d := by
    have h6 : (eulerProdPow S 5) ^ 6 = eulerProdPow S 5 * (eulerProdPow S 5) ^ 5 := by ring
    rw [h6]
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX5 (by omega)).symm) ?_
    have hpow_eq : ∀ (a b : S⟦X⟧) (m k : ℕ), (∀ t ≤ k, a.coeff t = b.coeff t) →
        (a ^ m).coeff k = (b ^ m).coeff k := by
      intro a b m
      induction m with
      | zero => intro k _; simp
      | succ m ih =>
        intro k h
        rw [pow_succ, pow_succ]
        exact coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ ih t (fun s hs ↦ h s (hs.trans ht))) h
    intro k hk
    exact hpow_eq _ _ 5 k fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX5 (by omega)).symm
  rw [hL, hR]
  congr 1
  -- Exact finite-product identity:
  have hfin_prod :
      (∏ j ∈ Finset.range 5, scalePS (ζ ^ j) (qPochhammer (X : S⟦X⟧) X (5 * M))) =
        (∏ r ∈ Finset.range 4, qPochhammer ((X : S⟦X⟧) ^ (5 * (r + 1))) (X ^ 25) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) M) ^ 5 := by
    have hstep : ∀ j ∈ Finset.range 5,
        scalePS (ζ ^ j) (qPochhammer (X : S⟦X⟧) X (5 * M)) =
          ∏ k ∈ Finset.range (5 * M),
            ((1 : S⟦X⟧) - PowerSeries.C ((ζ ^ j) ^ (k + 1)) * X ^ (k + 1)) := by
      intro j _
      rw [map_qPochhammer, qPochhammer]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [scalePS_X, mul_pow, ← map_pow]
      have h1 : PowerSeries.C (ζ ^ j) * (X : S⟦X⟧) *
          (PowerSeries.C ((ζ ^ j) ^ k) * X ^ k) =
          PowerSeries.C ((ζ ^ j) ^ (k + 1)) * X ^ (k + 1) := by
        rw [pow_succ', pow_succ', map_mul]; ring
      rw [h1]
    rw [Finset.prod_congr rfl hstep, Finset.prod_comm]
    have hsplit : ∀ f : ℕ → S⟦X⟧,
        (∏ k ∈ Finset.range (5 * M), f k) =
          (∏ r ∈ Finset.range 4, ∏ t ∈ Finset.range M, f (5 * t + r)) *
            (∏ t ∈ Finset.range M, f (5 * t + 4)) := by
      intro f
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.prod_range_add, ih]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero]
        ring
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [qPochhammer]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hndvd : ¬ 5 ∣ (5 * t + r + 1) := by omega
      rw [hpow _ hndvd]
      congr 2
      rw [← pow_mul, ← pow_add]
      congr 1; ring
    · rw [qPochhammer, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hterm : ∀ j ∈ Finset.range 5,
          ((1 : S⟦X⟧) - PowerSeries.C ((ζ ^ j) ^ (5 * t + 4 + 1)) * X ^ (5 * t + 4 + 1)) =
            1 - (X : S⟦X⟧) ^ 5 * (X ^ 5) ^ t := by
        intro j _
        have h1 : (ζ ^ j) ^ (5 * t + 4 + 1) = 1 := by
          rw [show 5 * t + 4 + 1 = 5 * (t + 1) by ring, ← pow_mul,
            show j * (5 * (t + 1)) = 5 * (j * (t + 1)) by ring, pow_mul, h5, one_pow]
        rw [h1, map_one, one_mul, ← pow_mul, ← pow_add]
        congr 2; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hfin_prod]
  have hmulti := qPochhammer_multisection (a := (X : S⟦X⟧) ^ 5) (q := (X : S⟦X⟧) ^ 5) 5 M
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    ← pow_mul] at hmulti
  have h5eq : (∏ r ∈ Finset.range 4, qPochhammer ((X : S⟦X⟧) ^ (5 * (r + 1))) (X ^ 25) M) *
      qPochhammer ((X : S⟦X⟧) ^ 25) (X ^ 25) M = qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) (5 * M) := by
    rw [hmulti]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num
    have h10 : (X : S⟦X⟧) ^ 5 * X ^ 5 = X ^ 10 := by rw [← pow_add]
    have h15 : (X : S⟦X⟧) ^ 5 * X ^ 10 = X ^ 15 := by rw [← pow_add]
    have h20 : (X : S⟦X⟧) ^ 5 * X ^ 15 = X ^ 20 := by rw [← pow_add]
    have h25 : (X : S⟦X⟧) ^ 5 * X ^ 20 = X ^ 25 := by rw [← pow_add]
    rw [h10, h15, h20, h25]
  calc (∏ r ∈ Finset.range 4, qPochhammer ((X : S⟦X⟧) ^ (5 * (r + 1))) (X ^ 25) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) M) ^ 5 *
          qPochhammer ((X : S⟦X⟧) ^ 25) (X ^ 25) M
      = ((∏ r ∈ Finset.range 4, qPochhammer ((X : S⟦X⟧) ^ (5 * (r + 1))) (X ^ 25) M) *
          qPochhammer ((X : S⟦X⟧) ^ 25) (X ^ 25) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) M) ^ 5 := by ring
    _ = qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) (5 * M) *
          (qPochhammer ((X : S⟦X⟧) ^ 5) (X ^ 5) M) ^ 5 := by rw [h5eq]

/-- Pure commutative-ring cancellation step for `LN_p236_id01` (keeps `ring` off `PowerSeries`). -/
private lemma ring_id01 {A : Type*} [CommRing A] {f5 f25 g h x P : A}
    (hP : P * f25 = f5 ^ 6)
    (hnorm : P * (g * h) ^ 5 =
      f25 ^ 5 * ((g ^ 2) ^ 5 - 11 * (x * g * h) ^ 5 - (x ^ 2 * h ^ 2) ^ 5))
    (hGH5 : g * h * f5 = f25) :
    f5 ^ 6 * (g * h) ^ 5 * 1 =
      f5 ^ 6 * (g * h) ^ 5 *
        (g ^ 11 * h - 11 * x ^ 5 * (g * h) ^ 6 - x ^ 10 * g * h ^ 11) := by
  calc f5 ^ 6 * (g * h) ^ 5 * 1
      = (P * f25) * (g * h) ^ 5 := by rw [hP, mul_one]
    _ = f25 * (P * (g * h) ^ 5) := by ring
    _ = f25 ^ 6 * ((g ^ 2) ^ 5 - 11 * (x * g * h) ^ 5 - (x ^ 2 * h ^ 2) ^ 5) := by
          rw [hnorm]; ring
    _ = (g * h * f5) ^ 6 * ((g ^ 2) ^ 5 - 11 * (x * g * h) ^ 5 - (x ^ 2 * h ^ 2) ^ 5) := by
          rw [hGH5]
    _ = f5 ^ 6 * (g * h) ^ 5 *
          (g ^ 11 * h - 11 * x ^ 5 * (g * h) ^ 6 - x ^ 10 * g * h ^ 11) := by ring

/-- Norm product of the 5-dissection of `f(-q)` over `j = 0..4`. -/
private lemma LN_p236_id01_norm (S : Type*) [CommRing S] (ζ : S) (hζ5 : ζ ^ 5 = 1)
    (hζsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (∏ j ∈ Finset.range 5, scalePS (ζ ^ j) (eulerProd S)) *
        ((rogersG S).expand 5 (by decide) * (rogersH S).expand 5 (by decide)) ^ 5 =
      (eulerProdPow S 25) ^ 5 *
        ((((rogersG S).expand 5 (by decide)) ^ 2) ^ 5 -
          11 * (X * (rogersG S).expand 5 (by decide) * (rogersH S).expand 5 (by decide)) ^ 5 -
          (X ^ 2 * ((rogersH S).expand 5 (by decide)) ^ 2) ^ 5) := by
  set G5 := (rogersG S).expand 5 (by decide)
  set H5 := (rogersH S).expand 5 (by decide)
  have h5dis := eulerProd_dissect_five S
  have hstep : ∀ j ∈ Finset.range 5,
      scalePS (ζ ^ j) (eulerProd S) * (G5 * H5) =
        eulerProdPow S 25 *
          (G5 ^ 2 - (PowerSeries.C ζ) ^ j * (X * G5 * H5) -
            (PowerSeries.C ζ) ^ (2 * j) * (X ^ 2 * H5 ^ 2)) := by
    intro j _
    have hζj5 : (ζ ^ j) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ5, one_pow]
    have hG5 : scalePS (ζ ^ j) G5 = G5 := scalePS_expand_of_pow_eq_one (by decide) hζj5 _
    have hH5 : scalePS (ζ ^ j) H5 = H5 := scalePS_expand_of_pow_eq_one (by decide) hζj5 _
    have hf25 : scalePS (ζ ^ j) (eulerProdPow S 25) = eulerProdPow S 25 := by
      rw [eulerProdPow_eq_expand S (by decide)]
      have h25 : (ζ ^ j) ^ 25 = 1 := by
        rw [show (25 : ℕ) = 5 * 5 by decide, pow_mul, hζj5, one_pow]
      exact scalePS_expand_of_pow_eq_one (by decide) h25 _
    have h := congrArg (scalePS (ζ ^ j)) h5dis
    change scalePS (ζ ^ j) (eulerProd S * G5 * H5) =
      scalePS (ζ ^ j) (eulerProdPow S 25 * (G5 ^ 2 - X * G5 * H5 - X ^ 2 * H5 ^ 2)) at h
    rw [map_mul (scalePS (ζ ^ j)), map_mul (scalePS (ζ ^ j)), map_mul (scalePS (ζ ^ j)),
      map_sub (scalePS (ζ ^ j)), map_sub (scalePS (ζ ^ j)),
      map_pow (scalePS (ζ ^ j)), map_mul (scalePS (ζ ^ j)), map_mul (scalePS (ζ ^ j)),
      map_mul (scalePS (ζ ^ j)), map_pow (scalePS (ζ ^ j)), map_pow (scalePS (ζ ^ j)),
      scalePS_X, hG5, hH5, hf25] at h
    calc scalePS (ζ ^ j) (eulerProd S) * (G5 * H5)
        = scalePS (ζ ^ j) (eulerProd S) * G5 * H5 := (mul_assoc _ _ _).symm
      _ = eulerProdPow S 25 *
            (G5 ^ 2 - PowerSeries.C (ζ ^ j) * X * G5 * H5 -
              (PowerSeries.C (ζ ^ j) * X) ^ 2 * H5 ^ 2) := h
      _ = eulerProdPow S 25 *
            (G5 ^ 2 - (PowerSeries.C ζ) ^ j * (X * G5 * H5) -
              (PowerSeries.C ζ) ^ (2 * j) * (X ^ 2 * H5 ^ 2)) := by
          rw [mul_pow, map_pow, ← pow_mul, mul_comm j 2, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  have hprod := Finset.prod_congr (s₁ := Finset.range 5) rfl hstep
  have hlhs : (∏ j ∈ Finset.range 5, scalePS (ζ ^ j) (eulerProd S) * (G5 * H5)) =
      (∏ j ∈ Finset.range 5, scalePS (ζ ^ j) (eulerProd S)) * (G5 * H5) ^ 5 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hrhs : (∏ j ∈ Finset.range 5,
      eulerProdPow S 25 *
        (G5 ^ 2 - (PowerSeries.C ζ) ^ j * (X * G5 * H5) -
          (PowerSeries.C ζ) ^ (2 * j) * (X ^ 2 * H5 ^ 2))) =
      (eulerProdPow S 25) ^ 5 *
        (∏ j ∈ Finset.range 5,
          (G5 ^ 2 - (PowerSeries.C ζ) ^ j * (X * G5 * H5) -
            (PowerSeries.C ζ) ^ (2 * j) * (X ^ 2 * H5 ^ 2))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [← hlhs, hprod, hrhs]
  congr 1
  have hC5 : (PowerSeries.C ζ : S⟦X⟧) ^ 5 = 1 := by rw [← map_pow, hζ5, map_one]
  have hCsum : (1 : S⟦X⟧) + PowerSeries.C ζ + (PowerSeries.C ζ) ^ 2 +
      (PowerSeries.C ζ) ^ 3 + (PowerSeries.C ζ) ^ 4 = 0 := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_pow, ← map_pow,
      ← map_add, ← map_add, ← map_add, ← map_add, hζsum, map_zero]
  have hrel : G5 ^ 2 * (X ^ 2 * H5 ^ 2) = (X * G5 * H5) ^ 2 := by
    rw [mul_pow, mul_pow, mul_left_comm (G5 ^ 2) (X ^ 2) (H5 ^ 2), mul_assoc]
  exact prod_trinomial_zeta5 hC5 hCsum hrel

/-- Helper for `LN_p236_id01` over any commutative ring `S` containing a primitive 5th root of
unity `ζ` (keeps elaboration completely independent of `ℂ`). -/
private lemma LN_p236_id01_of_zeta (S : Type*) [CommRing S] (ζ : S) (hζ5 : ζ ^ 5 = 1)
    (hζsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (rogersG S) ^ 11 * rogersH S - X ^ 2 * rogersG S * (rogersH S) ^ 11 =
      1 + 11 * X * (rogersG S * rogersH S) ^ 6 := by
  set G5 := (rogersG S).expand 5 (by decide)
  set H5 := (rogersH S).expand 5 (by decide)
  have hnorm := LN_p236_id01_norm S ζ hζ5 hζsum
  have hGH5 : G5 * H5 * eulerProdPow S 5 = eulerProdPow S 25 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (rogersG_mul_rogersH_mul_eulerProd S)
    rw [map_mul, map_mul, ← eulerProdPow_eq_expand S (by decide),
      expand_eulerProdPow S (m := 5) (n := 5) (by decide) (by decide)] at h
    exact h
  have h5eq : (eulerProdPow S 5) ^ 6 * (G5 * H5) ^ 5 * 1 =
      (eulerProdPow S 5) ^ 6 * (G5 * H5) ^ 5 *
        (G5 ^ 11 * H5 - 11 * X ^ 5 * (G5 * H5) ^ 6 - X ^ 10 * G5 * H5 ^ 11) :=
    ring_id01 (prod_scalePS_eulerProd (S := S) hζ5 hζsum) hnorm hGH5
  have hu : IsUnit ((eulerProdPow S 5) ^ 6 * (G5 * H5) ^ 5) :=
    ((isUnit_eulerProdPow S (by decide)).pow 6).mul
      ((((isUnit_expand_iff S (by decide)).mpr (isUnit_rogersG S)).mul
        ((isUnit_expand_iff S (by decide)).mpr (isUnit_rogersH S))).pow 5)
  have hexp5 : (1 : S⟦X⟧) = G5 ^ 11 * H5 - 11 * X ^ 5 * (G5 * H5) ^ 6 - X ^ 10 * G5 * H5 ^ 11 :=
    hu.mul_left_cancel h5eq
  have h5_unexp : ((rogersG S) ^ 11 * rogersH S - X ^ 2 * rogersG S * (rogersH S) ^ 11).expand 5
      (by decide) = (1 + 11 * X * (rogersG S * rogersH S) ^ 6).expand 5 (by decide) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      ← pow_mul]
    rw [show (5 * 2 : ℕ) = 10 by decide]
    have hrearr : ∀ a b c : S⟦X⟧, 1 = a - b - c → a - c = 1 + b := by
      intro a b c h; rw [h]; abel
    exact hrearr _ _ _ hexp5
  ext n
  have hn := congrArg (PowerSeries.coeff (5 * n)) h5_unexp
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
  exact hn

/-- Catalog ID: LN_p236_id01
**Ramanujan's Degree-5 Modular Equation for the Rogers-Ramanujan Functions** over any
commutative ring `R`:
`G(x)¹¹ H(x) - x² G(x) H(x)¹¹ = 1 + 11 x (G(x) H(x))⁶`. -/
theorem LN_p236_id01 (R : Type*) [CommRing R] :
    (rogersG R) ^ 11 * rogersH R - X ^ 2 * rogersG R * (rogersH R) ^ 11 =
      1 + 11 * X * (rogersG R * rogersH R) ^ 6 := by
  suffices hZ : (rogersG ℤ) ^ 11 * rogersH ℤ - X ^ 2 * rogersG ℤ * (rogersH ℤ) ^ 11 =
      1 + 11 * X * (rogersG ℤ * rogersH ℤ) ^ 6 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_rogersG, map_rogersH] using h
  suffices hC : (rogersG ℂ) ^ 11 * rogersH ℂ - X ^ 2 * rogersG ℂ * (rogersH ℂ) ^ 11 =
      1 + 11 * X * (rogersG ℂ * rogersH ℂ) ^ 6 by
    ext d
    apply Int.cast_injective (α := ℂ)
    have hmap : PowerSeries.map (Int.castRingHom ℂ)
        ((rogersG ℤ) ^ 11 * rogersH ℤ - X ^ 2 * rogersG ℤ * (rogersH ℤ) ^ 11) =
        PowerSeries.map (Int.castRingHom ℂ) (1 + 11 * X * (rogersG ℤ * rogersH ℤ) ^ 6) := by
      simpa [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
        map_rogersG, map_rogersH] using hC
    have hd' := congrArg (PowerSeries.coeff d) hmap
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd'
    exact hd'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ5 : ζ ^ 5 = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (5 : ℕ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have h5n : (n : ℂ) * 5 = 1 := by
      apply mul_right_cancel₀ hpiI
      calc (n : ℂ) * 5 * (2 * Real.pi * Complex.I)
          = 5 * ((n : ℂ) * (2 * Real.pi * Complex.I)) := by ring
        _ = 5 * (2 * Real.pi * Complex.I / 5) := by rw [← hn]
        _ = 1 * (2 * Real.pi * Complex.I) := by ring
    have h5nZ : n * 5 = 1 := by exact_mod_cast h5n
    omega
  have hζsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have hfac : (1 - ζ) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
      calc (1 - ζ) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 1 - ζ ^ 5 := by ring
        _ = 0 := by rw [hζ5, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζne1.symm)
  exact LN_p236_id01_of_zeta ℂ ζ hζ5 hζsum

end WatsonId01

end LostNotebook
