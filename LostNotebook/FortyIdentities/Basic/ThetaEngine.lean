/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Forty Identities: Core Helpers, Contraction Lemmas, and 2D Bilateral Theta Engine

Provides product/substitution helpers, contraction uniqueness lemmas, the unified `finsum`-based
2D bilateral theta-series engine (`theta1D`, coset splitting, involution cancellation, sublattice
bijections), and canonical `theta1D` representations of `A, B, f, φ, ψ`.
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

end LostNotebook
