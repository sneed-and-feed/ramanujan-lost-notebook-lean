/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.CubicCF.Product

/-!
# Ramanujan's Cubic Continued Fraction: 3-Dissections, Slips, Duplication, and Cubic Norm

Formal proofs (and manuscript slip disproofs + corrections) of `LN_p366_eq15b1`, `LN_p366_eq15c1`,
`LN_p366_mod_q2`, `LN_p366_eq15d1`, `LN_p366_eq15b2`, `LN_p366_eq15c2`, and `LN_p366_eq15d2`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Part 4: 3-Dissections of `ψ(q)` and `φ(-q)`, `LN_p366_eq15b1`, `LN_p366_eq15c1`, and Slips -/

section DissectionsAndSlips

variable (R : Type*) [CommRing R]

open Classical in
lemma coeff_cubicPentSeries_eq_ite (d : ℕ) :
    (cubicPentSeries R).coeff d =
      if ∃ m : ℤ, cubicPentExp m = d then (1 : R) else 0 := by
  classical
  rw [coeff_cubicPentSeries]
  by_cases hex : ∃ m : ℤ, cubicPentExp m = d
  · rw [ite_eq_left hex]
    obtain ⟨m₀, hm₀⟩ := hex
    have hm₀_mem : m₀ ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) := by
      rw [Finset.mem_Icc]
      by_contra hnot
      have hgt : d + 1 < m₀.natAbs := by omega
      have h1 := jtpPowExp_gt_of_natAbs_gt (k := 3) (r := 1) (by decide) (by decide) hgt
      have h2 : cubicPentExp m₀ = jtpPowExp 3 1 m₀ := by simp [cubicPentExp, jtpPowExp]
      omega
    rw [Finset.sum_eq_single m₀]
    · simp [hm₀]
    · intro m _ hne
      have : cubicPentExp m ≠ d := fun h ↦ hne (cubicPentExp_injective (h.trans hm₀.symm))
      exact ite_eq_right this
    · intro hnot; exact absurd hm₀_mem hnot
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have : cubicPentExp m ≠ d := fun h ↦ hex ⟨m, h⟩
    exact ite_eq_right this

/-- **3-Dissection of Ramanujan's `ψ(q)`**:
`ψ(q) = f(q³, q⁶) + q * ψ(q⁹)`. -/
theorem ramanujanPsi_dissect_three :
    ramanujanPsi R =
      (cubicPentSeries R).expand 3 (by decide) + X * (ramanujanPsi R).expand 9 (by decide) := by
  classical
  have htri_mod0 : ∀ r : ℕ, triNat (3 * r) = 3 * cubicPentExp (r : ℤ) := fun r ↦ by
    have h1 := two_mul_triNat (3 * r)
    have h2 := two_mul_cubicPentExp (r : ℤ)
    have h1' : (2 : ℤ) * (triNat (3 * r) : ℤ) = (3 * (r : ℤ)) * (3 * (r : ℤ) + 1) := by
      exact_mod_cast h1
    have h3 : (3 * (r : ℤ)) * (3 * (r : ℤ) + 1) = 3 * ((r : ℤ) * (3 * (r : ℤ) + 1)) := by ring
    omega
  have htri_mod1 : ∀ r : ℕ, triNat (3 * r + 1) = 9 * triNat r + 1 := fun r ↦ by
    have h1 := two_mul_triNat (3 * r + 1)
    have h2 := two_mul_triNat r
    nlinarith
  have htri_mod2 : ∀ r : ℕ, triNat (3 * r + 2) = 3 * cubicPentExp (-(r + 1 : ℤ)) := fun r ↦ by
    have h1 := two_mul_triNat (3 * r + 2)
    have h2 := two_mul_cubicPentExp (-(r + 1 : ℤ))
    have h1' : (2 : ℤ) * (triNat (3 * r + 2) : ℤ) = (3 * (r : ℤ) + 2) * (3 * (r : ℤ) + 3) := by
      exact_mod_cast h1
    have h3 : (3 * (r : ℤ) + 2) * (3 * (r : ℤ) + 3) =
        3 * ((-(r + 1 : ℤ)) * (3 * (-(r + 1 : ℤ)) + 1)) := by ring
    omega
  ext d
  rw [map_add, coeff_ramanujanPsi]
  by_cases h3 : 3 ∣ d
  · obtain ⟨m, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_cubicPentSeries_eq_ite]
    have hX0 : (X * (ramanujanPsi R).expand 9 (by decide)).coeff (3 * m) = 0 := by
      cases hm : 3 * m with
      | zero => simp
      | succ t =>
        rw [PowerSeries.coeff_succ_X_mul]
        exact PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega)
    rw [hX0, add_zero]
    have hiff : (∃ k : ℕ, triNat k = 3 * m) ↔ (∃ t : ℤ, cubicPentExp t = m) := by
      constructor
      · rintro ⟨k, hk⟩
        have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · have hk' : k = 3 * (k / 3) := by omega
          rw [hk', htri_mod0] at hk
          exact ⟨(k / 3 : ℕ), by omega⟩
        · have hk' : k = 3 * (k / 3) + 1 := by omega
          rw [hk', htri_mod1] at hk
          omega
        · have hk' : k = 3 * (k / 3) + 2 := by omega
          rw [hk', htri_mod2] at hk
          exact ⟨-((k / 3 : ℕ) + 1 : ℤ), by omega⟩
      · rintro ⟨t, ht⟩
        rcases le_or_gt 0 t with h0 | h0
        · lift t to ℕ using h0
          exact ⟨3 * t, by rw [htri_mod0, ht]⟩
        · have hpos : 0 ≤ -t - 1 := by omega
          lift (-t - 1) to ℕ using hpos with r hr
          have ht' : t = -(r + 1 : ℤ) := by omega
          rw [ht'] at ht
          exact ⟨3 * r + 2, by rw [htri_mod2, ht]⟩
    by_cases h : ∃ t : ℤ, cubicPentExp t = m
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hk ↦ h (hiff.mp hk)), ite_eq_right h]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3, zero_add]
    cases d with
    | zero => exact absurd (dvd_zero 3) h3
    | succ t =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_cases h9 : 9 ∣ t
      · obtain ⟨m, rfl⟩ := h9
        rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
        have hiff : (∃ k : ℕ, triNat k = 9 * m + 1) ↔ (∃ r : ℕ, triNat r = m) := by
          constructor
          · rintro ⟨k, hk⟩
            have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · have hk' : k = 3 * (k / 3) := by omega
              rw [hk', htri_mod0] at hk
              omega
            · have hk' : k = 3 * (k / 3) + 1 := by omega
              rw [hk', htri_mod1] at hk
              exact ⟨k / 3, by omega⟩
            · have hk' : k = 3 * (k / 3) + 2 := by omega
              rw [hk', htri_mod2] at hk
              omega
          · rintro ⟨r, hr⟩
            exact ⟨3 * r + 1, by rw [htri_mod1, hr]⟩
        by_cases h : ∃ r : ℕ, triNat r = m
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hk ↦ h (hiff.mp hk)), ite_eq_right h]
      · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9]
        have hnex : ¬ ∃ k : ℕ, triNat k = t + 1 := by
          rintro ⟨k, hk⟩
          have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hrem with h0 | h1 | h2
          · have hk' : k = 3 * (k / 3) := by omega
            rw [hk', htri_mod0] at hk
            exact h3 ⟨cubicPentExp (k / 3 : ℕ), hk.symm⟩
          · have hk' : k = 3 * (k / 3) + 1 := by omega
            rw [hk', htri_mod1] at hk
            exact h9 ⟨triNat (k / 3), by omega⟩
          · have hk' : k = 3 * (k / 3) + 2 := by omega
            rw [hk', htri_mod2] at hk
            exact h3 ⟨cubicPentExp (-((k / 3 : ℕ) + 1 : ℤ)), hk.symm⟩
        rw [ite_eq_right hnex]

/-- Catalog ID: LN_p366_eq15b1
**Corrected `ψ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15b), first equality; `q ↦ q³` denominator-cleared form) over any commutative ring `R`:
`ψ(q⁹) * (1 + q * cubicCF(q³)) = ψ(q) * cubicCF(q³)`. -/
theorem LN_p366_eq15b1 :
    (ramanujanPsi R).expand 9 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) =
      ramanujanPsi R * (cubicCF R).expand 3 (by decide) := by
  have hcf3 : (cubicCF R).expand 3 (by decide) * (cubicPentSeries R).expand 3 (by decide) =
      (ramanujanPsi R).expand 9 (by decide) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (cubicCF_mul_cubicPentSeries R)
    rw [map_mul, expand_expand_eq] at h
    exact h
  calc (ramanujanPsi R).expand 9 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide))
      = (ramanujanPsi R).expand 9 (by decide) +
          X * (ramanujanPsi R).expand 9 (by decide) * (cubicCF R).expand 3 (by decide) := by ring
    _ = ((cubicPentSeries R).expand 3 (by decide) +
          X * (ramanujanPsi R).expand 9 (by decide)) * (cubicCF R).expand 3 (by decide) := by
          rw [← hcf3]; ring
    _ = ramanujanPsi R * (cubicCF R).expand 3 (by decide) := by
          rw [← ramanujanPsi_dissect_three]

/-- Field division form of `LN_p366_eq15b1` (`q ↦ q³`):
`cubicCF(q³)⁻¹ = ψ(q) * ψ(q⁹)⁻¹ - q`. -/
theorem LN_p366_eq15b1_div {K : Type*} [Field K] :
    ((cubicCF K).expand 3 (by decide))⁻¹ =
      ramanujanPsi K * ((ramanujanPsi K).expand 9 (by decide))⁻¹ - X := by
  have hC : IsUnit ((cubicCF K).expand 3 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr (isUnit_cubicCF K)
  have hP : IsUnit ((ramanujanPsi K).expand 9 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K)
  have hCinv : (cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hPinv : (ramanujanPsi K).expand 9 (by decide) * ((ramanujanPsi K).expand 9 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply (hC.mul hP).mul_left_cancel
  calc (cubicCF K).expand 3 (by decide) * (ramanujanPsi K).expand 9 (by decide) *
        ((cubicCF K).expand 3 (by decide))⁻¹
      = (ramanujanPsi K).expand 9 (by decide) *
          ((cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹) := by ring
    _ = (ramanujanPsi K).expand 9 (by decide) := by rw [hCinv, mul_one]
    _ = ramanujanPsi K * (cubicCF K).expand 3 (by decide) -
          X * (cubicCF K).expand 3 (by decide) * (ramanujanPsi K).expand 9 (by decide) := by
          linear_combination LN_p366_eq15b1 K
    _ = ramanujanPsi K * (cubicCF K).expand 3 (by decide) *
          ((ramanujanPsi K).expand 9 (by decide) * ((ramanujanPsi K).expand 9 (by decide))⁻¹) -
          X * (cubicCF K).expand 3 (by decide) * (ramanujanPsi K).expand 9 (by decide) := by
          rw [hPinv, mul_one]
    _ = _ := by ring

/-- Exact coefficient discrepancy for Ramanujan's manuscript slip in `LN_p366_eq15b1` (p. 366,
eq. (15b): denominator `ψ(q)` instead of `ψ(q³)`, i.e., `ψ(q³)` instead of `ψ(q⁹)` after `q ↦ q³`).
In the cleared difference, the `q³` coefficient is `+1` (corresponding to `q^{2/3}` before clearing `q`). -/
theorem LN_p366_eq15b1_slip_coeff :
    ((ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) -
      ramanujanPsi R * (cubicCF R).expand 3 (by decide)).coeff 3 = 1 := by
  classical
  have hfac : (ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) -
      ramanujanPsi R * (cubicCF R).expand 3 (by decide) =
      ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)) *
        (1 + X * (cubicCF R).expand 3 (by decide)) := by
    linear_combination LN_p366_eq15b1 R
  rw [hfac, PowerSeries.coeff_mul]
  have h0 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 0 = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have h1 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 1 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), sub_self]
  have h2 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 2 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), sub_self]
  have h3 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 3 = 1 := by
    have hc3 : ((ramanujanPsi R).expand 3 (by decide)).coeff 3 = (ramanujanPsi R).coeff 1 := by
      simpa using PowerSeries.coeff_expand_mul 3 (by decide) (ramanujanPsi R) 1
    rw [map_sub, hc3, coeff_ramanujanPsi, ite_eq_left ⟨1, rfl⟩,
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), sub_zero]
  have hr0 : (1 + X * (cubicCF R).expand 3 (by decide)).coeff 0 = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [Finset.sum_eq_single (3, 0)]
  · rw [h3, hr0, mul_one]
  · intro kl hkl hne
    have hsum : kl.1 + kl.2 = 3 := HasAntidiagonal.mem_antidiagonal.mp hkl
    have hlt : kl.1 < 3 := by
      rcases kl with ⟨a, b⟩
      by_contra hge
      have ha : a = 3 := by omega
      have hb : b = 0 := by omega
      exact hne (by subst ha; subst hb; rfl)
    interval_cases kl.1
    · rw [h0, zero_mul]
    · rw [h1, zero_mul]
    · rw [h2, zero_mul]
  · intro hnot
    exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by decide : 3 + 0 = 3)) hnot

/-- Formal disproof of Ramanujan's manuscript slip in `LN_p366_eq15b1` over any nontrivial
commutative ring `R`: `ψ(q³) * (1 + q * cubicCF(q³)) ≠ ψ(q) * cubicCF(q³)`. -/
theorem LN_p366_eq15b1_slip_ne [Nontrivial R] :
    (ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) ≠
      ramanujanPsi R * (cubicCF R).expand 3 (by decide) := by
  intro h
  have h0 : ((ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) -
      ramanujanPsi R * (cubicCF R).expand 3 (by decide)).coeff 3 = 0 := by
    rw [h, sub_self, map_zero]
  rw [LN_p366_eq15b1_slip_coeff] at h0
  exact one_ne_zero h0

/-- **3-Dissection of `φ(-q)`**:
`φ(-q) = φ(-q⁹) - 2 * q * jtpPowSeries R 18 3`. -/
theorem negSubst_ramanujanPhi_dissect_three :
    negSubst R (ramanujanPhi R) =
      (negSubst R (ramanujanPhi R)).expand 9 (by decide) - 2 * X * jtpPowSeries R 18 3 := by
  have hjtp_sq : ∀ m : ℤ, (jtpPowExp 18 3 m : ℤ) + 1 = (3 * m + 1) ^ 2 := fun m ↦ by
    have hc := jtpPowExp_cast (k := 18) (r := 3) (by decide) (by decide) m
    have h2 := two_mul_triInt m
    push_cast at hc
    nlinarith
  have hjtp_inj : Function.Injective (jtpPowExp 18 3) := by
    intro m₁ m₂ h
    have h1 := hjtp_sq m₁
    have h2 := hjtp_sq m₂
    have hfac : (3 * m₁ + 1 - (3 * m₂ + 1)) * (3 * m₁ + 1 + (3 * m₂ + 1)) = 0 := by
      have : (jtpPowExp 18 3 m₁ : ℤ) = (jtpPowExp 18 3 m₂ : ℤ) := by exact_mod_cast h
      nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
  have hjtp_coeff : ∀ (t : ℕ) (m : ℤ), jtpPowExp 18 3 m = t →
      (jtpPowSeries R 18 3).coeff t = (m.negOnePow : R) := by
    intro t m hm
    rw [jtpPowSeries, PowerSeries.coeff_mk]
    have hmem : m ∈ Finset.Icc (-(t + 1 : ℤ)) (t + 1 : ℤ) := by
      rw [Finset.mem_Icc]
      by_contra hnot
      have hgt : t + 1 < m.natAbs := by omega
      have := jtpPowExp_gt_of_natAbs_gt (k := 18) (r := 3) (by decide) (by decide) hgt
      omega
    rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro k _ hne
      have : jtpPowExp 18 3 k ≠ t := fun h ↦ hne (hjtp_inj (h.trans hm.symm))
      exact ite_eq_right this
    · intro hnot; exact absurd hmem hnot
  have hjtp_coeff_zero : ∀ t : ℕ, (¬ ∃ m : ℤ, jtpPowExp 18 3 m = t) →
      (jtpPowSeries R 18 3).coeff t = 0 := by
    intro t hnex
    rw [jtpPowSeries, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    exact ite_eq_right fun h ↦ hnex ⟨m, h⟩
  have h2X : ∀ (f : R⟦X⟧) (n : ℕ), (2 * X * f).coeff (n + 1) = 2 * f.coeff n := fun f n ↦ by
    rw [mul_assoc, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
  ext d
  rw [map_sub, coeff_negSubst, coeff_ramanujanPhi]
  by_cases hd0 : d = 0
  · subst hd0
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [ite_eq_right hd0]
    by_cases hsq : IsSquare d
    · rw [ite_eq_left hsq]
      obtain ⟨k, rfl⟩ := hsq
      have hk0 : k ≠ 0 := fun h ↦ hd0 (by simp [h])
      have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · obtain ⟨r, rfl⟩ : ∃ r, k = 3 * r := ⟨k / 3, by omega⟩
        have hr0 : r * r ≠ 0 := fun h ↦ hk0 (by nlinarith)
        have h9 : 3 * r * (3 * r) = 9 * (r * r) := by ring
        rw [h9, PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi,
          ite_eq_right hr0, ite_eq_left ⟨r, rfl⟩]
        have hJ0 : (2 * X * jtpPowSeries R 18 3).coeff (9 * (r * r)) = 0 := by
          cases hrr : 9 * (r * r) with
          | zero => exact absurd hrr (by omega)
          | succ t =>
            rw [h2X]
            have hnex : ¬ ∃ m : ℤ, jtpPowExp 18 3 m = t := by
              rintro ⟨m, hm⟩
              have hsq' := hjtp_sq m
              have : (t : ℤ) + 1 = 9 * ((r * r : ℕ) : ℤ) := by exact_mod_cast hrr.symm
              rw [hm] at hsq'
              have hdiv : (3 : ℤ) ∣ (3 * m + 1) ^ 2 := ⟨3 * ((r * r : ℕ) : ℤ), by linarith⟩
              have hmod : (3 * m + 1) ^ 2 % 3 = 1 := by
                have : (3 * m + 1) ^ 2 = 3 * (3 * m ^ 2 + 2 * m) + 1 := by ring
                omega
              omega
            rw [hjtp_coeff_zero t hnex, mul_zero]
        rw [hJ0, sub_zero]
        have hpow : (-1 : R) ^ (9 * (r * r)) = (-1 : R) ^ (r * r) := by
          rw [show 9 * (r * r) = 2 * (4 * (r * r)) + r * r by ring, pow_add, pow_mul,
            neg_one_sq, one_pow, one_mul]
        rw [hpow]
      · obtain ⟨r, rfl⟩ : ∃ r, k = 3 * r + 1 := ⟨k / 3, by omega⟩
        have hnot9 : ¬ 9 ∣ (3 * r + 1) * (3 * r + 1) := by
          intro h
          have : (3 * r + 1) * (3 * r + 1) = 3 * (3 * r * r + 2 * r) + 1 := by ring
          omega
        rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ hnot9, zero_sub]
        have hexp : (3 * r + 1) * (3 * r + 1) = jtpPowExp 18 3 (r : ℤ) + 1 := by
          have h1' := hjtp_sq (r : ℤ)
          have h2' : (((3 * r + 1) * (3 * r + 1) : ℕ) : ℤ) = (3 * (r : ℤ) + 1) ^ 2 := by
            push_cast; ring
          omega
        rw [hexp, h2X, hjtp_coeff _ (r : ℤ) rfl]
        have hsign : (-1 : R) ^ (jtpPowExp 18 3 (r : ℤ) + 1) = -((r : ℤ).negOnePow : R) := by
          rw [← hexp, Int.coe_negOnePow_natCast]
          push_cast
          rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have hp : (3 * (t + t) + 1) * (3 * (t + t) + 1) = 2 * (18 * t * t + 6 * t) + 1 := by ring
            have hr : t + t = 2 * t := by ring
            rw [hp, hr, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, one_mul, pow_one]
          · have hp : (3 * (2 * t + 1) + 1) * (3 * (2 * t + 1) + 1) =
                2 * (18 * t * t + 24 * t + 8) := by ring
            rw [hp, pow_mul, neg_one_sq, one_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
              neg_neg]
        rw [hsign]; ring
      · obtain ⟨r, rfl⟩ : ∃ r, k = 3 * r + 2 := ⟨k / 3, by omega⟩
        have hnot9 : ¬ 9 ∣ (3 * r + 2) * (3 * r + 2) := by
          intro h
          have : (3 * r + 2) * (3 * r + 2) = 3 * (3 * r * r + 4 * r + 1) + 1 := by ring
          omega
        rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ hnot9, zero_sub]
        have hexp : (3 * r + 2) * (3 * r + 2) = jtpPowExp 18 3 (-(r + 1 : ℤ)) + 1 := by
          have h1' := hjtp_sq (-(r + 1 : ℤ))
          have h2' : (((3 * r + 2) * (3 * r + 2) : ℕ) : ℤ) = (3 * (-(r + 1 : ℤ)) + 1) ^ 2 := by
            push_cast; ring
          omega
        rw [hexp, h2X, hjtp_coeff _ (-(r + 1 : ℤ)) rfl]
        have hsign : (-1 : R) ^ (jtpPowExp 18 3 (-(r + 1 : ℤ)) + 1) =
            -(((-(r + 1 : ℤ)).negOnePow : ℤ) : R) := by
          rw [← hexp, Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_one]
          simp only [Int.coe_negOnePow_natCast, Units.val_mul, Units.val_neg, Units.val_one,
            Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_pow]
          rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have hp : (3 * (t + t) + 2) * (3 * (t + t) + 2) =
                2 * (18 * t * t + 12 * t + 2) := by ring
            have hr : t + t = 2 * t := by ring
            rw [hp, hr, pow_mul, pow_mul, neg_one_sq, one_pow]; ring
          · have hp : (3 * (2 * t + 1) + 2) * (3 * (2 * t + 1) + 2) =
                2 * (18 * t * t + 30 * t + 12) + 1 := by ring
            rw [hp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, pow_succ, pow_mul,
              neg_one_sq, one_pow, one_mul]
            ring
        rw [hsign]; ring
    · rw [ite_eq_right hsq, mul_zero]
      have h1 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide)).coeff d = 0 := by
        by_cases h9 : 9 ∣ d
        · obtain ⟨m, rfl⟩ := h9
          have hm0 : m ≠ 0 := fun h ↦ hd0 (by simp [h])
          have hnsq : ¬ IsSquare m := by
            rintro ⟨r, rfl⟩
            exact hsq ⟨3 * r, by ring⟩
          rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi,
            ite_eq_right hm0, ite_eq_right hnsq, mul_zero]
        · exact PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9
      have h2 : (2 * X * jtpPowSeries R 18 3).coeff d = 0 := by
        cases d with
        | zero => exact absurd rfl hd0
        | succ t =>
          rw [h2X]
          have hnex : ¬ ∃ m : ℤ, jtpPowExp 18 3 m = t := by
            rintro ⟨m, hm⟩
            apply hsq
            refine ⟨(3 * m + 1).natAbs, ?_⟩
            have hsq' := hjtp_sq m
            rw [hm] at hsq'
            have habs : ((3 * m + 1).natAbs : ℤ) ^ 2 = (3 * m + 1) ^ 2 := Int.natAbs_sq _
            have hZ : ((t + 1 : ℕ) : ℤ) =
                (((3 * m + 1).natAbs * (3 * m + 1).natAbs : ℕ) : ℤ) := by
              rw [Nat.cast_mul, ← sq, habs, Nat.cast_add, Nat.cast_one, hsq']
            exact_mod_cast hZ
          rw [hjtp_coeff_zero t hnex, mul_zero]
      rw [h1, h2, sub_self]

/-- Catalog ID: LN_p366_eq15c1
**Corrected `φ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15c), first equality; `q ↦ q³` denominator-cleared form) over any commutative ring `R`:
`φ(-q) = φ(-q⁹) * (1 - 2 * q * cubicCF(q³))`. -/
theorem LN_p366_eq15c1 :
    negSubst R (ramanujanPhi R) =
      (negSubst R (ramanujanPhi R)).expand 9 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by
  have hphi9 : (negSubst R (ramanujanPhi R)).expand 9 (by decide) =
      eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 2 := by
    have h1 := congrArg (PowerSeries.expand 9 (by decide)) (negSubst_ramanujanPhi_eq_prod R)
    rw [map_mul, ← eulerProdPow_eq_expand R (by decide),
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul] at h1
    have h2 := congrArg (PowerSeries.expand 9 (by decide)) (eulerProd_split_even_odd R)
    rw [← eulerProdPow_eq_expand R (by decide), map_mul,
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul, expand_eulerProdPow R (by decide) (by decide)] at h2
    rw [h1, h2]; ring
  have hcf3 : (cubicCF R).expand 3 (by decide) *
      qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3 =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p366_eq15a R)
    rw [map_mul, map_pow, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) (by simp), map_pow, map_pow, map_pow,
      PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h
  have hmulti : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 18) *
        qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) *
        qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 18) := by
    have h := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 3) (q := X ^ 6) (by simp)
      (m := 3) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      ← pow_mul, ← pow_add] at h
    exact h
  have hjtp := jacobi_triple_product_pow R (k := 18) (r := 3) (by decide) (by decide)
  rw [show 18 - 3 = 15 by decide] at hjtp
  have hprod : (negSubst R (ramanujanPhi R)).expand 9 (by decide) *
      (cubicCF R).expand 3 (by decide) = jtpPowSeries R 18 3 := by
    apply ((isUnit_qPochhammerInf (a := (X : R⟦X⟧) ^ 9) (q := X ^ 18) (by simp)).pow 3).mul_right_cancel
    calc (negSubst R (ramanujanPhi R)).expand 9 (by decide) * (cubicCF R).expand 3 (by decide) *
            qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3
        = (eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 2) *
            ((cubicCF R).expand 3 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3) := by
            rw [hphi9]; ring
      _ = (eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 2) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 18) *
              qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) *
              qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 18)) := by rw [hcf3, hmulti]
      _ = (eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 18) *
            qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 18)) *
            qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3 := by ring
      _ = jtpPowSeries R 18 3 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3 := by rw [hjtp]
  calc negSubst R (ramanujanPhi R)
      = (negSubst R (ramanujanPhi R)).expand 9 (by decide) - 2 * X * jtpPowSeries R 18 3 :=
          negSubst_ramanujanPhi_dissect_three R
    _ = (negSubst R (ramanujanPhi R)).expand 9 (by decide) -
          2 * X * ((negSubst R (ramanujanPhi R)).expand 9 (by decide) *
            (cubicCF R).expand 3 (by decide)) := by rw [hprod]
    _ = (negSubst R (ramanujanPhi R)).expand 9 (by decide) *
          (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by ring

/-- Field division form of `LN_p366_eq15c1` (`q ↦ q³`):
`2 * q * cubicCF(q³) = 1 - φ(-q) * φ(-q⁹)⁻¹`. -/
theorem LN_p366_eq15c1_div {K : Type*} [Field K] :
    2 * X * (cubicCF K).expand 3 (by decide) =
      1 - negSubst K (ramanujanPhi K) * ((negSubst K (ramanujanPhi K)).expand 9 (by decide))⁻¹ := by
  have hP : IsUnit ((negSubst K (ramanujanPhi K)).expand 9 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K))
  have hPinv : (negSubst K (ramanujanPhi K)).expand 9 (by decide) *
      ((negSubst K (ramanujanPhi K)).expand 9 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply hP.mul_left_cancel
  calc (negSubst K (ramanujanPhi K)).expand 9 (by decide) *
        (2 * X * (cubicCF K).expand 3 (by decide))
      = (negSubst K (ramanujanPhi K)).expand 9 (by decide) - negSubst K (ramanujanPhi K) := by
          linear_combination LN_p366_eq15c1 K
    _ = (negSubst K (ramanujanPhi K)).expand 9 (by decide) -
          negSubst K (ramanujanPhi K) *
            ((negSubst K (ramanujanPhi K)).expand 9 (by decide) *
              ((negSubst K (ramanujanPhi K)).expand 9 (by decide))⁻¹) := by rw [hPinv, mul_one]
    _ = _ := by ring

/-- Exact coefficient discrepancy for Ramanujan's manuscript slip in `LN_p366_eq15c1` (p. 366,
eq. (15c): denominator `φ(-q)` instead of `φ(-q³)`, i.e., `φ(-q³)` instead of `φ(-q⁹)` after `q ↦ q³`).
In the cleared difference, the `q³` coefficient is `+2` (corresponding to `q¹` before `q ↦ q³`). -/
theorem LN_p366_eq15c1_slip_coeff :
    (negSubst R (ramanujanPhi R) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide))).coeff 3 = 2 := by
  have hfac : negSubst R (ramanujanPhi R) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) =
      ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
        (negSubst R (ramanujanPhi R)).expand 3 (by decide)) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by
    linear_combination LN_p366_eq15c1 R
  rw [hfac, PowerSeries.coeff_mul]
  have h0 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 0 = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have h1 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 1 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide), sub_self]
  have h2 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 2 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide), sub_self]
  have h3 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 3 = 2 := by
    have hc3 : ((negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 3 =
        (negSubst R (ramanujanPhi R)).coeff 1 := by
      simpa using PowerSeries.coeff_expand_mul 3 (by decide) (negSubst R (ramanujanPhi R)) 1
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), hc3,
      coeff_negSubst, coeff_ramanujanPhi, ite_eq_right (by decide), ite_eq_left ⟨1, rfl⟩]
    ring
  have hr0 : (1 - 2 * X * (cubicCF R).expand 3 (by decide)).coeff 0 = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [Finset.sum_eq_single (3, 0)]
  · rw [h3, hr0, mul_one]
  · intro kl hkl hne
    have hsum : kl.1 + kl.2 = 3 := HasAntidiagonal.mem_antidiagonal.mp hkl
    have hlt : kl.1 < 3 := by
      rcases kl with ⟨a, b⟩
      by_contra hge
      have ha : a = 3 := by omega
      have hb : b = 0 := by omega
      exact hne (by subst ha; subst hb; rfl)
    interval_cases kl.1
    · rw [h0, zero_mul]
    · rw [h1, zero_mul]
    · rw [h2, zero_mul]
  · intro hnot
    exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by decide : 3 + 0 = 3)) hnot

/-- Formal disproof of Ramanujan's manuscript slip in `LN_p366_eq15c1` over any commutative ring
`R` with `(2 : R) ≠ 0`: `φ(-q) ≠ φ(-q³) * (1 - 2 * q * cubicCF(q³))`. -/
theorem LN_p366_eq15c1_slip_ne (h2 : (2 : R) ≠ 0) :
    negSubst R (ramanujanPhi R) ≠
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by
  intro h
  have h0 : (negSubst R (ramanujanPhi R) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide))).coeff 3 = 0 := by
    rw [sub_eq_zero.mpr h, map_zero]
  rw [LN_p366_eq15c1_slip_coeff] at h0
  exact h2 h0

end DissectionsAndSlips

/-! ### Part 5: Duplication Modular Equation (`LN_p366_mod_q2`) and `LN_p366_eq15d1` -/

section ModQ2And15d1

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p366_mod_q2
**Duplication Modular Equation for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
proved by H. H. Chan 1995) over any commutative ring `R`:
`cubicCF(q)² + 2 * q * cubicCF(q) * cubicCF(q²)² = cubicCF(q²)`. -/
theorem LN_p366_mod_q2 :
    (cubicCF R) ^ 2 + 2 * X * cubicCF R * ((cubicCF R).expand 2 (by decide)) ^ 2 =
      (cubicCF R).expand 2 (by decide) := by
  suffices hZ : (cubicCF ℤ) ^ 2 + 2 * X * cubicCF ℤ * ((cubicCF ℤ).expand 2 (by decide)) ^ 2 =
      (cubicCF ℤ).expand 2 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_cubicCF, map_expand] using h
  have h1 := LN_p366_eq15c1 ℤ
  have hneg : ramanujanPhi ℤ = (ramanujanPhi ℤ).expand 9 (by decide) *
      (1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) := by
    have h := congrArg (negSubst ℤ) h1
    rw [negSubst_negSubst, map_mul, map_sub, map_one, map_mul, map_mul, map_ofNat, negSubst_X,
      negSubst_expand_odd ℤ (k := 9) (by decide) ⟨4, rfl⟩, negSubst_negSubst,
      negSubst_expand_odd ℤ (k := 3) (by decide) ⟨1, rfl⟩] at h
    convert h using 2
    ring
  have hexp2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide) *
        (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h1
    rw [map_mul, map_sub, map_one, map_mul, map_mul, map_ofNat, PowerSeries.expand_X,
      expand_expand_eq, expand_expand_eq] at h
    exact h
  have hphi9_prod : (ramanujanPhi ℤ).expand 9 (by decide) *
      (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) =
      ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 := by
    have h := congrArg (PowerSeries.expand 9 (by decide)) (ramanujanPhi_mul_negSubst ℤ)
    rw [map_mul, map_pow, expand_expand_eq] at h
    exact h
  have hmul : ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
      ((1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) *
        (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide))) =
      ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
        (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) ^ 2 := by
    calc ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
          ((1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) *
            (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide)))
        = ((ramanujanPhi ℤ).expand 9 (by decide) *
            (1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide))) *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) *
            (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide))) := by rw [← hphi9_prod]; ring
      _ = ramanujanPhi ℤ * negSubst ℤ (ramanujanPhi ℤ) := by rw [← hneg, ← h1]
      _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide)) ^ 2 := ramanujanPhi_mul_negSubst ℤ
      _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
            (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) ^ 2 := by rw [hexp2]; ring
  have hu : IsUnit (((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2) :=
    ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ))).pow 2
  have hsq : (1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) *
      (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide)) =
      (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) ^ 2 :=
    hu.mul_left_cancel hmul
  have hneg3 : (cubicCF ℤ).expand 3 (by decide) * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide) =
      (cubicCF ℤ).expand 6 (by decide) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p366_mod_neg ℤ)
    rw [map_mul, expand_expand_eq] at h
    exact h
  have h2Xeq : (2 : ℤ⟦X⟧) * X *
      ((negSubst ℤ (cubicCF ℤ)).expand 3 (by decide) - (cubicCF ℤ).expand 3 (by decide)) =
      2 * X * (2 * X ^ 3 * ((cubicCF ℤ).expand 6 (by decide)) ^ 2) := by
    linear_combination hsq + 4 * X ^ 2 * hneg3
  have hdiff3 : (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide) - (cubicCF ℤ).expand 3 (by decide) =
      2 * X ^ 3 * ((cubicCF ℤ).expand 6 (by decide)) ^ 2 := by
    ext d
    have hd := congrArg (PowerSeries.coeff (d + 1)) h2Xeq
    have hcoeff2X : ∀ f : ℤ⟦X⟧, ((2 : ℤ⟦X⟧) * X * f).coeff (d + 1) = 2 * f.coeff d := fun f ↦ by
      rw [mul_assoc, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
    rw [hcoeff2X, hcoeff2X] at hd
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hd
  have hexp3 : ((cubicCF ℤ) ^ 2 + 2 * X * cubicCF ℤ * ((cubicCF ℤ).expand 2 (by decide)) ^ 2).expand 3
      (by decide) = ((cubicCF ℤ).expand 2 (by decide)).expand 3 (by decide) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X, expand_expand_eq]
    have h6 : (cubicCF ℤ).expand (2 * 3) (by decide) = (cubicCF ℤ).expand 6 (by decide) := rfl
    rw [h6]
    linear_combination -(cubicCF ℤ).expand 3 (by decide) * hdiff3 + hneg3
  ext n
  have hn := congrArg (PowerSeries.coeff (3 * n)) hexp3
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
  exact hn

/-- Classical theta product identity `ψ(q) * φ(-q)² = f(-q)³`. -/
theorem ramanujanPsi_mul_negSubst_ramanujanPhi_sq :
    ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2 = (eulerProd R) ^ 3 := by
  have hu : IsUnit (eulerProd R * (eulerProdPow R 2) ^ 2) :=
    (isUnit_eulerProd R).mul ((isUnit_eulerProdPow R (by decide)).pow 2)
  apply hu.mul_left_cancel
  calc eulerProd R * (eulerProdPow R 2) ^ 2 * (ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2)
      = (eulerProd R * ramanujanPsi R) *
          (negSubst R (ramanujanPhi R) * eulerProdPow R 2) ^ 2 := by ring
    _ = (eulerProdPow R 2) ^ 2 * ((eulerProd R) ^ 2) ^ 2 := by
          rw [ramanujanPsi_mul_eulerProd, negSubst_ramanujanPhi_mul_eulerProdPow_two]
    _ = eulerProd R * (eulerProdPow R 2) ^ 2 * (eulerProd R) ^ 3 := by ring

/-- Catalog ID: LN_p366_eq15d1
**Level-3 Eta-Quotient Identity for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15d), first equality; `q ↦ q³` denominator-cleared form) over any commutative ring `R`:
`(1 - 3 q cubicCF(q³) + 4 q³ cubicCF(q³)³) * f(-q⁹)³ = cubicCF(q³) * f(-q)³`. -/
theorem LN_p366_eq15d1 :
    (1 - 3 * X * (cubicCF R).expand 3 (by decide) +
        4 * X ^ 3 * ((cubicCF R).expand 3 (by decide)) ^ 3) * (eulerProdPow R 9) ^ 3 =
      (cubicCF R).expand 3 (by decide) * (eulerProd R) ^ 3 := by
  have h1 := LN_p366_eq15b1 R
  have h2 := LN_p366_eq15c1 R
  have h9 : (ramanujanPsi R).expand 9 (by decide) *
      ((negSubst R (ramanujanPhi R)).expand 9 (by decide)) ^ 2 = (eulerProdPow R 9) ^ 3 := by
    have h := congrArg (PowerSeries.expand 9 (by decide))
      (ramanujanPsi_mul_negSubst_ramanujanPhi_sq R)
    rw [map_mul, map_pow, map_pow, ← eulerProdPow_eq_expand R (by decide)] at h
    exact h
  calc (1 - 3 * X * (cubicCF R).expand 3 (by decide) +
          4 * X ^ 3 * ((cubicCF R).expand 3 (by decide)) ^ 3) * (eulerProdPow R 9) ^ 3
      = ((ramanujanPsi R).expand 9 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide))) *
          ((negSubst R (ramanujanPhi R)).expand 9 (by decide) *
            (1 - 2 * X * (cubicCF R).expand 3 (by decide))) ^ 2 := by rw [← h9]; ring
    _ = (ramanujanPsi R * (cubicCF R).expand 3 (by decide)) * (negSubst R (ramanujanPhi R)) ^ 2 := by
          rw [h1, ← h2]
    _ = (cubicCF R).expand 3 (by decide) *
          (ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2) := by ring
    _ = (cubicCF R).expand 3 (by decide) * (eulerProd R) ^ 3 := by
          rw [ramanujanPsi_mul_negSubst_ramanujanPhi_sq]

/-- Field division form of `LN_p366_eq15d1` (`q ↦ q³`):
`cubicCF(q³)⁻¹ + 4 q³ cubicCF(q³)² = 3 q + f(-q)³ * (f(-q⁹)³)⁻¹`. -/
theorem LN_p366_eq15d1_div {K : Type*} [Field K] :
    ((cubicCF K).expand 3 (by decide))⁻¹ + 4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 2 =
      3 * X + (eulerProd K) ^ 3 * ((eulerProdPow K 9) ^ 3)⁻¹ := by
  have hC : IsUnit ((cubicCF K).expand 3 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr (isUnit_cubicCF K)
  have hF : IsUnit ((eulerProdPow K 9) ^ 3) := (isUnit_eulerProdPow K (by decide)).pow 3
  have hCinv : (cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hFinv : (eulerProdPow K 9) ^ 3 * ((eulerProdPow K 9) ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hF; exact hF.ne_zero)
  apply (hC.mul hF).mul_left_cancel
  calc (cubicCF K).expand 3 (by decide) * (eulerProdPow K 9) ^ 3 *
        (((cubicCF K).expand 3 (by decide))⁻¹ +
          4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 2)
      = (eulerProdPow K 9) ^ 3 *
          ((cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹) +
          4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 3 * (eulerProdPow K 9) ^ 3 := by ring
    _ = (1 + 4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 3) * (eulerProdPow K 9) ^ 3 := by
          rw [hCinv, mul_one]; ring
    _ = 3 * X * (cubicCF K).expand 3 (by decide) * (eulerProdPow K 9) ^ 3 +
          (cubicCF K).expand 3 (by decide) * (eulerProd K) ^ 3 := by
          linear_combination LN_p366_eq15d1 K
    _ = 3 * X * (cubicCF K).expand 3 (by decide) * (eulerProdPow K 9) ^ 3 +
          (cubicCF K).expand 3 (by decide) * (eulerProd K) ^ 3 *
            ((eulerProdPow K 9) ^ 3 * ((eulerProdPow K 9) ^ 3)⁻¹) := by rw [hFinv, mul_one]
    _ = _ := by ring

end ModQ2And15d1

/-! ### Part 6: Cubic Norm Engine and `LN_p366_eq15b2`, `LN_p366_eq15c2`, `LN_p366_eq15d2` -/

section CubicNorm

/-- Scaling endomorphism `q ↦ c * q` on `R⟦X⟧`. -/
private noncomputable def scalePSCube {R : Type*} [CommRing R] (c : R) : R⟦X⟧ →+* R⟦X⟧ where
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
private lemma coeff_scalePSCube {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) (n : ℕ) :
    (scalePSCube c f).coeff n = c ^ n * f.coeff n := by
  simp [scalePSCube]

@[simp]
private lemma scalePSCube_X {R : Type*} [CommRing R] (c : R) :
    scalePSCube c (X : R⟦X⟧) = PowerSeries.C c * X := by
  ext n
  rw [coeff_scalePSCube, PowerSeries.coeff_C_mul]
  rcases eq_or_ne n 1 with rfl | hne
  · simp
  · simp [PowerSeries.coeff_X, hne]

private lemma scalePSCube_expand_of_pow_eq_one {R : Type*} [CommRing R] {c : R} {k : ℕ}
    (hk : k ≠ 0) (hc : c ^ k = 1) (f : R⟦X⟧) :
    scalePSCube c (f.expand k hk) = f.expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_scalePSCube, pow_mul, hc, one_pow, one_mul]
  · rw [coeff_scalePSCube, PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, mul_zero]

private lemma scalePSCube_expand_two {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    scalePSCube c (f.expand 2 (by decide)) = (scalePSCube (c ^ 2) f).expand 2 (by decide) := by
  ext n
  by_cases hdiv : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_scalePSCube, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      coeff_scalePSCube, pow_mul]
  · rw [coeff_scalePSCube, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv,
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv, mul_zero]

private lemma prod_one_sub_omega_mul {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) (y : S) :
    ∏ j ∈ Finset.range 3, (1 - ω ^ j * y) = 1 - y ^ 3 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
  linear_combination (-y + ω * y ^ 2) * hsum - y ^ 3 * h3

private lemma prod_one_add_omega_mul {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) (y : S) :
    ∏ j ∈ Finset.range 3, (1 + ω ^ j * y) = 1 + y ^ 3 := by
  have h := prod_one_sub_omega_mul h3 hsum (-y)
  have h1 : ∀ j ∈ Finset.range 3, 1 + ω ^ j * y = 1 - ω ^ j * (-y) := fun j _ ↦ by ring
  rw [Finset.prod_congr rfl h1, h]
  ring

/-- Cubic norm of Euler's product:
`(∏ j < 3, f(-ω^j q)) * f(-q⁹) = f(-q³)⁴`. -/
private lemma prod_scalePSCube_eulerProd {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9 =
      (eulerProdPow S 3) ^ 4 := by
  have hpow : ∀ (k : ℕ), ¬ 3 ∣ k →
      ∏ j ∈ Finset.range 3, ((1 : S⟦X⟧) - PowerSeries.C ((ω ^ j) ^ k) * X ^ k) =
        1 - X ^ (3 * k) := by
    intro k hk
    have hωk3 : (ω ^ k) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
    have hωksum : 1 + ω ^ k + (ω ^ k) ^ 2 = 0 := by
      have hm : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hmod : ∀ t : ℕ, ω ^ t = ω ^ (t % 3) := fun t ↦ by
        conv_lhs => rw [← Nat.div_add_mod t 3, pow_add, pow_mul, h3, one_pow, one_mul]
      rw [← pow_mul, hmod k, hmod (k * 2)]
      have h2 : (k * 2) % 3 = (k % 3 * 2) % 3 := by omega
      rw [h2]
      rcases hm with h | h <;> rw [h] <;> norm_num <;> linear_combination hsum
    have hC3 : (PowerSeries.C (ω ^ k) : S⟦X⟧) ^ 3 = 1 := by rw [← map_pow, hωk3, map_one]
    have hCsum : (1 : S⟦X⟧) + PowerSeries.C (ω ^ k) + (PowerSeries.C (ω ^ k)) ^ 2 = 0 := by
      rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, hωksum, map_zero]
    have hprod := prod_one_sub_omega_mul hC3 hCsum (X ^ k : S⟦X⟧)
    rw [← pow_mul, mul_comm k 3] at hprod
    rw [← hprod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_pow, ← pow_mul, mul_comm j k, pow_mul]
  ext d
  set M := d + 1
  set N := 3 * M
  have hqX : (X : S⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hqX3 : ((X : S⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have hqX9 : ((X : S⟦X⟧) ^ 9).constantCoeff = 0 := by simp
  have hL : ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9).coeff d =
      ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (qPochhammer (X : S⟦X⟧) X N)) *
        qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq ?_ ?_
    · intro k hk
      refine coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun j _ t ht ↦ ?_
      rw [coeff_scalePSCube, coeff_scalePSCube]
      congr 1
      exact (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm
    · intro k hk
      exact (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX9 (by omega)).symm
  have hR : ((eulerProdPow S 3) ^ 4).coeff d =
      (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) N *
        (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3).coeff d := by
    have h4 : (eulerProdPow S 3) ^ 4 = eulerProdPow S 3 * (eulerProdPow S 3) ^ 3 := by ring
    rw [h4]
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)).symm) ?_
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
    exact hpow_eq _ _ 3 k fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)).symm
  rw [hL, hR]
  congr 1
  have hfin_prod :
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (qPochhammer (X : S⟦X⟧) X (3 * M))) =
        (∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 := by
    have hstep : ∀ j ∈ Finset.range 3,
        scalePSCube (ω ^ j) (qPochhammer (X : S⟦X⟧) X (3 * M)) =
          ∏ k ∈ Finset.range (3 * M),
            ((1 : S⟦X⟧) - PowerSeries.C ((ω ^ j) ^ (k + 1)) * X ^ (k + 1)) := by
      intro j _
      rw [map_qPochhammer, qPochhammer]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [scalePSCube_X, mul_pow, ← map_pow]
      have h1 : PowerSeries.C (ω ^ j) * (X : S⟦X⟧) *
          (PowerSeries.C ((ω ^ j) ^ k) * X ^ k) =
          PowerSeries.C ((ω ^ j) ^ (k + 1)) * X ^ (k + 1) := by
        rw [pow_succ', pow_succ', map_mul]; ring
      rw [h1]
    rw [Finset.prod_congr rfl hstep, Finset.prod_comm]
    have hsplit : ∀ f : ℕ → S⟦X⟧,
        (∏ k ∈ Finset.range (3 * M), f k) =
          (∏ r ∈ Finset.range 2, ∏ t ∈ Finset.range M, f (3 * t + r)) *
            (∏ t ∈ Finset.range M, f (3 * t + 2)) := by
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
      have hndvd : ¬ 3 ∣ (3 * t + r + 1) := by omega
      rw [hpow _ hndvd]
      congr 2
      rw [← pow_mul, ← pow_add]
      congr 1; ring
    · rw [qPochhammer, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hterm : ∀ j ∈ Finset.range 3,
          ((1 : S⟦X⟧) - PowerSeries.C ((ω ^ j) ^ (3 * t + 2 + 1)) * X ^ (3 * t + 2 + 1)) =
            1 - (X : S⟦X⟧) ^ 3 * (X ^ 3) ^ t := by
        intro j _
        have h1 : (ω ^ j) ^ (3 * t + 2 + 1) = 1 := by
          rw [show 3 * t + 2 + 1 = 3 * (t + 1) by ring, ← pow_mul,
            show j * (3 * (t + 1)) = 3 * (j * (t + 1)) by ring, pow_mul, h3, one_pow]
        rw [h1, map_one, one_mul, ← pow_mul, ← pow_add]
        congr 2; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hfin_prod]
  have hmulti := qPochhammer_multisection (a := (X : S⟦X⟧) ^ 3) (q := (X : S⟦X⟧) ^ 3) 3 M
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    ← pow_mul] at hmulti
  have h3eq : (∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
      qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M = qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) (3 * M) := by
    rw [hmulti]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num
    have h6 : (X : S⟦X⟧) ^ 3 * X ^ 3 = X ^ 6 := by rw [← pow_add]
    have h9 : (X : S⟦X⟧) ^ 3 * X ^ 6 = X ^ 9 := by rw [← pow_add]
    rw [h6, h9]
  calc (∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 *
          qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M
      = ((∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
          qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 := by ring
    _ = qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) (3 * M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 := by rw [h3eq]

private lemma prod_scalePSCube_eulerProdPow2 {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) * eulerProdPow S 18 =
      (eulerProdPow S 6) ^ 4 := by
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  have hω2_sum : 1 + ω ^ 2 + (ω ^ 2) ^ 2 = 0 := by
    have h4 : (ω ^ 2) ^ 2 = ω := by
      calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
        _ = ω := by rw [h3, one_mul]
    rw [h4]; linear_combination hsum
  have h := congrArg (PowerSeries.expand 2 (by decide))
    (prod_scalePSCube_eulerProd (S := S) hω2_3 hω2_sum)
  rw [map_mul, map_prod, map_pow, expand_eulerProdPow S (by decide) (by decide),
    expand_eulerProdPow S (by decide) (by decide)] at h
  convert h using 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eulerProdPow_eq_expand S (by decide), scalePSCube_expand_two, ← pow_mul, mul_comm j 2,
    pow_mul]

private lemma prod_scalePSCube_ramanujanPsi {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (ramanujanPsi S).expand 9 (by decide) *
        (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) =
      ((ramanujanPsi S).expand 3 (by decide)) ^ 4 := by
  have hf1 := prod_scalePSCube_eulerProd (S := S) h3 hsum
  have hf2 := prod_scalePSCube_eulerProdPow2 (S := S) h3 hsum
  have hrel : (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) *
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) =
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_mul, ramanujanPsi_mul_eulerProd, map_pow]
  have hpsi3 : eulerProdPow S 3 * (ramanujanPsi S).expand 3 (by decide) =
      (eulerProdPow S 6) ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_mul_eulerProd S)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand S (by decide),
      expand_eulerProdPow S (by decide) (by decide)] at h
    exact h
  have hpsi9 : eulerProdPow S 9 * (ramanujanPsi S).expand 9 (by decide) =
      (eulerProdPow S 18) ^ 2 := by
    have h := congrArg (PowerSeries.expand 9 (by decide)) (ramanujanPsi_mul_eulerProd S)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand S (by decide),
      expand_eulerProdPow S (by decide) (by decide)] at h
    exact h
  have hu : IsUnit ((eulerProdPow S 3) ^ 4 * (eulerProdPow S 18) ^ 2) :=
    ((isUnit_eulerProdPow S (by decide)).pow 4).mul ((isUnit_eulerProdPow S (by decide)).pow 2)
  apply hu.mul_left_cancel
  calc (eulerProdPow S 3) ^ 4 * (eulerProdPow S 18) ^ 2 *
        ((ramanujanPsi S).expand 9 (by decide) *
          ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S))
      = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9) *
          (eulerProdPow S 18) ^ 2 *
          ((ramanujanPsi S).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) := by rw [hf1]
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) *
          (eulerProdPow S 18) ^ 2 * (eulerProdPow S 9 * (ramanujanPsi S).expand 9 (by decide)) := by
          ring
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) * eulerProdPow S 18) ^ 2 *
          (eulerProdPow S 18) ^ 2 := by rw [hrel, hpsi9]; ring
    _ = ((eulerProdPow S 6) ^ 2) ^ 4 * (eulerProdPow S 18) ^ 2 := by rw [hf2]; ring
    _ = (eulerProdPow S 3 * (ramanujanPsi S).expand 3 (by decide)) ^ 4 *
          (eulerProdPow S 18) ^ 2 := by rw [hpsi3]
    _ = (eulerProdPow S 3) ^ 4 * (eulerProdPow S 18) ^ 2 *
          ((ramanujanPsi S).expand 3 (by decide)) ^ 4 := by ring

private lemma prod_scalePSCube_negSubst_ramanujanPhi {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
        (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) =
      ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 := by
  have hf1 := prod_scalePSCube_eulerProd (S := S) h3 hsum
  have hf2 := prod_scalePSCube_eulerProdPow2 (S := S) h3 hsum
  have hrel : (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) *
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) =
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_mul, negSubst_ramanujanPhi_mul_eulerProdPow_two, map_pow]
  have hphi3 : (negSubst S (ramanujanPhi S)).expand 3 (by decide) * eulerProdPow S 6 =
      (eulerProdPow S 3) ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 (by decide))
      (negSubst_ramanujanPhi_mul_eulerProdPow_two S)
    rw [map_mul, map_pow, expand_eulerProdPow S (by decide) (by decide),
      ← eulerProdPow_eq_expand S (by decide)] at h
    exact h
  have hphi9 : (negSubst S (ramanujanPhi S)).expand 9 (by decide) * eulerProdPow S 18 =
      (eulerProdPow S 9) ^ 2 := by
    have h := congrArg (PowerSeries.expand 9 (by decide))
      (negSubst_ramanujanPhi_mul_eulerProdPow_two S)
    rw [map_mul, map_pow, expand_eulerProdPow S (by decide) (by decide),
      ← eulerProdPow_eq_expand S (by decide)] at h
    exact h
  have hu : IsUnit ((eulerProdPow S 6) ^ 4 * (eulerProdPow S 9) ^ 2) :=
    ((isUnit_eulerProdPow S (by decide)).pow 4).mul ((isUnit_eulerProdPow S (by decide)).pow 2)
  apply hu.mul_left_cancel
  calc (eulerProdPow S 6) ^ 4 * (eulerProdPow S 9) ^ 2 *
        ((negSubst S (ramanujanPhi S)).expand 9 (by decide) *
          ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S)))
      = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) * eulerProdPow S 18) *
          (eulerProdPow S 9) ^ 2 *
          ((negSubst S (ramanujanPhi S)).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) := by rw [hf2]
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) *
          (eulerProdPow S 9) ^ 2 *
          ((negSubst S (ramanujanPhi S)).expand 9 (by decide) * eulerProdPow S 18) := by ring
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9) ^ 2 *
          (eulerProdPow S 9) ^ 2 := by rw [hrel, hphi9]; ring
    _ = ((eulerProdPow S 3) ^ 2) ^ 4 * (eulerProdPow S 9) ^ 2 := by rw [hf1]; ring
    _ = ((negSubst S (ramanujanPhi S)).expand 3 (by decide) * eulerProdPow S 6) ^ 4 *
          (eulerProdPow S 9) ^ 2 := by rw [hphi3]
    _ = (eulerProdPow S 6) ^ 4 * (eulerProdPow S 9) ^ 2 *
          ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 := by ring

private lemma omega3_exists_complex :
    ∃ ω : ℂ, ω ^ 3 = 1 ∧ 1 + ω + ω ^ 2 = 0 := by
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3), ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have h3 : ω ^ 3 = 1 := by
      dsimp [ω]; rw [← Complex.exp_nat_mul]
      have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_two_pi_mul_I]
    have hne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have h3n : (n : ℂ) * 3 = 1 := by
        apply mul_right_cancel₀ hpiI
        calc (n : ℂ) * 3 * (2 * Real.pi * Complex.I)
            = 3 * ((n : ℂ) * (2 * Real.pi * Complex.I)) := by ring
          _ = 3 * (2 * Real.pi * Complex.I / 3) := by rw [← hn]
          _ = 1 * (2 * Real.pi * Complex.I) := by ring
      have h3nZ : n * 3 = 1 := by exact_mod_cast h3n
      omega
    have hfac : (1 - ω) * (1 + ω + ω ^ 2) = 0 := by
      calc (1 - ω) * (1 + ω + ω ^ 2) = 1 - ω ^ 3 := by ring
        _ = 0 := by rw [h3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne.symm)

private lemma LN_p366_eq15b2_of_omega (S : Type*) [CommRing S] (ω : S)
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    ((ramanujanPsi S).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF S) ^ 3) =
      (ramanujanPsi S) ^ 4 * (cubicCF S) ^ 3 := by
  have h15b := LN_p366_eq15b1 S
  have hstep : ∀ j ∈ Finset.range 3,
      (ramanujanPsi S).expand 9 (by decide) *
        (1 + (PowerSeries.C ω) ^ j * (X * (cubicCF S).expand 3 (by decide))) =
      scalePSCube (ω ^ j) (ramanujanPsi S) * (cubicCF S).expand 3 (by decide) := by
    intro j _
    have hωj3 : (ω ^ j) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
    have hωj9 : (ω ^ j) ^ 9 = 1 := by
      rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hωj3, one_pow]
    have h := congrArg (scalePSCube (ω ^ j)) h15b
    rw [map_mul, map_add, map_one, map_mul, map_mul, scalePSCube_X,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj9,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj3] at h
    simpa only [map_pow, mul_assoc] using h
  have hprod := Finset.prod_congr (s₁ := Finset.range 3) rfl hstep
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  have hC3 : (PowerSeries.C ω : S⟦X⟧) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  have hCsum : (1 : S⟦X⟧) + PowerSeries.C ω + (PowerSeries.C ω) ^ 2 = 0 := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, hsum, map_zero]
  rw [prod_one_add_omega_mul hC3 hCsum] at hprod
  have hexp3 : (((ramanujanPsi S).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF S) ^ 3)).expand 3
      (by decide) = ((ramanujanPsi S) ^ 4 * (cubicCF S) ^ 3).expand 3 (by decide) := by
    simp only [map_mul, map_add, map_one, map_pow, PowerSeries.expand_X, expand_expand_eq]
    calc ((ramanujanPsi S).expand 9 (by decide)) ^ 4 *
          (1 + X ^ 3 * ((cubicCF S).expand 3 (by decide)) ^ 3)
        = (ramanujanPsi S).expand 9 (by decide) *
            (((ramanujanPsi S).expand 9 (by decide)) ^ 3 *
              (1 + (X * (cubicCF S).expand 3 (by decide)) ^ 3)) := by rw [mul_pow]; ring
      _ = (ramanujanPsi S).expand 9 (by decide) *
            ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) *
              ((cubicCF S).expand 3 (by decide)) ^ 3) := by rw [hprod]
      _ = ((ramanujanPsi S).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) *
            ((cubicCF S).expand 3 (by decide)) ^ 3 := by ring
      _ = ((ramanujanPsi S).expand 3 (by decide)) ^ 4 *
            ((cubicCF S).expand 3 (by decide)) ^ 3 := by rw [prod_scalePSCube_ramanujanPsi h3 hsum]
  ext n
  have hn := congrArg (PowerSeries.coeff (3 * n)) hexp3
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
  exact hn

/-- Catalog ID: LN_p366_eq15b2
**Cubed `ψ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15b), second equality) over any commutative ring `R`:
`ψ(q³)⁴ * (1 + q * cubicCF(q)³) = ψ(q)⁴ * cubicCF(q)³`. -/
theorem LN_p366_eq15b2 (R : Type*) [CommRing R] :
    ((ramanujanPsi R).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF R) ^ 3) =
      (ramanujanPsi R) ^ 4 * (cubicCF R) ^ 3 := by
  suffices hZ : ((ramanujanPsi ℤ).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF ℤ) ^ 3) =
      (ramanujanPsi ℤ) ^ 4 * (cubicCF ℤ) ^ 3 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_add, map_one, map_pow, PowerSeries.map_X, map_ramanujanPsi, map_cubicCF,
      map_expand] using h
  obtain ⟨ω, h3, hsum⟩ := omega3_exists_complex
  have hC := LN_p366_eq15b2_of_omega ℂ ω h3 hsum
  ext d
  apply Int.cast_injective (α := ℂ)
  have hmap : PowerSeries.map (Int.castRingHom ℂ)
      (((ramanujanPsi ℤ).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF ℤ) ^ 3)) =
      PowerSeries.map (Int.castRingHom ℂ) ((ramanujanPsi ℤ) ^ 4 * (cubicCF ℤ) ^ 3) := by
    simpa [map_mul, map_add, map_one, map_pow, PowerSeries.map_X, map_ramanujanPsi, map_cubicCF,
      map_expand] using hC
  have hd := congrArg (PowerSeries.coeff d) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd
  exact hd

/-- Field division form of `LN_p366_eq15b2`:
`(cubicCF(q)³)⁻¹ = ψ(q)⁴ * (ψ(q³)⁴)⁻¹ - q`. -/
theorem LN_p366_eq15b2_div {K : Type*} [Field K] :
    ((cubicCF K) ^ 3)⁻¹ =
      (ramanujanPsi K) ^ 4 * (((ramanujanPsi K).expand 3 (by decide)) ^ 4)⁻¹ - X := by
  have hC : IsUnit ((cubicCF K) ^ 3) := (isUnit_cubicCF K).pow 3
  have hP : IsUnit (((ramanujanPsi K).expand 3 (by decide)) ^ 4) :=
    ((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K)).pow 4
  have hCinv : (cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hPinv : ((ramanujanPsi K).expand 3 (by decide)) ^ 4 *
      (((ramanujanPsi K).expand 3 (by decide)) ^ 4)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply (hC.mul hP).mul_left_cancel
  calc (cubicCF K) ^ 3 * ((ramanujanPsi K).expand 3 (by decide)) ^ 4 * ((cubicCF K) ^ 3)⁻¹
      = ((ramanujanPsi K).expand 3 (by decide)) ^ 4 *
          ((cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹) := by ring
    _ = ((ramanujanPsi K).expand 3 (by decide)) ^ 4 := by rw [hCinv, mul_one]
    _ = (ramanujanPsi K) ^ 4 * (cubicCF K) ^ 3 -
          X * (cubicCF K) ^ 3 * ((ramanujanPsi K).expand 3 (by decide)) ^ 4 := by
          linear_combination LN_p366_eq15b2 K
    _ = (ramanujanPsi K) ^ 4 * (cubicCF K) ^ 3 *
          (((ramanujanPsi K).expand 3 (by decide)) ^ 4 *
            (((ramanujanPsi K).expand 3 (by decide)) ^ 4)⁻¹) -
          X * (cubicCF K) ^ 3 * ((ramanujanPsi K).expand 3 (by decide)) ^ 4 := by
          rw [hPinv, mul_one]
    _ = _ := by ring

private lemma LN_p366_eq15c2_of_omega (S : Type*) [CommRing S] (ω : S)
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (negSubst S (ramanujanPhi S)) ^ 4 =
      ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 * (1 - 8 * X * (cubicCF S) ^ 3) := by
  have h15c := LN_p366_eq15c1 S
  have hstep : ∀ j ∈ Finset.range 3,
      scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S)) =
      (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
        (1 - (PowerSeries.C ω) ^ j * (2 * X * (cubicCF S).expand 3 (by decide))) := by
    intro j _
    have hωj3 : (ω ^ j) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
    have hωj9 : (ω ^ j) ^ 9 = 1 := by
      rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hωj3, one_pow]
    have h := congrArg (scalePSCube (ω ^ j)) h15c
    rw [map_mul, map_sub, map_one, map_mul, map_mul, map_ofNat, scalePSCube_X,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj9,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj3] at h
    rw [h, map_pow]
    congr 1
    ring
  have hprod := Finset.prod_congr (s₁ := Finset.range 3) rfl hstep
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  have hC3 : (PowerSeries.C ω : S⟦X⟧) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  have hCsum : (1 : S⟦X⟧) + PowerSeries.C ω + (PowerSeries.C ω) ^ 2 = 0 := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, hsum, map_zero]
  rw [prod_one_sub_omega_mul hC3 hCsum] at hprod
  have hexp3 : ((negSubst S (ramanujanPhi S)) ^ 4).expand 3 (by decide) =
      (((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 *
        (1 - 8 * X * (cubicCF S) ^ 3)).expand 3 (by decide) := by
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.expand_X, expand_expand_eq]
    calc ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4
        = (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S)) :=
            (prod_scalePSCube_negSubst_ramanujanPhi h3 hsum).symm
      _ = (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
            (((negSubst S (ramanujanPhi S)).expand 9 (by decide)) ^ 3 *
              (1 - (2 * X * (cubicCF S).expand 3 (by decide)) ^ 3)) := by rw [hprod]
      _ = ((negSubst S (ramanujanPhi S)).expand 9 (by decide)) ^ 4 *
            (1 - 8 * X ^ 3 * ((cubicCF S).expand 3 (by decide)) ^ 3) := by ring
  ext n
  have hn := congrArg (PowerSeries.coeff (3 * n)) hexp3
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
  exact hn

/-- Catalog ID: LN_p366_eq15c2
**Cubed `φ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15c), second equality) over any commutative ring `R`:
`φ(-q)⁴ = φ(-q³)⁴ * (1 - 8 * q * cubicCF(q)³)`. -/
theorem LN_p366_eq15c2 (R : Type*) [CommRing R] :
    (negSubst R (ramanujanPhi R)) ^ 4 =
      ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) ^ 4 * (1 - 8 * X * (cubicCF R) ^ 3) := by
  suffices hZ : (negSubst ℤ (ramanujanPhi ℤ)) ^ 4 =
      ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) ^ 4 * (1 - 8 * X * (cubicCF ℤ) ^ 3) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.map_X, map_negSubst,
      map_ramanujanPhi, map_cubicCF, map_expand] using h
  obtain ⟨ω, h3, hsum⟩ := omega3_exists_complex
  have hC := LN_p366_eq15c2_of_omega ℂ ω h3 hsum
  ext d
  apply Int.cast_injective (α := ℂ)
  have hmap : PowerSeries.map (Int.castRingHom ℂ) ((negSubst ℤ (ramanujanPhi ℤ)) ^ 4) =
      PowerSeries.map (Int.castRingHom ℂ)
        (((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) ^ 4 *
          (1 - 8 * X * (cubicCF ℤ) ^ 3)) := by
    simpa [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.map_X, map_negSubst,
      map_ramanujanPhi, map_cubicCF, map_expand] using hC
  have hd := congrArg (PowerSeries.coeff d) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd
  exact hd

/-- Field division form of `LN_p366_eq15c2`:
`8 * q * cubicCF(q)³ = 1 - φ(-q)⁴ * (φ(-q³)⁴)⁻¹`. -/
theorem LN_p366_eq15c2_div {K : Type*} [Field K] :
    8 * X * (cubicCF K) ^ 3 =
      1 - (negSubst K (ramanujanPhi K)) ^ 4 *
        (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4)⁻¹ := by
  have hP : IsUnit (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4) :=
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K))).pow 4
  have hPinv : ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 *
      (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply hP.mul_left_cancel
  calc ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 * (8 * X * (cubicCF K) ^ 3)
      = ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 -
          (negSubst K (ramanujanPhi K)) ^ 4 := by linear_combination LN_p366_eq15c2 K
    _ = ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 -
          (negSubst K (ramanujanPhi K)) ^ 4 *
            (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 *
              (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4)⁻¹) := by rw [hPinv, mul_one]
    _ = _ := by ring

/-- Catalog ID: LN_p366_eq15d2
**Cubed Level-3 Eta-Quotient Identity for Ramanujan's Cubic Continued Fraction** (Lost Notebook
p. 366, eq. (15d), second equality) over any commutative ring `R`:
`((1 + 4 q cubicCF(q)³)³ - 27 q cubicCF(q)³) * f(-q³)¹² = cubicCF(q)³ * f(-q)¹²`. -/
theorem LN_p366_eq15d2 (R : Type*) [CommRing R] :
    ((1 + 4 * X * (cubicCF R) ^ 3) ^ 3 - 27 * X * (cubicCF R) ^ 3) * (eulerProdPow R 3) ^ 12 =
      (cubicCF R) ^ 3 * (eulerProd R) ^ 12 := by
  have hb := LN_p366_eq15b2 R
  have hc := LN_p366_eq15c2 R
  have hrel1 : ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2 = (eulerProd R) ^ 3 :=
    ramanujanPsi_mul_negSubst_ramanujanPhi_sq R
  have hrel3 : (ramanujanPsi R).expand 3 (by decide) *
      ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) ^ 2 = (eulerProdPow R 3) ^ 3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hrel1
    rw [map_mul, map_pow, map_pow, ← eulerProdPow_eq_expand R (by decide)] at h
    exact h
  calc ((1 + 4 * X * (cubicCF R) ^ 3) ^ 3 - 27 * X * (cubicCF R) ^ 3) * (eulerProdPow R 3) ^ 12
      = (((ramanujanPsi R).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF R) ^ 3)) *
          (((negSubst R (ramanujanPhi R)).expand 3 (by decide)) ^ 4 *
            (1 - 8 * X * (cubicCF R) ^ 3)) ^ 2 := by
          have h12 : (eulerProdPow R 3) ^ 12 = ((eulerProdPow R 3) ^ 3) ^ 4 := by ring
          rw [h12, ← hrel3]; ring
    _ = ((ramanujanPsi R) ^ 4 * (cubicCF R) ^ 3) * ((negSubst R (ramanujanPhi R)) ^ 4) ^ 2 := by
          rw [hb, ← hc]
    _ = (cubicCF R) ^ 3 * (ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2) ^ 4 := by ring
    _ = (cubicCF R) ^ 3 * (eulerProd R) ^ 12 := by rw [hrel1]; ring

/-- Field division form of `LN_p366_eq15d2`:
`(1 + 4 q cubicCF(q)³)³ * (cubicCF(q)³)⁻¹ = 27 q + f(-q)¹² * (f(-q³)¹²)⁻¹`. -/
theorem LN_p366_eq15d2_div {K : Type*} [Field K] :
    (1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * ((cubicCF K) ^ 3)⁻¹ =
      27 * X + (eulerProd K) ^ 12 * ((eulerProdPow K 3) ^ 12)⁻¹ := by
  have hC : IsUnit ((cubicCF K) ^ 3) := (isUnit_cubicCF K).pow 3
  have hF : IsUnit ((eulerProdPow K 3) ^ 12) := (isUnit_eulerProdPow K (by decide)).pow 12
  have hCinv : (cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hFinv : (eulerProdPow K 3) ^ 12 * ((eulerProdPow K 3) ^ 12)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hF; exact hF.ne_zero)
  apply (hC.mul hF).mul_left_cancel
  calc (cubicCF K) ^ 3 * (eulerProdPow K 3) ^ 12 *
        ((1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * ((cubicCF K) ^ 3)⁻¹)
      = (1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * (eulerProdPow K 3) ^ 12 *
          ((cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹) := by ring
    _ = (1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * (eulerProdPow K 3) ^ 12 := by rw [hCinv, mul_one]
    _ = 27 * X * (cubicCF K) ^ 3 * (eulerProdPow K 3) ^ 12 +
          (cubicCF K) ^ 3 * (eulerProd K) ^ 12 := by linear_combination LN_p366_eq15d2 K
    _ = 27 * X * (cubicCF K) ^ 3 * (eulerProdPow K 3) ^ 12 +
          (cubicCF K) ^ 3 * (eulerProd K) ^ 12 *
            ((eulerProdPow K 3) ^ 12 * ((eulerProdPow K 3) ^ 12)⁻¹) := by rw [hFinv, mul_one]
    _ = _ := by ring

end CubicNorm

end LostNotebook
