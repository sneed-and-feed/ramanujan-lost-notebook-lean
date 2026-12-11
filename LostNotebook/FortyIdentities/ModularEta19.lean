/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core

/-!
# Rogers-Blecksmith-Lambert Level-19 Eta-Quotient Identity (LN_p236_id20, Book p. 236)

This module provides the shared theta-bridge and ℤ × ℤ lattice-coefficient machinery together
with the elementary formalization of **LN_p236_id20** (Berndt et al. Entry 3.17, Book p. 236
line 22, level 19):
G(x) G(x^{19}) + x^4 H(x) H(x^{19})
  = \frac{1}{4 x^{1/2}} \{\chi(x^{1/2}) \chi(x^{19/2})\}^2
  - \frac{1}{4 x^{1/2}} \{\chi(-x^{1/2}) \chi(-x^{19/2})\}^2
  - \frac{x^2}{\{\chi(-x) \chi(-x^{19})\}^2}
over any commutative ring R (with x = q²), together with its denominator-cleared theta form:
4 q \big(G(q^2) G(q^{38}) + q^8 H(q^2) H(q^{38})\big) f(-q^2) f(-q^{38})
  = \phi(q) \phi(q^{19}) - \phi(-q) \phi(-q^{19}) - 4 q^5 \psi(q^2) \psi(q^{38}).
Proved completely elementarily via an exact ℤ × ℤ Brahmagupta-Fibonacci lattice bijection
for the quadratic form u² + 19 v² = 20 (x² + 19 y²) (zero sorry, zero custom axioms).
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.FortyIdentities.ModularEta

/-! ### Auxiliary Product & Theta Identities -/

section ThetaBridges

variable (R : Type*) [CommRing R]

lemma map_negSubst {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) := by
  ext n
  simp [coeff_negSubst]

lemma map_expand {S : Type*} [CommRing S] (φ : R →+* S) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp [PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

lemma expand_expand_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : R⟦X⟧) :
    (f.expand a ha).expand b hb = f.expand (a * b) (mul_ne_zero ha hb) := by
  ext n
  by_cases h : a * b ∣ n
  · obtain ⟨m, rfl⟩ := h
    have heq : a * b * m = b * (a * m) := by ring
    rw [heq, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← heq,
      PowerSeries.coeff_expand_mul]
  · by_cases hb' : b ∣ n
    · obtain ⟨m, rfl⟩ := hb'
      have ha' : ¬ a ∣ m := fun ⟨t, ht⟩ ↦ h ⟨t, by rw [ht]; ring⟩
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_of_not_dvd a ha f ha',
        PowerSeries.coeff_expand_of_not_dvd (a * b) (mul_ne_zero ha hb) f h]
    · rw [PowerSeries.coeff_expand_of_not_dvd b hb _ hb',
        PowerSeries.coeff_expand_of_not_dvd (a * b) (mul_ne_zero ha hb) f h]

@[simp]
lemma constantCoeff_negSubst (f : R⟦X⟧) :
    (negSubst R f).constantCoeff = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- `φ(-q) = f(-q²) * χ(-q)²`. -/
theorem negSubst_ramanujanPhi_eq_eulerProdPow_mul_chi_sq :
    negSubst R (ramanujanPhi R) = eulerProdPow R 2 * (negSubst R (ramanujanChi R)) ^ 2 := by
  rw [negSubst_ramanujanPhi_eq_prod, eulerProd_split_even_odd, negSubst_ramanujanChi]
  ring

/-- `ψ(q) * χ(-q)² = f(-q)`. -/
theorem ramanujanPsi_mul_negSubst_chi_sq :
    ramanujanPsi R * (negSubst R (ramanujanChi R)) ^ 2 = eulerProd R := by
  rw [negSubst_ramanujanChi, eulerProd_split_even_odd]
  calc ramanujanPsi R * (qPochhammerInf (X : R⟦X⟧) (X ^ 2)) ^ 2
      = qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R) := by ring
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by
        rw [ramanujanPsi_mul_qPochhammerInf]

/-- `f(-q²) * (χ(-q²)²)⁻¹ = ψ(q²)`, expressed via `PowerSeries.invOfUnit`. -/
theorem eulerProdPow_two_mul_inv_chiNeg_sq :
    eulerProdPow R 2 *
      PowerSeries.invOfUnit (((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2) 1 =
      (ramanujanPsi R).expand 2 (by decide) := by
  have hc : (((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2).constantCoeff = 1 := by
    simp
  have hu : IsUnit (((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  have hmul : (ramanujanPsi R).expand 2 (by decide) *
      ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2 = eulerProdPow R 2 := by
    rw [← map_pow, ← map_mul, ramanujanPsi_mul_negSubst_chi_sq, eulerProdPow_eq_expand R (by decide)]
  apply hu.mul_right_cancel
  rw [mul_assoc, PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one, hmul]

end ThetaBridges

/-! ### `ℤ × ℤ` Quadratic Theta Series Coefficient Lemmas -/

section LatticeCoefficients

/-- Periodic sign function modulo `20` for the Rogers-Ramanujan theta expansions:
`+1` on `{1, 3, 17, 19} (mod 20)`, `-1` on `{7, 9, 11, 13} (mod 20)`, and `0` otherwise. -/
def s20 (u : ℤ) : ℤ :=
  if u % 20 = 1 ∨ u % 20 = 3 ∨ u % 20 = 17 ∨ u % 20 = 19 then 1
  else if u % 20 = 7 ∨ u % 20 = 9 ∨ u % 20 = 11 ∨ u % 20 = 13 then -1
  else 0

lemma s20_neg (u : ℤ) : s20 (-u) = s20 u := by
  unfold s20
  have hmod : (-u) % 20 = if u % 20 = 0 then 0 else 20 - u % 20 := by omega
  have hr : 0 ≤ u % 20 ∧ u % 20 < 20 :=
    ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  rw [hmod]
  split_ifs <;> omega

lemma s20_ten_mul_add_one (m : ℤ) : s20 (10 * m + 1) = (m.negOnePow : ℤ) := by
  unfold s20
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (10 * (k + k) + 1) % 20 = 1 := by omega
    have hpow : ((k + k : ℤ).negOnePow : ℤ) = 1 := by
      rw [show k + k = 2 * k by ring, Int.negOnePow_even _ ⟨k, by ring⟩]
      rfl
    rw [hmod, hpow]; decide
  · have hmod : (10 * (2 * k + 1) + 1) % 20 = 11 := by omega
    have hpow : ((2 * k + 1 : ℤ).negOnePow : ℤ) = -1 := by
      rw [Int.negOnePow_odd _ ⟨k, rfl⟩]
      rfl
    rw [hmod, hpow]; decide

lemma s20_ten_mul_add_three (m : ℤ) : s20 (10 * m + 3) = (m.negOnePow : ℤ) := by
  unfold s20
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (10 * (k + k) + 3) % 20 = 3 := by omega
    have hpow : ((k + k : ℤ).negOnePow : ℤ) = 1 := by
      rw [show k + k = 2 * k by ring, Int.negOnePow_even _ ⟨k, by ring⟩]
      rfl
    rw [hmod, hpow]; decide
  · have hmod : (10 * (2 * k + 1) + 3) % 20 = 13 := by omega
    have hpow : ((2 * k + 1 : ℤ).negOnePow : ℤ) = -1 := by
      rw [Int.negOnePow_odd _ ⟨k, rfl⟩]
      rfl
    rw [hmod, hpow]; decide

/-- Pointwise indicator identity modulo `20` for odd `(u, v)` with `5 ∣ (u² + 19 v²)`:
`s20(u) * s20(v) = [u ≡ v (20)] + [u ≡ -v (20)] - [u ≡ v + 10 (20)] - [u ≡ -v + 10 (20)]`. -/
lemma s20_mul_eq_indicators {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h5 : (u * u + 19 * (v * v)) % 5 = 0) :
    s20 u * s20 v =
      (if (u - v) % 20 = 0 then (1 : ℤ) else 0) +
      (if (u + v) % 20 = 0 then (1 : ℤ) else 0) -
      (if (u - v) % 20 = 10 then (1 : ℤ) else 0) -
      (if (u + v) % 20 = 10 then (1 : ℤ) else 0) := by
  have hu0 : 0 ≤ u % 20 ∧ u % 20 < 20 :=
    ⟨Int.emod_nonneg u (by decide), Int.emod_lt_of_pos u (by decide)⟩
  have hv0 : 0 ≤ v % 20 ∧ v % 20 < 20 :=
    ⟨Int.emod_nonneg v (by decide), Int.emod_lt_of_pos v (by decide)⟩
  have h5' : ((u % 20) * (u % 20) + 19 * ((v % 20) * (v % 20))) % 5 = 0 := by
    have h1 : (u * u + 19 * (v * v)) % 5 =
        ((u % 20) * (u % 20) + 19 * ((v % 20) * (v % 20))) % 5 := by
      have hu20 : u = 20 * (u / 20) + u % 20 := by omega
      have hv20 : v = 20 * (v / 20) + v % 20 := by omega
      conv_lhs => rw [hu20, hv20]
      ring_nf
      omega
    omega
  have hsub : (u - v) % 20 = (u % 20 - v % 20) % 20 := by omega
  have hadd : (u + v) % 20 = (u % 20 + v % 20) % 20 := by omega
  rw [hsub, hadd]
  unfold s20
  have ha : u % 20 = 1 ∨ u % 20 = 3 ∨ u % 20 = 5 ∨ u % 20 = 7 ∨ u % 20 = 9 ∨
      u % 20 = 11 ∨ u % 20 = 13 ∨ u % 20 = 15 ∨ u % 20 = 17 ∨ u % 20 = 19 := by
    omega
  have hb : v % 20 = 1 ∨ v % 20 = 3 ∨ v % 20 = 5 ∨ v % 20 = 7 ∨ v % 20 = 9 ∨
      v % 20 = 11 ∨ v % 20 = 13 ∨ v % 20 = 15 ∨ v % 20 = 17 ∨ v % 20 = 19 := by
    omega
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;>
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb <;>
  rw [ha, hb] at h5' ⊢ <;>
  first | omega | decide

lemma mem_Icc_of_sq_le {u B : ℤ} (hB : 0 ≤ B) (hsq : u * u ≤ B) :
    u ∈ Finset.Icc (-B) B := by
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

/-- Symmetric `2 ×` coefficient formula for `jtpPowSeries ℤ 5 2 = G(q) f(-q)`:
`2 * coeff d = ∑_{u ∈ [-B, B], u ≡ ±1 (10), u² = 40d + 1} s20(u)` whenever `40 * d + 1 ≤ B`. -/
lemma two_mul_coeff_jtpPowSeries_5_2 {d : ℕ} {B : ℤ} (hB : 40 * (d : ℤ) + 1 ≤ B) :
    2 * (jtpPowSeries ℤ 5 2).coeff d =
      ∑ u ∈ Finset.Icc (-B) B,
        if (u % 10 = 1 ∨ u % 10 = 9) ∧ u * u = 40 * (d : ℤ) + 1 then s20 u else 0 := by
  simp only [jtpPowSeries, PowerSeries.coeff_mk, Int.cast_id]
  have hsq_exp : ∀ m : ℤ, (10 * m + 1) * (10 * m + 1) = 40 * (jtpPowExp 5 2 m : ℤ) + 1 := by
    intro m
    have hc := jtpPowExp_cast (k := 5) (r := 2) (by decide) (by decide) m
    have h2 := two_mul_triInt m
    push_cast at hc
    nlinarith
  have hsplit : (∑ u ∈ Finset.Icc (-B) B,
        if (u % 10 = 1 ∨ u % 10 = 9) ∧ u * u = 40 * (d : ℤ) + 1 then s20 u else 0) =
      (∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 1 ∧ u * u = 40 * (d : ℤ) + 1 then s20 u else 0) +
      (∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 9 ∧ u * u = 40 * (d : ℤ) + 1 then s20 u else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h1 : u % 10 = 1
    · have h9 : u % 10 ≠ 9 := by omega
      simp [h1]
    · by_cases h9 : u % 10 = 9
      · simp [h9]
      · simp [h1, h9]
  have hneg_eq : (∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 9 ∧ u * u = 40 * (d : ℤ) + 1 then s20 u else 0) =
      ∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 1 ∧ u * u = 40 * (d : ℤ) + 1 then s20 u else 0 := by
    refine Finset.sum_bij (fun u _ ↦ -u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ _ u₂ _ h; omega
    · intro u hu; refine ⟨-u, ?_, neg_neg u⟩; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u _
      have hmod : (-u) % 10 = 1 ↔ u % 10 = 9 := by omega
      simp only [hmod, neg_mul_neg, s20_neg]
  rw [hsplit, hneg_eq, ← two_mul]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun m ↦ 10 * m + 1) (fun u ↦ (u - 1) / 10) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨mem_Icc_of_sq_le (by omega) ?_, by omega, ?_⟩
    · rw [hsq_exp m, hm.2]; exact hB
    · rw [hsq_exp m, hm.2]
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    have hu1 : 10 * ((u - 1) / 10) + 1 = u := by omega
    have hjd : jtpPowExp 5 2 ((u - 1) / 10) = d := by
      have hsq := hsq_exp ((u - 1) / 10)
      rw [hu1, hu.2.2] at hsq
      omega
    refine ⟨Finset.mem_Icc.mpr ?_, hjd⟩
    by_contra hnot
    have hgt : d + 1 < ((u - 1) / 10).natAbs := by omega
    have := jtpPowExp_gt_of_natAbs_gt (k := 5) (r := 2) (by decide) (by decide) hgt
    omega
  · intro m _; omega
  · intro u hu; rw [Finset.mem_filter] at hu; omega
  · intro m _; exact (s20_ten_mul_add_one m).symm

/-- Symmetric `2 ×` coefficient formula for `jtpPowSeries ℤ 5 1 = H(q) f(-q)`:
`2 * coeff d = ∑_{u ∈ [-B, B], u ≡ ±3 (10), u² = 40d + 9} s20(u)` whenever `40 * d + 9 ≤ B`. -/
lemma two_mul_coeff_jtpPowSeries_5_1 {d : ℕ} {B : ℤ} (hB : 40 * (d : ℤ) + 9 ≤ B) :
    2 * (jtpPowSeries ℤ 5 1).coeff d =
      ∑ u ∈ Finset.Icc (-B) B,
        if (u % 10 = 3 ∨ u % 10 = 7) ∧ u * u = 40 * (d : ℤ) + 9 then s20 u else 0 := by
  simp only [jtpPowSeries, PowerSeries.coeff_mk, Int.cast_id]
  have hsq_exp : ∀ m : ℤ, (10 * m + 3) * (10 * m + 3) = 40 * (jtpPowExp 5 1 m : ℤ) + 9 := by
    intro m
    have hc := jtpPowExp_cast (k := 5) (r := 1) (by decide) (by decide) m
    have h2 := two_mul_triInt m
    push_cast at hc
    nlinarith
  have hsplit : (∑ u ∈ Finset.Icc (-B) B,
        if (u % 10 = 3 ∨ u % 10 = 7) ∧ u * u = 40 * (d : ℤ) + 9 then s20 u else 0) =
      (∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 3 ∧ u * u = 40 * (d : ℤ) + 9 then s20 u else 0) +
      (∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 7 ∧ u * u = 40 * (d : ℤ) + 9 then s20 u else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h3 : u % 10 = 3
    · have h7 : u % 10 ≠ 7 := by omega
      simp [h3]
    · by_cases h7 : u % 10 = 7
      · simp [h7]
      · simp [h3, h7]
  have hneg_eq : (∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 7 ∧ u * u = 40 * (d : ℤ) + 9 then s20 u else 0) =
      ∑ u ∈ Finset.Icc (-B) B,
        if u % 10 = 3 ∧ u * u = 40 * (d : ℤ) + 9 then s20 u else 0 := by
    refine Finset.sum_bij (fun u _ ↦ -u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ _ u₂ _ h; omega
    · intro u hu; refine ⟨-u, ?_, neg_neg u⟩; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u _
      have hmod : (-u) % 10 = 3 ↔ u % 10 = 7 := by omega
      simp only [hmod, neg_mul_neg, s20_neg]
  rw [hsplit, hneg_eq, ← two_mul]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun m ↦ 10 * m + 3) (fun u ↦ (u - 3) / 10) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨mem_Icc_of_sq_le (by omega) ?_, by omega, ?_⟩
    · rw [hsq_exp m, hm.2]; exact hB
    · rw [hsq_exp m, hm.2]
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    have hu3 : 10 * ((u - 3) / 10) + 3 = u := by omega
    have hjd : jtpPowExp 5 1 ((u - 3) / 10) = d := by
      have hsq := hsq_exp ((u - 3) / 10)
      rw [hu3, hu.2.2] at hsq
      omega
    refine ⟨Finset.mem_Icc.mpr ?_, hjd⟩
    by_contra hnot
    have hgt : d + 1 < ((u - 3) / 10).natAbs := by omega
    have := jtpPowExp_gt_of_natAbs_gt (k := 5) (r := 1) (by decide) (by decide) hgt
    omega
  · intro m _; omega
  · intro u hu; rw [Finset.mem_filter] at hu; omega
  · intro m _; exact (s20_ten_mul_add_three m).symm

/-- Coefficient formula for `φ(q)`: `coeff d = ∑_{x ∈ [-B, B], x² = d} 1` for `d ≤ B`. -/
lemma coeff_ramanujanPhi_eq_sum {d : ℕ} {B : ℤ} (hB : (d : ℤ) ≤ B) :
    (ramanujanPhi ℤ).coeff d =
      ∑ x ∈ Finset.Icc (-B) B, if x * x = (d : ℤ) then (1 : ℤ) else 0 := by
  rw [coeff_ramanujanPhi]
  by_cases hd0 : d = 0
  · subst hd0
    rw [ite_eq_left rfl, Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro x _ hne
      have hsq : x * x ≠ 0 := mul_ne_zero hne hne
      exact ite_eq_right hsq
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  · rw [ite_eq_right hd0]
    by_cases hsq : IsSquare d
    · rw [ite_eq_left hsq]
      obtain ⟨k, rfl⟩ := hsq
      have hk0 : k ≠ 0 := fun h ↦ hd0 (by simp [h])
      have hpair : (Finset.Icc (-B) B).filter (fun x : ℤ ↦ x * x = ((k * k : ℕ) : ℤ)) =
          {(k : ℤ), -(k : ℤ)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx⟩
          have hfac : (x - k) * (x + k) = 0 := by push_cast at hx; linarith
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; omega
          · right; omega
        · rintro (rfl | rfl)
          · push_cast at hB
            refine ⟨⟨by nlinarith, by nlinarith⟩, by push_cast; ring⟩
          · push_cast at hB
            refine ⟨⟨by nlinarith, by nlinarith⟩, by push_cast; ring⟩
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (by omega : (k : ℤ) ≠ -(k : ℤ))]
      norm_num
    · rw [ite_eq_right hsq]
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
      apply ite_eq_right
      intro hx
      apply hsq
      refine ⟨x.natAbs, ?_⟩
      have hnat : (x.natAbs : ℤ) * (x.natAbs : ℤ) = x * x := by
        cases Int.natAbs_eq x with
        | inl h => rw [← h]
        | inr h => rw [← neg_mul_neg, ← h]
      have : ((x.natAbs * x.natAbs : ℕ) : ℤ) = (d : ℤ) := by rw [Nat.cast_mul, hnat, hx]
      exact_mod_cast this.symm

/-- Symmetric `2 ×` coefficient formula for `ψ(q²)`:
`2 * (ψ(q²)).coeff d = ∑_{a ∈ [-B, B], a odd, a² = 4d + 1} 1` whenever `4d + 1 ≤ B`. -/
lemma two_mul_coeff_ramanujanPsi_expand_two {d : ℕ} {B : ℤ} (hB : 4 * (d : ℤ) + 1 ≤ B) :
    2 * ((ramanujanPsi ℤ).expand 2 (by decide)).coeff d =
      ∑ a ∈ Finset.Icc (-B) B, if a % 2 = 1 ∧ a * a = 4 * (d : ℤ) + 1 then (1 : ℤ) else 0 := by
  classical
  by_cases h2 : 2 ∣ d
  · obtain ⟨m, rfl⟩ := h2
    rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
    by_cases hex : ∃ k : ℕ, triNat k = m
    · rw [ite_eq_left hex, mul_one]
      obtain ⟨k, rfl⟩ := hex
      have h2t := two_mul_triNat k
      have hsqk : (2 * (k : ℤ) + 1) * (2 * (k : ℤ) + 1) = 4 * ((2 * triNat k : ℕ) : ℤ) + 1 := by
        have h2t' : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast h2t
        push_cast; linarith
      have hpair : (Finset.Icc (-B) B).filter
            (fun a : ℤ ↦ a % 2 = 1 ∧ a * a = 4 * ((2 * triNat k : ℕ) : ℤ) + 1) =
          {2 * (k : ℤ) + 1, -(2 * (k : ℤ) + 1)} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, _, ha⟩
          have hfac : (a - (2 * (k : ℤ) + 1)) * (a + (2 * (k : ℤ) + 1)) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; omega
          · right; omega
        · rintro (rfl | rfl)
          · refine ⟨⟨by nlinarith, by nlinarith⟩, by omega, hsqk⟩
          · refine ⟨⟨by nlinarith, by nlinarith⟩, by omega, by linarith⟩
      rw [← Finset.sum_filter, hpair,
        Finset.sum_pair (by omega : 2 * (k : ℤ) + 1 ≠ -(2 * (k : ℤ) + 1))]
      norm_num
    · rw [ite_eq_right hex, mul_zero]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      apply ite_eq_right
      rintro ⟨haodd, hasq⟩
      apply hex
      have hpos : ∃ k : ℕ, a.natAbs = 2 * k + 1 := by
        refine ⟨(a.natAbs - 1) / 2, ?_⟩
        omega
      obtain ⟨k, hk⟩ := hpos
      refine ⟨k, ?_⟩
      have h2t := two_mul_triNat k
      have hnat : (a.natAbs : ℤ) * (a.natAbs : ℤ) = a * a := by
        cases Int.natAbs_eq a with
        | inl h => rw [← h]
        | inr h => rw [← neg_mul_neg, ← h]
      have h2t' : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast h2t
      have hka : (a.natAbs : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      have hsq : (2 * (k : ℤ) + 1) * (2 * (k : ℤ) + 1) = 4 * ((2 * m : ℕ) : ℤ) + 1 := by
        rw [← hka, hnat, hasq]
      push_cast at hsq
      have heq : (triNat k : ℤ) = (m : ℤ) := by nlinarith
      exact_mod_cast heq
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2, mul_zero]
    refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
    apply ite_eq_right
    rintro ⟨haodd, hasq⟩
    have ha8 : (a * a) % 8 = 1 := by
      have ha2 : a = 2 * (a / 2) + 1 := by omega
      conv_lhs => rw [ha2]
      have hmod : (2 * (a / 2) + 1) * (2 * (a / 2) + 1) = 4 * ((a / 2) * (a / 2 + 1)) + 1 := by ring
      rw [hmod]
      have hev : (2 : ℤ) ∣ (a / 2) * (a / 2 + 1) := (Int.even_mul_succ_self (a / 2)).two_dvd
      obtain ⟨t, ht⟩ := hev
      rw [ht]; omega
    omega

lemma sq_pos_of_odd {a : ℤ} (h : a % 2 = 1) : 1 ≤ a * a := by
  have h1 : 1 ≤ a ∨ a ≤ -1 := by omega
  rcases h1 with h1 | h1 <;> nlinarith

lemma sq_ge_nine_of_mod_ten {a : ℤ} (h : a % 10 = 3 ∨ a % 10 = 7) : 9 ≤ a * a := by
  have h1 : 3 ≤ a ∨ a ≤ -3 := by omega
  rcases h1 with h1 | h1 <;> nlinarith

lemma dvd_4_sq_sub_one {a : ℤ} (h : a % 2 = 1) : 4 ∣ (a * a - 1) := by
  refine ⟨(a / 2) * (a / 2) + a / 2, ?_⟩
  have ha : a = 2 * (a / 2) + 1 := by omega
  nlinarith

lemma dvd_40_sq_sub_one {a : ℤ} (h : a % 10 = 1 ∨ a % 10 = 9) : 40 ∣ (a * a - 1) := by
  rcases h with h1 | h9
  · set q := a / 10
    have ha : a = 10 * q + 1 := by omega
    rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨10 * k * k + k, ?_⟩; rw [ha, hk]; ring
    · refine ⟨10 * k * k + 11 * k + 3, ?_⟩; rw [ha, hk]; ring
  · set q := a / 10
    have ha : a = 10 * q + 9 := by omega
    rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨10 * k * k + 9 * k + 2, ?_⟩; rw [ha, hk]; ring
    · refine ⟨10 * k * k + 19 * k + 9, ?_⟩; rw [ha, hk]; ring

lemma dvd_40_sq_sub_nine {a : ℤ} (h : a % 10 = 3 ∨ a % 10 = 7) : 40 ∣ (a * a - 9) := by
  rcases h with h3 | h7
  · set q := a / 10
    have ha : a = 10 * q + 3 := by omega
    rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨10 * k * k + 3 * k, ?_⟩; rw [ha, hk]; ring
    · refine ⟨10 * k * k + 13 * k + 4, ?_⟩; rw [ha, hk]; ring
  · set q := a / 10
    have ha : a = 10 * q + 7 := by omega
    rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨10 * k * k + 7 * k + 1, ?_⟩; rw [ha, hk]; ring
    · refine ⟨10 * k * k + 17 * k + 7, ?_⟩; rw [ha, hk]; ring

private lemma sq_add_19_sq_mod_2 (a b : ℤ) : (a * a + 19 * (b * b)) % 2 = (a + b) % 2 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
  rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
  (ring_nf; omega)

lemma mod10_cases_of_sq_add_19_sq {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h5 : (u * u + 19 * (v * v)) % 5 = 0) :
    ((u % 10 = 1 ∨ u % 10 = 9) ∧ (v % 10 = 1 ∨ v % 10 = 9)) ∨
    ((u % 10 = 3 ∨ u % 10 = 7) ∧ (v % 10 = 3 ∨ v % 10 = 7)) ∨
    (u % 10 = 5 ∧ v % 10 = 5) := by
  have h1 : u % 10 = 1 ∨ u % 10 = 3 ∨ u % 10 = 5 ∨ u % 10 = 7 ∨ u % 10 = 9 := by omega
  have h2 : v % 10 = 1 ∨ v % 10 = 3 ∨ v % 10 = 5 ∨ v % 10 = 7 ∨ v % 10 = 9 := by omega
  have hmod5 : ((u % 10) * (u % 10) + 19 * ((v % 10) * (v % 10))) % 5 = 0 := by
    have ha : u = 10 * (u / 10) + u % 10 := by omega
    have hb : v = 10 * (v / 10) + v % 10 := by omega
    have heq : (u * u + 19 * (v * v)) % 5 =
        ((u % 10) * (u % 10) + 19 * ((v % 10) * (v % 10))) % 5 := by
      conv_lhs => rw [ha, hb]
      ring_nf; omega
    omega
  rcases h1 with ha | ha | ha | ha | ha <;>
  rcases h2 with hb | hb | hb | hb | hb <;>
  rw [ha, hb] at hmod5 ⊢ <;>
  omega

end LatticeCoefficients

/-! ### `LN_p236_id20` (Berndt et al. Entry 3.17, Level 19) -/

section Level19_LN_p236_id20

/-- Helper: double-sum expansion of the LHS of `LN_p236_id20` (after multiplying by
`4 q f(-q²) f(-q³⁸)`). -/
private lemma coeff_lhs_id20_theta (n : ℕ) :
    let P19 : ℤ⟦X⟧ :=
      jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 19 (by decide) +
        X ^ 4 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 19 (by decide))
    let B : ℤ := 20 * (n : ℤ) + 20
    (4 * X * P19.expand 2 (by decide)).coeff n =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ)
        then s20 p.1 * s20 p.2 else 0 := by
  intro P19 B
  have h4X : (4 * X * P19.expand 2 (by decide)).coeff n =
      4 * (X * P19.expand 2 (by decide)).coeff n := by
    rw [mul_assoc, show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul]
  rw [h4X]
  -- Check parity of n: for odd p.1, p.2, p.1^2 + 19*p.2^2 ≡ 20 ≡ 4 (mod 8), so n must be odd.
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- n = m + m is even: both sides are 0!
    have hL0 : (X * P19.expand 2 (by decide)).coeff (m + m) = 0 := by
      cases m with
      | zero => simp
      | succ m =>
        have hsucc : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hsucc, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)]
    rw [hL0, mul_zero]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    apply ite_eq_right
    rintro ⟨h1, h2, hsq⟩
    have h1m : (p.1 * p.1) % 8 = 1 := by
      have : p.1 = 2 * (p.1 / 2) + 1 := by omega
      conv_lhs => rw [this]
      have hfac : (2 * (p.1 / 2) + 1) * (2 * (p.1 / 2) + 1) =
          4 * ((p.1 / 2) * (p.1 / 2 + 1)) + 1 := by ring
      rw [hfac]
      obtain ⟨t, ht⟩ := (Int.even_mul_succ_self (p.1 / 2)).two_dvd
      rw [ht]; omega
    have h2m : (p.2 * p.2) % 8 = 1 := by
      have : p.2 = 2 * (p.2 / 2) + 1 := by omega
      conv_lhs => rw [this]
      have hfac : (2 * (p.2 / 2) + 1) * (2 * (p.2 / 2) + 1) =
          4 * ((p.2 / 2) * (p.2 / 2 + 1)) + 1 := by ring
      rw [hfac]
      obtain ⟨t, ht⟩ := (Int.even_mul_succ_self (p.2 / 2)).two_dvd
      rw [ht]; omega
    omega
  · -- n = 2*m + 1 is odd!
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul]
    simp only [P19, map_add, mul_add]
    have hB_ge : 40 * (m : ℤ) + 20 ≤ B := by
      simp only [B]; push_cast; omega
    -- Term G*G:
    have hGG : 4 * (jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 19 (by decide)).coeff m =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
              p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)
          then s20 p.1 * s20 p.2 else 0 := by
      rw [PowerSeries.coeff_mul, Finset.mul_sum]
      have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal m,
          4 * ((jtpPowSeries ℤ 5 2).coeff kl.1 *
            ((jtpPowSeries ℤ 5 2).expand 19 (by decide)).coeff kl.2) =
          if 19 ∣ kl.2 then
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              if ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                 ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 19 : ℕ) : ℤ) + 1)
              then s20 p.1 * s20 p.2 else 0
          else 0 := by
        intro kl hkl
        have hsum : kl.1 + kl.2 = m := HasAntidiagonal.mem_antidiagonal.mp hkl
        by_cases h19 : 19 ∣ kl.2
        · rw [ite_eq_left h19]
          obtain ⟨j, hj⟩ := h19
          have hdiv : kl.2 / 19 = j := by omega
          rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv]
          have h1 := two_mul_coeff_jtpPowSeries_5_2 (d := kl.1) (B := B) (by omega)
          have h2 := two_mul_coeff_jtpPowSeries_5_2 (d := j) (B := B) (by omega)
          calc 4 * ((jtpPowSeries ℤ 5 2).coeff kl.1 * (jtpPowSeries ℤ 5 2).coeff j)
              = (2 * (jtpPowSeries ℤ 5 2).coeff kl.1) * (2 * (jtpPowSeries ℤ 5 2).coeff j) := by
                ring
            _ = (∑ u ∈ Finset.Icc (-B) B,
                  if (u % 10 = 1 ∨ u % 10 = 9) ∧ u * u = 40 * (kl.1 : ℤ) + 1 then s20 u else 0) *
                (∑ v ∈ Finset.Icc (-B) B,
                  if (v % 10 = 1 ∨ v % 10 = 9) ∧ v * v = 40 * (j : ℤ) + 1 then s20 v else 0) := by
                rw [h1, h2]
            _ = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                  (if (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1
                    then s20 p.1 else 0) *
                  (if (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * (j : ℤ) + 1
                    then s20 p.2 else 0) := by
                rw [Finset.sum_mul_sum, Finset.sum_product]
            _ = _ := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                split_ifs <;> simp_all
        · rw [ite_eq_right h19, PowerSeries.coeff_expand_of_not_dvd 19 (by decide) _ h19,
            mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hstep]
      have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal m,
            if 19 ∣ kl.2 then
              ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                if ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                   ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 19 : ℕ) : ℤ) + 1)
                then s20 p.1 * s20 p.2 else 0
            else 0) =
          ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
            ∑ kl ∈ HasAntidiagonal.antidiagonal m,
              if 19 ∣ kl.2 ∧
                 ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                 ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 19 : ℕ) : ℤ) + 1)
              then s20 p.1 * s20 p.2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        split_ifs with h19
        · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h19]
        · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h19]
      rw [hcomm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
          p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)
      · rw [ite_eq_left hp]
        rcases hp with ⟨hp1, hp2, hsq⟩
        have h40_1 : 40 ∣ (p.1 * p.1 - 1) := dvd_40_sq_sub_one hp1
        have h40_2 : 40 ∣ (p.2 * p.2 - 1) := dvd_40_sq_sub_one hp2
        have hnn1 : 0 ≤ (p.1 * p.1 - 1) / 40 := by
          have := sq_pos_of_odd (a := p.1) (by omega); omega
        have hnn2 : 0 ≤ (p.2 * p.2 - 1) / 40 := by
          have := sq_pos_of_odd (a := p.2) (by omega); omega
        set d1 : ℕ := ((p.1 * p.1 - 1) / 40).toNat
        set d2 : ℕ := ((p.2 * p.2 - 1) / 40).toNat
        have hd1 : p.1 * p.1 = 40 * (d1 : ℤ) + 1 := by
          obtain ⟨t, ht⟩ := h40_1
          have : (d1 : ℤ) = t := by simp only [d1]; omega
          omega
        have hd2 : p.2 * p.2 = 40 * (d2 : ℤ) + 1 := by
          obtain ⟨t, ht⟩ := h40_2
          have : (d2 : ℤ) = t := by simp only [d2]; omega
          omega
        have hdm : d1 + 19 * d2 = m := by
          push_cast at hsq; omega
        rw [Finset.sum_eq_single (d1, 19 * d2)]
        · have hcond : 19 ∣ 19 * d2 ∧
              ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (d1 : ℤ) + 1) ∧
              ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((19 * d2 / 19 : ℕ) : ℤ) + 1) := by
            refine ⟨⟨d2, rfl⟩, ⟨hp1, hd1⟩, ⟨hp2, ?_⟩⟩
            rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
          rw [ite_eq_left hcond]
        · intro kl _ hne
          apply ite_eq_right
          rintro ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩
          have hkl1 : kl.1 = d1 := by omega
          have hj2 : j = d2 := by
            rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2; omega
          exact hne (Prod.ext hkl1 (by omega))
        · intro hnot
          exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
      · rw [ite_eq_right hp]
        refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        apply ite_eq_right
        rintro ⟨⟨j, hj⟩, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
        rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
        apply hp
        refine ⟨hp1, hp2, ?_⟩
        push_cast; omega
    -- Term X^4 * H*H:
    have hHH : 4 * (X ^ 4 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 19 (by decide))).coeff m =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
              p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)
          then s20 p.1 * s20 p.2 else 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      by_cases hm4 : 4 ≤ m
      · rw [ite_eq_left hm4, PowerSeries.coeff_mul, Finset.mul_sum]
        have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal (m - 4),
            4 * ((jtpPowSeries ℤ 5 1).coeff kl.1 *
              ((jtpPowSeries ℤ 5 1).expand 19 (by decide)).coeff kl.2) =
            if 19 ∣ kl.2 then
              ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                if ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                   ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 19 : ℕ) : ℤ) + 9)
                then s20 p.1 * s20 p.2 else 0
            else 0 := by
          intro kl hkl
          have hsum : kl.1 + kl.2 = m - 4 := HasAntidiagonal.mem_antidiagonal.mp hkl
          by_cases h19 : 19 ∣ kl.2
          · rw [ite_eq_left h19]
            obtain ⟨j, hj⟩ := h19
            have hdiv : kl.2 / 19 = j := by omega
            rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv]
            have h1 := two_mul_coeff_jtpPowSeries_5_1 (d := kl.1) (B := B) (by omega)
            have h2 := two_mul_coeff_jtpPowSeries_5_1 (d := j) (B := B) (by omega)
            calc 4 * ((jtpPowSeries ℤ 5 1).coeff kl.1 * (jtpPowSeries ℤ 5 1).coeff j)
                = (2 * (jtpPowSeries ℤ 5 1).coeff kl.1) * (2 * (jtpPowSeries ℤ 5 1).coeff j) := by
                  ring
              _ = (∑ u ∈ Finset.Icc (-B) B,
                    if (u % 10 = 3 ∨ u % 10 = 7) ∧ u * u = 40 * (kl.1 : ℤ) + 9 then s20 u else 0) *
                  (∑ v ∈ Finset.Icc (-B) B,
                    if (v % 10 = 3 ∨ v % 10 = 7) ∧ v * v = 40 * (j : ℤ) + 9 then s20 v else 0) := by
                  rw [h1, h2]
              _ = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                    (if (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9
                      then s20 p.1 else 0) *
                    (if (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * (j : ℤ) + 9
                      then s20 p.2 else 0) := by
                  rw [Finset.sum_mul_sum, Finset.sum_product]
              _ = _ := by
                  refine Finset.sum_congr rfl fun p _ ↦ ?_
                  split_ifs <;> simp_all
          · rw [ite_eq_right h19, PowerSeries.coeff_expand_of_not_dvd 19 (by decide) _ h19,
              mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hstep]
        have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal (m - 4),
              if 19 ∣ kl.2 then
                ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                  if ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                     ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 19 : ℕ) : ℤ) + 9)
                  then s20 p.1 * s20 p.2 else 0
              else 0) =
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              ∑ kl ∈ HasAntidiagonal.antidiagonal (m - 4),
                if 19 ∣ kl.2 ∧
                   ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                   ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 19 : ℕ) : ℤ) + 9)
                then s20 p.1 * s20 p.2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun kl _ ↦ ?_
          split_ifs with h19
          · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h19]
          · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h19]
        rw [hcomm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)
        · rw [ite_eq_left hp]
          rcases hp with ⟨hp1, hp2, hsq⟩
          have h40_1 : 40 ∣ (p.1 * p.1 - 9) := dvd_40_sq_sub_nine hp1
          have h40_2 : 40 ∣ (p.2 * p.2 - 9) := dvd_40_sq_sub_nine hp2
          have hnn1 : 0 ≤ (p.1 * p.1 - 9) / 40 := by
            have := sq_ge_nine_of_mod_ten hp1; omega
          have hnn2 : 0 ≤ (p.2 * p.2 - 9) / 40 := by
            have := sq_ge_nine_of_mod_ten hp2; omega
          set d1 : ℕ := ((p.1 * p.1 - 9) / 40).toNat
          set d2 : ℕ := ((p.2 * p.2 - 9) / 40).toNat
          have hd1 : p.1 * p.1 = 40 * (d1 : ℤ) + 9 := by
            obtain ⟨t, ht⟩ := h40_1
            have : (d1 : ℤ) = t := by simp only [d1]; omega
            omega
          have hd2 : p.2 * p.2 = 40 * (d2 : ℤ) + 9 := by
            obtain ⟨t, ht⟩ := h40_2
            have : (d2 : ℤ) = t := by simp only [d2]; omega
            omega
          have hdm : d1 + 19 * d2 = m - 4 := by
            push_cast at hsq; omega
          rw [Finset.sum_eq_single (d1, 19 * d2)]
          · have hcond : 19 ∣ 19 * d2 ∧
                ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (d1 : ℤ) + 9) ∧
                ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((19 * d2 / 19 : ℕ) : ℤ) + 9) := by
              refine ⟨⟨d2, rfl⟩, ⟨hp1, hd1⟩, ⟨hp2, ?_⟩⟩
              rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
            rw [ite_eq_left hcond]
          · intro kl _ hne
            apply ite_eq_right
            rintro ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩
            have hkl1 : kl.1 = d1 := by omega
            have hj2 : j = d2 := by
              rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2; omega
            exact hne (Prod.ext hkl1 (by omega))
          · intro hnot
            exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
        · rw [ite_eq_right hp]
          refine Finset.sum_eq_zero fun kl hkl ↦ ?_
          apply ite_eq_right
          rintro ⟨⟨j, hj⟩, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
          have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
          rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
          apply hp
          refine ⟨hp1, hp2, ?_⟩
          push_cast; omega
      · rw [ite_eq_right hm4, mul_zero]
        refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
        apply ite_eq_right
        rintro ⟨hp1, hp2, hsq⟩
        have hge1 : 9 ≤ p.1 * p.1 := by
          have : 3 ≤ p.1 ∨ p.1 ≤ -3 := by omega
          rcases this with h | h <;> nlinarith
        have hge2 : 9 ≤ p.2 * p.2 := by
          have : 3 ≤ p.2 ∨ p.2 ≤ -3 := by omega
          rcases this with h | h <;> nlinarith
        push_cast at hsq
        omega
    -- Combine G*G + X^4*H*H:
    rw [hGG, hHH, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hsq : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
        p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)
    · rw [ite_eq_left hsq]
      rcases hsq with ⟨h1, h2, hsum⟩
      have h5 : (p.1 * p.1 + 19 * (p.2 * p.2)) % 5 = 0 := by omega
      have h10 := mod10_cases_of_sq_add_19_sq h1 h2 h5
      rcases h10 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hnot : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_left ⟨ha, hb, hsum⟩, ite_eq_right hnot, add_zero]
      · have hnot : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
            p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_right hnot, ite_eq_left ⟨ha, hb, hsum⟩, zero_add]
      · have hs0 : s20 p.1 = 0 := by
          unfold s20
          have : p.1 % 20 = 5 ∨ p.1 % 20 = 15 := by omega
          rcases this with h | h <;> simp [h]
        have hnot1 : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
            p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        have hnot3 : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_right hnot1, ite_eq_right hnot3, hs0, zero_mul, add_zero]
    · rw [ite_eq_right hsq]
      have hnot1 : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
          p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)) := by
        rintro ⟨ha, hb, hs⟩; exact hsq ⟨by omega, by omega, hs⟩
      have hnot3 : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
          p.1 * p.1 + 19 * (p.2 * p.2) = 20 * ((2 * m + 1 : ℕ) : ℤ)) := by
        rintro ⟨ha, hb, hs⟩; exact hsq ⟨by omega, by omega, hs⟩
      rw [ite_eq_right hnot1, ite_eq_right hnot3, add_zero]

/-- Helper: double-sum expansion of `(φ(q) φ(q¹⁹) - φ(-q) φ(-q¹⁹)).coeff n`. -/
private lemma coeff_phi_diff_19 (n : ℕ) :
    let B : ℤ := 20 * (n : ℤ) + 20
    (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 19 (by decide) -
      negSubst ℤ (ramanujanPhi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 19 (by decide)).coeff n =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if (p.1 + p.2) % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = (n : ℤ) then (2 : ℤ) else 0 := by
  intro B
  have hneg : negSubst ℤ (ramanujanPhi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 19 (by decide) =
      negSubst ℤ (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 19 (by decide)) := by
    rw [map_mul]
    congr 1
    ext k
    by_cases h19 : 19 ∣ k
    · obtain ⟨j, rfl⟩ := h19
      rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_negSubst,
        PowerSeries.coeff_expand_mul]
      have hpow : (-1 : ℤ) ^ (19 * j) = (-1 : ℤ) ^ j := by
        rw [show 19 * j = 2 * (9 * j) + j by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hpow]
    · rw [PowerSeries.coeff_expand_of_not_dvd 19 (by decide) _ h19, coeff_negSubst,
        PowerSeries.coeff_expand_of_not_dvd 19 (by decide) _ h19, mul_zero]
  rw [hneg, map_sub, coeff_negSubst]
  have hphi_prod : (ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 19 (by decide)).coeff n =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if p.1 * p.1 + 19 * (p.2 * p.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [PowerSeries.coeff_mul]
    have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal n,
        (ramanujanPhi ℤ).coeff kl.1 * ((ramanujanPhi ℤ).expand 19 (by decide)).coeff kl.2 =
          if 19 ∣ kl.2 then
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              if p.1 * p.1 = (kl.1 : ℤ) ∧ p.2 * p.2 = ((kl.2 / 19 : ℕ) : ℤ) then (1 : ℤ) else 0
          else 0 := by
      intro kl hkl
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
      by_cases h19 : 19 ∣ kl.2
      · rw [ite_eq_left h19]
        obtain ⟨j, hj⟩ := h19
        have hdiv : kl.2 / 19 = j := by omega
        rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv,
          coeff_ramanujanPhi_eq_sum (B := B) (by omega),
          coeff_ramanujanPhi_eq_sum (B := B) (by omega),
          Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp_all
      · rw [ite_eq_right h19, PowerSeries.coeff_expand_of_not_dvd 19 (by decide) _ h19, mul_zero]
    rw [Finset.sum_congr rfl hstep]
    have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal n,
          if 19 ∣ kl.2 then
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              if p.1 * p.1 = (kl.1 : ℤ) ∧ p.2 * p.2 = ((kl.2 / 19 : ℕ) : ℤ) then (1 : ℤ) else 0
          else 0) =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          ∑ kl ∈ HasAntidiagonal.antidiagonal n,
            if 19 ∣ kl.2 ∧ p.1 * p.1 = (kl.1 : ℤ) ∧ p.2 * p.2 = ((kl.2 / 19 : ℕ) : ℤ)
            then (1 : ℤ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      split_ifs with h19
      · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h19]
      · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h19]
    rw [hcomm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 * p.1 + 19 * (p.2 * p.2) = (n : ℤ)
    · rw [ite_eq_left hp]
      set d1 : ℕ := (p.1 * p.1).toNat
      set d2 : ℕ := (p.2 * p.2).toNat
      have hd1 : (d1 : ℤ) = p.1 * p.1 := Int.toNat_of_nonneg (mul_self_nonneg p.1)
      have hd2 : (d2 : ℤ) = p.2 * p.2 := Int.toNat_of_nonneg (mul_self_nonneg p.2)
      have hdm : d1 + 19 * d2 = n := by omega
      rw [Finset.sum_eq_single (d1, 19 * d2)]
      · have hcond : 19 ∣ 19 * d2 ∧ p.1 * p.1 = (d1 : ℤ) ∧
            p.2 * p.2 = ((19 * d2 / 19 : ℕ) : ℤ) := by
          refine ⟨⟨d2, rfl⟩, hd1.symm, ?_⟩
          rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
        rw [ite_eq_left hcond]
      · intro kl _ hne
        apply ite_eq_right
        rintro ⟨⟨j, hj⟩, h1, h2⟩
        rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
        exact hne (Prod.ext (by omega) (by omega))
      · intro hnot
        exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
    · rw [ite_eq_right hp]
      refine Finset.sum_eq_zero fun kl hkl ↦ ?_
      apply ite_eq_right
      rintro ⟨⟨j, hj⟩, h1, h2⟩
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
      rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
      omega
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : (-1 : ℤ) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by ring, pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_mul, sub_self]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    apply ite_eq_right
    rintro ⟨hodd, hsq⟩
    have hpar := sq_add_19_sq_mod_2 p.1 p.2
    omega
  · have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpow, neg_one_mul, sub_neg_eq_add, ← two_mul, hphi_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hsq : p.1 * p.1 + 19 * (p.2 * p.2) = ((2 * m + 1 : ℕ) : ℤ)
    · have hodd : (p.1 + p.2) % 2 = 1 := by
        have hpar := sq_add_19_sq_mod_2 p.1 p.2
        omega
      rw [ite_eq_left hsq, ite_eq_left ⟨hodd, hsq⟩, mul_one]
    · rw [ite_eq_right hsq, ite_eq_right (fun h ↦ hsq h.2), mul_zero]

/-- Helper: double-sum expansion of `(4 * X⁵ * ψ(q²) * ψ(q³⁸)).coeff n`. -/
private lemma coeff_psi_prod_19 (n : ℕ) :
    let B : ℤ := 20 * (n : ℤ) + 20
    (4 * X ^ 5 * ((ramanujanPsi ℤ).expand 2 (by decide) *
        (ramanujanPsi ℤ).expand 38 (by decide))).coeff n =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ)
        then (1 : ℤ) else 0 := by
  intro B
  have h38 : (ramanujanPsi ℤ).expand 38 (by decide) =
      ((ramanujanPsi ℤ).expand 2 (by decide)).expand 19 (by decide) :=
    (expand_expand_eq ℤ (a := 2) (b := 19) (by decide) (by decide) (ramanujanPsi ℤ)).symm
  rw [h38, mul_assoc, show (4 : ℤ⟦X⟧) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  by_cases hn5 : 5 ≤ n
  · rw [ite_eq_left hn5, PowerSeries.coeff_mul, Finset.mul_sum]
    have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal (n - 5),
        4 * (((ramanujanPsi ℤ).expand 2 (by decide)).coeff kl.1 *
          (((ramanujanPsi ℤ).expand 2 (by decide)).expand 19 (by decide)).coeff kl.2) =
        if 19 ∣ kl.2 then
          ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
            if (p.1 % 2 = 1 ∧ p.1 * p.1 = 4 * (kl.1 : ℤ) + 1) ∧
               (p.2 % 2 = 1 ∧ p.2 * p.2 = 4 * ((kl.2 / 19 : ℕ) : ℤ) + 1)
            then (1 : ℤ) else 0
        else 0 := by
      intro kl hkl
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
      by_cases h19 : 19 ∣ kl.2
      · rw [ite_eq_left h19]
        obtain ⟨j, hj⟩ := h19
        have hdiv : kl.2 / 19 = j := by omega
        rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv]
        have h1 := two_mul_coeff_ramanujanPsi_expand_two (d := kl.1) (B := B) (by omega)
        have h2 := two_mul_coeff_ramanujanPsi_expand_two (d := j) (B := B) (by omega)
        calc 4 * (((ramanujanPsi ℤ).expand 2 (by decide)).coeff kl.1 *
              ((ramanujanPsi ℤ).expand 2 (by decide)).coeff j)
            = (2 * ((ramanujanPsi ℤ).expand 2 (by decide)).coeff kl.1) *
              (2 * ((ramanujanPsi ℤ).expand 2 (by decide)).coeff j) := by ring
          _ = (∑ u ∈ Finset.Icc (-B) B,
                if u % 2 = 1 ∧ u * u = 4 * (kl.1 : ℤ) + 1 then (1 : ℤ) else 0) *
              (∑ v ∈ Finset.Icc (-B) B,
                if v % 2 = 1 ∧ v * v = 4 * (j : ℤ) + 1 then (1 : ℤ) else 0) := by
              rw [h1, h2]
          _ = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                (if p.1 % 2 = 1 ∧ p.1 * p.1 = 4 * (kl.1 : ℤ) + 1 then (1 : ℤ) else 0) *
                (if p.2 % 2 = 1 ∧ p.2 * p.2 = 4 * (j : ℤ) + 1 then (1 : ℤ) else 0) := by
              rw [Finset.sum_mul_sum, Finset.sum_product]
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              split_ifs <;> simp_all
      · rw [ite_eq_right h19, PowerSeries.coeff_expand_of_not_dvd 19 (by decide) _ h19,
          mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hstep]
    have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal (n - 5),
          if 19 ∣ kl.2 then
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              if (p.1 % 2 = 1 ∧ p.1 * p.1 = 4 * (kl.1 : ℤ) + 1) ∧
                 (p.2 % 2 = 1 ∧ p.2 * p.2 = 4 * ((kl.2 / 19 : ℕ) : ℤ) + 1)
              then (1 : ℤ) else 0
          else 0) =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          ∑ kl ∈ HasAntidiagonal.antidiagonal (n - 5),
            if 19 ∣ kl.2 ∧
               (p.1 % 2 = 1 ∧ p.1 * p.1 = 4 * (kl.1 : ℤ) + 1) ∧
               (p.2 % 2 = 1 ∧ p.2 * p.2 = 4 * ((kl.2 / 19 : ℕ) : ℤ) + 1)
            then (1 : ℤ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      split_ifs with h19
      · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h19]
      · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h19]
    rw [hcomm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ)
    · rw [ite_eq_left hp]
      rcases hp with ⟨h1, h2, hsq⟩
      have h4_1 : 4 ∣ (p.1 * p.1 - 1) := dvd_4_sq_sub_one h1
      have h4_2 : 4 ∣ (p.2 * p.2 - 1) := dvd_4_sq_sub_one h2
      have hge1 : 1 ≤ p.1 * p.1 := sq_pos_of_odd h1
      have hge2 : 1 ≤ p.2 * p.2 := sq_pos_of_odd h2
      set d1 : ℕ := ((p.1 * p.1 - 1) / 4).toNat
      set d2 : ℕ := ((p.2 * p.2 - 1) / 4).toNat
      have hd1 : p.1 * p.1 = 4 * (d1 : ℤ) + 1 := by
        obtain ⟨t, ht⟩ := h4_1
        have : (d1 : ℤ) = t := by simp only [d1]; omega
        omega
      have hd2 : p.2 * p.2 = 4 * (d2 : ℤ) + 1 := by
        obtain ⟨t, ht⟩ := h4_2
        have : (d2 : ℤ) = t := by simp only [d2]; omega
        omega
      have hdm : d1 + 19 * d2 = n - 5 := by omega
      rw [Finset.sum_eq_single (d1, 19 * d2)]
      · have hcond : 19 ∣ 19 * d2 ∧
            (p.1 % 2 = 1 ∧ p.1 * p.1 = 4 * (d1 : ℤ) + 1) ∧
            (p.2 % 2 = 1 ∧ p.2 * p.2 = 4 * ((19 * d2 / 19 : ℕ) : ℤ) + 1) := by
          refine ⟨⟨d2, rfl⟩, ⟨h1, hd1⟩, ⟨h2, ?_⟩⟩
          rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
        rw [ite_eq_left hcond]
      · intro kl _ hne
        apply ite_eq_right
        rintro ⟨⟨j, hj⟩, ⟨_, hs1⟩, ⟨_, hs2⟩⟩
        rw [hj, Nat.mul_div_cancel_left j (by decide)] at hs2
        exact hne (Prod.ext (by omega) (by omega))
      · intro hnot
        exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
    · rw [ite_eq_right hp]
      refine Finset.sum_eq_zero fun kl hkl ↦ ?_
      apply ite_eq_right
      rintro ⟨⟨j, hj⟩, ⟨h1, hs1⟩, ⟨h2, hs2⟩⟩
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
      rw [hj, Nat.mul_div_cancel_left j (by decide)] at hs2
      apply hp
      refine ⟨h1, h2, ?_⟩
      omega
  · rw [ite_eq_right hn5, mul_zero]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    apply ite_eq_right
    rintro ⟨h1, h2, hsq⟩
    have hge1 : 1 ≤ p.1 * p.1 := by
      have : 1 ≤ p.1 ∨ p.1 ≤ -1 := by omega
      rcases this with h | h <;> nlinarith
    have hge2 : 1 ≤ p.2 * p.2 := by
      have : 1 ≤ p.2 ∨ p.2 ≤ -1 := by omega
      rcases this with h | h <;> nlinarith
    omega

/-- **Core Theta Identity for `LN_p236_id20` (Berndt Entry 3.17, Level 19)** over `ℤ`:
`4 q (G(q²) G(q³⁸) + q⁸ H(q²) H(q³⁸)) f(-q²) f(-q³⁸) = φ(q) φ(q¹⁹) - φ(-q) φ(-q¹⁹) - 4 q⁵ ψ(q²) ψ(q³⁸)`.
Proved by an exact pointwise `ℤ × ℤ` Brahmagupta-Fibonacci bijection for `20 (x² + 19 y²) = (x + 19 y)² + 19 (x - y)²`. -/
theorem ln_p236_id20_theta_int :
    let P19 : ℤ⟦X⟧ :=
      jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 19 (by decide) +
        X ^ 4 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 19 (by decide))
    4 * X * P19.expand 2 (by decide) =
      ramanujanPhi ℤ * (ramanujanPhi ℤ).expand 19 (by decide) -
      negSubst ℤ (ramanujanPhi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 19 (by decide) -
      4 * X ^ 5 * ((ramanujanPsi ℤ).expand 2 (by decide) *
        (ramanujanPsi ℤ).expand 38 (by decide)) := by
  intro P19
  ext n
  rw [map_sub, coeff_lhs_id20_theta n, coeff_phi_diff_19 n, coeff_psi_prod_19 n]
  set B : ℤ := 20 * (n : ℤ) + 20
  set S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by simp only [B]; omega
  -- Apply the pointwise indicator identity on S:
  have hL : (∑ p ∈ S,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ)
        then s20 p.1 * s20 p.2 else 0) =
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
          (p.1 - p.2) % 20 = 0 then (1 : ℤ) else 0) +
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
          (p.1 + p.2) % 20 = 0 then (1 : ℤ) else 0) -
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
          (p.1 - p.2) % 20 = 10 then (1 : ℤ) else 0) -
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
          (p.1 + p.2) % 20 = 10 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ)
    · rw [ite_eq_left hp, s20_mul_eq_indicators hp.1 hp.2.1 (by rw [hp.2.2]; omega)]
      simp [hp.1, hp.2.1, hp.2.2]
    · rw [ite_eq_right hp]
      have hnot : ∀ Q : Prop,
          ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧ Q) :=
        fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right (hnot _), ite_eq_right (hnot _), ite_eq_right (hnot _),
        ite_eq_right (hnot _)]
      ring
  rw [hL]
  -- Bijection 1: (u, v) with u ≡ v (20) ↔ (x, y) with x + y odd, x² + 19 y² = n
  have hBij1 : (∑ p ∈ S,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
            (p.1 - p.2) % 20 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if (p.1 + p.2) % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = (n : ℤ)
        then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ ((p.1 + 19 * p.2) / 20, (p.1 - p.2) / 20))
      (fun q ↦ (q.1 + 19 * q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨h1, h2, hsq, h20⟩
      have hd1 : 20 ∣ (p.1 + 19 * p.2) := by omega
      have hd2 : 20 ∣ (p.1 - p.2) := by omega
      have hx : 20 * ((p.1 + 19 * p.2) / 20) = p.1 + 19 * p.2 := Int.mul_ediv_cancel' hd1
      have hy : 20 * ((p.1 - p.2) / 20) = p.1 - p.2 := Int.mul_ediv_cancel' hd2
      have hqsq : ((p.1 + 19 * p.2) / 20) * ((p.1 + 19 * p.2) / 20) +
          19 * (((p.1 - p.2) / 20) * ((p.1 - p.2) / 20)) = (n : ℤ) := by
        have h400 : 400 * (((p.1 + 19 * p.2) / 20) * ((p.1 + 19 * p.2) / 20) +
            19 * (((p.1 - p.2) / 20) * ((p.1 - p.2) / 20))) =
            20 * (p.1 * p.1 + 19 * (p.2 * p.2)) := by
          calc 400 * (((p.1 + 19 * p.2) / 20) * ((p.1 + 19 * p.2) / 20) +
                19 * (((p.1 - p.2) / 20) * ((p.1 - p.2) / 20)))
              = (20 * ((p.1 + 19 * p.2) / 20)) * (20 * ((p.1 + 19 * p.2) / 20)) +
                19 * ((20 * ((p.1 - p.2) / 20)) * (20 * ((p.1 - p.2) / 20))) := by ring
            _ = (p.1 + 19 * p.2) * (p.1 + 19 * p.2) + 19 * ((p.1 - p.2) * (p.1 - p.2)) := by
                rw [hx, hy]
            _ = 20 * (p.1 * p.1 + 19 * (p.2 * p.2)) := by ring
        omega
      refine ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, ?_, hqsq⟩
      omega
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      rcases hq.2 with ⟨hodd, hsq⟩
      have hpsq : (q.1 + 19 * q.2) * (q.1 + 19 * q.2) + 19 * ((q.1 - q.2) * (q.1 - q.2)) =
          20 * (n : ℤ) := by nlinarith
      refine ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨_, _, _, h20⟩
      ext <;> dsimp <;> omega
    · intro q _
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  -- Bijection 2: (u, v) with u ≡ -v (20) ↔ (u, -v) with u ≡ v (20)
  have hBij2 : (∑ p ∈ S,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
            (p.1 + p.2) % 20 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ S,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
            (p.1 - p.2) % 20 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · intro p hp
      refine ⟨(p.1, -p.2), ?_, by simp⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm20 : (p.1 - -p.2) % 20 = 0 ↔ (p.1 + p.2) % 20 = 0 := by omega
      simp only [hm2, hm20, neg_mul_neg]
  -- Bijection 3: (u, v) with u ≡ v + 10 (20) ↔ (a, b) odd, a ≡ -b (4), a² + 19 b² = 4n
  have hBij3 : (∑ p ∈ S,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
            (p.1 - p.2) % 20 = 10 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ) ∧
          (p.1 + p.2) % 4 = 0 then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ ((p.1 + 19 * p.2) / 10, (p.1 - p.2) / 10))
      (fun q ↦ ((q.1 + 19 * q.2) / 2, (q.1 - q.2) / 2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨h1, h2, hsq, h10⟩
      have hd1 : 10 ∣ (p.1 + 19 * p.2) := by omega
      have hd2 : 10 ∣ (p.1 - p.2) := by omega
      have ha : 10 * ((p.1 + 19 * p.2) / 10) = p.1 + 19 * p.2 := Int.mul_ediv_cancel' hd1
      have hb : 10 * ((p.1 - p.2) / 10) = p.1 - p.2 := Int.mul_ediv_cancel' hd2
      have hqsq : ((p.1 + 19 * p.2) / 10) * ((p.1 + 19 * p.2) / 10) +
          19 * (((p.1 - p.2) / 10) * ((p.1 - p.2) / 10)) = 4 * (n : ℤ) := by
        have h100 : 100 * (((p.1 + 19 * p.2) / 10) * ((p.1 + 19 * p.2) / 10) +
            19 * (((p.1 - p.2) / 10) * ((p.1 - p.2) / 10))) =
            20 * (p.1 * p.1 + 19 * (p.2 * p.2)) := by
          calc 100 * (((p.1 + 19 * p.2) / 10) * ((p.1 + 19 * p.2) / 10) +
                19 * (((p.1 - p.2) / 10) * ((p.1 - p.2) / 10)))
              = (10 * ((p.1 + 19 * p.2) / 10)) * (10 * ((p.1 + 19 * p.2) / 10)) +
                19 * ((10 * ((p.1 - p.2) / 10)) * (10 * ((p.1 - p.2) / 10))) := by ring
            _ = (p.1 + 19 * p.2) * (p.1 + 19 * p.2) + 19 * ((p.1 - p.2) * (p.1 - p.2)) := by
                rw [ha, hb]
            _ = 20 * (p.1 * p.1 + 19 * (p.2 * p.2)) := by ring
        omega
      refine ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, by omega, by omega, hqsq, by omega⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      rcases hq.2 with ⟨h1, h2, hsq, h4⟩
      have hd1 : 2 ∣ (q.1 + 19 * q.2) := by omega
      have hd2 : 2 ∣ (q.1 - q.2) := by omega
      have hu : 2 * ((q.1 + 19 * q.2) / 2) = q.1 + 19 * q.2 := Int.mul_ediv_cancel' hd1
      have hv : 2 * ((q.1 - q.2) / 2) = q.1 - q.2 := Int.mul_ediv_cancel' hd2
      have hpsq : ((q.1 + 19 * q.2) / 2) * ((q.1 + 19 * q.2) / 2) +
          19 * (((q.1 - q.2) / 2) * ((q.1 - q.2) / 2)) = 20 * (n : ℤ) := by
        have h4m : 4 * (((q.1 + 19 * q.2) / 2) * ((q.1 + 19 * q.2) / 2) +
            19 * (((q.1 - q.2) / 2) * ((q.1 - q.2) / 2))) =
            20 * (q.1 * q.1 + 19 * (q.2 * q.2)) := by
          calc 4 * (((q.1 + 19 * q.2) / 2) * ((q.1 + 19 * q.2) / 2) +
                19 * (((q.1 - q.2) / 2) * ((q.1 - q.2) / 2)))
              = (2 * ((q.1 + 19 * q.2) / 2)) * (2 * ((q.1 + 19 * q.2) / 2)) +
                19 * ((2 * ((q.1 - q.2) / 2)) * (2 * ((q.1 - q.2) / 2))) := by ring
            _ = (q.1 + 19 * q.2) * (q.1 + 19 * q.2) + 19 * ((q.1 - q.2) * (q.1 - q.2)) := by
                rw [hu, hv]
            _ = 20 * (q.1 * q.1 + 19 * (q.2 * q.2)) := by ring
        omega
      refine ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨_, _, _, h10⟩
      ext <;> dsimp <;> omega
    · intro q hq
      rw [Finset.mem_filter] at hq
      rcases hq.2 with ⟨h1, h2, _, _⟩
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  -- Bijection 4: (u, v) with u ≡ -v + 10 (20) ↔ (a, b) odd, a ≡ b (4), a² + 19 b² = 4n
  have hBij4 : (∑ p ∈ S,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
            (p.1 + p.2) % 20 = 10 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ) ∧
          (p.1 - p.2) % 4 = 0 then (1 : ℤ) else 0 := by
    have hflip : (∑ p ∈ S,
          if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
              (p.1 + p.2) % 20 = 10 then (1 : ℤ) else 0) =
        ∑ p ∈ S,
          if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 20 * (n : ℤ) ∧
              (p.1 - p.2) % 20 = 10 then (1 : ℤ) else 0 := by
      refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1, by omega, by omega⟩
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (by omega)
      · intro p hp
        refine ⟨(p.1, -p.2), ?_, by simp⟩
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1, by omega, by omega⟩
      · intro p _
        have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
        have hm20 : (p.1 - -p.2) % 20 = 10 ↔ (p.1 + p.2) % 20 = 10 := by omega
        simp only [hm2, hm20, neg_mul_neg]
    rw [hflip, hBij3]
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · intro p hp
      refine ⟨(p.1, -p.2), ?_, by simp⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm4 : (p.1 - -p.2) % 4 = 0 ↔ (p.1 + p.2) % 4 = 0 := by omega
      simp only [hm2, hm4, neg_mul_neg]
  -- Combine all 4 bijections!
  rw [hBij2, hBij1, hBij3, hBij4]
  have h12 : (∑ p ∈ S, if (p.1 + p.2) % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = (n : ℤ)
        then (1 : ℤ) else 0) +
      (∑ p ∈ S, if (p.1 + p.2) % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = (n : ℤ)
        then (1 : ℤ) else 0) =
      ∑ p ∈ S, if (p.1 + p.2) % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = (n : ℤ)
        then (2 : ℤ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> norm_num
  have h34 : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ) ∧
        (p.1 + p.2) % 4 = 0 then (1 : ℤ) else 0) +
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ) ∧
        (p.1 - p.2) % 4 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ)
        then (1 : ℤ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ)
    · rw [ite_eq_left hp]
      by_cases h4 : (p.1 + p.2) % 4 = 0
      · have h4' : (p.1 - p.2) % 4 ≠ 0 := by omega
        simp [hp.1, hp.2.1, hp.2.2, h4, h4']
      · have h4' : (p.1 - p.2) % 4 = 0 := by omega
        simp [hp.1, hp.2.1, hp.2.2, h4, h4']
    · rw [ite_eq_right hp]
      have hnot : ∀ Q : Prop,
          ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 19 * (p.2 * p.2) = 4 * (n : ℤ) ∧ Q) :=
        fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right (hnot _), ite_eq_right (hnot _), add_zero]
  linarith

/--
Catalog ID: LN_p236_id20
**Ramanujan's Level-19 Rogers-Ramanujan Identity** (Book p. 236, line 22; Berndt et al. Entry 3.17),
expressed faithfully in `R⟦X⟧` over any commutative ring `R` via `x = q²` (clearing the `4 q`
factor and using `PowerSeries.invOfUnit` for the unit `χ(-q²)² χ(-q³⁸)²`):
$$4 q \big(G(q^2) G(q^{38}) + q^8 H(q^2) H(q^{38})\big)
  = \big(\chi(q) \chi(q^{19})\big)^2 - \big(\chi(-q) \chi(-q^{19})\big)^2
    - \frac{4 q^5}{\big(\chi(-q^2) \chi(-q^{38})\big)^2}.$$
-/
theorem ln_p236_id20 (R : Type*) [CommRing R] :
    4 * X * ((rogersG R).expand 2 (by decide) * (rogersG R).expand 38 (by decide) +
        X ^ 8 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 38 (by decide))) =
      (ramanujanChi R * (ramanujanChi R).expand 19 (by decide)) ^ 2 -
      (negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 19 (by decide)) ^ 2 -
      4 * X ^ 5 * PowerSeries.invOfUnit
        (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
          (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) 1 := by
  -- Multiply both sides by the unit u = f(-q²) * f(-q³⁸)
  set u : R⟦X⟧ := eulerProdPow R 2 * eulerProdPow R 38
  have hu : IsUnit u := (isUnit_eulerProdPow R (by decide)).mul (isUnit_eulerProdPow R (by decide))
  apply hu.mul_right_cancel
  -- Lift the integer theta identity to R
  have htheta :
      4 * X * (jtpPowSeries R 5 2 * (jtpPowSeries R 5 2).expand 19 (by decide) +
        X ^ 4 * (jtpPowSeries R 5 1 * (jtpPowSeries R 5 1).expand 19 (by decide))).expand 2 (by decide) =
      ramanujanPhi R * (ramanujanPhi R).expand 19 (by decide) -
      negSubst R (ramanujanPhi R) * (negSubst R (ramanujanPhi R)).expand 19 (by decide) -
      4 * X ^ 5 * ((ramanujanPsi R).expand 2 (by decide) *
        (ramanujanPsi R).expand 38 (by decide)) := by
    have hZ := congrArg (PowerSeries.map (Int.castRingHom R)) ln_p236_id20_theta_int
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat, map_expand, map_negSubst,
      map_jtpPowSeries, map_ramanujanPhi, map_ramanujanPsi] using hZ
  -- Show LHS * u equals LHS of htheta
  have hLHS :
      4 * X * ((rogersG R).expand 2 (by decide) * (rogersG R).expand 38 (by decide) +
          X ^ 8 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 38 (by decide))) * u =
      4 * X * (jtpPowSeries R 5 2 * (jtpPowSeries R 5 2).expand 19 (by decide) +
        X ^ 4 * (jtpPowSeries R 5 1 * (jtpPowSeries R 5 1).expand 19 (by decide))).expand 2 (by decide) := by
    have hG2 : (rogersG R).expand 2 (by decide) * eulerProdPow R 2 =
        (jtpPowSeries R 5 2).expand 2 (by decide) := by
      rw [eulerProdPow_eq_expand R (by decide), ← map_mul, rogersG_mul_eulerProd_eq_theta]
    have hG38 : (rogersG R).expand 38 (by decide) * eulerProdPow R 38 =
        ((jtpPowSeries R 5 2).expand 19 (by decide)).expand 2 (by decide) := by
      rw [expand_expand_eq R (a := 19) (b := 2) (by decide) (by decide),
        eulerProdPow_eq_expand R (by decide), ← map_mul, rogersG_mul_eulerProd_eq_theta]
    have hH2 : (rogersH R).expand 2 (by decide) * eulerProdPow R 2 =
        (jtpPowSeries R 5 1).expand 2 (by decide) := by
      rw [eulerProdPow_eq_expand R (by decide), ← map_mul, rogersH_mul_eulerProd_eq_theta]
    have hH38 : (rogersH R).expand 38 (by decide) * eulerProdPow R 38 =
        ((jtpPowSeries R 5 1).expand 19 (by decide)).expand 2 (by decide) := by
      rw [expand_expand_eq R (a := 19) (b := 2) (by decide) (by decide),
        eulerProdPow_eq_expand R (by decide), ← map_mul, rogersH_mul_eulerProd_eq_theta]
    have hX8 : (X ^ 4 : R⟦X⟧).expand 2 (by decide) = X ^ 8 := by
      rw [map_pow, PowerSeries.expand_X, ← pow_mul]
    simp only [map_add, map_mul, hX8, u]
    calc 4 * X * ((rogersG R).expand 2 (by decide) * (rogersG R).expand 38 (by decide) +
            X ^ 8 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 38 (by decide))) *
          (eulerProdPow R 2 * eulerProdPow R 38)
        = 4 * X * (((rogersG R).expand 2 (by decide) * eulerProdPow R 2) *
            ((rogersG R).expand 38 (by decide) * eulerProdPow R 38) +
            X ^ 8 * (((rogersH R).expand 2 (by decide) * eulerProdPow R 2) *
              ((rogersH R).expand 38 (by decide) * eulerProdPow R 38))) := by ring
      _ = _ := by rw [hG2, hG38, hH2, hH38]
  -- Show RHS * u equals RHS of htheta
  have hRHS :
      ((ramanujanChi R * (ramanujanChi R).expand 19 (by decide)) ^ 2 -
        (negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 19 (by decide)) ^ 2 -
        4 * X ^ 5 * PowerSeries.invOfUnit
          (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
            (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) 1) * u =
      ramanujanPhi R * (ramanujanPhi R).expand 19 (by decide) -
      negSubst R (ramanujanPhi R) * (negSubst R (ramanujanPhi R)).expand 19 (by decide) -
      4 * X ^ 5 * ((ramanujanPsi R).expand 2 (by decide) *
        (ramanujanPsi R).expand 38 (by decide)) := by
    have hPhi19 : (ramanujanPhi R).expand 19 (by decide) =
        eulerProdPow R 38 * ((ramanujanChi R).expand 19 (by decide)) ^ 2 := by
      rw [ramanujanPhi_eq_prod, map_mul, map_pow, eulerProdPow_eq_expand R (by decide),
        expand_expand_eq R (a := 2) (b := 19) (by decide) (by decide),
        ← eulerProdPow_eq_expand R (by decide)]
    have hPhiNeg19 : (negSubst R (ramanujanPhi R)).expand 19 (by decide) =
        eulerProdPow R 38 * ((negSubst R (ramanujanChi R)).expand 19 (by decide)) ^ 2 := by
      rw [negSubst_ramanujanPhi_eq_eulerProdPow_mul_chi_sq, map_mul, map_pow,
        eulerProdPow_eq_expand R (by decide),
        expand_expand_eq R (a := 2) (b := 19) (by decide) (by decide),
        ← eulerProdPow_eq_expand R (by decide)]
    have hPsiInv :
        PowerSeries.invOfUnit
          (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
            (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) 1 * u =
        (ramanujanPsi R).expand 2 (by decide) * (ramanujanPsi R).expand 38 (by decide) := by
      have hc : (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
          (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2).constantCoeff = 1 := by
        simp
      have hu2 : IsUnit (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
          (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, hc]
        exact isUnit_one
      have hPsi2 : (ramanujanPsi R).expand 2 (by decide) *
          ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2 = eulerProdPow R 2 := by
        rw [← map_pow, ← map_mul, ramanujanPsi_mul_negSubst_chi_sq,
          eulerProdPow_eq_expand R (by decide)]
      have hPsi38 : (ramanujanPsi R).expand 38 (by decide) *
          ((negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2 = eulerProdPow R 38 := by
        rw [← map_pow, ← map_mul, ramanujanPsi_mul_negSubst_chi_sq,
          eulerProdPow_eq_expand R (by decide)]
      apply hu2.mul_left_cancel
      rw [← mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simp), one_mul]
      calc u = eulerProdPow R 2 * eulerProdPow R 38 := rfl
        _ = ((ramanujanPsi R).expand 2 (by decide) *
              ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2) *
            ((ramanujanPsi R).expand 38 (by decide) *
              ((negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) := by
              rw [hPsi2, hPsi38]
        _ = ((negSubst R (ramanujanChi R)).expand 2 (by decide) *
              (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2 *
            ((ramanujanPsi R).expand 2 (by decide) * (ramanujanPsi R).expand 38 (by decide)) := by
              ring
    rw [sub_mul, sub_mul, mul_assoc (4 * X ^ 5), hPsiInv]
    congr 1
    congr 1
    · rw [hPhi19, ramanujanPhi_eq_prod]; simp only [u]; ring
    · rw [hPhiNeg19, negSubst_ramanujanPhi_eq_eulerProdPow_mul_chi_sq]; simp only [u]; ring
  rw [hLHS, hRHS, htheta]

/--
Catalog ID: LN_p236_id20
Denominator-cleared theta-series form of Ramanujan's Level-19 identity over any commutative
ring `R`:
`4 q (G(q²) G(q³⁸) + q⁸ H(q²) H(q³⁸)) f(-q²) f(-q³⁸) = φ(q) φ(q¹⁹) - φ(-q) φ(-q¹⁹) - 4 q⁵ ψ(q²) ψ(q³⁸)`.
-/
theorem ln_p236_id20_theta (R : Type*) [CommRing R] :
    4 * X * ((rogersG R).expand 2 (by decide) * (rogersG R).expand 38 (by decide) +
        X ^ 8 * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 38 (by decide))) *
        (eulerProdPow R 2 * eulerProdPow R 38) =
      ramanujanPhi R * (ramanujanPhi R).expand 19 (by decide) -
      negSubst R (ramanujanPhi R) * (negSubst R (ramanujanPhi R)).expand 19 (by decide) -
      4 * X ^ 5 * ((ramanujanPsi R).expand 2 (by decide) *
        (ramanujanPsi R).expand 38 (by decide)) := by
  have h := congrArg (· * (eulerProdPow R 2 * eulerProdPow R 38)) (ln_p236_id20 R)
  have hPhi19 : (ramanujanPhi R).expand 19 (by decide) =
      eulerProdPow R 38 * ((ramanujanChi R).expand 19 (by decide)) ^ 2 := by
    rw [ramanujanPhi_eq_prod, map_mul, map_pow, eulerProdPow_eq_expand R (by decide),
      expand_expand_eq R (a := 2) (b := 19) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (by decide)]
  have hPhiNeg19 : (negSubst R (ramanujanPhi R)).expand 19 (by decide) =
      eulerProdPow R 38 * ((negSubst R (ramanujanChi R)).expand 19 (by decide)) ^ 2 := by
    rw [negSubst_ramanujanPhi_eq_eulerProdPow_mul_chi_sq, map_mul, map_pow,
      eulerProdPow_eq_expand R (by decide),
      expand_expand_eq R (a := 2) (b := 19) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (by decide)]
  have hPsiInv :
      PowerSeries.invOfUnit
        (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
          (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) 1 *
        (eulerProdPow R 2 * eulerProdPow R 38) =
      (ramanujanPsi R).expand 2 (by decide) * (ramanujanPsi R).expand 38 (by decide) := by
    have hc : (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
        (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2).constantCoeff = 1 := by
      simp
    have hu2 : IsUnit (((negSubst R (ramanujanChi R)).expand 2 (by decide) *
        (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hc]
      exact isUnit_one
    have hPsi2 : (ramanujanPsi R).expand 2 (by decide) *
        ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2 = eulerProdPow R 2 := by
      rw [← map_pow, ← map_mul, ramanujanPsi_mul_negSubst_chi_sq,
        eulerProdPow_eq_expand R (by decide)]
    have hPsi38 : (ramanujanPsi R).expand 38 (by decide) *
        ((negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2 = eulerProdPow R 38 := by
      rw [← map_pow, ← map_mul, ramanujanPsi_mul_negSubst_chi_sq,
        eulerProdPow_eq_expand R (by decide)]
    apply hu2.mul_left_cancel
    rw [← mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simp), one_mul]
    calc eulerProdPow R 2 * eulerProdPow R 38
        = ((ramanujanPsi R).expand 2 (by decide) *
            ((negSubst R (ramanujanChi R)).expand 2 (by decide)) ^ 2) *
          ((ramanujanPsi R).expand 38 (by decide) *
            ((negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2) := by
            rw [hPsi2, hPsi38]
      _ = ((negSubst R (ramanujanChi R)).expand 2 (by decide) *
            (negSubst R (ramanujanChi R)).expand 38 (by decide)) ^ 2 *
          ((ramanujanPsi R).expand 2 (by decide) * (ramanujanPsi R).expand 38 (by decide)) := by
            ring
  rw [h, sub_mul, sub_mul, mul_assoc (4 * X ^ 5), hPsiInv]
  congr 1
  congr 1
  · rw [hPhi19, ramanujanPhi_eq_prod]; ring
  · rw [hPhiNeg19, negSubst_ramanujanPhi_eq_eulerProdPow_mul_chi_sq]; ring

end Level19_LN_p236_id20

end LostNotebook.FortyIdentities.ModularEta
