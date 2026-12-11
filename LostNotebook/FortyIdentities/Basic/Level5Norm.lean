/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.Basic.ThetaEngine

/-!
# Forty Identities: 5-Dissection of `f(-q)` and Level-5 Norm (`LN_p236_id01`)

Formal proof of the 5-dissection of `f(-q)` and Ramanujan's flagship identity `LN_p236_id01`.
-/

@[expose] public section

open Finset Function PowerSeries
open scoped Polynomial

namespace LostNotebook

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
