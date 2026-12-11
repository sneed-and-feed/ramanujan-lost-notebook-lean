/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Core

/-!
# Rogers–Ramanujan Continued Fraction: Pentagonal Quotients and 2- and 5-Dissections

Formal proofs (and manuscript slip disproofs + corrections) of `LN_p050_top01`, `LN_p050_top02`,
`LN_p050_dissect5_u0`, `LN_p050_dissect2_u0`, `LN_p050_dissect2_u1`, `LN_p050_dissect2_v0`,
and `LN_p050_dissect2_v1`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped ArithmeticFunction.sigma Polynomial

namespace LostNotebook

/-! ### Part 4: Pentagonal Quotients, 2- & 5-Dissections, and Finite CF (`rr_cf_dissection_finite`) -/

section RRDissectionFinite

variable (R : Type*) [CommRing R]

private lemma jtpPowSeries_eq_theta1D {k r : ℕ} :
    jtpPowSeries ℤ k r = theta1D (jtpPowExp k r) sAlt := by
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt, Int.cast_id]

private lemma bound_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m + 1 := by
  by_contra h
  push Not at h
  have hgt := jtpPowExp_gt_of_natAbs_gt hr0 hrk (d := jtpPowExp k r m) h
  omega

private lemma two_mul_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    (2 : ℤ) * (jtpPowExp k r m : ℤ) = m * ((k : ℤ) * m + ((k : ℤ) - 2 * (r : ℤ))) := by
  have h1 := jtpPowExp_cast hr0 hrk m
  have h2 := two_mul_triInt m
  have h3 : (2 : ℤ) * ((k : ℤ) * (triInt m : ℤ) - (r : ℤ) * m) =
      (k : ℤ) * ((2 : ℤ) * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by ring
  rw [h2] at h3
  linarith [show (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m =
    m * ((k : ℤ) * m + ((k : ℤ) - 2 * (r : ℤ))) by ring]

private lemma eulerProdPow_five_eq_theta1D :
    eulerProdPow ℤ 5 = theta1D (fun n ↦ 5 * qPent n) sAlt := by
  rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide), eulerProd_eq_theta1D]
  ext d
  by_cases h5 : 5 ∣ d
  · obtain ⟨k, rfl⟩ := h5
    rw [PowerSeries.coeff_expand_mul, coeff_theta1D_eq_finsum bound_qPent,
      coeff_theta1D_eq_finsum (bound_mul bound_qPent (by decide : 1 ≤ 5))]
    congr 1; ext n
    have : qPent n = k ↔ 5 * qPent n = 5 * k := by omega
    simp only [this]
  · rw [PowerSeries.coeff_expand_of_not_dvd 5 (by decide) _ h5,
      coeff_theta1D_eq_finsum (bound_mul bound_qPent (by decide : 1 ≤ 5))]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    exact ite_eq_right fun h ↦ h5 ⟨qPent n, h.symm⟩

/-- Catalog ID: LN_p050_top01
**Two-Part Pentagonal/Theta Representation of `R̃(q)`** (Book p. 50, line 1, cleared form over
any commutative ring `R`):
`R̃(q) * f(-q⁵) = f(-q⁴, -q¹¹) - q f(-q, -q¹⁴)`. -/
theorem LN_p050_top01_cleared :
    rogersCF R * eulerProdPow R 5 = jtpPowSeries R 15 4 - X * jtpPowSeries R 15 1 := by
  suffices hZ : rogersCF ℤ * eulerProdPow ℤ 5 = jtpPowSeries ℤ 15 4 - X * jtpPowSeries ℤ 15 1 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_rogersCF, map_eulerProdPow,
      map_jtpPowSeries] using h
  -- Multiply by unit G(q) * f(-q) and use 2-coset lattice bijection!
  have hunit : IsUnit (rogersG ℤ * eulerProd ℤ) := (isUnit_rogersG ℤ).mul (isUnit_eulerProd ℤ)
  apply hunit.mul_left_cancel
  have hL : rogersG ℤ * eulerProd ℤ * (rogersCF ℤ * eulerProdPow ℤ 5) =
      theta1D qB sAlt * theta1D (fun n ↦ 5 * qPent n) sAlt := by
    have hRG := rogersCF_eq_rogersH_div_rogersG ℤ
    rw [← rogersH_mul_eulerProd_eq_theta1D, ← eulerProdPow_five_eq_theta1D]
    calc rogersG ℤ * eulerProd ℤ * (rogersCF ℤ * eulerProdPow ℤ 5)
        = (rogersCF ℤ * rogersG ℤ) * eulerProd ℤ * eulerProdPow ℤ 5 := by ring
      _ = rogersH ℤ * eulerProd ℤ * eulerProdPow ℤ 5 := by rw [hRG]
  have hR : rogersG ℤ * eulerProd ℤ * (jtpPowSeries ℤ 15 4 - X * jtpPowSeries ℤ 15 1) =
      theta1D qA sAlt * theta1D (jtpPowExp 15 4) sAlt -
        X ^ 1 * (theta1D qA sAlt * theta1D (jtpPowExp 15 1) sAlt) := by
    rw [rogersG_mul_eulerProd_eq_theta1D, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D]
    ring
  rw [hL, hR]
  ext d
  rw [map_sub,
    coeff_theta1D_mul_eq_finsum bound_qB (bound_mul bound_qPent (by decide : 1 ≤ 5)),
    coeff_theta1D_mul_eq_finsum bound_qA (bound_jtpPowExp (by decide) (by decide)),
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qA (bound_jtpPowExp (by decide) (by decide))]
  have hfinL : (Function.support fun p : ℤ × ℤ ↦
      if qB p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qB (bound_mul bound_qPent (by decide : 1 ≤ 5))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR0 : (Function.support fun p : ℤ × ℤ ↦
      if qA p.1 + jtpPowExp 15 4 p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qA
      (bound_jtpPowExp (k := 15) (r := 4) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR1 : (Function.support fun p : ℤ × ℤ ↦
      if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0).Finite :=
    theta2D_support_finite bound_qA
      (bound_jtpPowExp (k := 15) (r := 1) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 1 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hfinL,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR0,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR1]
  have h1 : (∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then
        if qB p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 4 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 - 3 * p.2) / 2, (p.1 - p.2) / 2))
      (fun q ↦ ((-q.1 + 3 * q.2) / 2, (-q.1 - q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (-m - 3 * n) / 2
    set b : ℤ := (m - n) / 2
    have ha : 2 * a = -m - 3 * n := by omega
    have hb : 2 * b = m - n := by omega
    have hexp : qA a + jtpPowExp 15 4 b = qB m + 5 * qPent n := by
      have hA := two_mul_qA a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) b
      have hB := two_mul_qB m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 2) + (2 * b) * (15 * (2 * b) + 14) =
          4 * (m * (5 * m + 3) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qA a + jtpPowExp 15 4 b : ℕ) : ℤ) =
          (8 : ℤ) * ((qB m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : sAlt a * sAlt b = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  have h2 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then
        if qB p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) := by
    have hneg : -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
        ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then -(sAlt p.1 * sAlt p.2) else 0 else 0 := by
      rw [← finsum_neg_distrib]
      congr 1; ext p
      split_ifs <;> simp
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 + 3 * p.2 - 1) / 2, (-p.1 - p.2 - 1) / 2))
      (fun q ↦ ((-q.1 - 3 * q.2 - 2) / 2, (q.1 - q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (-m + 3 * n - 1) / 2
    set b : ℤ := (-m - n - 1) / 2
    have ha : 2 * a = -m + 3 * n - 1 := by omega
    have hb : 2 * b = -m - n - 1 := by omega
    have hexp : qA a + jtpPowExp 15 1 b + 1 = qB m + 5 * qPent n := by
      have hA := two_mul_qA a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) b
      have hB := two_mul_qB m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 2) + (2 * b) * (15 * (2 * b) + 26) + 8 =
          4 * (m * (5 * m + 3) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qA a + jtpPowExp 15 1 b + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qB m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : -(sAlt a * sAlt b) = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      have := sAlt_eq_neg_of_mod_two (a := a + b) (b := m + n) (by omega)
      linarith
    rw [hexp, hsgn]
  have hcancel : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 4 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 - 3 * p.2 - 1) / 2, (p.1 - p.2 - 1) / 2))
      (fun q ↦ ((-q.1 + 3 * q.2 + 1) / 2, (-q.1 - q.2 - 1) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨a, b⟩ hp
    dsimp only at hp ⊢
    set ap : ℤ := (-a - 3 * b - 1) / 2
    set bp : ℤ := (a - b - 1) / 2
    have hap : 2 * ap = -a - 3 * b - 1 := by omega
    have hbp : 2 * bp = a - b - 1 := by omega
    have hexp : qA ap + jtpPowExp 15 1 bp + 1 = qA a + jtpPowExp 15 4 b := by
      have hA := two_mul_qA a
      have hAp := two_mul_qA ap
      have hJ4 := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) b
      have hJ1 := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) bp
      have hpoly : (2 * ap) * (5 * (2 * ap) + 2) + (2 * bp) * (15 * (2 * bp) + 26) + 8 =
          4 * (a * (5 * a + 1) + b * (15 * b + 7)) := by rw [hap, hbp]; ring
      have hcast : (8 : ℤ) * ((qA ap + jtpPowExp 15 1 bp + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qA a + jtpPowExp 15 4 b : ℕ) : ℤ) := by
        push_cast; norm_num at hJ4 hJ1; linarith
      omega
    have hsgn : sAlt ap * sAlt bp = sAlt a * sAlt b := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  rw [h1, h2, hcancel]
  ring

/-- Catalog ID: LN_p050_top01
Field-division form `R̃(q) = (f(-q⁴, -q¹¹) - q f(-q, -q¹⁴)) / f(-q⁵)` over any field `K`. -/
theorem LN_p050_top01 {K : Type*} [Field K] :
    rogersCF K = (jtpPowSeries K 15 4 - X * jtpPowSeries K 15 1) * (eulerProdPow K 5)⁻¹ :=
  eq_mul_inv_of_mul_eq (isUnit_eulerProdPow K (k := 5) (by decide)) (LN_p050_top01_cleared K)

/-- Catalog ID: LN_p050_top02
**Two-Part Pentagonal/Theta Representation of `1 / R̃(q)`** (Book p. 50, line 2, cleared form over
any commutative ring `R`):
`f(-q⁵) = R̃(q) * (f(-q⁷, -q⁸) + q f(-q², -q¹³))`. -/
theorem LN_p050_top02_cleared :
    eulerProdPow R 5 = rogersCF R * (jtpPowSeries R 15 7 + X * jtpPowSeries R 15 2) := by
  suffices hZ : eulerProdPow ℤ 5 = rogersCF ℤ * (jtpPowSeries ℤ 15 7 + X * jtpPowSeries ℤ 15 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, PowerSeries.map_X, map_rogersCF, map_eulerProdPow,
      map_jtpPowSeries] using h
  have hunit : IsUnit (rogersG ℤ * eulerProd ℤ) := (isUnit_rogersG ℤ).mul (isUnit_eulerProd ℤ)
  apply hunit.mul_left_cancel
  have hL : rogersG ℤ * eulerProd ℤ * eulerProdPow ℤ 5 =
      theta1D qA sAlt * theta1D (fun n ↦ 5 * qPent n) sAlt := by
    rw [rogersG_mul_eulerProd_eq_theta1D, eulerProdPow_five_eq_theta1D]
  have hR : rogersG ℤ * eulerProd ℤ * (rogersCF ℤ * (jtpPowSeries ℤ 15 7 + X * jtpPowSeries ℤ 15 2)) =
      theta1D qB sAlt * theta1D (jtpPowExp 15 7) sAlt +
        X ^ 1 * (theta1D qB sAlt * theta1D (jtpPowExp 15 2) sAlt) := by
    have hRG := rogersCF_eq_rogersH_div_rogersG ℤ
    rw [← rogersH_mul_eulerProd_eq_theta1D, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D]
    calc rogersG ℤ * eulerProd ℤ *
            (rogersCF ℤ * (theta1D (jtpPowExp 15 7) sAlt + X * theta1D (jtpPowExp 15 2) sAlt))
        = (rogersCF ℤ * rogersG ℤ) * eulerProd ℤ *
            (theta1D (jtpPowExp 15 7) sAlt + X * theta1D (jtpPowExp 15 2) sAlt) := by ring
      _ = rogersH ℤ * eulerProd ℤ *
            (theta1D (jtpPowExp 15 7) sAlt + X * theta1D (jtpPowExp 15 2) sAlt) := by rw [hRG]
      _ = _ := by ring
  rw [hL, hR]
  ext d
  rw [map_add,
    coeff_theta1D_mul_eq_finsum bound_qA (bound_mul bound_qPent (by decide : 1 ≤ 5)),
    coeff_theta1D_mul_eq_finsum bound_qB (bound_jtpPowExp (by decide) (by decide)),
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qB (bound_jtpPowExp (by decide) (by decide))]
  have hfinL : (Function.support fun p : ℤ × ℤ ↦
      if qA p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qA (bound_mul bound_qPent (by decide : 1 ≤ 5))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR0 : (Function.support fun p : ℤ × ℤ ↦
      if qB p.1 + jtpPowExp 15 7 p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qB
      (bound_jtpPowExp (k := 15) (r := 7) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR1 : (Function.support fun p : ℤ × ℤ ↦
      if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0).Finite :=
    theta2D_support_finite bound_qB
      (bound_jtpPowExp (k := 15) (r := 2) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 1 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hfinL,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR0,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR1]
  have h1 : (∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then
        if qA p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 7 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((p.1 - 3 * p.2) / 2, (-p.1 - p.2) / 2))
      (fun q ↦ ((q.1 - 3 * q.2) / 2, (-q.1 - q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (m - 3 * n) / 2
    set b : ℤ := (-m - n) / 2
    have ha : 2 * a = m - 3 * n := by omega
    have hb : 2 * b = -m - n := by omega
    have hexp : qB a + jtpPowExp 15 7 b = qA m + 5 * qPent n := by
      have hB := two_mul_qB a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 7) (by decide) (by decide) b
      have hA := two_mul_qA m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 6) + (2 * b) * (15 * (2 * b) + 2) =
          4 * (m * (5 * m + 1) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qB a + jtpPowExp 15 7 b : ℕ) : ℤ) =
          (8 : ℤ) * ((qA m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : sAlt a * sAlt b = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  have h2 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then
        if qA p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((p.1 + 3 * p.2 - 1) / 2, (-p.1 + p.2 - 1) / 2))
      (fun q ↦ ((q.1 - 3 * q.2 - 1) / 2, (q.1 + q.2 + 1) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (m + 3 * n - 1) / 2
    set b : ℤ := (-m + n - 1) / 2
    have ha : 2 * a = m + 3 * n - 1 := by omega
    have hb : 2 * b = -m + n - 1 := by omega
    have hexp : qB a + jtpPowExp 15 2 b + 1 = qA m + 5 * qPent n := by
      have hB := two_mul_qB a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 2) (by decide) (by decide) b
      have hA := two_mul_qA m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 6) + (2 * b) * (15 * (2 * b) + 22) + 8 =
          4 * (m * (5 * m + 1) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qB a + jtpPowExp 15 2 b + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qA m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : sAlt a * sAlt b = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  have hcancel : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 7 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) := by
    have hneg : -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
        ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then -(sAlt p.1 * sAlt p.2) else 0 else 0 := by
      rw [← finsum_neg_distrib]
      congr 1; ext p
      split_ifs <;> simp
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 - 3 * p.2 - 1) / 2, (-p.1 + p.2 - 1) / 2))
      (fun q ↦ ((-q.1 - 3 * q.2 - 2) / 2, (-q.1 + q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨u, v⟩ hp
    dsimp only at hp ⊢
    set ap : ℤ := (-u - 3 * v - 1) / 2
    set bp : ℤ := (-u + v - 1) / 2
    have hap : 2 * ap = -u - 3 * v - 1 := by omega
    have hbp : 2 * bp = -u + v - 1 := by omega
    have hexp : qB ap + jtpPowExp 15 2 bp + 1 = qB u + jtpPowExp 15 7 v := by
      have hBu := two_mul_qB u
      have hBp := two_mul_qB ap
      have hJ7 := two_mul_jtpPowExp (k := 15) (r := 7) (by decide) (by decide) v
      have hJ2 := two_mul_jtpPowExp (k := 15) (r := 2) (by decide) (by decide) bp
      have hpoly : (2 * ap) * (5 * (2 * ap) + 6) + (2 * bp) * (15 * (2 * bp) + 22) + 8 =
          4 * (u * (5 * u + 3) + v * (15 * v + 1)) := by rw [hap, hbp]; ring
      have hcast : (8 : ℤ) * ((qB ap + jtpPowExp 15 2 bp + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qB u + jtpPowExp 15 7 v : ℕ) : ℤ) := by
        push_cast; norm_num at hJ7 hJ2; linarith
      omega
    have hsgn : -(sAlt ap * sAlt bp) = sAlt u * sAlt v := by
      rw [← sAlt_add, ← sAlt_add]
      have := sAlt_eq_neg_of_mod_two (a := ap + bp) (b := u + v) (by omega)
      linarith
    rw [hexp, hsgn]
  rw [h1, h2, hcancel]
  ring

/-- Catalog ID: LN_p050_top02
Field-division form `1 / R̃(q) = (f(-q⁷, -q⁸) + q f(-q², -q¹³)) / f(-q⁵)` over any field `K`. -/
theorem LN_p050_top02 {K : Type*} [Field K] :
    (rogersCF K)⁻¹ = (jtpPowSeries K 15 7 + X * jtpPowSeries K 15 2) * (eulerProdPow K 5)⁻¹ := by
  have hu : IsUnit (rogersCF K * eulerProdPow K 5) :=
    (isUnit_rogersCF K).mul (isUnit_eulerProdPow K (k := 5) (by decide))
  apply hu.mul_left_cancel
  have hR : rogersCF K * (rogersCF K)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hf : eulerProdPow K 5 * (eulerProdPow K 5)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  calc rogersCF K * eulerProdPow K 5 * (rogersCF K)⁻¹
      = (rogersCF K * (rogersCF K)⁻¹) * eulerProdPow K 5 := by ring
    _ = eulerProdPow K 5 := by rw [hR, one_mul]
    _ = rogersCF K * (jtpPowSeries K 15 7 + X * jtpPowSeries K 15 2) := LN_p050_top02_cleared K
    _ = rogersCF K * (jtpPowSeries K 15 7 + X * jtpPowSeries K 15 2) *
          (eulerProdPow K 5 * (eulerProdPow K 5)⁻¹) := by rw [hf, mul_one]
    _ = _ := by ring

/-- Catalog ID: LN_p050_dissect5_u0
**5-Dissection (`r = 0` Component) of `R̃(q)`** (Book p. 50, cleared form over any commutative
ring `R`):
`(dissect 5 0 R̃(q)) * f(-q) = f(-q³⁴, -q⁴¹) + q³ f(-q¹⁶, -q⁵⁹)`. -/
theorem LN_p050_dissect5_u0_cleared :
    dissect 5 0 (rogersCF R) * eulerProd R =
      jtpPowSeries R 75 34 + X ^ 3 * jtpPowSeries R 75 16 := by
  suffices hZ : dissect 5 0 (rogersCF ℤ) * eulerProd ℤ =
      jtpPowSeries ℤ 75 34 + X ^ 3 * jtpPowSeries ℤ 75 16 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X, map_dissect, map_rogersCF,
      map_eulerProd, map_jtpPowSeries] using h
  have htop := congrArg (dissect 5 0) (LN_p050_top01_cleared ℤ)
  rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide), mul_comm (rogersCF ℤ),
    dissect_mul_expand (by decide) (by decide), mul_comm, dissect_sub] at htop
  rw [htop]
  have hd1 : dissect 5 0 (jtpPowSeries ℤ 15 4) = jtpPowSeries ℤ 75 34 := by
    ext n
    rw [dissect, PowerSeries.coeff_mk, add_zero, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D,
      coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide)),
      coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide))]
    have hpred : (∑ᶠ m : ℤ, if jtpPowExp 15 4 m = 5 * n then sAlt m else 0) =
        ∑ᶠ m : ℤ, if m % 5 = 0 then if jtpPowExp 15 4 m = 5 * n then sAlt m else 0 else 0 := by
      congr 1; ext m
      by_cases hm : m % 5 = 0
      · simp [hm]
      · rw [ite_eq_right hm]
        refine ite_eq_right fun heq ↦ hm ?_
        have hJ := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) m
        norm_num at hJ
        have h0 : (m * (15 * m + 7)) % 5 = 0 := by
          rw [← hJ, heq]; omega
        have hrem : (m * (15 * m + 7)) % 5 = (2 * (m % 5)) % 5 := by
          have : m * (15 * m + 7) = 5 * (3 * m * m + m) + 2 * m := by ring
          rw [this]; omega
        omega
    rw [hpred]
    symm
    refine finsum_eq_finsum_pred (fun k ↦ 5 * k) (fun m ↦ m / 5)
      (fun k ↦ by omega) (fun k ↦ by omega) (fun m hm ↦ by omega) _ _ ?_
    intro k
    have hexp : jtpPowExp 15 4 (5 * k) = 5 * jtpPowExp 75 34 k := by
      have h1 := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) (5 * k)
      have h2 := two_mul_jtpPowExp (k := 75) (r := 34) (by decide) (by decide) k
      norm_num at h1 h2
      have : (5 * k) * (15 * (5 * k) + 7) = 5 * (k * (75 * k + 7)) := by ring
      have hcast : (2 : ℤ) * (jtpPowExp 15 4 (5 * k) : ℤ) =
          (2 : ℤ) * (5 * (jtpPowExp 75 34 k : ℤ)) := by linarith
      omega
    have hsgn : sAlt (5 * k) = sAlt k := sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
    have : 5 * jtpPowExp 75 34 k = 5 * n ↔ jtpPowExp 75 34 k = n := by omega
    simp only [this]
  have hd2 : dissect 5 0 (X * jtpPowSeries ℤ 15 1) = -(X ^ 3 * jtpPowSeries ℤ 75 16) := by
    ext n
    rw [dissect, PowerSeries.coeff_mk, add_zero, map_neg, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_X_mul]
    | succ m =>
      have h5m : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
      rw [h5m, PowerSeries.coeff_succ_X_mul, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D,
        coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide)),
        coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide))]
      have hpred : (∑ᶠ t : ℤ, if jtpPowExp 15 1 t = 5 * m + 4 then sAlt t else 0) =
          ∑ᶠ t : ℤ, if t % 5 = 1 then
            if jtpPowExp 15 1 t = 5 * m + 4 then sAlt t else 0 else 0 := by
        congr 1; ext t
        by_cases ht : t % 5 = 1
        · simp [ht]
        · rw [ite_eq_right ht]
          refine ite_eq_right fun heq ↦ ht ?_
          have hJ := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) t
          norm_num at hJ
          have hmod : (t * (15 * t + 13)) % 5 = 3 := by
            rw [← hJ, heq]; omega
          have hrem : (t * (15 * t + 13)) % 5 = (3 * (t % 5)) % 5 := by
            have : t * (15 * t + 13) = 5 * (3 * t * t + 2 * t) + 3 * t := by ring
            rw [this]; omega
          omega
      rw [hpred]
      by_cases h3 : 3 ≤ m + 1
      · rw [ite_eq_left h3, ← finsum_neg_distrib]
        symm
        refine finsum_eq_finsum_pred (fun k ↦ 5 * k + 1) (fun t ↦ (t - 1) / 5)
          (fun k ↦ by omega) (fun k ↦ by omega) (fun t ht ↦ by omega) _ _ ?_
        intro k
        have hexp : jtpPowExp 15 1 (5 * k + 1) = 5 * jtpPowExp 75 16 k + 14 := by
          have h1 := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) (5 * k + 1)
          have h2 := two_mul_jtpPowExp (k := 75) (r := 16) (by decide) (by decide) k
          norm_num at h1 h2
          have : (5 * k + 1) * (15 * (5 * k + 1) + 13) = 5 * (k * (75 * k + 43)) + 28 := by ring
          have hcast : (2 : ℤ) * (jtpPowExp 15 1 (5 * k + 1) : ℤ) =
              (2 : ℤ) * (5 * (jtpPowExp 75 16 k : ℤ) + 14) := by linarith
          omega
        have hsgn : sAlt (5 * k + 1) = -sAlt k := sAlt_eq_neg_of_mod_two (by omega)
        rw [hexp, hsgn]
        have heq : 5 * jtpPowExp 75 16 k + 14 = 5 * m + 4 ↔ jtpPowExp 75 16 k = m + 1 - 3 := by
          omega
        split_ifs <;> simp_all
      · rw [ite_eq_right h3, neg_zero]
        refine finsum_eq_zero_of_forall_eq_zero fun t ↦ ?_
        split_ifs with ht heq
        · exfalso
          have hJ := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) t
          norm_num at hJ
          have hsmall : t * (15 * t + 13) ≤ 18 := by omega
          have hle : t ≤ 0 := by by_contra h; nlinarith
          have hge : -1 ≤ t := by by_contra h; nlinarith
          omega
        · rfl
        · rfl
  rw [hd1, hd2, sub_neg_eq_add]

/-- Catalog ID: LN_p050_dissect5_u0
Field-division form `dissect 5 0 R̃(q) = (f(-q³⁴, -q⁴¹) + q³ f(-q¹⁶, -q⁵⁹)) / f(-q)` over any
field `K`. -/
theorem LN_p050_dissect5_u0 {K : Type*} [Field K] :
    dissect 5 0 (rogersCF K) =
      (jtpPowSeries K 75 34 + X ^ 3 * jtpPowSeries K 75 16) * (eulerProd K)⁻¹ :=
  eq_mul_inv_of_mul_eq (isUnit_eulerProd K) (LN_p050_dissect5_u0_cleared K)

/-! #### 2-Dissections of `R̃(q)` and `1 / R̃(q)` (`LN_p050_dissect2_u0..v1`) -/

private lemma two_mul_dissect2_even (f : ℤ⟦X⟧) :
    ((2 : ℤ) : ℤ⟦X⟧) * (dissect 2 0 f).expand 2 (by decide) = f + negSubst ℤ f := by
  ext n
  have h2 : ((2 : ℤ) : ℤ⟦X⟧) = PowerSeries.C 2 := by simp
  rw [h2, PowerSeries.coeff_C_mul, map_add, coeff_negSubst]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k, PowerSeries.coeff_expand_mul, dissect, PowerSeries.coeff_mk, add_zero,
      pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  · have hnot : ¬ (2 ∣ 2 * k + 1) := by omega
    rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hnot, mul_zero,
      pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

private lemma two_mul_X_dissect2_odd (f : ℤ⟦X⟧) :
    ((2 : ℤ) : ℤ⟦X⟧) * (X * (dissect 2 1 f).expand 2 (by decide)) = f - negSubst ℤ f := by
  ext n
  have h2 : ((2 : ℤ) : ℤ⟦X⟧) = PowerSeries.C 2 := by simp
  rw [h2, PowerSeries.coeff_C_mul, map_sub, coeff_negSubst]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by ring
      rw [h2k, PowerSeries.coeff_expand_mul, dissect, PowerSeries.coeff_mk,
        pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    · have hnot : ¬ (2 ∣ 2 * k + 1) := by omega
      rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hnot, mul_zero,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow, one_mul, sub_self]

private lemma ring_gh_denom_pair {A : Type*} [CommRing A] {a b c d am bm p1 p2 : A}
    (h1 : a * am = p1) (h2 : b * bm = p2) :
    a * c * (d * b) * (am * c * (d * bm)) = p1 * p2 * d ^ 2 * c ^ 2 := by
  calc a * c * (d * b) * (am * c * (d * bm))
      = (a * am) * (b * bm) * d ^ 2 * c ^ 2 := by ring
    _ = p1 * p2 * d ^ 2 * c ^ 2 := by rw [h1, h2]

private lemma ring_gh_denom_pair_H {A : Type*} [CommRing A] {a b c d am bm p1 p2 : A}
    (h1 : a * am = p1) (h2 : b * bm = p2) :
    c * b * (a * d) * (c * bm * (am * d)) = p1 * p2 * c ^ 2 * d ^ 2 := by
  calc c * b * (a * d) * (c * bm * (am * d))
      = (a * am) * (b * bm) * c ^ 2 * d ^ 2 := by ring
    _ = p1 * p2 * c ^ 2 * d ^ 2 := by rw [h1, h2]

private lemma ring_gh_prod_calc {A : Type*} [CommRing A]
    {G Gm GD GDm p2 p8 pm2 pm8 phi2 phi10 f2 f4 f10 f20 q2 q4 q8 q12 q16 q18 r4 r6 : A}
    (hGm : G * GD = 1) (hGmn : Gm * GDm = 1)
    (hn2 : p2 * pm2 = q4) (hn8 : p8 * pm8 = q16)
    (hphi2 : phi2 * f4 = f2 ^ 2) (hphi10 : phi10 * f20 = f10 ^ 2)
    (hf2 : f2 = p2 * r4 * r6 * p8 * f10)
    (hsp2 : p2 = q2 * q12) (hsp8 : p8 = q8 * q18)
    (hGD : GD * GDm = q2 * q18 * r4 ^ 2 * r6 ^ 2)
    (hf4 : f4 = q4 * q8 * q12 * q16 * f20) :
    GD * GDm * p2 * p8 * f4 * f20 * (G * Gm * pm2 * pm8 * phi2) =
      GD * GDm * p2 * p8 * f4 * f20 * phi10 := by
  calc GD * GDm * p2 * p8 * f4 * f20 * (G * Gm * pm2 * pm8 * phi2)
      = (G * GD) * (Gm * GDm) * (p2 * pm2) * (p8 * pm8) * (phi2 * f4) * f20 := by ring
    _ = q4 * q16 * f2 ^ 2 * f20 := by rw [hGm, hGmn, hn2, hn8, hphi2]; ring
    _ = (q2 * q18 * r4 ^ 2 * r6 ^ 2) * p2 * p8 * (q4 * q8 * q12 * q16 * f20) * f10 ^ 2 := by
          rw [hf2, sq]; nth_rw 1 [hsp2, hsp8]; ring
    _ = GD * GDm * p2 * p8 * f4 * (phi10 * f20) := by rw [← hGD, ← hf4, ← hphi10]
    _ = GD * GDm * p2 * p8 * f4 * f20 * phi10 := by ring

private lemma ring_gh_prod_calc_H {A : Type*} [CommRing A]
    {H Hm HD HDm p4 p6 pm4 pm6 phi2 phi10 f2 f4 f10 f20 q4 q6 q8 q12 q14 q16 r2 r8 : A}
    (hHm : H * HD = 1) (hHmn : Hm * HDm = 1)
    (hn4 : p4 * pm4 = q8) (hn6 : p6 * pm6 = q12)
    (hphi2 : phi2 * f4 = f2 ^ 2) (hphi10 : phi10 * f20 = f10 ^ 2)
    (hf2 : f2 = r2 * p4 * p6 * r8 * f10)
    (hsp4 : p4 = q4 * q14) (hsp6 : p6 = q6 * q16)
    (hHD : HD * HDm = q6 * q14 * r2 ^ 2 * r8 ^ 2)
    (hf4 : f4 = q4 * q8 * q12 * q16 * f20) :
    HD * HDm * p4 * p6 * f4 * f20 * (H * Hm * pm4 * pm6 * phi2) =
      HD * HDm * p4 * p6 * f4 * f20 * phi10 := by
  calc HD * HDm * p4 * p6 * f4 * f20 * (H * Hm * pm4 * pm6 * phi2)
      = (H * HD) * (Hm * HDm) * (p4 * pm4) * (p6 * pm6) * (phi2 * f4) * f20 := by ring
    _ = q8 * q12 * f2 ^ 2 * f20 := by rw [hHm, hHmn, hn4, hn6, hphi2]; ring
    _ = (q6 * q14 * r2 ^ 2 * r8 ^ 2) * p4 * p6 * (q4 * q8 * q12 * q16 * f20) * f10 ^ 2 := by
          rw [hf2, sq]; nth_rw 1 [hsp4, hsp6]; ring
    _ = HD * HDm * p4 * p6 * f4 * (phi10 * f20) := by rw [← hHD, ← hf4, ← hphi10]
    _ = HD * HDm * p4 * p6 * f4 * f20 * phi10 := by ring

/-- Product identity for `G(q) G(-q)` in `ℤ⟦X⟧`:
`G(q) * G(-q) * (-q²; q¹⁰)_∞ * (-q⁸; q¹⁰)_∞ * φ(-q²) = φ(-q¹⁰)`. -/
private lemma rogersG_mul_negSubst_rogersG :
    rogersG ℤ * negSubst ℤ (rogersG ℤ) *
        qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) *
        qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) := by
  have h10 : ((X : ℤ⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have h5 : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have h2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h4 : ((X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hGD : rogersGDenom ℤ * negSubst ℤ (rogersGDenom ℤ) =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 18 : ℤ⟦X⟧) (X ^ 20) *
        (qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10)) ^ 2 *
        (qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10)) ^ 2 := by
    have hsp1 : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) * X ^ 5 = X ^ 6 by ring] at h
    have hsp4 : qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 9 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) ^ 4 * X ^ 5 = X ^ 9 by ring] at h
    have hneg1 : negSubst ℤ (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp1, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 6 = X ^ 6 by ring]
    have hneg4 : negSubst ℤ (qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 9 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp4, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 4 = X ^ 4 by ring,
        show (-X : ℤ⟦X⟧) ^ 9 = -X ^ 9 by ring]
    have hp1 : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    have hp9 : qPochhammerInf (X ^ 9 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 9 : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 18 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 9) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 9) ^ 2 = X ^ 18 by ring,
        show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    rw [rogersGDenom, map_mul, hneg1, hneg4, hsp1, hsp4]
    exact ring_gh_denom_pair hp1 hp9
  have hf2_m5 : eulerProdPow ℤ 2 =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 10 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) h2
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 2 = qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 2) := rfl
    have hr10 : eulerProdPow ℤ 10 = qPochhammerInf (X ^ 10 : ℤ⟦X⟧) (X ^ 10) := rfl
    rw [hr, hr10, h,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 0 = X ^ 2 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 1 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 6 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 10 by ring]
  have hf4_m5 : eulerProdPow ℤ 4 =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) *
      qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) *
      eulerProdPow ℤ 20 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 4) h4
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 4 = qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 4) := rfl
    have hr20 : eulerProdPow ℤ 20 = qPochhammerInf (X ^ 20 : ℤ⟦X⟧) (X ^ 20) := rfl
    rw [hr, hr20, h,
      show ((X : ℤ⟦X⟧) ^ 4) ^ 5 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 0 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 1 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 2 = X ^ 12 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 3 = X ^ 16 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 4 = X ^ 20 by ring]
  have hsp2 : qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * X ^ 10 = X ^ 12 by ring] at h
  have hsp8 : qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 18 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 8) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 8 * X ^ 10 = X ^ 18 by ring] at h
  have hn2 : qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hn8 : qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 8) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 8) ^ 2 = X ^ 16 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hphi10 : (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * eulerProdPow ℤ 20 =
      (eulerProdPow ℤ 10) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have hu : IsUnit (rogersGDenom ℤ * negSubst ℤ (rogersGDenom ℤ) *
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 4 * eulerProdPow ℤ 20) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hG0 : (rogersGDenom ℤ).constantCoeff = 1 := by simp [rogersGDenom]
    have h2_0 : (qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    have h8_0 : (qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    simp [hG0, h2_0, h8_0]
  apply hu.mul_left_cancel
  have hGm : rogersG ℤ * rogersGDenom ℤ = 1 := rogersG_mul_denom ℤ
  have hGmn : negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersGDenom ℤ) = 1 := by
    simpa only [map_mul, map_one] using congrArg (negSubst ℤ) hGm
  exact ring_gh_prod_calc hGm hGmn hn2 hn8 hphi2 hphi10 hf2_m5 hsp2 hsp8 hGD hf4_m5

/-- Product identity for `H(q) H(-q)` in `ℤ⟦X⟧`:
`H(q) * H(-q) * (-q⁴; q¹⁰)_∞ * (-q⁶; q¹⁰)_∞ * φ(-q²) = φ(-q¹⁰)`. -/
private lemma rogersH_mul_negSubst_rogersH :
    rogersH ℤ * negSubst ℤ (rogersH ℤ) *
        qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
        qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) := by
  have h10 : ((X : ℤ⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have h5 : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have h2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h4 : ((X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hHD : rogersHDenom ℤ * negSubst ℤ (rogersHDenom ℤ) =
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 14 : ℤ⟦X⟧) (X ^ 20) *
        (qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10)) ^ 2 *
        (qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10)) ^ 2 := by
    have hsp2 : qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 7 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) ^ 2 * X ^ 5 = X ^ 7 by ring] at h
    have hsp3 : qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 3) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) ^ 3 * X ^ 5 = X ^ 8 by ring] at h
    have hneg2 : negSubst ℤ (qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 7 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp2, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 2 = X ^ 2 by ring,
        show (-X : ℤ⟦X⟧) ^ 7 = -X ^ 7 by ring]
    have hneg3 : negSubst ℤ (qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp3, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 3 = -X ^ 3 by ring,
        show (-X : ℤ⟦X⟧) ^ 8 = X ^ 8 by ring]
    have hp3 : qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 3) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring,
        show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    have hp7 : qPochhammerInf (X ^ 7 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 7 : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 14 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 7) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 7) ^ 2 = X ^ 14 by ring,
        show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    rw [rogersHDenom, map_mul, hneg2, hneg3, hsp2, hsp3]
    exact ring_gh_denom_pair_H hp3 hp7
  have hf2_m5 : eulerProdPow ℤ 2 =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 10 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) h2
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 2 = qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 2) := rfl
    have hr10 : eulerProdPow ℤ 10 = qPochhammerInf (X ^ 10 : ℤ⟦X⟧) (X ^ 10) := rfl
    rw [hr, hr10, h,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 0 = X ^ 2 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 1 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 6 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 10 by ring]
  have hf4_m5 : eulerProdPow ℤ 4 =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) *
      qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) *
      eulerProdPow ℤ 20 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 4) h4
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 4 = qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 4) := rfl
    have hr20 : eulerProdPow ℤ 20 = qPochhammerInf (X ^ 20 : ℤ⟦X⟧) (X ^ 20) := rfl
    rw [hr, hr20, h,
      show ((X : ℤ⟦X⟧) ^ 4) ^ 5 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 0 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 1 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 2 = X ^ 12 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 3 = X ^ 16 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 4 = X ^ 20 by ring]
  have hsp4 : qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 14 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * X ^ 10 = X ^ 14 by ring] at h
  have hsp6 : qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 6) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 6 * X ^ 10 = X ^ 16 by ring] at h
  have hn4 : qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 4) ^ 2 = X ^ 8 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hn6 : qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 6) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 6) ^ 2 = X ^ 12 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hphi10 : (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * eulerProdPow ℤ 20 =
      (eulerProdPow ℤ 10) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have hu : IsUnit (rogersHDenom ℤ * negSubst ℤ (rogersHDenom ℤ) *
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 4 * eulerProdPow ℤ 20) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hH0 : (rogersHDenom ℤ).constantCoeff = 1 := by simp [rogersHDenom]
    have h4_0 : (qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    have h6_0 : (qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    simp [hH0, h4_0, h6_0]
  apply hu.mul_left_cancel
  have hHm : rogersH ℤ * rogersHDenom ℤ = 1 := rogersH_mul_denom ℤ
  have hHmn : negSubst ℤ (rogersH ℤ) * negSubst ℤ (rogersHDenom ℤ) = 1 := by
    simpa only [map_mul, map_one] using congrArg (negSubst ℤ) hHm
  exact ring_gh_prod_calc_H hHm hHmn hn4 hn6 hphi2 hphi10 hf2_m5 hsp4 hsp6 hHD hf4_m5

/-- Helper: `(-q²; q¹⁰)_∞ (-q⁴; q¹⁰)_∞ (-q⁶; q¹⁰)_∞ (-q⁸; q¹⁰)_∞ * f(-q²) * f(-q²⁰) = f(-q⁴) * f(-q¹⁰)`. -/
private lemma neg_qPoch_mod10_prod :
    qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
        qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
        eulerProdPow ℤ 2 * eulerProdPow ℤ 20 =
      eulerProdPow ℤ 4 * eulerProdPow ℤ 10 := by
  have h2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hm5 := qPochhammerInf_multisection (a := -(X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) h2
    (m := 5) (by decide)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one] at hm5
  have hneg2 : eulerProdPow ℤ 2 * qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 2) = eulerProdPow ℤ 4 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_mul_neg ℤ)
    simpa only [map_mul, expand_qPochhammerInf (k := 2) (by decide) PowerSeries.constantCoeff_X,
      map_neg, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hneg10 : eulerProdPow ℤ 10 * qPochhammerInf (-X ^ 10 : ℤ⟦X⟧) (X ^ 10) = eulerProdPow ℤ 20 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (eulerProd_mul_neg ℤ)
    simpa only [map_mul, expand_qPochhammerInf (k := 10) (by decide) PowerSeries.constantCoeff_X,
      map_neg, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have hm5' : qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 2) =
      qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (-X ^ 10 : ℤ⟦X⟧) (X ^ 10) := by
    rw [hm5,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 0 = -X ^ 2 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 1 = -X ^ 4 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 2 = -X ^ 6 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 3 = -X ^ 8 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 4 = -X ^ 10 by ring]
  have hu : IsUnit (qPochhammerInf (-X ^ 10 : ℤ⟦X⟧) (X ^ 10)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hu.mul_right_cancel
  have hcalc : ∀ {p2 p4 p6 p8 p10 pq2 f2 f4 f10 f20 : ℤ⟦X⟧},
      pq2 = p2 * p4 * p6 * p8 * p10 → f2 * pq2 = f4 → f10 * p10 = f20 →
      p2 * p4 * p6 * p8 * f2 * f20 * p10 = f4 * f10 * p10 := by
    intro p2 p4 p6 p8 p10 pq2 f2 f4 f10 f20 h1 h2 h3
    calc p2 * p4 * p6 * p8 * f2 * f20 * p10
        = (f2 * (p2 * p4 * p6 * p8 * p10)) * f20 := by ring
      _ = (f2 * pq2) * (f10 * p10) := by rw [← h1, ← h3]
      _ = f4 * f10 * p10 := by rw [h2]; ring
  exact hcalc hm5' hneg2 hneg10

/-- Helper: `φ(-q²) * (G(q) H(-q) + G(-q) H(q)) = 2 f(-q⁴)` in `ℤ⟦X⟧`. -/
private lemma phiNeg2_mul_GH_sum :
    (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
        (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) =
      2 * eulerProdPow ℤ 4 := by
  have hchi_phi : ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * eulerProdPow ℤ 4 =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) := by
    have h1 : (negSubst ℤ (ramanujanChi ℤ)) ^ 2 * eulerProdPow ℤ 2 = negSubst ℤ (ramanujanPhi ℤ) := by
      apply (isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul_right_cancel
      calc (negSubst ℤ (ramanujanChi ℤ)) ^ 2 * eulerProdPow ℤ 2 * eulerProdPow ℤ 2
          = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) ^ 2 := by ring
        _ = (eulerProd ℤ) ^ 2 := by rw [negSubst_ramanujanChi_mul_eulerProdPow_two ℤ]
        _ = negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 :=
              (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ).symm
    have h2 := congrArg (PowerSeries.expand 2 (by decide)) h1
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide)] using h2
  rw [← hchi_phi]
  calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * eulerProdPow ℤ 4 *
          (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)
      = (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) *
          eulerProdPow ℤ 4 := by ring
    _ = 2 * eulerProdPow ℤ 4 := by rw [LN_p237_id01_cleared ℤ]

private lemma ring_dissect2_even_calc {A : Type*} [CommRing A]
    {d r rm g gm h hm pa pb phi2 phi10 f4 : A}
    (hd : 2 * d = r + rm) (hprod : g * gm * pa * pb * phi2 = phi10)
    (h1 : r * g = h) (h2 : rm * gm = hm)
    (hsum : phi2 * (g * hm + gm * h) = 2 * f4) :
    2 * (d * phi10) = 2 * (pa * pb * f4) := by
  calc 2 * (d * phi10) = (2 * d) * phi10 := by ring
    _ = (r + rm) * (g * gm * pa * pb * phi2) := by rw [hd, ← hprod]
    _ = pa * pb * (phi2 * ((r * g) * gm + g * (rm * gm))) := by ring
    _ = pa * pb * (phi2 * (g * hm + gm * h)) := by rw [h1, h2]; ring
    _ = pa * pb * (2 * f4) := by rw [hsum]
    _ = 2 * (pa * pb * f4) := by ring

private lemma ring_dissect2_even_calc_v {A : Type*} [CommRing A]
    {d r rm g gm h hm pa pb phi2 phi10 f4 : A}
    (hd : 2 * d = r + rm) (hprod : h * hm * pa * pb * phi2 = phi10)
    (h1 : r * h = g) (h2 : rm * hm = gm)
    (hsum : phi2 * (g * hm + gm * h) = 2 * f4) :
    2 * (d * phi10) = 2 * (pa * pb * f4) := by
  calc 2 * (d * phi10) = (2 * d) * phi10 := by ring
    _ = (r + rm) * (h * hm * pa * pb * phi2) := by rw [hd, ← hprod]
    _ = pa * pb * (phi2 * ((r * h) * hm + (rm * hm) * h)) := by ring
    _ = pa * pb * (phi2 * (g * hm + gm * h)) := by rw [h1, h2]
    _ = pa * pb * (2 * f4) := by rw [hsum]
    _ = 2 * (pa * pb * f4) := by ring

private lemma ring_dissect2_odd_calc_u {A : Type*} [CommRing A]
    {x d r rm g gm h hm p2 p4 p6 p8 phi2 phi10 f2 f4 f10 f20 psi10 : A}
    (hd : 2 * (x * d) = r - rm)
    (hprod : g * gm * p2 * p8 * phi2 = phi10)
    (h1 : r * g = h) (h2 : rm * gm = hm)
    (hmod10 : p2 * p4 * p6 * p8 * f2 * f20 = f4 * f10)
    (hid : f2 * (g * hm - gm * h) = 2 * (x * psi10))
    (hphi2 : phi2 * f4 = f2 ^ 2) (hpsi10 : f10 * psi10 = f20 ^ 2) :
    x * (2 * (d * (p4 * p6 * phi10))) * (f2 ^ 2 * f20) =
      x * (2 * -f20) * (f2 ^ 2 * f20) := by
  calc x * (2 * (d * (p4 * p6 * phi10))) * (f2 ^ 2 * f20)
      = (2 * (x * d)) * p4 * p6 * phi10 * (f2 ^ 2 * f20) := by ring
    _ = (r - rm) * p4 * p6 * (g * gm * p2 * p8 * phi2) * (f2 ^ 2 * f20) := by rw [hd, ← hprod]
    _ = -(f2 * (g * (rm * gm) - gm * (r * g))) * (p2 * p4 * p6 * p8 * f2 * f20) * phi2 := by ring
    _ = -(f2 * (g * hm - gm * h)) * (f4 * f10) * phi2 := by rw [h1, h2, hmod10]
    _ = -(2 * (x * psi10)) * (f4 * f10) * phi2 := by rw [hid]
    _ = -2 * x * (phi2 * f4) * (f10 * psi10) := by ring
    _ = -2 * x * f2 ^ 2 * f20 ^ 2 := by rw [hphi2, hpsi10]
    _ = x * (2 * -f20) * (f2 ^ 2 * f20) := by ring

private lemma ring_dissect2_odd_calc_v {A : Type*} [CommRing A]
    {x d r rm g gm h hm p2 p4 p6 p8 phi2 phi10 f2 f4 f10 f20 psi10 : A}
    (hd : 2 * (x * d) = r - rm)
    (hprod : h * hm * p4 * p6 * phi2 = phi10)
    (h1 : r * h = g) (h2 : rm * hm = gm)
    (hmod10 : p2 * p4 * p6 * p8 * f2 * f20 = f4 * f10)
    (hid : f2 * (g * hm - gm * h) = 2 * (x * psi10))
    (hphi2 : phi2 * f4 = f2 ^ 2) (hpsi10 : f10 * psi10 = f20 ^ 2) :
    x * (2 * (d * (p2 * p8 * phi10))) * (f2 ^ 2 * f20) =
      x * (2 * f20) * (f2 ^ 2 * f20) := by
  calc x * (2 * (d * (p2 * p8 * phi10))) * (f2 ^ 2 * f20)
      = (2 * (x * d)) * p2 * p8 * phi10 * (f2 ^ 2 * f20) := by ring
    _ = (r - rm) * p2 * p8 * (h * hm * p4 * p6 * phi2) * (f2 ^ 2 * f20) := by rw [hd, ← hprod]
    _ = (f2 * ((r * h) * hm - (rm * hm) * h)) * (p2 * p4 * p6 * p8 * f2 * f20) * phi2 := by ring
    _ = (f2 * (g * hm - gm * h)) * (f4 * f10) * phi2 := by rw [h1, h2, hmod10]
    _ = (2 * (x * psi10)) * (f4 * f10) * phi2 := by rw [hid]
    _ = 2 * x * (phi2 * f4) * (f10 * psi10) := by ring
    _ = 2 * x * f2 ^ 2 * f20 ^ 2 := by rw [hphi2, hpsi10]
    _ = x * (2 * f20) * (f2 ^ 2 * f20) := by ring

/-- Catalog ID: LN_p050_dissect2_u0
**Even 2-Dissection of `R̃(q)`** (Book p. 50, cleared form over any commutative ring `R`):
`(dissect 2 0 R̃(q)) * φ(-q⁵) = (-q; q⁵)_∞ (-q⁴; q⁵)_∞ f(-q²)`. -/
theorem LN_p050_dissect2_u0_cleared :
    dissect 2 0 (rogersCF R) * (negSubst R (ramanujanPhi R)).expand 5 (by decide) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
        eulerProdPow R 2 := by
  suffices hZ : dissect 2 0 (rogersCF ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) =
      qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 5) *
        eulerProdPow ℤ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      map_rogersCF, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_neg, map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 8 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  have hRG : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRGm : negSubst ℤ (rogersCF ℤ) * negSubst ℤ (rogersG ℤ) = negSubst ℤ (rogersH ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRG
  have h2d := two_mul_dissect2_even (rogersCF ℤ)
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_even_calc h2d rogersG_mul_negSubst_rogersG hRG hRGm phiNeg2_mul_GH_sum

/-- Catalog ID: LN_p050_dissect2_u0
Field-division form `dissect 2 0 R̃(q) = (-q; q⁵)_∞ (-q⁴; q⁵)_∞ f(-q²) / φ(-q⁵)` over any field `K`. -/
theorem LN_p050_dissect2_u0 {K : Type*} [Field K] :
    dissect 2 0 (rogersCF K) =
      qPochhammerInf (-X : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : K⟦X⟧) (X ^ 5) *
        eulerProdPow K 2 * ((negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K)))
    (LN_p050_dissect2_u0_cleared K)

/-- Catalog ID: LN_p050_dissect2_u1
**Odd 2-Dissection of `R̃(q)` — Corrected Form** (Book p. 50, cleared form over any commutative
ring `R`):
`(dissect 2 1 R̃(q)) * (-q²; q⁵)_∞ (-q³; q⁵)_∞ φ(-q⁵) = -f(-q¹⁰)`.
(Ramanujan's manuscript omits the leading minus sign; see `LN_p050_dissect2_u1_slip_disproof`.) -/
theorem LN_p050_dissect2_u1_corrected_cleared :
    dissect 2 1 (rogersCF R) *
        (qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) =
      -eulerProdPow R 10 := by
  suffices hZ : dissect 2 1 (rogersCF ℤ) *
      (qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 5) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) = -eulerProdPow ℤ 10 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      map_rogersCF, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, map_neg, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
    show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  refine mul_X_cancel ?_
  have hu : IsUnit ((eulerProdPow ℤ 2) ^ 2 * eulerProdPow ℤ 20) :=
    ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul
      (isUnit_eulerProdPow ℤ (k := 20) (by decide))
  apply hu.mul_right_cancel
  have hRG : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRGm : negSubst ℤ (rogersCF ℤ) * negSubst ℤ (rogersG ℤ) = negSubst ℤ (rogersH ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRG
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hpsi10 : eulerProdPow ℤ 10 * (ramanujanPsi ℤ).expand 10 (by decide) = (eulerProdPow ℤ 20) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have h2d := two_mul_X_dissect2_odd (rogersCF ℤ)
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_odd_calc_u h2d rogersG_mul_negSubst_rogersG hRG hRGm
    neg_qPoch_mod10_prod (LN_p237_id03_cleared ℤ) hphi2 hpsi10

/-- Catalog ID: LN_p050_dissect2_u1
Field-division form of the corrected odd 2-dissection of `R̃(q)` over any field `K`:
`dissect 2 1 R̃(q) = -f(-q¹⁰) / ((-q²; q⁵)_∞ (-q³; q⁵)_∞ φ(-q⁵))`. -/
theorem LN_p050_dissect2_u1_corrected {K : Type*} [Field K] :
    dissect 2 1 (rogersCF K) =
      (-eulerProdPow K 10) *
        (qPochhammerInf (-X ^ 2 : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : K⟦X⟧) (X ^ 5) *
          (negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ := by
  have hu : IsUnit (qPochhammerInf (-X ^ 2 : K⟦X⟧) (X ^ 5) *
      qPochhammerInf (-X ^ 3 : K⟦X⟧) (X ^ 5) *
      (negSubst K (ramanujanPhi K)).expand 5 (by decide)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  exact eq_mul_inv_of_mul_eq hu (LN_p050_dissect2_u1_corrected_cleared K)

/-- Catalog ID: LN_p050_dissect2_u1
**Exact Discrepancy of Ramanujan's p. 50 Slip** on `u_{2n+1}`: the cleared difference between the
LHS and Ramanujan's manuscript RHS (missing leading minus sign) has constant coefficient `-2`. -/
theorem LN_p050_dissect2_u1_slip_discrepancy :
    (dissect 2 1 (rogersCF R) *
        (qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) -
      eulerProdPow R 10).constantCoeff = -2 := by
  rw [LN_p050_dissect2_u1_corrected_cleared R]
  simp
  ring

/-- Catalog ID: LN_p050_dissect2_u1
**Formal Disproof of Ramanujan's Manuscript Slip** on Book p. 50 (`u_{2n+1}`) over any commutative
ring `R` with `(2 : R) ≠ 0`: omitting the leading minus sign in `∑ u_{2n+1} q^n` is false. -/
theorem LN_p050_dissect2_u1_slip_disproof (h2 : (2 : R) ≠ 0) :
    dissect 2 1 (rogersCF R) *
        (qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) ≠
      eulerProdPow R 10 := by
  intro heq
  have hc := LN_p050_dissect2_u1_slip_discrepancy R
  rw [heq, sub_self, map_zero] at hc
  exact h2 (neg_eq_zero.mp hc.symm)

/-- Catalog ID: LN_p050_dissect2_v0
**Even 2-Dissection of `1 / R̃(q)`** (Book p. 50, cleared form over any commutative ring `R`,
where `PowerSeries.invOfUnit (rogersCF R) 1` is `1 / R̃(q)`):
`(dissect 2 0 (1 / R̃(q))) * φ(-q⁵) = (-q²; q⁵)_∞ (-q³; q⁵)_∞ f(-q²)`. -/
theorem LN_p050_dissect2_v0_cleared :
    dissect 2 0 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (negSubst R (ramanujanPhi R)).expand 5 (by decide) =
      qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
        eulerProdPow R 2 := by
  suffices hZ : dissect 2 0 (PowerSeries.invOfUnit (rogersCF ℤ) 1) *
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) =
      qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 5) *
        eulerProdPow ℤ 2 by
    have hmap_inv : PowerSeries.map (Int.castRingHom R) (PowerSeries.invOfUnit (rogersCF ℤ) 1) =
        PowerSeries.invOfUnit (rogersCF R) 1 := by
      apply (isUnit_rogersCF R).mul_left_cancel
      have h1 : rogersCF ℤ * PowerSeries.invOfUnit (rogersCF ℤ) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF ℤ)
      have h2 : rogersCF R * PowerSeries.invOfUnit (rogersCF R) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF R)
      have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h1
      rw [map_mul, map_one, map_rogersCF] at hm
      exact hm.trans h2.symm
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      hmap_inv, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_neg, map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
    show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  set Rinv := PowerSeries.invOfUnit (rogersCF ℤ) 1
  have hRH : Rinv * rogersH ℤ = rogersG ℤ := by
    have h1 : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
    have hi : Rinv * rogersCF ℤ = 1 := PowerSeries.invOfUnit_mul _ 1 (constantCoeff_rogersCF ℤ)
    calc Rinv * rogersH ℤ = Rinv * (rogersCF ℤ * rogersG ℤ) := by rw [← h1]
      _ = (Rinv * rogersCF ℤ) * rogersG ℤ := by rw [mul_assoc]
      _ = rogersG ℤ := by rw [hi, one_mul]
  have hRHm : negSubst ℤ Rinv * negSubst ℤ (rogersH ℤ) = negSubst ℤ (rogersG ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRH
  have h2d := two_mul_dissect2_even Rinv
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_even_calc_v h2d rogersH_mul_negSubst_rogersH hRH hRHm phiNeg2_mul_GH_sum

/-- Catalog ID: LN_p050_dissect2_v0
Field-division form `dissect 2 0 (1 / R̃(q)) = (-q²; q⁵)_∞ (-q³; q⁵)_∞ f(-q²) / φ(-q⁵)` over any
field `K`. -/
theorem LN_p050_dissect2_v0 {K : Type*} [Field K] :
    dissect 2 0 (rogersCF K)⁻¹ =
      qPochhammerInf (-X ^ 2 : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : K⟦X⟧) (X ^ 5) *
        eulerProdPow K 2 * ((negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ := by
  have hinv : (rogersCF K)⁻¹ = PowerSeries.invOfUnit (rogersCF K) 1 := by
    apply (isUnit_rogersCF K).mul_left_cancel
    rw [PowerSeries.mul_inv_cancel _ (by simp), PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF K)]
  rw [hinv]
  exact eq_mul_inv_of_mul_eq
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K)))
    (LN_p050_dissect2_v0_cleared K)

/-- Catalog ID: LN_p050_dissect2_v1
**Odd 2-Dissection of `1 / R̃(q)` — Corrected Form** (Book p. 50, cleared form over any commutative
ring `R`):
`(dissect 2 1 (1 / R̃(q))) * (-q; q⁵)_∞ (-q⁴; q⁵)_∞ φ(-q⁵) = f(-q¹⁰)`.
(Ramanujan's manuscript writes an extraneous leading minus sign; see `LN_p050_dissect2_v1_slip_disproof`.) -/
theorem LN_p050_dissect2_v1_corrected_cleared :
    dissect 2 1 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) =
      eulerProdPow R 10 := by
  suffices hZ : dissect 2 1 (PowerSeries.invOfUnit (rogersCF ℤ) 1) *
      (qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 5) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) = eulerProdPow ℤ 10 by
    have hmap_inv : PowerSeries.map (Int.castRingHom R) (PowerSeries.invOfUnit (rogersCF ℤ) 1) =
        PowerSeries.invOfUnit (rogersCF R) 1 := by
      apply (isUnit_rogersCF R).mul_left_cancel
      have h1 : rogersCF ℤ * PowerSeries.invOfUnit (rogersCF ℤ) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF ℤ)
      have h2 : rogersCF R * PowerSeries.invOfUnit (rogersCF R) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF R)
      have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h1
      rw [map_mul, map_one, map_rogersCF] at hm
      exact hm.trans h2.symm
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      hmap_inv, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_neg, map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 8 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  refine mul_X_cancel ?_
  have hu : IsUnit ((eulerProdPow ℤ 2) ^ 2 * eulerProdPow ℤ 20) :=
    ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul
      (isUnit_eulerProdPow ℤ (k := 20) (by decide))
  apply hu.mul_right_cancel
  set Rinv := PowerSeries.invOfUnit (rogersCF ℤ) 1
  have hRH : Rinv * rogersH ℤ = rogersG ℤ := by
    have h1 : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
    have hi : Rinv * rogersCF ℤ = 1 := PowerSeries.invOfUnit_mul _ 1 (constantCoeff_rogersCF ℤ)
    calc Rinv * rogersH ℤ = Rinv * (rogersCF ℤ * rogersG ℤ) := by rw [← h1]
      _ = (Rinv * rogersCF ℤ) * rogersG ℤ := by rw [mul_assoc]
      _ = rogersG ℤ := by rw [hi, one_mul]
  have hRHm : negSubst ℤ Rinv * negSubst ℤ (rogersH ℤ) = negSubst ℤ (rogersG ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRH
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hpsi10 : eulerProdPow ℤ 10 * (ramanujanPsi ℤ).expand 10 (by decide) = (eulerProdPow ℤ 20) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have h2d := two_mul_X_dissect2_odd Rinv
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_odd_calc_v h2d rogersH_mul_negSubst_rogersH hRH hRHm
    neg_qPoch_mod10_prod (LN_p237_id03_cleared ℤ) hphi2 hpsi10

/-- Catalog ID: LN_p050_dissect2_v1
Field-division form of the corrected odd 2-dissection of `1 / R̃(q)` over any field `K`:
`dissect 2 1 (1 / R̃(q)) = f(-q¹⁰) / ((-q; q⁵)_∞ (-q⁴; q⁵)_∞ φ(-q⁵))`. -/
theorem LN_p050_dissect2_v1_corrected {K : Type*} [Field K] :
    dissect 2 1 (rogersCF K)⁻¹ =
      eulerProdPow K 10 *
        (qPochhammerInf (-X : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : K⟦X⟧) (X ^ 5) *
          (negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ := by
  have hinv : (rogersCF K)⁻¹ = PowerSeries.invOfUnit (rogersCF K) 1 := by
    apply (isUnit_rogersCF K).mul_left_cancel
    rw [PowerSeries.mul_inv_cancel _ (by simp), PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF K)]
  rw [hinv]
  have hu : IsUnit (qPochhammerInf (-X : K⟦X⟧) (X ^ 5) *
      qPochhammerInf (-X ^ 4 : K⟦X⟧) (X ^ 5) *
      (negSubst K (ramanujanPhi K)).expand 5 (by decide)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  exact eq_mul_inv_of_mul_eq hu (LN_p050_dissect2_v1_corrected_cleared K)

/-- Catalog ID: LN_p050_dissect2_v1
**Exact Discrepancy of Ramanujan's p. 50 Slip** on `v_{2n+1}`: the cleared difference between the
LHS and Ramanujan's manuscript RHS (extraneous leading minus sign) has constant coefficient `+2`. -/
theorem LN_p050_dissect2_v1_slip_discrepancy :
    (dissect 2 1 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) -
      (-eulerProdPow R 10)).constantCoeff = 2 := by
  rw [LN_p050_dissect2_v1_corrected_cleared R]
  simp
  ring

/-- Catalog ID: LN_p050_dissect2_v1
**Formal Disproof of Ramanujan's Manuscript Slip** on Book p. 50 (`v_{2n+1}`) over any commutative
ring `R` with `(2 : R) ≠ 0`: writing an extraneous minus sign in `∑ v_{2n+1} q^n` is false. -/
theorem LN_p050_dissect2_v1_slip_disproof (h2 : (2 : R) ≠ 0) :
    dissect 2 1 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) ≠
      -eulerProdPow R 10 := by
  intro heq
  have hc := LN_p050_dissect2_v1_slip_discrepancy R
  rw [heq, sub_self, map_zero] at hc
  exact h2 hc.symm


end RRDissectionFinite

end LostNotebook
