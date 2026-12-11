/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.Basic.ThetaEngine

/-!
# Forty Identities: Watson Algebraic Identities (`LN_p236_id02`–`04`, `LN_p237_id01`–`04`)

Formal proofs of the first batch of Watson algebraic identities from Book pp. 236–237.
-/

@[expose] public section

open Finset Function PowerSeries
open scoped Polynomial

namespace LostNotebook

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

end LostNotebook
