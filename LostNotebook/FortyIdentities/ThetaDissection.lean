/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.Basic

/-!
# Theta-Dissection Identities in Ramanujan's Forty Identities (Book pp. 236–237)

This module proves eight `theta_dissection` identities from Ramanujan's Lost Notebook (Book pp. 236–237)
using the unified `finsum`-based 2D bilateral theta-series engine from `LostNotebook.FortyIdentities.Basic`:

- **Index `K = 1` (Direct 5-coset sublattice + `D = 5` involution):**
  - `LN_p236_id08`: `G(x²) G(x³) + x H(x²) H(x³) = χ(-x³) / χ(-x)`
  - `LN_p236_id09`: `G(x⁶) H(x) - x G(x) H(x⁶) = χ(-x) / χ(-x³)`
  - `LN_p237_id05`: `G(-x²) G(-x³) + x H(-x²) H(-x³) = χ(x) χ(x⁶) / (χ(x²) χ(x³))`
  - `LN_p237_id06`: `G(-x⁶) H(-x) - x H(-x⁶) G(-x) = χ(x²) χ(x³) / (χ(x) χ(x⁶))`
- **Index `K = 2` (Parity-dissected 5-coset partition + `D = 5` involution):**
  - `LN_p236_id06`: `G(x¹⁶) H(x) - x³ G(x) H(x¹⁶) = χ(x²)`
  - `LN_p236_id12`: `G(x⁸) H(x³) - x G(x³) H(x⁸) = χ(-x) χ(-x⁴) / (χ(-x³) χ(-x¹²))`
  - `LN_p236_id13`: `G(x) G(x²⁴) + x⁵ H(x) H(x²⁴) = χ(-x³) χ(-x¹²) / (χ(-x) χ(-x⁴))`
- **Index `K = 3` (Mod-3 dissection with exact LHS cancellation + `D = 5` involution):**
  - `LN_p236_id07`: `G(x) G(x⁹) + x² H(x) H(x⁹) = f(-x³)² / (f(-x) f(-x⁹))`
-/

@[expose] public section

open Finset Function PowerSeries
open scoped Polynomial

namespace LostNotebook

/-! ### Part 1: Expanded `χ`, `φ`, `ψ`, and `f` Product-Clearing Helpers -/

section ExpandedProductHelpers

variable (R : Type*) [CommRing R]

private lemma negSubst_ramanujanChi_expand_mul_eulerProdPow (k : ℕ) (hk : k ≠ 0) :
    (negSubst R (ramanujanChi R)).expand k hk * eulerProdPow R (2 * k) = eulerProdPow R k := by
  have h := congrArg (PowerSeries.expand k hk) (negSubst_ramanujanChi_mul_eulerProdPow_two R)
  rw [map_mul, expand_eulerProdPow R (by decide) hk, ← eulerProdPow_eq_expand R hk] at h
  exact h

private lemma ramanujanChi_expand_mul_eulerProdPow (k : ℕ) (hk : k ≠ 0) :
    (ramanujanChi R).expand k hk * eulerProdPow R k * eulerProdPow R (4 * k) =
      (eulerProdPow R (2 * k)) ^ 2 := by
  have h := congrArg (PowerSeries.expand k hk) (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four R)
  rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand R hk,
    expand_eulerProdPow R (by decide) hk, expand_eulerProdPow R (by decide) hk] at h
  exact h

private lemma negSubst_ramanujanPhi_expand_mul_eulerProdPow (k : ℕ) (hk : k ≠ 0) :
    (negSubst R (ramanujanPhi R)).expand k hk * eulerProdPow R (2 * k) =
      (eulerProdPow R k) ^ 2 := by
  have h := congrArg (PowerSeries.expand k hk) (negSubst_ramanujanPhi_mul_eulerProdPow_two R)
  rw [map_mul, map_pow, expand_eulerProdPow R (by decide) hk,
    ← eulerProdPow_eq_expand R hk] at h
  exact h

private lemma eulerProdPow_mul_ramanujanPsi_expand (k : ℕ) (hk : k ≠ 0) :
    eulerProdPow R k * (ramanujanPsi R).expand k hk = (eulerProdPow R (2 * k)) ^ 2 := by
  have h := congrArg (PowerSeries.expand k hk) (ramanujanPsi_mul_eulerProd R)
  rw [map_mul, map_pow, ← eulerProdPow_eq_expand R hk,
    expand_eulerProdPow R (by decide) hk] at h
  exact h

private lemma negSubst_ramanujanPsi_expand_mul_eulerProdPow (k : ℕ) (hk : k ≠ 0) :
    (negSubst R (ramanujanPsi R)).expand k hk * eulerProdPow R (2 * k) =
      eulerProdPow R k * eulerProdPow R (4 * k) := by
  have h := congrArg (PowerSeries.expand k hk) (negSubst_ramanujanPsi_mul_eulerProdPow_two R)
  rw [map_mul, map_mul, expand_eulerProdPow R (by decide) hk,
    ← eulerProdPow_eq_expand R hk, expand_eulerProdPow R (by decide) hk] at h
  exact h

private lemma negSubst_eulerProd_expand_eq (k : ℕ) (hk : k ≠ 0) :
    (negSubst R (eulerProd R)).expand k hk =
      (ramanujanChi R).expand k hk * eulerProdPow R (2 * k) := by
  have h := congrArg (PowerSeries.expand k hk) (negSubst_eulerProd_eq R)
  rw [map_mul, expand_eulerProdPow R (by decide) hk] at h
  exact h

end ExpandedProductHelpers

/-! ### Part 2: Index `K = 1` Identities (`LN_p236_id08`, `LN_p236_id09`, `LN_p237_id05`, `LN_p237_id06`) -/

section IndexOneIdentities

/-! #### `LN_p236_id08`: `G(x²) G(x³) + x H(x²) H(x³) = χ(-x³) / χ(-x)` -/

private lemma p236_id08_theta_int :
    (rogersG ℤ * eulerProd ℤ).expand 2 (by decide) *
        (rogersG ℤ * eulerProd ℤ).expand 3 (by decide) +
      X * ((rogersH ℤ * eulerProd ℤ).expand 2 (by decide) *
        (rogersH ℤ * eulerProd ℤ).expand 3 (by decide)) =
      ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) := by
  have h2 : (2 : ℤ⟦X⟧) *
      ((rogersG ℤ * eulerProd ℤ).expand 2 (by decide) *
          (rogersG ℤ * eulerProd ℤ).expand 3 (by decide) +
        X * ((rogersH ℤ * eulerProd ℤ).expand 2 (by decide) *
          (rogersH ℤ * eulerProd ℤ).expand 3 (by decide))) =
      ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) := by
    rw [rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D,
      two_mul_ramanujanPsi_eq_theta1D, negSubst_ramanujanPhi_eq_theta1D,
      expand_theta1D bound_qA, expand_theta1D bound_qA,
      expand_theta1D bound_qB, expand_theta1D bound_qB,
      expand_theta1D bound_qSq]
    have hQ2A := bound_mul bound_qA (k := 2) (by decide)
    have hQ3A := bound_mul bound_qA (k := 3) (by decide)
    have hQ2B := bound_mul bound_qB (k := 2) (by decide)
    have hQ3B := bound_mul bound_qB (k := 3) (by decide)
    have hQ3S := bound_mul bound_qSq (k := 3) (by decide)
    ext d
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_add,
      coeff_theta1D_mul_eq_finsum hQ2A hQ3A,
      show X * (theta1D (fun m ↦ 2 * qB m) sAlt * theta1D (fun m ↦ 3 * qB m) sAlt) =
        X ^ 1 * (theta1D (fun m ↦ 2 * qB m) sAlt * theta1D (fun m ↦ 3 * qB m) sAlt) by rw [pow_one],
      coeff_X_pow_mul_theta1D_mul_eq_finsum hQ2B hQ3B,
      coeff_theta1D_mul_eq_finsum bound_qTri hQ3S]
    set G : ℤ × ℤ → ℤ := fun uv ↦ if qTri uv.1 + 3 * qSq uv.2 = d then sAlt uv.2 else 0
    have hGsimp : (∑ᶠ p : ℤ × ℤ, if qTri p.1 + 3 * qSq p.2 = d then 1 * sAlt p.2 else 0) =
        ∑ᶠ uv : ℤ × ℤ, G uv := by
      congr 1; ext uv; simp [G]
    rw [hGsimp]
    have hGfin : G.support.Finite := by
      simpa [G] using theta2D_support_finite bound_qTri hQ3S (fun uv ↦ sAlt uv.2) 0 d
    let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 - 2 * uv.2) % 5).toNat, by omega⟩
    rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
    have hc0 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0) =
        ∑ᶠ p : ℤ × ℤ, if 2 * qA p.1 + 3 * qA p.2 = d then sAlt p.1 * sAlt p.2 else 0 := by
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (2 * p.1 + 3 * p.2, p.1 - p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 + 3 * uv.2) / 5, (uv.1 - 2 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (uv.1 - 2 * uv.2) % 5 = 0 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qA p.1
      have h2 := two_mul_qA p.2
      have h3 := two_mul_qTri (2 * p.1 + 3 * p.2)
      have h4 := qSq_cast (p.1 - p.2)
      have hq : qTri (2 * p.1 + 3 * p.2) + 3 * qSq (p.1 - p.2) = 2 * qA p.1 + 3 * qA p.2 := by
        have hpoly : (2 * p.1 + 3 * p.2) * (2 * p.1 + 3 * p.2 + 1) +
            6 * ((p.1 - p.2) * (p.1 - p.2)) =
            2 * (p.1 * (5 * p.1 + 1)) + 3 * (p.2 * (5 * p.2 + 1)) := by ring
        nlinarith
      rw [hq, sAlt_sub]
    have hc1 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0) =
        ∑ᶠ p : ℤ × ℤ, if 2 * qB p.1 + 3 * qB p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 := by
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (2 * p.1 + 3 * p.2 + 1, p.1 - p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 1 + 3 * uv.2) / 5, (uv.1 - 1 - 2 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (uv.1 - 2 * uv.2) % 5 = 1 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qB p.1
      have h2 := two_mul_qB p.2
      have h3 := two_mul_qTri (2 * p.1 + 3 * p.2 + 1)
      have h4 := qSq_cast (p.1 - p.2)
      have hq : qTri (2 * p.1 + 3 * p.2 + 1) + 3 * qSq (p.1 - p.2) =
          2 * qB p.1 + 3 * qB p.2 + 1 := by
        have hpoly : (2 * p.1 + 3 * p.2 + 1) * (2 * p.1 + 3 * p.2 + 2) +
            6 * ((p.1 - p.2) * (p.1 - p.2)) =
            2 * (p.1 * (5 * p.1 + 3)) + 3 * (p.2 * (5 * p.2 + 3)) + 2 := by ring
        nlinarith
      rw [hq, sAlt_sub]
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
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) =
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) = 0 := by
      refine finsum_eq_zero_of_involutive
        (ι := fun uv : ℤ × ℤ ↦
          if r5 uv = 2 then ((-uv.1 + 12 * uv.2 - 3) / 5, (2 * uv.1 + uv.2 + 1) / 5) else uv)
        ?_ ?_
      · intro uv
        dsimp only
        by_cases h : r5 uv = 2
        · have hm : (uv.1 - 2 * uv.2) % 5 = 2 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          have h' : r5 ((-uv.1 + 12 * uv.2 - 3) / 5, (2 * uv.1 + uv.2 + 1) / 5) = 2 := by
            apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h']
          ext <;> dsimp <;> omega
        · rw [ite_eq_right h, ite_eq_right h]
      · intro uv
        by_cases h : r5 uv = 2
        · have hm : (uv.1 - 2 * uv.2) % 5 = 2 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          set u' := (-uv.1 + 12 * uv.2 - 3) / 5
          set v' := (2 * uv.1 + uv.2 + 1) / 5
          have h5u : 5 * u' = -uv.1 + 12 * uv.2 - 3 := by omega
          have h5v : 5 * v' = 2 * uv.1 + uv.2 + 1 := by omega
          have h' : r5 (u', v') = 2 := by apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
          dsimp [G]
          have h1 := two_mul_qTri u'
          have h2 := two_mul_qTri uv.1
          have h3 := qSq_cast v'
          have h4 := qSq_cast uv.2
          have hq : qTri u' + 3 * qSq v' = qTri uv.1 + 3 * qSq uv.2 := by
            have hpoly : (5 * u') * (5 * u' + 5) + 6 * ((5 * v') * (5 * v')) =
                25 * (uv.1 * (uv.1 + 1) + 6 * (uv.2 * uv.2)) := by
              rw [h5u, h5v]; ring
            nlinarith
          have hsgn : sAlt v' = -sAlt uv.2 := sAlt_eq_neg_of_mod_two (by omega)
          rw [hq, hsgn]
          split_ifs <;> ring
        · rw [ite_eq_right h, ite_eq_right h, neg_zero]
    rw [hc4, hc3, hc2, hc0, hc1]
    ring
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [mul_assoc, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Catalog ID: LN_p236_id08
`G(x²) G(x³) + x H(x²) H(x³) = χ(-x³) / χ(-x)` (cleared-denominator form over any commutative
ring `R`: `χ(-x) * (G(x²) G(x³) + x H(x²) H(x³)) = χ(-x³)`). -/
theorem LN_p236_id08_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanChi R) *
      ((rogersG R).expand 2 (by decide) * (rogersG R).expand 3 (by decide) +
        X * ((rogersH R).expand 2 (by decide) * (rogersH R).expand 3 (by decide))) =
    (negSubst R (ramanujanChi R)).expand 3 (by decide) := by
  suffices hZ : negSubst ℤ (ramanujanChi ℤ) *
      ((rogersG ℤ).expand 2 (by decide) * (rogersG ℤ).expand 3 (by decide) +
        X * ((rogersH ℤ).expand 2 (by decide) * (rogersH ℤ).expand 3 (by decide))) =
      (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have hprod : negSubst ℤ (ramanujanChi ℤ) *
      (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) =
      eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
        (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) := by
    have hmul : eulerProd ℤ * eulerProdPow ℤ 6 *
        (negSubst ℤ (ramanujanChi ℤ) *
          (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide))) =
        eulerProd ℤ * eulerProdPow ℤ 6 *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
            (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) := by
      have hphi3 := negSubst_ramanujanPhi_expand_mul_eulerProdPow ℤ 3 (by decide)
      have hchi3 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 3 (by decide)
      calc eulerProd ℤ * eulerProdPow ℤ 6 *
            (negSubst ℤ (ramanujanChi ℤ) *
              (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)))
          = negSubst ℤ (ramanujanChi ℤ) * (eulerProd ℤ * ramanujanPsi ℤ) *
              ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) := by ring
        _ = negSubst ℤ (ramanujanChi ℤ) * (eulerProdPow ℤ 2) ^ 2 * (eulerProdPow ℤ 3) ^ 2 := by
              rw [ramanujanPsi_mul_eulerProd, hphi3]
        _ = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) * eulerProdPow ℤ 2 *
              eulerProdPow ℤ 3 * eulerProdPow ℤ 3 := by ring
        _ = eulerProd ℤ * eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) := by
              rw [negSubst_ramanujanChi_mul_eulerProdPow_two, ← hchi3]
        _ = eulerProd ℤ * eulerProdPow ℤ 6 *
              (eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
                (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) := by ring
    exact ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel hmul
  have hfac : eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
      (negSubst ℤ (ramanujanChi ℤ) *
        ((rogersG ℤ).expand 2 (by decide) * (rogersG ℤ).expand 3 (by decide) +
          X * ((rogersH ℤ).expand 2 (by decide) * (rogersH ℤ).expand 3 (by decide)))) =
      eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
        (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) := by
    rw [← hprod, ← p236_id08_theta_int, map_mul, map_mul, map_mul, map_mul,
      ← eulerProdPow_eq_expand ℤ (by decide), ← eulerProdPow_eq_expand ℤ (by decide)]
    ring
  exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
    hfac

/-- Catalog ID: LN_p236_id08
`G(x²) G(x³) + x H(x²) H(x³) = χ(-x³) / χ(-x)` over any field `K`. -/
theorem LN_p236_id08 {K : Type*} [Field K] :
    (rogersG K).expand 2 (by decide) * (rogersG K).expand 3 (by decide) +
      X * ((rogersH K).expand 2 (by decide) * (rogersH K).expand 3 (by decide)) =
    (negSubst K (ramanujanChi K)).expand 3 (by decide) * (negSubst K (ramanujanChi K))⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)) (by
    rw [mul_comm]; exact LN_p236_id08_cleared K)

/-! #### `LN_p236_id09`: `G(x⁶) H(x) - x G(x) H(x⁶) = χ(-x) / χ(-x³)` -/

private lemma p236_id09_theta_int :
    (rogersG ℤ * eulerProd ℤ).expand 6 (by decide) * (rogersH ℤ * eulerProd ℤ) -
      X * ((rogersH ℤ * eulerProd ℤ).expand 6 (by decide) * (rogersG ℤ * eulerProd ℤ)) =
      negSubst ℤ (ramanujanPhi ℤ) * (ramanujanPsi ℤ).expand 3 (by decide) := by
  have h2 : (2 : ℤ⟦X⟧) *
      ((rogersG ℤ * eulerProd ℤ).expand 6 (by decide) * (rogersH ℤ * eulerProd ℤ) -
        X * ((rogersH ℤ * eulerProd ℤ).expand 6 (by decide) * (rogersG ℤ * eulerProd ℤ))) =
      negSubst ℤ (ramanujanPhi ℤ) * ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ).expand 3 (by decide) := by
    rw [rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D,
      two_mul_ramanujanPsi_eq_theta1D, negSubst_ramanujanPhi_eq_theta1D,
      expand_theta1D bound_qA, expand_theta1D bound_qB, expand_theta1D bound_qTri]
    have hQ6A := bound_mul bound_qA (k := 6) (by decide)
    have hQ6B := bound_mul bound_qB (k := 6) (by decide)
    have hQ3T := bound_mul bound_qTri (k := 3) (by decide)
    ext d
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sub,
      coeff_theta1D_mul_eq_finsum hQ6A bound_qB,
      show X * (theta1D (fun m ↦ 6 * qB m) sAlt * theta1D qA sAlt) =
        X ^ 1 * (theta1D (fun m ↦ 6 * qB m) sAlt * theta1D qA sAlt) by rw [pow_one],
      coeff_X_pow_mul_theta1D_mul_eq_finsum hQ6B bound_qA,
      coeff_theta1D_mul_eq_finsum bound_qSq hQ3T]
    set G : ℤ × ℤ → ℤ := fun uv ↦ if qSq uv.1 + 3 * qTri uv.2 = d then sAlt uv.1 else 0
    have hGsimp : (∑ᶠ p : ℤ × ℤ, if qSq p.1 + 3 * qTri p.2 = d then sAlt p.1 * 1 else 0) =
        ∑ᶠ uv : ℤ × ℤ, G uv := by
      congr 1; ext uv; simp [G]
    rw [hGsimp]
    have hGfin : G.support.Finite := by
      simpa [G] using theta2D_support_finite bound_qSq hQ3T (fun uv ↦ sAlt uv.1) 0 d
    let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((2 * uv.1 - 3 * uv.2) % 5).toNat, by omega⟩
    rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
    have hc0 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0) =
        ∑ᶠ p : ℤ × ℤ, if 6 * qA p.1 + qB p.2 = d then sAlt p.1 * sAlt p.2 else 0 := by
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (3 * p.1 - p.2, 2 * p.1 + p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 + uv.2) / 5, (-2 * uv.1 + 3 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (2 * uv.1 - 3 * uv.2) % 5 = 0 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qA p.1
      have h2 := two_mul_qB p.2
      have h3 := qSq_cast (3 * p.1 - p.2)
      have h4 := two_mul_qTri (2 * p.1 + p.2)
      have hq : qSq (3 * p.1 - p.2) + 3 * qTri (2 * p.1 + p.2) = 6 * qA p.1 + qB p.2 := by
        have hpoly : 2 * ((3 * p.1 - p.2) * (3 * p.1 - p.2)) +
            3 * ((2 * p.1 + p.2) * (2 * p.1 + p.2 + 1)) =
            6 * (p.1 * (5 * p.1 + 1)) + p.2 * (5 * p.2 + 3) := by ring
        nlinarith
      have hs : sAlt (3 * p.1 - p.2) = sAlt p.1 * sAlt p.2 := by
        rw [← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
      rw [hq, hs]
    have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) =
        -(∑ᶠ p : ℤ × ℤ, if 6 * qB p.1 + qA p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0) := by
      rw [← finsum_neg_distrib]
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (3 * p.1 + p.2 + 1, 2 * p.1 - p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 1 + uv.2) / 5, (2 * (uv.1 - 1) - 3 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (2 * uv.1 - 3 * uv.2) % 5 = 2 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qB p.1
      have h2 := two_mul_qA p.2
      have h3 := qSq_cast (3 * p.1 + p.2 + 1)
      have h4 := two_mul_qTri (2 * p.1 - p.2)
      have hq : qSq (3 * p.1 + p.2 + 1) + 3 * qTri (2 * p.1 - p.2) =
          6 * qB p.1 + qA p.2 + 1 := by
        have hpoly : 2 * ((3 * p.1 + p.2 + 1) * (3 * p.1 + p.2 + 1)) +
            3 * ((2 * p.1 - p.2) * (2 * p.1 - p.2 + 1)) =
            6 * (p.1 * (5 * p.1 + 3)) + p.2 * (5 * p.2 + 1) + 2 := by ring
        nlinarith
      have hs : sAlt (3 * p.1 + p.2 + 1) = -(sAlt p.1 * sAlt p.2) := by
        rw [← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
      rw [hq, hs]
      split_ifs <;> ring
    have hsym : ∀ uv : ℤ × ℤ, G (-uv.1, -1 - uv.2) = G uv := fun uv ↦ by
      dsimp [G]
      have h1 := qSq_cast (-uv.1)
      have h2 := qSq_cast uv.1
      have h3 := two_mul_qTri (-1 - uv.2)
      have h4 := two_mul_qTri uv.2
      have hsq : qSq (-uv.1) = qSq uv.1 := by nlinarith
      have htri : qTri (-1 - uv.2) = qTri uv.2 := by
        have : (-1 - uv.2) * (-1 - uv.2 + 1) = uv.2 * (uv.2 + 1) := by ring
        omega
      rw [hsq, htri, sAlt_neg]
    have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) =
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc1 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0) =
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc4 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0) = 0 := by
      refine finsum_eq_zero_of_involutive
        (ι := fun uv : ℤ × ℤ ↦
          if r5 uv = 4 then ((-uv.1 - 6 * uv.2 - 3) / 5, (-4 * uv.1 + uv.2 - 2) / 5) else uv)
        ?_ ?_
      · intro uv
        dsimp only
        by_cases h : r5 uv = 4
        · have hm : (2 * uv.1 - 3 * uv.2) % 5 = 4 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          have h' : r5 ((-uv.1 - 6 * uv.2 - 3) / 5, (-4 * uv.1 + uv.2 - 2) / 5) = 4 := by
            apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h']
          ext <;> dsimp <;> omega
        · rw [ite_eq_right h, ite_eq_right h]
      · intro uv
        by_cases h : r5 uv = 4
        · have hm : (2 * uv.1 - 3 * uv.2) % 5 = 4 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          set u' := (-uv.1 - 6 * uv.2 - 3) / 5
          set v' := (-4 * uv.1 + uv.2 - 2) / 5
          have h5u : 5 * u' = -uv.1 - 6 * uv.2 - 3 := by omega
          have h5v : 5 * v' = -4 * uv.1 + uv.2 - 2 := by omega
          have h' : r5 (u', v') = 4 := by apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
          dsimp [G]
          have h1 := qSq_cast u'
          have h2 := qSq_cast uv.1
          have h3 := two_mul_qTri v'
          have h4 := two_mul_qTri uv.2
          have hq : qSq u' + 3 * qTri v' = qSq uv.1 + 3 * qTri uv.2 := by
            have hpoly : 2 * ((5 * u') * (5 * u')) + 3 * ((5 * v') * (5 * v' + 5)) =
                25 * (2 * (uv.1 * uv.1) + 3 * (uv.2 * (uv.2 + 1))) := by
              rw [h5u, h5v]; ring
            nlinarith
          have hsgn : sAlt u' = -sAlt uv.1 := sAlt_eq_neg_of_mod_two (by omega)
          rw [hq, hsgn]
          split_ifs <;> ring
        · rw [ite_eq_right h, ite_eq_right h, neg_zero]
    rw [hc3, hc1, hc4, hc0, hc2]
    ring
  have h3 : ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ).expand 3 (by decide) =
      2 * (ramanujanPsi ℤ).expand 3 (by decide) := by
    rw [map_mul, map_ofNat]
  rw [h3] at h2
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show negSubst ℤ (ramanujanPhi ℤ) * ((2 : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 3 (by decide)) =
    (2 : ℤ⟦X⟧) * (negSubst ℤ (ramanujanPhi ℤ) * (ramanujanPsi ℤ).expand 3 (by decide)) by ring,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Catalog ID: LN_p236_id09
`G(x⁶) H(x) - x G(x) H(x⁶) = χ(-x) / χ(-x³)` (cleared-denominator form over any commutative
ring `R`: `χ(-x³) * (G(x⁶) H(x) - x G(x) H(x⁶)) = χ(-x)`). -/
theorem LN_p236_id09_cleared (R : Type*) [CommRing R] :
    (negSubst R (ramanujanChi R)).expand 3 (by decide) *
      ((rogersG R).expand 6 (by decide) * rogersH R -
        X * (rogersG R * (rogersH R).expand 6 (by decide))) =
    negSubst R (ramanujanChi R) := by
  suffices hZ : (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      ((rogersG ℤ).expand 6 (by decide) * rogersH ℤ -
        X * (rogersG ℤ * (rogersH ℤ).expand 6 (by decide))) =
      negSubst ℤ (ramanujanChi ℤ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have hprod : (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (negSubst ℤ (ramanujanPhi ℤ) * (ramanujanPsi ℤ).expand 3 (by decide)) =
      eulerProd ℤ * eulerProdPow ℤ 6 * negSubst ℤ (ramanujanChi ℤ) := by
    have hmul : eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
        ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
          (negSubst ℤ (ramanujanPhi ℤ) * (ramanujanPsi ℤ).expand 3 (by decide))) =
        eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
          (eulerProd ℤ * eulerProdPow ℤ 6 * negSubst ℤ (ramanujanChi ℤ)) := by
      have hpsi3 := eulerProdPow_mul_ramanujanPsi_expand ℤ 3 (by decide)
      have hchi3 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 3 (by decide)
      calc eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
              (negSubst ℤ (ramanujanPhi ℤ) * (ramanujanPsi ℤ).expand 3 (by decide)))
          = (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
              (negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2) *
              (eulerProdPow ℤ 3 * (ramanujanPsi ℤ).expand 3 (by decide)) := by ring
        _ = (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
              (eulerProd ℤ) ^ 2 * (eulerProdPow ℤ 6) ^ 2 := by
              rw [negSubst_ramanujanPhi_mul_eulerProdPow_two, hpsi3]
        _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
              eulerProdPow ℤ 6 * eulerProd ℤ * eulerProd ℤ := by ring
        _ = eulerProdPow ℤ 3 * eulerProdPow ℤ 6 * eulerProd ℤ *
              (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) := by
              rw [hchi3, ← negSubst_ramanujanChi_mul_eulerProdPow_two]
        _ = eulerProdPow ℤ 2 * eulerProdPow ℤ 3 *
              (eulerProd ℤ * eulerProdPow ℤ 6 * negSubst ℤ (ramanujanChi ℤ)) := by ring
    exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
      hmul
  have hfac : eulerProd ℤ * eulerProdPow ℤ 6 *
      ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
        ((rogersG ℤ).expand 6 (by decide) * rogersH ℤ -
          X * (rogersG ℤ * (rogersH ℤ).expand 6 (by decide)))) =
      eulerProd ℤ * eulerProdPow ℤ 6 * negSubst ℤ (ramanujanChi ℤ) := by
    rw [← hprod, ← p236_id09_theta_int, map_mul, map_mul, ← eulerProdPow_eq_expand ℤ (by decide)]
    ring
  exact ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel hfac

/-- Catalog ID: LN_p236_id09
`G(x⁶) H(x) - x G(x) H(x⁶) = χ(-x) / χ(-x³)` over any field `K`. -/
theorem LN_p236_id09 {K : Type*} [Field K] :
    (rogersG K).expand 6 (by decide) * rogersH K -
      X * (rogersG K * (rogersH K).expand 6 (by decide)) =
    negSubst K (ramanujanChi K) * ((negSubst K (ramanujanChi K)).expand 3 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)))
    (by rw [mul_comm]; exact LN_p236_id09_cleared K)

/-! #### `LN_p237_id05`: `G(-x²) G(-x³) + x H(-x²) H(-x³) = χ(x) χ(x⁶) / (χ(x²) χ(x³))` -/

private lemma p237_id05_theta_int :
    (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 2 (by decide) *
        (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 3 (by decide) +
      X * ((negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 2 (by decide) *
        (negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 3 (by decide)) =
      ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 12 (by decide) := by
  have h2 : (2 : ℤ⟦X⟧) *
      ((negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 2 (by decide) *
          (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 3 (by decide) +
        X * ((negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 2 (by decide) *
          (negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 3 (by decide))) =
      ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 12 (by decide) := by
    rw [negSubst_rogersG_mul_eulerProd_eq_theta1D, negSubst_rogersH_mul_eulerProd_eq_theta1D,
      two_mul_ramanujanPsi_eq_theta1D, negSubst_ramanujanPhi_eq_theta1D,
      expand_theta1D bound_qA, expand_theta1D bound_qA,
      expand_theta1D bound_qB, expand_theta1D bound_qB,
      expand_theta1D bound_qSq]
    have hQ2A := bound_mul bound_qA (k := 2) (by decide)
    have hQ3A := bound_mul bound_qA (k := 3) (by decide)
    have hQ2B := bound_mul bound_qB (k := 2) (by decide)
    have hQ3B := bound_mul bound_qB (k := 3) (by decide)
    have hQ12S := bound_mul bound_qSq (k := 12) (by decide)
    have hQ3S := bound_mul bound_qSq (k := 3) (by decide)
    ext d
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_add,
      coeff_theta1D_mul_eq_finsum hQ2A hQ3A,
      show X * (theta1D (fun m ↦ 2 * qB m) sBNeg * theta1D (fun m ↦ 3 * qB m) sBNeg) =
        X ^ 1 * (theta1D (fun m ↦ 2 * qB m) sBNeg * theta1D (fun m ↦ 3 * qB m) sBNeg) by rw [pow_one],
      coeff_X_pow_mul_theta1D_mul_eq_finsum hQ2B hQ3B,
      coeff_theta1D_mul_eq_finsum bound_qTri hQ12S]
    set sgnUV : ℤ × ℤ → ℤ := fun uv ↦ sAlt (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ))
    set G : ℤ × ℤ → ℤ := fun uv ↦ if qTri uv.1 + 3 * qSq uv.2 = d then sgnUV uv else 0
    have hGfin : G.support.Finite := by
      simpa [G] using theta2D_support_finite bound_qTri hQ3S sgnUV 0 d
    -- Step 1: RHS = ∑ᶠ uv, G uv (split v by parity; v odd vanishes via (-1-u, v))
    have hRHS_eq_G : (∑ᶠ p : ℤ × ℤ, if qTri p.1 + 12 * qSq p.2 = d then 1 * sAlt p.2 else 0) =
        ∑ᶠ uv : ℤ × ℤ, G uv := by
      rw [finsum_split_pred (fun uv : ℤ × ℤ ↦ uv.2 % 2 = 0) hGfin]
      have hodd : (∑ᶠ uv : ℤ × ℤ, if ¬ (uv.2 % 2 = 0) then G uv else 0) = 0 := by
        refine finsum_eq_zero_of_involutive
          (ι := fun uv : ℤ × ℤ ↦ (-1 - uv.1, uv.2))
          (fun uv ↦ Prod.ext (by dsimp; omega) rfl) ?_
        intro uv
        dsimp only
        by_cases hv : uv.2 % 2 = 0
        · simp [hv]
        · rw [ite_eq_left hv, ite_eq_left hv]
          dsimp [G, sgnUV]
          have h1 := two_mul_qTri (-1 - uv.1)
          have h2 := two_mul_qTri uv.1
          have htri : qTri (-1 - uv.1) = qTri uv.1 := by
            have : (-1 - uv.1) * (-1 - uv.1 + 1) = uv.1 * (uv.1 + 1) := by ring
            omega
          have hpar : (((-1 - uv.1) * uv.2 + (qTri (uv.2 - 1) : ℤ)) -
              (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ))) % 2 = 1 := by
            have : (-1 - uv.1) * uv.2 - uv.1 * uv.2 = -2 * (uv.1 * uv.2) - uv.2 := by ring
            omega
          rw [htri, sAlt_eq_neg_of_mod_two hpar]
          split_ifs <;> ring
      rw [hodd, add_zero]
      refine finsum_eq_finsum_pred
        (f := fun uk : ℤ × ℤ ↦ (uk.1, 2 * uk.2))
        (g := fun uv : ℤ × ℤ ↦ (uv.1, uv.2 / 2))
        (fun uk ↦ by dsimp; omega)
        (fun uk ↦ Prod.ext rfl (by dsimp; omega))
        (fun uv huv ↦ Prod.ext rfl (by dsimp; omega))
        _ _ fun uk ↦ ?_
      dsimp [G, sgnUV]
      have h1 := qSq_cast (2 * uk.2)
      have h2 := qSq_cast uk.2
      have hsq : 3 * qSq (2 * uk.2) = 12 * qSq uk.2 := by nlinarith
      have h3 := two_mul_qTri (2 * uk.2 - 1)
      have hpar : (uk.1 * (2 * uk.2) + (qTri (2 * uk.2 - 1) : ℤ)) % 2 = uk.2 % 2 := by
        have hpoly : 2 * (qTri (2 * uk.2 - 1) : ℤ) = 2 * (uk.2 * (2 * uk.2 - 1)) := by
          have : (2 * uk.2 - 1) * (2 * uk.2 - 1 + 1) = 2 * (uk.2 * (2 * uk.2 - 1)) := by ring
          linarith
        have hqt : (qTri (2 * uk.2 - 1) : ℤ) = 2 * (uk.2 * uk.2) - uk.2 := by linarith
        rw [hqt]
        have : uk.1 * (2 * uk.2) + (2 * (uk.2 * uk.2) - uk.2) =
            2 * (uk.1 * uk.2 + uk.2 * uk.2 - uk.2) + uk.2 := by ring
        omega
      rw [hsq, sAlt_eq_of_mod_two hpar, one_mul]
    rw [hRHS_eq_G]
    -- Step 2: Split ∑ᶠ uv, G uv by r5(u, v) = (u - 2v) % 5 (same maps as LN_p236_id08!)
    let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 - 2 * uv.2) % 5).toNat, by omega⟩
    rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
    have hsgn_A : ∀ m n : ℤ, sANeg m * sANeg n = sgnUV (2 * m + 3 * n, m - n) := fun m n ↦ by
      dsimp [sANeg, sgnUV]
      have hq1 := two_mul_qA m
      have hq2 := two_mul_qA n
      have hqt := two_mul_qTri (m - n - 1)
      have hpow1 : (-1 : ℤ) ^ qA m = sAlt (qA m : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      have hpow2 : (-1 : ℤ) ^ qA n = sAlt (qA n : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      rw [hpow1, hpow2]
      have hmul : sAlt (qA m : ℤ) * sAlt m * (sAlt (qA n : ℤ) * sAlt n) =
          sAlt ((qA m : ℤ) + m + (qA n : ℤ) + n) := by
        rw [sAlt_add, sAlt_add, sAlt_add]; ring
      rw [hmul]
      apply sAlt_eq_of_mod_two
      have hpoly : 2 * (((qA m : ℤ) + m + (qA n : ℤ) + n) -
          ((2 * m + 3 * n) * (m - n) + (qTri (m - n - 1) : ℤ))) =
          4 * m + 4 * (qA n : ℤ) := by
        have hring : m * (5 * m + 1) + n * (5 * n + 1) + 2 * m + 2 * n -
            2 * ((2 * m + 3 * n) * (m - n)) - (m - n - 1) * (m - n - 1 + 1) =
            4 * m + 2 * (n * (5 * n + 1)) := by ring
        linarith
      omega
    have hsgn_B : ∀ m n : ℤ, sBNeg m * sBNeg n = sgnUV (2 * m + 3 * n + 1, m - n) := fun m n ↦ by
      dsimp [sBNeg, sgnUV]
      have hq1 := two_mul_qB m
      have hq2 := two_mul_qB n
      have hqt := two_mul_qTri (m - n - 1)
      have hpow1 : (-1 : ℤ) ^ qB m = sAlt (qB m : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      have hpow2 : (-1 : ℤ) ^ qB n = sAlt (qB n : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      rw [hpow1, hpow2]
      have hmul : sAlt (qB m : ℤ) * sAlt m * (sAlt (qB n : ℤ) * sAlt n) =
          sAlt ((qB m : ℤ) + m + (qB n : ℤ) + n) := by
        rw [sAlt_add, sAlt_add, sAlt_add]; ring
      rw [hmul]
      apply sAlt_eq_of_mod_two
      have hpoly : 2 * (((qB m : ℤ) + m + (qB n : ℤ) + n) -
          ((2 * m + 3 * n + 1) * (m - n) + (qTri (m - n - 1) : ℤ))) =
          4 * m + 4 * (qB n : ℤ) := by
        have hring : m * (5 * m + 3) + n * (5 * n + 3) + 2 * m + 2 * n -
            2 * ((2 * m + 3 * n + 1) * (m - n)) - (m - n - 1) * (m - n - 1 + 1) =
            4 * m + 2 * (n * (5 * n + 3)) := by ring
        linarith
      omega
    have hc0 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0) =
        ∑ᶠ p : ℤ × ℤ, if 2 * qA p.1 + 3 * qA p.2 = d then sANeg p.1 * sANeg p.2 else 0 := by
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (2 * p.1 + 3 * p.2, p.1 - p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 + 3 * uv.2) / 5, (uv.1 - 2 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (uv.1 - 2 * uv.2) % 5 = 0 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qA p.1
      have h2 := two_mul_qA p.2
      have h3 := two_mul_qTri (2 * p.1 + 3 * p.2)
      have h4 := qSq_cast (p.1 - p.2)
      have hq : qTri (2 * p.1 + 3 * p.2) + 3 * qSq (p.1 - p.2) = 2 * qA p.1 + 3 * qA p.2 := by
        have hpoly : (2 * p.1 + 3 * p.2) * (2 * p.1 + 3 * p.2 + 1) +
            6 * ((p.1 - p.2) * (p.1 - p.2)) =
            2 * (p.1 * (5 * p.1 + 1)) + 3 * (p.2 * (5 * p.2 + 1)) := by ring
        nlinarith
      rw [hq, hsgn_A]
    have hc1 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0) =
        ∑ᶠ p : ℤ × ℤ, if 2 * qB p.1 + 3 * qB p.2 + 1 = d then sBNeg p.1 * sBNeg p.2 else 0 := by
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (2 * p.1 + 3 * p.2 + 1, p.1 - p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 1 + 3 * uv.2) / 5, (uv.1 - 1 - 2 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (uv.1 - 2 * uv.2) % 5 = 1 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qB p.1
      have h2 := two_mul_qB p.2
      have h3 := two_mul_qTri (2 * p.1 + 3 * p.2 + 1)
      have h4 := qSq_cast (p.1 - p.2)
      have hq : qTri (2 * p.1 + 3 * p.2 + 1) + 3 * qSq (p.1 - p.2) =
          2 * qB p.1 + 3 * qB p.2 + 1 := by
        have hpoly : (2 * p.1 + 3 * p.2 + 1) * (2 * p.1 + 3 * p.2 + 2) +
            6 * ((p.1 - p.2) * (p.1 - p.2)) =
            2 * (p.1 * (5 * p.1 + 3)) + 3 * (p.2 * (5 * p.2 + 3)) + 2 := by ring
        nlinarith
      rw [hq, hsgn_B]
    have hsym : ∀ uv : ℤ × ℤ, G (-1 - uv.1, -uv.2) = G uv := fun uv ↦ by
      dsimp [G, sgnUV]
      have h1 := two_mul_qTri (-1 - uv.1)
      have h2 := two_mul_qTri uv.1
      have h3 := qSq_cast (-uv.2)
      have h4 := qSq_cast uv.2
      have h5 := two_mul_qTri (-uv.2 - 1)
      have h6 := two_mul_qTri (uv.2 - 1)
      have htri : qTri (-1 - uv.1) = qTri uv.1 := by
        have : (-1 - uv.1) * (-1 - uv.1 + 1) = uv.1 * (uv.1 + 1) := by ring
        omega
      have hsq : qSq (-uv.2) = qSq uv.2 := by nlinarith
      have hpar : ((-1 - uv.1) * (-uv.2) + (qTri (-uv.2 - 1) : ℤ)) % 2 =
          (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ)) % 2 := by
        have hring : 2 * ((-1 - uv.1) * (-uv.2)) + (-uv.2 - 1) * (-uv.2 - 1 + 1) -
            (2 * (uv.1 * uv.2) + (uv.2 - 1) * (uv.2 - 1 + 1)) = 4 * uv.2 := by ring
        have : 2 * (((-1 - uv.1) * (-uv.2) + (qTri (-uv.2 - 1) : ℤ)) -
            (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ))) = 4 * uv.2 := by linarith
        omega
      rw [htri, hsq, sAlt_eq_of_mod_two hpar]
    have hc4 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0) =
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) =
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-1 - uv.1, -uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) = 0 := by
      refine finsum_eq_zero_of_involutive
        (ι := fun uv : ℤ × ℤ ↦
          if r5 uv = 2 then ((-uv.1 + 12 * uv.2 - 3) / 5, (2 * uv.1 + uv.2 + 1) / 5) else uv)
        ?_ ?_
      · intro uv
        dsimp only
        by_cases h : r5 uv = 2
        · have hm : (uv.1 - 2 * uv.2) % 5 = 2 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          have h' : r5 ((-uv.1 + 12 * uv.2 - 3) / 5, (2 * uv.1 + uv.2 + 1) / 5) = 2 := by
            apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h']
          ext <;> dsimp <;> omega
        · rw [ite_eq_right h, ite_eq_right h]
      · intro uv
        by_cases h : r5 uv = 2
        · have hm : (uv.1 - 2 * uv.2) % 5 = 2 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          set u' := (-uv.1 + 12 * uv.2 - 3) / 5
          set v' := (2 * uv.1 + uv.2 + 1) / 5
          have h5u : 5 * u' = -uv.1 + 12 * uv.2 - 3 := by omega
          have h5v : 5 * v' = 2 * uv.1 + uv.2 + 1 := by omega
          have h' : r5 (u', v') = 2 := by apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
          dsimp [G, sgnUV]
          have h1 := two_mul_qTri u'
          have h2 := two_mul_qTri uv.1
          have h3 := qSq_cast v'
          have h4 := qSq_cast uv.2
          have h5 := two_mul_qTri (v' - 1)
          have h6 := two_mul_qTri (uv.2 - 1)
          have hq : qTri u' + 3 * qSq v' = qTri uv.1 + 3 * qSq uv.2 := by
            have hpoly : (5 * u') * (5 * u' + 5) + 6 * ((5 * v') * (5 * v')) =
                25 * (uv.1 * (uv.1 + 1) + 6 * (uv.2 * uv.2)) := by
              rw [h5u, h5v]; ring
            nlinarith
          have hpar : ((u' * v' + (qTri (v' - 1) : ℤ)) -
              (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ))) % 2 = 1 := by
            set m := (uv.1 + 3 * uv.2 + 3) / 5
            set n := (uv.1 - 2 * uv.2 - 2) / 5
            have hu : uv.1 = 2 * m + 3 * n := by omega
            have hv : uv.2 = m - n - 1 := by omega
            have hu' : u' = 2 * m - 3 * n - 3 := by omega
            have hv' : v' = m + n := by omega
            have hpoly : 2 * ((u' * v' + (qTri (v' - 1) : ℤ)) -
                (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ))) = 2 * (-2 * n - 1) := by
              have hlin : 2 * ((u' * v' + (qTri (v' - 1) : ℤ)) -
                  (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ))) =
                  2 * (u' * v') + (v' - 1) * (v' - 1 + 1) -
                  2 * (uv.1 * uv.2) - (uv.2 - 1) * (uv.2 - 1 + 1) := by linarith
              rw [hlin, hu, hv, hu', hv']
              ring
            have hdiv : (u' * v' + (qTri (v' - 1) : ℤ)) -
                (uv.1 * uv.2 + (qTri (uv.2 - 1) : ℤ)) = -2 * n - 1 := by linarith
            rw [hdiv]; omega
          rw [hq, sAlt_eq_neg_of_mod_two hpar]
          split_ifs <;> ring
        · rw [ite_eq_right h, ite_eq_right h, neg_zero]
    rw [hc4, hc3, hc2, hc0, hc1]
    ring
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [mul_assoc, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Catalog ID: LN_p237_id05
`G(-x²) G(-x³) + x H(-x²) H(-x³) = χ(x) χ(x⁶) / (χ(x²) χ(x³))` (cleared-denominator form over
any commutative ring `R`:
`χ(x²) χ(x³) * (G(-x²) G(-x³) + x H(-x²) H(-x³)) = χ(x) χ(x⁶)`). -/
theorem LN_p237_id05_cleared (R : Type*) [CommRing R] :
    (ramanujanChi R).expand 2 (by decide) * (ramanujanChi R).expand 3 (by decide) *
      ((negSubst R (rogersG R)).expand 2 (by decide) *
          (negSubst R (rogersG R)).expand 3 (by decide) +
        X * ((negSubst R (rogersH R)).expand 2 (by decide) *
          (negSubst R (rogersH R)).expand 3 (by decide))) =
    ramanujanChi R * (ramanujanChi R).expand 6 (by decide) := by
  suffices hZ : (ramanujanChi ℤ).expand 2 (by decide) * (ramanujanChi ℤ).expand 3 (by decide) *
      ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide) *
          (negSubst ℤ (rogersG ℤ)).expand 3 (by decide) +
        X * ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide) *
          (negSubst ℤ (rogersH ℤ)).expand 3 (by decide))) =
      ramanujanChi ℤ * (ramanujanChi ℤ).expand 6 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have hprod : ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 12 (by decide) =
      eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
        (ramanujanChi ℤ * (ramanujanChi ℤ).expand 6 (by decide)) := by
    have hmul : eulerProd ℤ * eulerProdPow ℤ 24 *
        (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 12 (by decide)) =
        eulerProd ℤ * eulerProdPow ℤ 24 *
          (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
            (ramanujanChi ℤ * (ramanujanChi ℤ).expand 6 (by decide))) := by
      have hphi12 := negSubst_ramanujanPhi_expand_mul_eulerProdPow ℤ 12 (by decide)
      have hchi6 := ramanujanChi_expand_mul_eulerProdPow ℤ 6 (by decide)
      calc eulerProd ℤ * eulerProdPow ℤ 24 *
            (ramanujanPsi ℤ * (negSubst ℤ (ramanujanPhi ℤ)).expand 12 (by decide))
          = (eulerProd ℤ * ramanujanPsi ℤ) *
              ((negSubst ℤ (ramanujanPhi ℤ)).expand 12 (by decide) * eulerProdPow ℤ 24) := by ring
        _ = (eulerProdPow ℤ 2) ^ 2 * (eulerProdPow ℤ 12) ^ 2 := by
              rw [ramanujanPsi_mul_eulerProd, hphi12]
        _ = (ramanujanChi ℤ * eulerProd ℤ * eulerProdPow ℤ 4) *
              ((ramanujanChi ℤ).expand 6 (by decide) * eulerProdPow ℤ 6 * eulerProdPow ℤ 24) := by
              rw [← ramanujanChi_mul_eulerProd_mul_eulerProdPow_four, ← hchi6]
        _ = eulerProd ℤ * eulerProdPow ℤ 24 *
              (eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
                (ramanujanChi ℤ * (ramanujanChi ℤ).expand 6 (by decide))) := by ring
    exact ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel hmul
  have hfac : eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
      ((ramanujanChi ℤ).expand 2 (by decide) * (ramanujanChi ℤ).expand 3 (by decide) *
        ((negSubst ℤ (rogersG ℤ)).expand 2 (by decide) *
            (negSubst ℤ (rogersG ℤ)).expand 3 (by decide) +
          X * ((negSubst ℤ (rogersH ℤ)).expand 2 (by decide) *
            (negSubst ℤ (rogersH ℤ)).expand 3 (by decide)))) =
      eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
        (ramanujanChi ℤ * (ramanujanChi ℤ).expand 6 (by decide)) := by
    rw [← hprod, ← p237_id05_theta_int, map_mul, map_mul, map_mul, map_mul,
      negSubst_eulerProd_expand_eq ℤ 2 (by decide),
      negSubst_eulerProd_expand_eq ℤ 3 (by decide)]
    ring
  exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
    hfac

/-- Catalog ID: LN_p237_id05
`G(-x²) G(-x³) + x H(-x²) H(-x³) = χ(x) χ(x⁶) / (χ(x²) χ(x³))` over any field `K`. -/
theorem LN_p237_id05 {K : Type*} [Field K] :
    (negSubst K (rogersG K)).expand 2 (by decide) *
        (negSubst K (rogersG K)).expand 3 (by decide) +
      X * ((negSubst K (rogersH K)).expand 2 (by decide) *
        (negSubst K (rogersH K)).expand 3 (by decide)) =
    (ramanujanChi K * (ramanujanChi K).expand 6 (by decide)) *
      ((ramanujanChi K).expand 2 (by decide) * (ramanujanChi K).expand 3 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    (((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanChi K)).mul
      ((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanChi K)))
    (by rw [mul_comm]; exact LN_p237_id05_cleared K)

/-! #### `LN_p237_id06`: `G(-x⁶) H(-x) - x H(-x⁶) G(-x) = χ(x²) χ(x³) / (χ(x) χ(x⁶))` -/

private lemma p237_id06_theta_int :
    (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 6 (by decide) *
        (negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)) -
      X * ((negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 6 (by decide) *
        (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ))) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) * (ramanujanPsi ℤ).expand 3 (by decide) := by
  have h2 : (2 : ℤ⟦X⟧) *
      ((negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)).expand 6 (by decide) *
          (negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)) -
        X * ((negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ)).expand 6 (by decide) *
          (negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ)))) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
        ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ).expand 3 (by decide) := by
    rw [negSubst_rogersG_mul_eulerProd_eq_theta1D, negSubst_rogersH_mul_eulerProd_eq_theta1D,
      two_mul_ramanujanPsi_eq_theta1D, negSubst_ramanujanPhi_eq_theta1D,
      expand_theta1D bound_qA, expand_theta1D bound_qB,
      expand_theta1D bound_qSq, expand_theta1D bound_qTri]
    have hQ6A := bound_mul bound_qA (k := 6) (by decide)
    have hQ6B := bound_mul bound_qB (k := 6) (by decide)
    have hQ4S := bound_mul bound_qSq (k := 4) (by decide)
    have hQ3T := bound_mul bound_qTri (k := 3) (by decide)
    ext d
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sub,
      coeff_theta1D_mul_eq_finsum hQ6A bound_qB,
      show X * (theta1D (fun m ↦ 6 * qB m) sBNeg * theta1D qA sANeg) =
        X ^ 1 * (theta1D (fun m ↦ 6 * qB m) sBNeg * theta1D qA sANeg) by rw [pow_one],
      coeff_X_pow_mul_theta1D_mul_eq_finsum hQ6B bound_qA,
      coeff_theta1D_mul_eq_finsum hQ4S hQ3T]
    set sgnUV : ℤ × ℤ → ℤ := fun uv ↦ sAlt (uv.1 * uv.2 + (qTri uv.1 : ℤ))
    set G : ℤ × ℤ → ℤ := fun uv ↦ if qSq uv.1 + 3 * qTri uv.2 = d then sgnUV uv else 0
    have hGfin : G.support.Finite := by
      simpa [G] using theta2D_support_finite bound_qSq hQ3T sgnUV 0 d
    -- Step 1: RHS = ∑ᶠ uv, G uv (split u by parity; u odd vanishes via (u, -1-v))
    have hRHS_eq_G : (∑ᶠ p : ℤ × ℤ, if 4 * qSq p.1 + 3 * qTri p.2 = d then sAlt p.1 * 1 else 0) =
        ∑ᶠ uv : ℤ × ℤ, G uv := by
      rw [finsum_split_pred (fun uv : ℤ × ℤ ↦ uv.1 % 2 = 0) hGfin]
      have hodd : (∑ᶠ uv : ℤ × ℤ, if ¬ (uv.1 % 2 = 0) then G uv else 0) = 0 := by
        refine finsum_eq_zero_of_involutive
          (ι := fun uv : ℤ × ℤ ↦ (uv.1, -1 - uv.2))
          (fun uv ↦ Prod.ext rfl (by dsimp; omega)) ?_
        intro uv
        dsimp only
        by_cases hu : uv.1 % 2 = 0
        · simp [hu]
        · rw [ite_eq_left hu, ite_eq_left hu]
          dsimp [G, sgnUV]
          have h1 := two_mul_qTri (-1 - uv.2)
          have h2 := two_mul_qTri uv.2
          have htri : qTri (-1 - uv.2) = qTri uv.2 := by
            have : (-1 - uv.2) * (-1 - uv.2 + 1) = uv.2 * (uv.2 + 1) := by ring
            omega
          have hpar : ((uv.1 * (-1 - uv.2) + (qTri uv.1 : ℤ)) -
              (uv.1 * uv.2 + (qTri uv.1 : ℤ))) % 2 = 1 := by
            have : uv.1 * (-1 - uv.2) - uv.1 * uv.2 = -2 * (uv.1 * uv.2) - uv.1 := by ring
            omega
          rw [htri, sAlt_eq_neg_of_mod_two hpar]
          split_ifs <;> ring
      rw [hodd, add_zero]
      refine finsum_eq_finsum_pred
        (f := fun kv : ℤ × ℤ ↦ (2 * kv.1, kv.2))
        (g := fun uv : ℤ × ℤ ↦ (uv.1 / 2, uv.2))
        (fun kv ↦ by dsimp; omega)
        (fun kv ↦ Prod.ext (by dsimp; omega) rfl)
        (fun uv huv ↦ Prod.ext (by dsimp; omega) rfl)
        _ _ fun kv ↦ ?_
      dsimp [G, sgnUV]
      have h1 := qSq_cast (2 * kv.1)
      have h2 := qSq_cast kv.1
      have hsq : qSq (2 * kv.1) = 4 * qSq kv.1 := by nlinarith
      have h3 := two_mul_qTri (2 * kv.1)
      have hpar : (2 * kv.1 * kv.2 + (qTri (2 * kv.1) : ℤ)) % 2 = kv.1 % 2 := by
        have hqt : (qTri (2 * kv.1) : ℤ) = 2 * (kv.1 * kv.1) + kv.1 := by
          have : (2 * kv.1) * (2 * kv.1 + 1) = 2 * (2 * (kv.1 * kv.1) + kv.1) := by ring
          linarith
        rw [hqt]
        have : 2 * kv.1 * kv.2 + (2 * (kv.1 * kv.1) + kv.1) =
            2 * (kv.1 * kv.2 + kv.1 * kv.1) + kv.1 := by ring
        omega
      rw [hsq, sAlt_eq_of_mod_two hpar, mul_one]
    rw [hRHS_eq_G]
    -- Step 2: Split ∑ᶠ uv, G uv by r5(u, v) = (2u - 3v) % 5 (same maps as LN_p236_id09!)
    let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((2 * uv.1 - 3 * uv.2) % 5).toNat, by omega⟩
    rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
    have hsgn_A : ∀ m n : ℤ, sANeg m * sBNeg n = sgnUV (3 * m - n, 2 * m + n) := fun m n ↦ by
      dsimp [sANeg, sBNeg, sgnUV]
      have hq1 := two_mul_qA m
      have hq2 := two_mul_qB n
      have hqt := two_mul_qTri (3 * m - n)
      have hqtn := two_mul_qTri n
      have hpow1 : (-1 : ℤ) ^ qA m = sAlt (qA m : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      have hpow2 : (-1 : ℤ) ^ qB n = sAlt (qB n : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      rw [hpow1, hpow2]
      have hmul : sAlt (qA m : ℤ) * sAlt m * (sAlt (qB n : ℤ) * sAlt n) =
          sAlt ((qA m : ℤ) + m + (qB n : ℤ) + n) := by
        rw [sAlt_add, sAlt_add, sAlt_add]; ring
      rw [hmul]
      apply sAlt_eq_of_mod_two
      have hpoly : 2 * (((qA m : ℤ) + m + (qB n : ℤ) + n) -
          ((3 * m - n) * (2 * m + n) + (qTri (3 * m - n) : ℤ))) =
          4 * (-4 * m * m + m * n + n * n + n + (qTri n : ℤ)) := by
        have hring : m * (5 * m + 1) + n * (5 * n + 3) + 2 * m + 2 * n -
            2 * ((3 * m - n) * (2 * m + n)) - (3 * m - n) * (3 * m - n + 1) =
            4 * (-4 * m * m + m * n + n * n + n) + 2 * (n * (n + 1)) := by ring
        linarith
      omega
    have hsgn_B : ∀ m n : ℤ, -(sBNeg m * sANeg n) = sgnUV (3 * m + n + 1, 2 * m - n) := fun m n ↦ by
      dsimp [sANeg, sBNeg, sgnUV]
      have hq1 := two_mul_qB m
      have hq2 := two_mul_qA n
      have hqt := two_mul_qTri (3 * m + n + 1)
      have hqtn := two_mul_qTri n
      have hpow1 : (-1 : ℤ) ^ qB m = sAlt (qB m : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      have hpow2 : (-1 : ℤ) ^ qA n = sAlt (qA n : ℤ) := by simp [sAlt, Int.coe_negOnePow_natCast]
      rw [hpow1, hpow2]
      have hmul : sAlt (qB m : ℤ) * sAlt m * (sAlt (qA n : ℤ) * sAlt n) =
          sAlt ((qB m : ℤ) + m + (qA n : ℤ) + n) := by
        rw [sAlt_add, sAlt_add, sAlt_add]; ring
      rw [hmul]
      symm
      apply sAlt_eq_neg_of_mod_two
      have hpoly : 2 * (((3 * m + n + 1) * (2 * m - n) + (qTri (3 * m + n + 1) : ℤ)) -
          ((qB m : ℤ) + m + (qA n : ℤ) + n)) =
          4 * (4 * m * m + m * n - n * n + 2 * m - (qTri n : ℤ)) + 2 := by
        have hring : 2 * ((3 * m + n + 1) * (2 * m - n)) + (3 * m + n + 1) * (3 * m + n + 2) -
            (m * (5 * m + 3) + n * (5 * n + 1) + 2 * m + 2 * n) =
            4 * (4 * m * m + m * n - n * n + 2 * m) - 2 * (n * (n + 1)) + 2 := by ring
        linarith
      omega
    have hc0 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0) =
        ∑ᶠ p : ℤ × ℤ, if 6 * qA p.1 + qB p.2 = d then sANeg p.1 * sBNeg p.2 else 0 := by
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (3 * p.1 - p.2, 2 * p.1 + p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 + uv.2) / 5, (-2 * uv.1 + 3 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (2 * uv.1 - 3 * uv.2) % 5 = 0 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qA p.1
      have h2 := two_mul_qB p.2
      have h3 := qSq_cast (3 * p.1 - p.2)
      have h4 := two_mul_qTri (2 * p.1 + p.2)
      have hq : qSq (3 * p.1 - p.2) + 3 * qTri (2 * p.1 + p.2) = 6 * qA p.1 + qB p.2 := by
        have hpoly : 2 * ((3 * p.1 - p.2) * (3 * p.1 - p.2)) +
            3 * ((2 * p.1 + p.2) * (2 * p.1 + p.2 + 1)) =
            6 * (p.1 * (5 * p.1 + 1)) + p.2 * (5 * p.2 + 3) := by ring
        nlinarith
      rw [hq, hsgn_A]
    have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) =
        -(∑ᶠ p : ℤ × ℤ, if 6 * qB p.1 + qA p.2 + 1 = d then sBNeg p.1 * sANeg p.2 else 0) := by
      rw [← finsum_neg_distrib]
      symm
      refine finsum_eq_finsum_pred
        (f := fun p : ℤ × ℤ ↦ (3 * p.1 + p.2 + 1, 2 * p.1 - p.2))
        (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 1 + uv.2) / 5, (2 * (uv.1 - 1) - 3 * uv.2) / 5))
        (fun p ↦ by apply Fin.ext; dsimp [r5]; omega)
        (fun p ↦ by ext <;> dsimp <;> omega)
        (fun uv huv ↦ by
          have hm : (2 * uv.1 - 3 * uv.2) % 5 = 2 := by
            have := congrArg Fin.val huv; dsimp [r5] at this; omega
          ext <;> dsimp <;> omega)
        _ _ fun p ↦ ?_
      dsimp [G]
      have h1 := two_mul_qB p.1
      have h2 := two_mul_qA p.2
      have h3 := qSq_cast (3 * p.1 + p.2 + 1)
      have h4 := two_mul_qTri (2 * p.1 - p.2)
      have hq : qSq (3 * p.1 + p.2 + 1) + 3 * qTri (2 * p.1 - p.2) =
          6 * qB p.1 + qA p.2 + 1 := by
        have hpoly : 2 * ((3 * p.1 + p.2 + 1) * (3 * p.1 + p.2 + 1)) +
            3 * ((2 * p.1 - p.2) * (2 * p.1 - p.2 + 1)) =
            6 * (p.1 * (5 * p.1 + 3)) + p.2 * (5 * p.2 + 1) + 2 := by ring
        nlinarith
      rw [hq, ← hsgn_B]
      split_ifs <;> ring
    have hsym : ∀ uv : ℤ × ℤ, G (-uv.1, -1 - uv.2) = G uv := fun uv ↦ by
      dsimp [G, sgnUV]
      have h1 := qSq_cast (-uv.1)
      have h2 := qSq_cast uv.1
      have h3 := two_mul_qTri (-1 - uv.2)
      have h4 := two_mul_qTri uv.2
      have h5 := two_mul_qTri (-uv.1)
      have h6 := two_mul_qTri uv.1
      have hsq : qSq (-uv.1) = qSq uv.1 := by nlinarith
      have htri : qTri (-1 - uv.2) = qTri uv.2 := by
        have : (-1 - uv.2) * (-1 - uv.2 + 1) = uv.2 * (uv.2 + 1) := by ring
        omega
      have hpar : ((-uv.1) * (-1 - uv.2) + (qTri (-uv.1) : ℤ)) % 2 =
          (uv.1 * uv.2 + (qTri uv.1 : ℤ)) % 2 := by
        have hring : 2 * ((-uv.1) * (-1 - uv.2)) + (-uv.1) * (-uv.1 + 1) -
            (2 * (uv.1 * uv.2) + uv.1 * (uv.1 + 1)) = 0 := by ring
        have : 2 * (((-uv.1) * (-1 - uv.2) + (qTri (-uv.1) : ℤ)) -
            (uv.1 * uv.2 + (qTri uv.1 : ℤ))) = 0 := by linarith
        omega
      rw [hsq, htri, sAlt_eq_of_mod_two hpar]
    have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) =
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc1 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0) =
        ∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0 :=
      finsum_pred_eq_finsum_pred
        (f := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (g := fun uv : ℤ × ℤ ↦ (-uv.1, -1 - uv.2))
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv h ↦ by have := congrArg Fin.val h; apply Fin.ext; dsimp [r5] at this ⊢; omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        (fun uv _ ↦ by ext <;> dsimp <;> omega)
        G G (fun uv _ ↦ hsym uv)
    have hc4 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0) = 0 := by
      refine finsum_eq_zero_of_involutive
        (ι := fun uv : ℤ × ℤ ↦
          if r5 uv = 4 then ((-uv.1 - 6 * uv.2 - 3) / 5, (-4 * uv.1 + uv.2 - 2) / 5) else uv)
        ?_ ?_
      · intro uv
        dsimp only
        by_cases h : r5 uv = 4
        · have hm : (2 * uv.1 - 3 * uv.2) % 5 = 4 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          have h' : r5 ((-uv.1 - 6 * uv.2 - 3) / 5, (-4 * uv.1 + uv.2 - 2) / 5) = 4 := by
            apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h']
          ext <;> dsimp <;> omega
        · rw [ite_eq_right h, ite_eq_right h]
      · intro uv
        by_cases h : r5 uv = 4
        · have hm : (2 * uv.1 - 3 * uv.2) % 5 = 4 := by
            have := congrArg Fin.val h; dsimp [r5] at this; omega
          set u' := (-uv.1 - 6 * uv.2 - 3) / 5
          set v' := (-4 * uv.1 + uv.2 - 2) / 5
          have h5u : 5 * u' = -uv.1 - 6 * uv.2 - 3 := by omega
          have h5v : 5 * v' = -4 * uv.1 + uv.2 - 2 := by omega
          have h' : r5 (u', v') = 4 := by apply Fin.ext; dsimp [r5]; omega
          rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
          dsimp [G, sgnUV]
          have h1 := qSq_cast u'
          have h2 := qSq_cast uv.1
          have h3 := two_mul_qTri v'
          have h4 := two_mul_qTri uv.2
          have h5 := two_mul_qTri u'
          have h6 := two_mul_qTri uv.1
          have hq : qSq u' + 3 * qTri v' = qSq uv.1 + 3 * qTri uv.2 := by
            have hpoly : 2 * ((5 * u') * (5 * u')) + 3 * ((5 * v') * (5 * v' + 5)) =
                25 * (2 * (uv.1 * uv.1) + 3 * (uv.2 * (uv.2 + 1))) := by
              rw [h5u, h5v]; ring
            nlinarith
          have hpar : ((u' * v' + (qTri u' : ℤ)) -
              (uv.1 * uv.2 + (qTri uv.1 : ℤ))) % 2 = 1 := by
            set m := (uv.1 + uv.2 - 2) / 5
            set n := (-2 * uv.1 + 3 * uv.2 + 4) / 5
            have hu : uv.1 = 3 * m - n + 2 := by omega
            have hv : uv.2 = 2 * m + n := by omega
            have hu' : u' = -3 * m - n - 1 := by omega
            have hv' : v' = -2 * m + n - 2 := by omega
            have hpoly : 2 * ((u' * v' + (qTri u' : ℤ)) -
                (uv.1 * uv.2 + (qTri uv.1 : ℤ))) =
                2 * (4 * m * n - 2 * m + 2 * n - 1) := by
              have hlin : 2 * ((u' * v' + (qTri u' : ℤ)) -
                  (uv.1 * uv.2 + (qTri uv.1 : ℤ))) =
                  2 * (u' * v') + u' * (u' + 1) -
                  2 * (uv.1 * uv.2) - uv.1 * (uv.1 + 1) := by linarith
              rw [hlin, hu, hv, hu', hv']
              ring
            have hdiv : (u' * v' + (qTri u' : ℤ)) -
                (uv.1 * uv.2 + (qTri uv.1 : ℤ)) = 2 * (2 * m * n - m + n) - 1 := by linarith
            rw [hdiv]; omega
          rw [hq, sAlt_eq_neg_of_mod_two hpar]
          split_ifs <;> ring
        · rw [ite_eq_right h, ite_eq_right h, neg_zero]
    rw [hc3, hc1, hc4, hc0, hc2]
    ring
  have h3 : ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ).expand 3 (by decide) =
      2 * (ramanujanPsi ℤ).expand 3 (by decide) := by
    rw [map_mul, map_ofNat]
  rw [h3] at h2
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
        ((2 : ℤ⟦X⟧) * (ramanujanPsi ℤ).expand 3 (by decide)) =
      (2 : ℤ⟦X⟧) * ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
        (ramanujanPsi ℤ).expand 3 (by decide)) by ring,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Catalog ID: LN_p237_id06
`G(-x⁶) H(-x) - x H(-x⁶) G(-x) = χ(x²) χ(x³) / (χ(x) χ(x⁶))` (cleared-denominator form over
any commutative ring `R`:
`χ(x) χ(x⁶) * (G(-x⁶) H(-x) - x H(-x⁶) G(-x)) = χ(x²) χ(x³)`). -/
theorem LN_p237_id06_cleared (R : Type*) [CommRing R] :
    ramanujanChi R * (ramanujanChi R).expand 6 (by decide) *
      ((negSubst R (rogersG R)).expand 6 (by decide) * negSubst R (rogersH R) -
        X * ((negSubst R (rogersH R)).expand 6 (by decide) * negSubst R (rogersG R))) =
    (ramanujanChi R).expand 2 (by decide) * (ramanujanChi R).expand 3 (by decide) := by
  suffices hZ : ramanujanChi ℤ * (ramanujanChi ℤ).expand 6 (by decide) *
      ((negSubst ℤ (rogersG ℤ)).expand 6 (by decide) * negSubst ℤ (rogersH ℤ) -
        X * ((negSubst ℤ (rogersH ℤ)).expand 6 (by decide) * negSubst ℤ (rogersG ℤ))) =
      (ramanujanChi ℤ).expand 2 (by decide) * (ramanujanChi ℤ).expand 3 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have hprod : (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
      (ramanujanPsi ℤ).expand 3 (by decide) =
      eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
        ((ramanujanChi ℤ).expand 2 (by decide) * (ramanujanChi ℤ).expand 3 (by decide)) := by
    have hmul : eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
        ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
          (ramanujanPsi ℤ).expand 3 (by decide)) =
        eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
          (eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
            ((ramanujanChi ℤ).expand 2 (by decide) * (ramanujanChi ℤ).expand 3 (by decide))) := by
      have hphi4 := negSubst_ramanujanPhi_expand_mul_eulerProdPow ℤ 4 (by decide)
      have hpsi3 := eulerProdPow_mul_ramanujanPsi_expand ℤ 3 (by decide)
      have hchi2 := ramanujanChi_expand_mul_eulerProdPow ℤ 2 (by decide)
      have hchi3 := ramanujanChi_expand_mul_eulerProdPow ℤ 3 (by decide)
      calc eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
            ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) *
              (ramanujanPsi ℤ).expand 3 (by decide))
          = ((negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) * eulerProdPow ℤ 8) *
              (eulerProdPow ℤ 3 * (ramanujanPsi ℤ).expand 3 (by decide)) := by ring
        _ = (eulerProdPow ℤ 4) ^ 2 * (eulerProdPow ℤ 6) ^ 2 := by rw [hphi4, hpsi3]
        _ = ((ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 8) *
              ((ramanujanChi ℤ).expand 3 (by decide) * eulerProdPow ℤ 3 * eulerProdPow ℤ 12) := by
              rw [← hchi2, ← hchi3]
        _ = eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
              (eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
                ((ramanujanChi ℤ).expand 2 (by decide) * (ramanujanChi ℤ).expand 3 (by decide))) := by
              ring
    exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
      hmul
  have hfac : eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
      (ramanujanChi ℤ * (ramanujanChi ℤ).expand 6 (by decide) *
        ((negSubst ℤ (rogersG ℤ)).expand 6 (by decide) * negSubst ℤ (rogersH ℤ) -
          X * ((negSubst ℤ (rogersH ℤ)).expand 6 (by decide) * negSubst ℤ (rogersG ℤ)))) =
      eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
        ((ramanujanChi ℤ).expand 2 (by decide) * (ramanujanChi ℤ).expand 3 (by decide)) := by
    rw [← hprod, ← p237_id06_theta_int, map_mul, map_mul,
      negSubst_eulerProd_expand_eq ℤ 6 (by decide), negSubst_eulerProd_eq ℤ]
    ring
  exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
    hfac

/-- Catalog ID: LN_p237_id06
`G(-x⁶) H(-x) - x H(-x⁶) G(-x) = χ(x²) χ(x³) / (χ(x) χ(x⁶))` over any field `K`. -/
theorem LN_p237_id06 {K : Type*} [Field K] :
    (negSubst K (rogersG K)).expand 6 (by decide) * negSubst K (rogersH K) -
      X * ((negSubst K (rogersH K)).expand 6 (by decide) * negSubst K (rogersG K)) =
    ((ramanujanChi K).expand 2 (by decide) * (ramanujanChi K).expand 3 (by decide)) *
      (ramanujanChi K * (ramanujanChi K).expand 6 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    ((isUnit_ramanujanChi K).mul ((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanChi K)))
    (by rw [mul_comm]; exact LN_p237_id06_cleared K)

end IndexOneIdentities

/-! ### Part 3: Index `K = 2` Identities (`LN_p236_id06`, `LN_p236_id12`, `LN_p236_id13`) -/

section IndexTwoIdentities

/-! #### `LN_p236_id06`: `G(x¹⁶) H(x) - x³ G(x) H(x¹⁶) = χ(x²)` -/

private lemma p236_id06_theta_int :
    (rogersG ℤ * eulerProd ℤ).expand 16 (by decide) * (rogersH ℤ * eulerProd ℤ) -
      X ^ 3 * ((rogersH ℤ * eulerProd ℤ).expand 16 (by decide) * (rogersG ℤ * eulerProd ℤ)) =
      negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 4 (by decide) := by
  rw [rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D,
    negSubst_ramanujanPsi_eq_theta1D,
    expand_theta1D bound_qA, expand_theta1D bound_qB, expand_theta1D bound_qPsiNeg]
  have hQ16A := bound_mul bound_qA (k := 16) (by decide)
  have hQ16B := bound_mul bound_qB (k := 16) (by decide)
  have hQ4P := bound_mul bound_qPsiNeg (k := 4) (by decide)
  ext d
  rw [map_sub, coeff_theta1D_mul_eq_finsum hQ16A bound_qB,
    coeff_X_pow_mul_theta1D_mul_eq_finsum hQ16B bound_qA,
    coeff_theta1D_mul_eq_finsum bound_qPsiNeg hQ4P]
  set F0 : ℤ × ℤ → ℤ := fun p ↦ if 16 * qA p.1 + qB p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set F1 : ℤ × ℤ → ℤ := fun p ↦ if 16 * qB p.1 + qA p.2 + 3 = d then sAlt p.1 * sAlt p.2 else 0
  set G : ℤ × ℤ → ℤ := fun uv ↦ if qPsiNeg uv.1 + 4 * qPsiNeg uv.2 = d then sAlt uv.1 * sAlt uv.2 else 0
  have hF0fin : F0.support.Finite := by
    simpa [F0] using theta2D_support_finite hQ16A bound_qB (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hF1fin : F1.support.Finite := by
    simpa [F1] using theta2D_support_finite hQ16B bound_qA (fun p ↦ sAlt p.1 * sAlt p.2) 3 d
  have hGfin : G.support.Finite := by
    simpa [G] using theta2D_support_finite bound_qPsiNeg hQ4P (fun uv ↦ sAlt uv.1 * sAlt uv.2) 0 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ p.2 % 2 = 0) hF0fin,
    finsum_split_pred (fun p : ℤ × ℤ ↦ p.2 % 2 = 0) hF1fin]
  let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 + uv.2) % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
  have hc0 : (∑ᶠ p : ℤ × ℤ, if p.2 % 2 = 0 then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((8 * p.1 - p.2) / 2, (2 * p.1 + p.2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 + uv.2) / 5, (-2 * uv.1 + 8 * uv.2) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    dsimp [F0, G]
    set u := (8 * p.1 - p.2) / 2
    set v := (2 * p.1 + p.2) / 2
    have h2u : 2 * u = 8 * p.1 - p.2 := by omega
    have h2v : 2 * v = 2 * p.1 + p.2 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qB p.2
    have hq : qPsiNeg u + 4 * qPsiNeg v = 16 * qA p.1 + qB p.2 := by
      have hpoly : (2 * u) * (4 * u + 2) + 4 * ((2 * v) * (4 * v + 2)) =
          2 * (16 * (p.1 * (5 * p.1 + 1)) + p.2 * (5 * p.2 + 3)) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc4 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.2 % 2 = 0) then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-8 * p.1 + p.2 - 1) / 2, (-2 * p.1 - p.2 - 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ (-(uv.1 + uv.2 + 1) / 5, (2 * uv.1 - 8 * uv.2 - 3) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    dsimp [F0, G]
    set u := (-8 * p.1 + p.2 - 1) / 2
    set v := (-2 * p.1 - p.2 - 1) / 2
    have h2u : 2 * u = -8 * p.1 + p.2 - 1 := by omega
    have h2v : 2 * v = -2 * p.1 - p.2 - 1 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qB p.2
    have hq : qPsiNeg u + 4 * qPsiNeg v = 16 * qA p.1 + qB p.2 := by
      have hpoly : (2 * u) * (4 * u + 2) + 4 * ((2 * v) * (4 * v + 2)) =
          2 * (16 * (p.1 * (5 * p.1 + 1)) + p.2 * (5 * p.2 + 3)) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc1 : -(∑ᶠ p : ℤ × ℤ, if p.2 % 2 = 0 then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 := by
    rw [← finsum_neg_distrib]
    have hneg : (fun p : ℤ × ℤ ↦ -(if p.2 % 2 = 0 then F1 p else 0)) =
        fun p : ℤ × ℤ ↦ if p.2 % 2 = 0 then -F1 p else 0 := by
      ext p; split_ifs <;> ring
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((8 * p.1 + p.2 + 2) / 2, (2 * p.1 - p.2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 + uv.2 - 1) / 5, (2 * (uv.1 - 1) - 8 * uv.2) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      (fun p ↦ -F1 p) G fun p hp ↦ ?_
    dsimp [F1, G]
    set u := (8 * p.1 + p.2 + 2) / 2
    set v := (2 * p.1 - p.2) / 2
    have h2u : 2 * u = 8 * p.1 + p.2 + 2 := by omega
    have h2v : 2 * v = 2 * p.1 - p.2 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qA p.2
    have hq : qPsiNeg u + 4 * qPsiNeg v = 16 * qB p.1 + qA p.2 + 3 := by
      have hpoly : (2 * u) * (4 * u + 2) + 4 * ((2 * v) * (4 * v + 2)) =
          2 * (16 * (p.1 * (5 * p.1 + 3)) + p.2 * (5 * p.2 + 1) + 6) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = -(sAlt p.1 * sAlt p.2) := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    split_ifs <;> ring
  have hc3 : -(∑ᶠ p : ℤ × ℤ, if ¬ (p.2 % 2 = 0) then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0 := by
    rw [← finsum_neg_distrib]
    have hneg : (fun p : ℤ × ℤ ↦ -(if ¬ (p.2 % 2 = 0) then F1 p else 0)) =
        fun p : ℤ × ℤ ↦ if ¬ (p.2 % 2 = 0) then -F1 p else 0 := by
      ext p; split_ifs <;> ring
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-8 * p.1 - p.2 - 3) / 2, (-2 * p.1 + p.2 - 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ (-(uv.1 + uv.2 + 2) / 5, (-2 * uv.1 + 8 * uv.2 + 1) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 3 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 3 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      (fun p ↦ -F1 p) G fun p hp ↦ ?_
    dsimp [F1, G]
    set u := (-8 * p.1 - p.2 - 3) / 2
    set v := (-2 * p.1 + p.2 - 1) / 2
    have h2u : 2 * u = -8 * p.1 - p.2 - 3 := by omega
    have h2v : 2 * v = -2 * p.1 + p.2 - 1 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qA p.2
    have hq : qPsiNeg u + 4 * qPsiNeg v = 16 * qB p.1 + qA p.2 + 3 := by
      have hpoly : (2 * u) * (4 * u + 2) + 4 * ((2 * v) * (4 * v + 2)) =
          2 * (16 * (p.1 * (5 * p.1 + 3)) + p.2 * (5 * p.2 + 1) + 6) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = -(sAlt p.1 * sAlt p.2) := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    split_ifs <;> ring
  have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) = 0 := by
    refine finsum_eq_zero_of_involutive
      (ι := fun uv : ℤ × ℤ ↦
        if r5 uv = 2 then ((-3 * uv.1 - 8 * uv.2 - 4) / 5, (-2 * uv.1 + 3 * uv.2 - 1) / 5) else uv)
      ?_ ?_
    · intro uv
      dsimp only
      by_cases h : r5 uv = 2
      · have hm : (uv.1 + uv.2) % 5 = 2 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        have h' : r5 ((-3 * uv.1 - 8 * uv.2 - 4) / 5, (-2 * uv.1 + 3 * uv.2 - 1) / 5) = 2 := by
          apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h']
        ext <;> dsimp <;> omega
      · rw [ite_eq_right h, ite_eq_right h]
    · intro uv
      by_cases h : r5 uv = 2
      · have hm : (uv.1 + uv.2) % 5 = 2 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        set u' := (-3 * uv.1 - 8 * uv.2 - 4) / 5
        set v' := (-2 * uv.1 + 3 * uv.2 - 1) / 5
        have h5u : 5 * u' = -3 * uv.1 - 8 * uv.2 - 4 := by omega
        have h5v : 5 * v' = -2 * uv.1 + 3 * uv.2 - 1 := by omega
        have h' : r5 (u', v') = 2 := by apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
        dsimp [G]
        have h1 := qPsiNeg_cast u'; have h2 := qPsiNeg_cast v'
        have h3 := qPsiNeg_cast uv.1; have h4 := qPsiNeg_cast uv.2
        have hq : qPsiNeg u' + 4 * qPsiNeg v' = qPsiNeg uv.1 + 4 * qPsiNeg uv.2 := by
          have hpoly : (5 * u') * (2 * (5 * u') + 5) + 4 * ((5 * v') * (2 * (5 * v') + 5)) =
              25 * (uv.1 * (2 * uv.1 + 1) + 4 * (uv.2 * (2 * uv.2 + 1))) := by
            rw [h5u, h5v]; ring
          nlinarith
        have hs : sAlt u' * sAlt v' = -(sAlt uv.1 * sAlt uv.2) := by
          rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
        rw [hq, hs]
        split_ifs <;> ring
      · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  rw [← hc0, ← hc4, ← hc1, ← hc3, hc2]
  ring

/-- Catalog ID: LN_p236_id06
`G(x¹⁶) H(x) - x³ G(x) H(x¹⁶) = χ(x²)` over any commutative ring `R`. -/
theorem LN_p236_id06 (R : Type*) [CommRing R] :
    (rogersG R).expand 16 (by decide) * rogersH R -
      X ^ 3 * (rogersG R * (rogersH R).expand 16 (by decide)) =
    (ramanujanChi R).expand 2 (by decide) := by
  suffices hZ : (rogersG ℤ).expand 16 (by decide) * rogersH ℤ -
      X ^ 3 * (rogersG ℤ * (rogersH ℤ).expand 16 (by decide)) =
      (ramanujanChi ℤ).expand 2 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have hprod : negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 4 (by decide) =
      eulerProd ℤ * eulerProdPow ℤ 16 * (ramanujanChi ℤ).expand 2 (by decide) := by
    have hmul : eulerProdPow ℤ 2 * eulerProdPow ℤ 8 *
        (negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 4 (by decide)) =
        eulerProdPow ℤ 2 * eulerProdPow ℤ 8 *
          (eulerProd ℤ * eulerProdPow ℤ 16 * (ramanujanChi ℤ).expand 2 (by decide)) := by
      have hpsi4 := negSubst_ramanujanPsi_expand_mul_eulerProdPow ℤ 4 (by decide)
      have hchi2 := ramanujanChi_expand_mul_eulerProdPow ℤ 2 (by decide)
      calc eulerProdPow ℤ 2 * eulerProdPow ℤ 8 *
            (negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 4 (by decide))
          = (negSubst ℤ (ramanujanPsi ℤ) * eulerProdPow ℤ 2) *
              ((negSubst ℤ (ramanujanPsi ℤ)).expand 4 (by decide) * eulerProdPow ℤ 8) := by ring
        _ = (eulerProd ℤ * eulerProdPow ℤ 4) * (eulerProdPow ℤ 4 * eulerProdPow ℤ 16) := by
              rw [negSubst_ramanujanPsi_mul_eulerProdPow_two, hpsi4]
        _ = eulerProd ℤ * eulerProdPow ℤ 16 * (eulerProdPow ℤ 4) ^ 2 := by ring
        _ = eulerProd ℤ * eulerProdPow ℤ 16 *
              ((ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 8) := by
              rw [← hchi2]
        _ = eulerProdPow ℤ 2 * eulerProdPow ℤ 8 *
              (eulerProd ℤ * eulerProdPow ℤ 16 * (ramanujanChi ℤ).expand 2 (by decide)) := by ring
    exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
      hmul
  have hfac : eulerProd ℤ * eulerProdPow ℤ 16 *
      ((rogersG ℤ).expand 16 (by decide) * rogersH ℤ -
        X ^ 3 * (rogersG ℤ * (rogersH ℤ).expand 16 (by decide))) =
      eulerProd ℤ * eulerProdPow ℤ 16 * (ramanujanChi ℤ).expand 2 (by decide) := by
    rw [← hprod, ← p236_id06_theta_int, map_mul, map_mul, ← eulerProdPow_eq_expand ℤ (by decide)]
    ring
  exact ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel hfac

/-! #### `LN_p236_id12`: `G(x⁸) H(x³) - x G(x³) H(x⁸) = χ(-x) χ(-x⁴) / (χ(-x³) χ(-x¹²))` -/

private lemma p236_id12_theta_int :
    (rogersG ℤ * eulerProd ℤ).expand 8 (by decide) *
        (rogersH ℤ * eulerProd ℤ).expand 3 (by decide) -
      X * ((rogersH ℤ * eulerProd ℤ).expand 8 (by decide) *
        (rogersG ℤ * eulerProd ℤ).expand 3 (by decide)) =
      negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 6 (by decide) := by
  rw [rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D,
    negSubst_ramanujanPsi_eq_theta1D,
    expand_theta1D bound_qA, expand_theta1D bound_qA,
    expand_theta1D bound_qB, expand_theta1D bound_qB,
    expand_theta1D bound_qPsiNeg]
  have hQ8A := bound_mul bound_qA (k := 8) (by decide)
  have hQ3B := bound_mul bound_qB (k := 3) (by decide)
  have hQ8B := bound_mul bound_qB (k := 8) (by decide)
  have hQ3A := bound_mul bound_qA (k := 3) (by decide)
  have hQ6P := bound_mul bound_qPsiNeg (k := 6) (by decide)
  ext d
  rw [map_sub, coeff_theta1D_mul_eq_finsum hQ8A hQ3B,
    show X * (theta1D (fun m ↦ 8 * qB m) sAlt * theta1D (fun m ↦ 3 * qA m) sAlt) =
      X ^ 1 * (theta1D (fun m ↦ 8 * qB m) sAlt * theta1D (fun m ↦ 3 * qA m) sAlt) by rw [pow_one],
    coeff_X_pow_mul_theta1D_mul_eq_finsum hQ8B hQ3A,
    coeff_theta1D_mul_eq_finsum bound_qPsiNeg hQ6P]
  set F0 : ℤ × ℤ → ℤ := fun p ↦ if 8 * qA p.1 + 3 * qB p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set F1 : ℤ × ℤ → ℤ := fun p ↦ if 8 * qB p.1 + 3 * qA p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0
  set G : ℤ × ℤ → ℤ := fun uv ↦ if qPsiNeg uv.1 + 6 * qPsiNeg uv.2 = d then sAlt uv.1 * sAlt uv.2 else 0
  have hF0fin : F0.support.Finite := by
    simpa [F0] using theta2D_support_finite hQ8A hQ3B (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hF1fin : F1.support.Finite := by
    simpa [F1] using theta2D_support_finite hQ8B hQ3A (fun p ↦ sAlt p.1 * sAlt p.2) 1 d
  have hGfin : G.support.Finite := by
    simpa [G] using theta2D_support_finite bound_qPsiNeg hQ6P (fun uv ↦ sAlt uv.1 * sAlt uv.2) 0 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ p.2 % 2 = 0) hF0fin,
    finsum_split_pred (fun p : ℤ × ℤ ↦ p.2 % 2 = 0) hF1fin]
  let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 - 3 * uv.2) % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
  have hc0 : (∑ᶠ p : ℤ × ℤ, if p.2 % 2 = 0 then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-4 * p.1 + 3 * p.2) / 2, (2 * p.1 + p.2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((-uv.1 + 3 * uv.2) / 5, (2 * uv.1 + 4 * uv.2) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    dsimp [F0, G]
    set u := (-4 * p.1 + 3 * p.2) / 2
    set v := (2 * p.1 + p.2) / 2
    have h2u : 2 * u = -4 * p.1 + 3 * p.2 := by omega
    have h2v : 2 * v = 2 * p.1 + p.2 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qB p.2
    have hq : qPsiNeg u + 6 * qPsiNeg v = 8 * qA p.1 + 3 * qB p.2 := by
      have hpoly : (2 * u) * (4 * u + 2) + 6 * ((2 * v) * (4 * v + 2)) =
          2 * (8 * (p.1 * (5 * p.1 + 1)) + 3 * (p.2 * (5 * p.2 + 3))) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc1 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.2 % 2 = 0) then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((4 * p.1 - 3 * p.2 - 1) / 2, (-2 * p.1 - p.2 - 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 3 * uv.2 - 1) / 5, (-2 * uv.1 - 4 * uv.2 - 3) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    dsimp [F0, G]
    set u := (4 * p.1 - 3 * p.2 - 1) / 2
    set v := (-2 * p.1 - p.2 - 1) / 2
    have h2u : 2 * u = 4 * p.1 - 3 * p.2 - 1 := by omega
    have h2v : 2 * v = -2 * p.1 - p.2 - 1 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qB p.2
    have hq : qPsiNeg u + 6 * qPsiNeg v = 8 * qA p.1 + 3 * qB p.2 := by
      have hpoly : (2 * u) * (4 * u + 2) + 6 * ((2 * v) * (4 * v + 2)) =
          2 * (8 * (p.1 * (5 * p.1 + 1)) + 3 * (p.2 * (5 * p.2 + 3))) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc4 : -(∑ᶠ p : ℤ × ℤ, if p.2 % 2 = 0 then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0 := by
    rw [← finsum_neg_distrib]
    have hneg : (fun p : ℤ × ℤ ↦ -(if p.2 % 2 = 0 then F1 p else 0)) =
        fun p : ℤ × ℤ ↦ if p.2 % 2 = 0 then -F1 p else 0 := by
      ext p; split_ifs <;> ring
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-4 * p.1 - 3 * p.2 - 2) / 2, (2 * p.1 - p.2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((-uv.1 + 3 * uv.2 - 1) / 5, (-2 * uv.1 - 4 * uv.2 - 2) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      (fun p ↦ -F1 p) G fun p hp ↦ ?_
    dsimp [F1, G]
    set u := (-4 * p.1 - 3 * p.2 - 2) / 2
    set v := (2 * p.1 - p.2) / 2
    have h2u : 2 * u = -4 * p.1 - 3 * p.2 - 2 := by omega
    have h2v : 2 * v = 2 * p.1 - p.2 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qA p.2
    have hq : qPsiNeg u + 6 * qPsiNeg v = 8 * qB p.1 + 3 * qA p.2 + 1 := by
      have hpoly : (2 * u) * (4 * u + 2) + 6 * ((2 * v) * (4 * v + 2)) =
          2 * (8 * (p.1 * (5 * p.1 + 3)) + 3 * (p.2 * (5 * p.2 + 1)) + 2) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = -(sAlt p.1 * sAlt p.2) := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    split_ifs <;> ring
  have hc2 : -(∑ᶠ p : ℤ × ℤ, if ¬ (p.2 % 2 = 0) then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0 := by
    rw [← finsum_neg_distrib]
    have hneg : (fun p : ℤ × ℤ ↦ -(if ¬ (p.2 % 2 = 0) then F1 p else 0)) =
        fun p : ℤ × ℤ ↦ if ¬ (p.2 % 2 = 0) then -F1 p else 0 := by
      ext p; split_ifs <;> ring
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((4 * p.1 + 3 * p.2 + 1) / 2, (-2 * p.1 + p.2 - 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((uv.1 - 3 * uv.2 - 2) / 5, (2 * uv.1 + 4 * uv.2 + 1) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 2 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 - 3 * uv.2) % 5 = 2 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      (fun p ↦ -F1 p) G fun p hp ↦ ?_
    dsimp [F1, G]
    set u := (4 * p.1 + 3 * p.2 + 1) / 2
    set v := (-2 * p.1 + p.2 - 1) / 2
    have h2u : 2 * u = 4 * p.1 + 3 * p.2 + 1 := by omega
    have h2v : 2 * v = -2 * p.1 + p.2 - 1 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qA p.2
    have hq : qPsiNeg u + 6 * qPsiNeg v = 8 * qB p.1 + 3 * qA p.2 + 1 := by
      have hpoly : (2 * u) * (4 * u + 2) + 6 * ((2 * v) * (4 * v + 2)) =
          2 * (8 * (p.1 * (5 * p.1 + 3)) + 3 * (p.2 * (5 * p.2 + 1)) + 2) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = -(sAlt p.1 * sAlt p.2) := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    split_ifs <;> ring
  have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) = 0 := by
    refine finsum_eq_zero_of_involutive
      (ι := fun uv : ℤ × ℤ ↦
        if r5 uv = 3 then ((uv.1 + 12 * uv.2 + 2) / 5, (2 * uv.1 - uv.2 - 1) / 5) else uv)
      ?_ ?_
    · intro uv
      dsimp only
      by_cases h : r5 uv = 3
      · have hm : (uv.1 - 3 * uv.2) % 5 = 3 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        have h' : r5 ((uv.1 + 12 * uv.2 + 2) / 5, (2 * uv.1 - uv.2 - 1) / 5) = 3 := by
          apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h']
        ext <;> dsimp <;> omega
      · rw [ite_eq_right h, ite_eq_right h]
    · intro uv
      by_cases h : r5 uv = 3
      · have hm : (uv.1 - 3 * uv.2) % 5 = 3 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        set u' := (uv.1 + 12 * uv.2 + 2) / 5
        set v' := (2 * uv.1 - uv.2 - 1) / 5
        have h5u : 5 * u' = uv.1 + 12 * uv.2 + 2 := by omega
        have h5v : 5 * v' = 2 * uv.1 - uv.2 - 1 := by omega
        have h' : r5 (u', v') = 3 := by apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
        dsimp [G]
        have h1 := qPsiNeg_cast u'; have h2 := qPsiNeg_cast v'
        have h3 := qPsiNeg_cast uv.1; have h4 := qPsiNeg_cast uv.2
        have hq : qPsiNeg u' + 6 * qPsiNeg v' = qPsiNeg uv.1 + 6 * qPsiNeg uv.2 := by
          have hpoly : (5 * u') * (2 * (5 * u') + 5) + 6 * ((5 * v') * (2 * (5 * v') + 5)) =
              25 * (uv.1 * (2 * uv.1 + 1) + 6 * (uv.2 * (2 * uv.2 + 1))) := by
            rw [h5u, h5v]; ring
          nlinarith
        have hs : sAlt u' * sAlt v' = -(sAlt uv.1 * sAlt uv.2) := by
          rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
        rw [hq, hs]
        split_ifs <;> ring
      · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  rw [← hc0, ← hc1, ← hc4, ← hc2, hc3]
  ring

/-- Catalog ID: LN_p236_id12
`G(x⁸) H(x³) - x G(x³) H(x⁸) = χ(-x) χ(-x⁴) / (χ(-x³) χ(-x¹²))` (cleared-denominator form over
any commutative ring `R`:
`χ(-x³) χ(-x¹²) * (G(x⁸) H(x³) - x G(x³) H(x⁸)) = χ(-x) χ(-x⁴)`). -/
theorem LN_p236_id12_cleared (R : Type*) [CommRing R] :
    (negSubst R (ramanujanChi R)).expand 3 (by decide) *
        (negSubst R (ramanujanChi R)).expand 12 (by decide) *
      ((rogersG R).expand 8 (by decide) * (rogersH R).expand 3 (by decide) -
        X * ((rogersG R).expand 3 (by decide) * (rogersH R).expand 8 (by decide))) =
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 4 (by decide) := by
  suffices hZ : (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) *
      ((rogersG ℤ).expand 8 (by decide) * (rogersH ℤ).expand 3 (by decide) -
        X * ((rogersG ℤ).expand 3 (by decide) * (rogersH ℤ).expand 8 (by decide))) =
      negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_rogersG, map_rogersH,
      map_ramanujanChi] using h
  have hprod : (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
      (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) *
      (negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 6 (by decide)) =
      eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
        (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide)) := by
    have hmul : eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
        ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
          (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) *
          (negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 6 (by decide))) =
        eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
          (eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
            (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide))) := by
      have hpsi6 := negSubst_ramanujanPsi_expand_mul_eulerProdPow ℤ 6 (by decide)
      have hchi3 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 3 (by decide)
      have hchi4 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 4 (by decide)
      have hchi12 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 12 (by decide)
      calc eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
              (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) *
              (negSubst ℤ (ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPsi ℤ)).expand 6 (by decide)))
          = (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
              (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) *
              (negSubst ℤ (ramanujanPsi ℤ) * eulerProdPow ℤ 2) *
              ((negSubst ℤ (ramanujanPsi ℤ)).expand 6 (by decide) * eulerProdPow ℤ 12) := by ring
        _ = (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
              (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) *
              (eulerProd ℤ * eulerProdPow ℤ 4) * (eulerProdPow ℤ 6 * eulerProdPow ℤ 24) := by
              rw [negSubst_ramanujanPsi_mul_eulerProdPow_two, hpsi6]
        _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) * eulerProdPow ℤ 24) *
              eulerProd ℤ * eulerProdPow ℤ 4 := by ring
        _ = eulerProdPow ℤ 3 * eulerProdPow ℤ 12 *
              (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) * eulerProdPow ℤ 8) := by
              rw [hchi3, hchi12, ← negSubst_ramanujanChi_mul_eulerProdPow_two, ← hchi4]
        _ = eulerProdPow ℤ 2 * eulerProdPow ℤ 12 *
              (eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
                (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide))) := by
              ring
    exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
      hmul
  have hfac : eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
      ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
          (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) *
        ((rogersG ℤ).expand 8 (by decide) * (rogersH ℤ).expand 3 (by decide) -
          X * ((rogersG ℤ).expand 3 (by decide) * (rogersH ℤ).expand 8 (by decide)))) =
      eulerProdPow ℤ 8 * eulerProdPow ℤ 3 *
        (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide)) := by
    rw [← hprod, ← p236_id12_theta_int, map_mul, map_mul, map_mul, map_mul,
      ← eulerProdPow_eq_expand ℤ (by decide), ← eulerProdPow_eq_expand ℤ (by decide)]
    ring
  exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
    hfac

/-- Catalog ID: LN_p236_id12
`G(x⁸) H(x³) - x G(x³) H(x⁸) = χ(-x) χ(-x⁴) / (χ(-x³) χ(-x¹²))` over any field `K`. -/
theorem LN_p236_id12 {K : Type*} [Field K] :
    (rogersG K).expand 8 (by decide) * (rogersH K).expand 3 (by decide) -
      X * ((rogersG K).expand 3 (by decide) * (rogersH K).expand 8 (by decide)) =
    (negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 4 (by decide)) *
      ((negSubst K (ramanujanChi K)).expand 3 (by decide) *
        (negSubst K (ramanujanChi K)).expand 12 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    (((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))))
    (by rw [mul_comm]; exact LN_p236_id12_cleared K)

/-! #### `LN_p236_id13`: `G(x) G(x²⁴) + x⁵ H(x) H(x²⁴) = χ(-x³) χ(-x¹²) / (χ(-x) χ(-x⁴))` -/

private lemma p236_id13_theta_int :
    (rogersG ℤ * eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ).expand 24 (by decide) +
      X ^ 5 * ((rogersH ℤ * eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ).expand 24 (by decide)) =
      (negSubst ℤ (ramanujanPsi ℤ)).expand 2 (by decide) *
        (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) := by
  rw [rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D,
    negSubst_ramanujanPsi_eq_theta1D,
    expand_theta1D bound_qA, expand_theta1D bound_qB,
    expand_theta1D bound_qPsiNeg, expand_theta1D bound_qPsiNeg]
  have hQ24A := bound_mul bound_qA (k := 24) (by decide)
  have hQ24B := bound_mul bound_qB (k := 24) (by decide)
  have hQ2P := bound_mul bound_qPsiNeg (k := 2) (by decide)
  have hQ3P := bound_mul bound_qPsiNeg (k := 3) (by decide)
  ext d
  rw [map_add, coeff_theta1D_mul_eq_finsum bound_qA hQ24A,
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qB hQ24B,
    coeff_theta1D_mul_eq_finsum hQ2P hQ3P]
  set F0 : ℤ × ℤ → ℤ := fun p ↦ if qA p.1 + 24 * qA p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set F1 : ℤ × ℤ → ℤ := fun p ↦ if qB p.1 + 24 * qB p.2 + 5 = d then sAlt p.1 * sAlt p.2 else 0
  set G : ℤ × ℤ → ℤ := fun uv ↦ if 2 * qPsiNeg uv.1 + 3 * qPsiNeg uv.2 = d then sAlt uv.1 * sAlt uv.2 else 0
  have hF0fin : F0.support.Finite := by
    simpa [F0] using theta2D_support_finite bound_qA hQ24A (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hF1fin : F1.support.Finite := by
    simpa [F1] using theta2D_support_finite bound_qB hQ24B (fun p ↦ sAlt p.1 * sAlt p.2) 5 d
  have hGfin : G.support.Finite := by
    simpa [G] using theta2D_support_finite hQ2P hQ3P (fun uv ↦ sAlt uv.1 * sAlt uv.2) 0 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ p.1 % 2 = 0) hF0fin,
    finsum_split_pred (fun p : ℤ × ℤ ↦ p.1 % 2 = 0) hF1fin]
  let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 + uv.2) % 5).toNat, by omega⟩
  rw [finsum_split_fin r5 hGfin, Fin.sum_univ_five]
  have hc0 : (∑ᶠ p : ℤ × ℤ, if p.1 % 2 = 0 then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-p.1 + 6 * p.2) / 2, (p.1 + 4 * p.2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((-4 * uv.1 + 6 * uv.2) / 5, (uv.1 + uv.2) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    dsimp [F0, G]
    set u := (-p.1 + 6 * p.2) / 2
    set v := (p.1 + 4 * p.2) / 2
    have h2u : 2 * u = -p.1 + 6 * p.2 := by omega
    have h2v : 2 * v = p.1 + 4 * p.2 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qA p.2
    have hq : 2 * qPsiNeg u + 3 * qPsiNeg v = qA p.1 + 24 * qA p.2 := by
      have hpoly : 2 * ((2 * u) * (4 * u + 2)) + 3 * ((2 * v) * (4 * v + 2)) =
          2 * (p.1 * (5 * p.1 + 1) + 24 * (p.2 * (5 * p.2 + 1))) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc4 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 % 2 = 0) then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((p.1 - 6 * p.2 - 1) / 2, (-p.1 - 4 * p.2 - 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((4 * uv.1 - 6 * uv.2 - 1) / 5, -(uv.1 + uv.2 + 1) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    dsimp [F0, G]
    set u := (p.1 - 6 * p.2 - 1) / 2
    set v := (-p.1 - 4 * p.2 - 1) / 2
    have h2u : 2 * u = p.1 - 6 * p.2 - 1 := by omega
    have h2v : 2 * v = -p.1 - 4 * p.2 - 1 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qA p.2
    have hq : 2 * qPsiNeg u + 3 * qPsiNeg v = qA p.1 + 24 * qA p.2 := by
      have hpoly : 2 * ((2 * u) * (4 * u + 2)) + 3 * ((2 * v) * (4 * v + 2)) =
          2 * (p.1 * (5 * p.1 + 1) + 24 * (p.2 * (5 * p.2 + 1))) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc3 : (∑ᶠ p : ℤ × ℤ, if p.1 % 2 = 0 then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((p.1 - 6 * p.2 - 2) / 2, (-p.1 - 4 * p.2 - 2) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((4 * uv.1 - 6 * uv.2 - 2) / 5, -(uv.1 + uv.2 + 2) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 3 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 3 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F1 G fun p hp ↦ ?_
    dsimp [F1, G]
    set u := (p.1 - 6 * p.2 - 2) / 2
    set v := (-p.1 - 4 * p.2 - 2) / 2
    have h2u : 2 * u = p.1 - 6 * p.2 - 2 := by omega
    have h2v : 2 * v = -p.1 - 4 * p.2 - 2 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qB p.2
    have hq : 2 * qPsiNeg u + 3 * qPsiNeg v = qB p.1 + 24 * qB p.2 + 5 := by
      have hpoly : 2 * ((2 * u) * (4 * u + 2)) + 3 * ((2 * v) * (4 * v + 2)) =
          2 * (p.1 * (5 * p.1 + 3) + 24 * (p.2 * (5 * p.2 + 3)) + 10) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc1 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 % 2 = 0) then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-p.1 + 6 * p.2 + 1) / 2, (p.1 + 4 * p.2 + 1) / 2))
      (g := fun uv : ℤ × ℤ ↦ ((-4 * uv.1 + 6 * uv.2 - 1) / 5, (uv.1 + uv.2 - 1) / 5))
      (fun p hp ↦ by apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        dsimp; omega)
      (fun p hp ↦ by ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F1 G fun p hp ↦ ?_
    dsimp [F1, G]
    set u := (-p.1 + 6 * p.2 + 1) / 2
    set v := (p.1 + 4 * p.2 + 1) / 2
    have h2u : 2 * u = -p.1 + 6 * p.2 + 1 := by omega
    have h2v : 2 * v = p.1 + 4 * p.2 + 1 := by omega
    have h1 := qPsiNeg_cast u; have h2 := qPsiNeg_cast v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qB p.2
    have hq : 2 * qPsiNeg u + 3 * qPsiNeg v = qB p.1 + 24 * qB p.2 + 5 := by
      have hpoly : 2 * ((2 * u) * (4 * u + 2)) + 3 * ((2 * v) * (4 * v + 2)) =
          2 * (p.1 * (5 * p.1 + 3) + 24 * (p.2 * (5 * p.2 + 3)) + 10) := by
        rw [show 4 * u = 2 * (2 * u) by ring, show 4 * v = 2 * (2 * v) by ring, h2u, h2v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc2 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0) = 0 := by
    refine finsum_eq_zero_of_involutive
      (ι := fun uv : ℤ × ℤ ↦
        if r5 uv = 2 then ((-uv.1 - 6 * uv.2 - 3) / 5, (-4 * uv.1 + uv.2 - 2) / 5) else uv)
      ?_ ?_
    · intro uv
      dsimp only
      by_cases h : r5 uv = 2
      · have hm : (uv.1 + uv.2) % 5 = 2 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        have h' : r5 ((-uv.1 - 6 * uv.2 - 3) / 5, (-4 * uv.1 + uv.2 - 2) / 5) = 2 := by
          apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h']
        ext <;> dsimp <;> omega
      · rw [ite_eq_right h, ite_eq_right h]
    · intro uv
      by_cases h : r5 uv = 2
      · have hm : (uv.1 + uv.2) % 5 = 2 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        set u' := (-uv.1 - 6 * uv.2 - 3) / 5
        set v' := (-4 * uv.1 + uv.2 - 2) / 5
        have h5u : 5 * u' = -uv.1 - 6 * uv.2 - 3 := by omega
        have h5v : 5 * v' = -4 * uv.1 + uv.2 - 2 := by omega
        have h' : r5 (u', v') = 2 := by apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
        dsimp [G]
        have h1 := qPsiNeg_cast u'; have h2 := qPsiNeg_cast v'
        have h3 := qPsiNeg_cast uv.1; have h4 := qPsiNeg_cast uv.2
        have hq : 2 * qPsiNeg u' + 3 * qPsiNeg v' = 2 * qPsiNeg uv.1 + 3 * qPsiNeg uv.2 := by
          have hpoly : 2 * ((5 * u') * (2 * (5 * u') + 5)) + 3 * ((5 * v') * (2 * (5 * v') + 5)) =
              25 * (2 * (uv.1 * (2 * uv.1 + 1)) + 3 * (uv.2 * (2 * uv.2 + 1))) := by
            rw [h5u, h5v]; ring
          nlinarith
        have hs : sAlt u' * sAlt v' = -(sAlt uv.1 * sAlt uv.2) := by
          rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
        rw [hq, hs]
        split_ifs <;> ring
      · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  rw [← hc0, ← hc4, ← hc3, ← hc1, hc2]
  ring

/-- Catalog ID: LN_p236_id13
`G(x) G(x²⁴) + x⁵ H(x) H(x²⁴) = χ(-x³) χ(-x¹²) / (χ(-x) χ(-x⁴))` (cleared-denominator form over
any commutative ring `R`:
`χ(-x) χ(-x⁴) * (G(x) G(x²⁴) + x⁵ H(x) H(x²⁴)) = χ(-x³) χ(-x¹²)`). -/
theorem LN_p236_id13_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 4 (by decide) *
      (rogersG R * (rogersG R).expand 24 (by decide) +
        X ^ 5 * (rogersH R * (rogersH R).expand 24 (by decide))) =
    (negSubst R (ramanujanChi R)).expand 3 (by decide) *
      (negSubst R (ramanujanChi R)).expand 12 (by decide) := by
  suffices hZ : negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) *
      (rogersG ℤ * (rogersG ℤ).expand 24 (by decide) +
        X ^ 5 * (rogersH ℤ * (rogersH ℤ).expand 24 (by decide))) =
      (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst, map_rogersG,
      map_rogersH, map_ramanujanChi] using h
  have hprod : negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) *
      ((negSubst ℤ (ramanujanPsi ℤ)).expand 2 (by decide) *
        (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide)) =
      eulerProd ℤ * eulerProdPow ℤ 24 *
        ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
          (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide)) := by
    have hmul : eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
        (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) *
          ((negSubst ℤ (ramanujanPsi ℤ)).expand 2 (by decide) *
            (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide))) =
        eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
          (eulerProd ℤ * eulerProdPow ℤ 24 *
            ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
              (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide))) := by
      have hpsi2 := negSubst_ramanujanPsi_expand_mul_eulerProdPow ℤ 2 (by decide)
      have hpsi3 := negSubst_ramanujanPsi_expand_mul_eulerProdPow ℤ 3 (by decide)
      have hchi3 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 3 (by decide)
      have hchi4 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 4 (by decide)
      have hchi12 := negSubst_ramanujanChi_expand_mul_eulerProdPow ℤ 12 (by decide)
      calc eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
            (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) *
              ((negSubst ℤ (ramanujanPsi ℤ)).expand 2 (by decide) *
                (negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide)))
          = negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) *
              ((negSubst ℤ (ramanujanPsi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4) *
              ((negSubst ℤ (ramanujanPsi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) := by ring
        _ = negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) *
              (eulerProdPow ℤ 2 * eulerProdPow ℤ 8) * (eulerProdPow ℤ 3 * eulerProdPow ℤ 12) := by
              rw [hpsi2, hpsi3]
        _ = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) * eulerProdPow ℤ 8) *
              eulerProdPow ℤ 3 * eulerProdPow ℤ 12 := by ring
        _ = eulerProd ℤ * eulerProdPow ℤ 4 *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide) * eulerProdPow ℤ 24) := by
              rw [negSubst_ramanujanChi_mul_eulerProdPow_two, hchi4, ← hchi3, ← hchi12]
        _ = eulerProdPow ℤ 4 * eulerProdPow ℤ 6 *
              (eulerProd ℤ * eulerProdPow ℤ 24 *
                ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
                  (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide))) := by ring
    exact ((isUnit_eulerProdPow ℤ (by decide)).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel
      hmul
  have hfac : eulerProd ℤ * eulerProdPow ℤ 24 *
      (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 4 (by decide) *
        (rogersG ℤ * (rogersG ℤ).expand 24 (by decide) +
          X ^ 5 * (rogersH ℤ * (rogersH ℤ).expand 24 (by decide)))) =
      eulerProd ℤ * eulerProdPow ℤ 24 *
        ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
          (negSubst ℤ (ramanujanChi ℤ)).expand 12 (by decide)) := by
    rw [← hprod, ← p236_id13_theta_int, map_mul, map_mul, ← eulerProdPow_eq_expand ℤ (by decide)]
    ring
  exact ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (by decide))).mul_left_cancel hfac

/-- Catalog ID: LN_p236_id13
`G(x) G(x²⁴) + x⁵ H(x) H(x²⁴) = χ(-x³) χ(-x¹²) / (χ(-x) χ(-x⁴))` over any field `K`. -/
theorem LN_p236_id13 {K : Type*} [Field K] :
    rogersG K * (rogersG K).expand 24 (by decide) +
      X ^ 5 * (rogersH K * (rogersH K).expand 24 (by decide)) =
    ((negSubst K (ramanujanChi K)).expand 3 (by decide) *
      (negSubst K (ramanujanChi K)).expand 12 (by decide)) *
      (negSubst K (ramanujanChi K) * (negSubst K (ramanujanChi K)).expand 4 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    (((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K)).mul
      ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanChi K))))
    (by rw [mul_comm]; exact LN_p236_id13_cleared K)

end IndexTwoIdentities

/-! ### Part 4: Index `K = 3` Identity (`LN_p236_id07`) -/

section IndexThreeIdentity

/-! #### `LN_p236_id07`: `G(x) G(x⁹) + x² H(x) H(x⁹) = f(-x³)² / (f(-x) f(-x⁹))` -/

private lemma p236_id07_theta_int :
    (rogersG ℤ * eulerProd ℤ) * (rogersG ℤ * eulerProd ℤ).expand 9 (by decide) +
      X ^ 2 * ((rogersH ℤ * eulerProd ℤ) * (rogersH ℤ * eulerProd ℤ).expand 9 (by decide)) =
      (eulerProdPow ℤ 3) ^ 2 := by
  rw [sq (eulerProdPow ℤ 3), eulerProdPow_eq_expand ℤ (by decide),
    rogersG_mul_eulerProd_eq_theta1D, rogersH_mul_eulerProd_eq_theta1D, eulerProd_eq_theta1D,
    expand_theta1D bound_qA, expand_theta1D bound_qB, expand_theta1D bound_qPent]
  have hQ9A := bound_mul bound_qA (k := 9) (by decide)
  have hQ9B := bound_mul bound_qB (k := 9) (by decide)
  have hQ3P := bound_mul bound_qPent (k := 3) (by decide)
  ext d
  rw [map_add, coeff_theta1D_mul_eq_finsum bound_qA hQ9A,
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qB hQ9B,
    coeff_theta1D_mul_eq_finsum hQ3P hQ3P]
  set F0 : ℤ × ℤ → ℤ := fun p ↦ if qA p.1 + 9 * qA p.2 = d then sAlt p.1 * sAlt p.2 else 0
  set F1 : ℤ × ℤ → ℤ := fun p ↦ if qB p.1 + 9 * qB p.2 + 2 = d then sAlt p.1 * sAlt p.2 else 0
  set G : ℤ × ℤ → ℤ := fun uv ↦ if 3 * qPent uv.1 + 3 * qPent uv.2 = d then sAlt uv.1 * sAlt uv.2 else 0
  have hF0fin : F0.support.Finite := by
    simpa [F0] using theta2D_support_finite bound_qA hQ9A (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hF1fin : F1.support.Finite := by
    simpa [F1] using theta2D_support_finite bound_qB hQ9B (fun p ↦ sAlt p.1 * sAlt p.2) 2 d
  have hGfin : G.support.Finite := by
    simpa [G] using theta2D_support_finite hQ3P hQ3P (fun uv ↦ sAlt uv.1 * sAlt uv.2) 0 d
  let r3 : ℤ × ℤ → Fin 3 := fun p ↦ ⟨(p.1 % 3).toNat, by omega⟩
  let r5 : ℤ × ℤ → Fin 5 := fun uv ↦ ⟨((uv.1 + 2 * uv.2) % 5).toNat, by omega⟩
  rw [finsum_split_fin r3 hF0fin, Fin.sum_univ_three,
    finsum_split_fin r3 hF1fin, Fin.sum_univ_three,
    finsum_split_fin r5 hGfin, Fin.sum_univ_five]
  -- Exact cancellation between F0 (m % 3 = 2) and F1 (m' % 3 = 0):
  have hcancel : (∑ᶠ p : ℤ × ℤ, if r3 p = 2 then F0 p else 0) =
      -(∑ᶠ p : ℤ × ℤ, if r3 p = 0 then F1 p else 0) := by
    rw [← finsum_neg_distrib]
    have hneg : (fun p : ℤ × ℤ ↦ -(if r3 p = 0 then F1 p else 0)) =
        fun p : ℤ × ℤ ↦ if r3 p = 0 then -F1 p else 0 := by
      ext p; split_ifs <;> ring
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ (3 * p.2, -(p.1 + 1) / 3))
      (g := fun p : ℤ × ℤ ↦ (-3 * p.2 - 1, p.1 / 3))
      (fun p hp ↦ by
        have hm : p.1 % 3 = 2 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        apply Fin.ext; dsimp [r3]; omega)
      (fun p hp ↦ by
        have hm : p.1 % 3 = 0 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        apply Fin.ext; dsimp [r3]; omega)
      (fun p hp ↦ by
        have hm : p.1 % 3 = 2 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        ext <;> dsimp <;> omega)
      (fun p hp ↦ by
        have hm : p.1 % 3 = 0 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        ext <;> dsimp <;> omega)
      F0 (fun p ↦ -F1 p) fun p hp ↦ ?_
    have hm : p.1 % 3 = 2 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
    dsimp [F0, F1]
    set n' := -(p.1 + 1) / 3
    have h3n' : 3 * n' = -(p.1 + 1) := by omega
    have h1 := two_mul_qB (3 * p.2); have h2 := two_mul_qB n'
    have h3 := two_mul_qA p.1; have h4 := two_mul_qA p.2
    have hq : qB (3 * p.2) + 9 * qB n' + 2 = qA p.1 + 9 * qA p.2 := by
      have hpoly : (3 * p.2) * (5 * (3 * p.2) + 3) + (3 * n') * (5 * (3 * n') + 9) + 4 =
          p.1 * (5 * p.1 + 1) + 9 * (p.2 * (5 * p.2 + 1)) := by
        rw [h3n']; ring
      nlinarith
    have hs : sAlt (3 * p.2) * sAlt n' = -(sAlt p.1 * sAlt p.2) := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
    rw [hq, hs]
    split_ifs <;> ring
  have hc0 : (∑ᶠ p : ℤ × ℤ, if r3 p = 0 then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 0 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-2 * p.1 - 3 * p.2) / 3, (p.1 - 6 * p.2) / 3))
      (g := fun uv : ℤ × ℤ ↦ ((-6 * uv.1 + 3 * uv.2) / 5, (-uv.1 - 2 * uv.2) / 5))
      (fun p hp ↦ by
        have hm : p.1 % 3 = 0 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        apply Fin.ext; dsimp [r3]; omega)
      (fun p hp ↦ by
        have hm : p.1 % 3 = 0 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 0 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    have hm : p.1 % 3 = 0 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
    dsimp [F0, G]
    set u := (-2 * p.1 - 3 * p.2) / 3
    set v := (p.1 - 6 * p.2) / 3
    have h3u : 3 * u = -2 * p.1 - 3 * p.2 := by omega
    have h3v : 3 * v = p.1 - 6 * p.2 := by omega
    have h1 := two_mul_qPent u; have h2 := two_mul_qPent v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qA p.2
    have hq : 3 * qPent u + 3 * qPent v = qA p.1 + 9 * qA p.2 := by
      have hpoly : (3 * u) * (3 * (3 * u) - 3) + (3 * v) * (3 * (3 * v) - 3) =
          3 * (p.1 * (5 * p.1 + 1) + 9 * (p.2 * (5 * p.2 + 1))) := by
        rw [h3u, h3v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc1 : (∑ᶠ p : ℤ × ℤ, if r3 p = 1 then F0 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 1 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((2 * p.1 + 3 * p.2 + 1) / 3, (-p.1 + 6 * p.2 + 1) / 3))
      (g := fun uv : ℤ × ℤ ↦ ((6 * uv.1 - 3 * uv.2 - 1) / 5, (uv.1 + 2 * uv.2 - 1) / 5))
      (fun p hp ↦ by
        have hm : p.1 % 3 = 1 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        apply Fin.ext; dsimp [r3]; omega)
      (fun p hp ↦ by
        have hm : p.1 % 3 = 1 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 1 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F0 G fun p hp ↦ ?_
    have hm : p.1 % 3 = 1 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
    dsimp [F0, G]
    set u := (2 * p.1 + 3 * p.2 + 1) / 3
    set v := (-p.1 + 6 * p.2 + 1) / 3
    have h3u : 3 * u = 2 * p.1 + 3 * p.2 + 1 := by omega
    have h3v : 3 * v = -p.1 + 6 * p.2 + 1 := by omega
    have h1 := two_mul_qPent u; have h2 := two_mul_qPent v
    have h3 := two_mul_qA p.1; have h4 := two_mul_qA p.2
    have hq : 3 * qPent u + 3 * qPent v = qA p.1 + 9 * qA p.2 := by
      have hpoly : (3 * u) * (3 * (3 * u) - 3) + (3 * v) * (3 * (3 * v) - 3) =
          3 * (p.1 * (5 * p.1 + 1) + 9 * (p.2 * (5 * p.2 + 1))) := by
        rw [h3u, h3v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc4 : (∑ᶠ p : ℤ × ℤ, if r3 p = 1 then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 4 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((-2 * p.1 - 3 * p.2 - 1) / 3, (p.1 - 6 * p.2 - 1) / 3))
      (g := fun uv : ℤ × ℤ ↦ ((-6 * uv.1 + 3 * uv.2 - 1) / 5, (-uv.1 - 2 * uv.2 - 1) / 5))
      (fun p hp ↦ by
        have hm : p.1 % 3 = 1 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        apply Fin.ext; dsimp [r3]; omega)
      (fun p hp ↦ by
        have hm : p.1 % 3 = 1 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 4 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F1 G fun p hp ↦ ?_
    have hm : p.1 % 3 = 1 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
    dsimp [F1, G]
    set u := (-2 * p.1 - 3 * p.2 - 1) / 3
    set v := (p.1 - 6 * p.2 - 1) / 3
    have h3u : 3 * u = -2 * p.1 - 3 * p.2 - 1 := by omega
    have h3v : 3 * v = p.1 - 6 * p.2 - 1 := by omega
    have h1 := two_mul_qPent u; have h2 := two_mul_qPent v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qB p.2
    have hq : 3 * qPent u + 3 * qPent v = qB p.1 + 9 * qB p.2 + 2 := by
      have hpoly : (3 * u) * (3 * (3 * u) - 3) + (3 * v) * (3 * (3 * v) - 3) =
          3 * (p.1 * (5 * p.1 + 3) + 9 * (p.2 * (5 * p.2 + 3)) + 4) := by
        rw [h3u, h3v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc2 : (∑ᶠ p : ℤ × ℤ, if r3 p = 2 then F1 p else 0) =
      ∑ᶠ uv : ℤ × ℤ, if r5 uv = 2 then G uv else 0 := by
    refine finsum_pred_eq_finsum_pred
      (f := fun p : ℤ × ℤ ↦ ((2 * p.1 + 3 * p.2 + 2) / 3, (-p.1 + 6 * p.2 + 2) / 3))
      (g := fun uv : ℤ × ℤ ↦ ((6 * uv.1 - 3 * uv.2 - 2) / 5, (uv.1 + 2 * uv.2 - 2) / 5))
      (fun p hp ↦ by
        have hm : p.1 % 3 = 2 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        apply Fin.ext; dsimp [r5]; omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 2 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        apply Fin.ext; dsimp [r3]; omega)
      (fun p hp ↦ by
        have hm : p.1 % 3 = 2 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
        ext <;> dsimp <;> omega)
      (fun uv huv ↦ by
        have hm : (uv.1 + 2 * uv.2) % 5 = 2 := by have := congrArg Fin.val huv; dsimp [r5] at this; omega
        ext <;> dsimp <;> omega)
      F1 G fun p hp ↦ ?_
    have hm : p.1 % 3 = 2 := by have := congrArg Fin.val hp; dsimp [r3] at this; omega
    dsimp [F1, G]
    set u := (2 * p.1 + 3 * p.2 + 2) / 3
    set v := (-p.1 + 6 * p.2 + 2) / 3
    have h3u : 3 * u = 2 * p.1 + 3 * p.2 + 2 := by omega
    have h3v : 3 * v = -p.1 + 6 * p.2 + 2 := by omega
    have h1 := two_mul_qPent u; have h2 := two_mul_qPent v
    have h3 := two_mul_qB p.1; have h4 := two_mul_qB p.2
    have hq : 3 * qPent u + 3 * qPent v = qB p.1 + 9 * qB p.2 + 2 := by
      have hpoly : (3 * u) * (3 * (3 * u) - 3) + (3 * v) * (3 * (3 * v) - 3) =
          3 * (p.1 * (5 * p.1 + 3) + 9 * (p.2 * (5 * p.2 + 3)) + 4) := by
        rw [h3u, h3v]; ring
      nlinarith
    have hs : sAlt u * sAlt v = sAlt p.1 * sAlt p.2 := by
      rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_of_mod_two (by omega)
    rw [hq, hs]
  have hc3 : (∑ᶠ uv : ℤ × ℤ, if r5 uv = 3 then G uv else 0) = 0 := by
    refine finsum_eq_zero_of_involutive
      (ι := fun uv : ℤ × ℤ ↦
        if r5 uv = 3 then ((3 * uv.1 - 4 * uv.2 + 1) / 5, (-4 * uv.1 - 3 * uv.2 + 2) / 5) else uv)
      ?_ ?_
    · intro uv
      dsimp only
      by_cases h : r5 uv = 3
      · have hm : (uv.1 + 2 * uv.2) % 5 = 3 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        have h' : r5 ((3 * uv.1 - 4 * uv.2 + 1) / 5, (-4 * uv.1 - 3 * uv.2 + 2) / 5) = 3 := by
          apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h']
        ext <;> dsimp <;> omega
      · rw [ite_eq_right h, ite_eq_right h]
    · intro uv
      by_cases h : r5 uv = 3
      · have hm : (uv.1 + 2 * uv.2) % 5 = 3 := by have := congrArg Fin.val h; dsimp [r5] at this; omega
        set u' := (3 * uv.1 - 4 * uv.2 + 1) / 5
        set v' := (-4 * uv.1 - 3 * uv.2 + 2) / 5
        have h5u : 5 * u' = 3 * uv.1 - 4 * uv.2 + 1 := by omega
        have h5v : 5 * v' = -4 * uv.1 - 3 * uv.2 + 2 := by omega
        have h' : r5 (u', v') = 3 := by apply Fin.ext; dsimp [r5]; omega
        rw [ite_eq_left h, ite_eq_left h', ite_eq_left h]
        dsimp [G]
        have h1 := two_mul_qPent u'; have h2 := two_mul_qPent v'
        have h3 := two_mul_qPent uv.1; have h4 := two_mul_qPent uv.2
        have hq : 3 * qPent u' + 3 * qPent v' = 3 * qPent uv.1 + 3 * qPent uv.2 := by
          have hpoly : (5 * u') * (3 * (5 * u') - 5) + (5 * v') * (3 * (5 * v') - 5) =
              25 * (uv.1 * (3 * uv.1 - 1) + uv.2 * (3 * uv.2 - 1)) := by
            rw [h5u, h5v]; ring
          nlinarith
        have hs : sAlt u' * sAlt v' = -(sAlt uv.1 * sAlt uv.2) := by
          rw [← sAlt_add, ← sAlt_add]; exact sAlt_eq_neg_of_mod_two (by omega)
        rw [hq, hs]
        split_ifs <;> ring
      · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  rw [hcancel, hc0, hc1, hc4, hc2, hc3]
  ring

/-- Catalog ID: LN_p236_id07
`G(x) G(x⁹) + x² H(x) H(x⁹) = f(-x³)² / (f(-x) f(-x⁹))` (cleared-denominator form over any
commutative ring `R`: `f(-x) f(-x⁹) * (G(x) G(x⁹) + x² H(x) H(x⁹)) = f(-x³)²`). -/
theorem LN_p236_id07_cleared (R : Type*) [CommRing R] :
    eulerProd R * eulerProdPow R 9 *
      (rogersG R * (rogersG R).expand 9 (by decide) +
        X ^ 2 * (rogersH R * (rogersH R).expand 9 (by decide))) =
    (eulerProdPow R 3) ^ 2 := by
  suffices hZ : eulerProd ℤ * eulerProdPow ℤ 9 *
      (rogersG ℤ * (rogersG ℤ).expand 9 (by decide) +
        X ^ 2 * (rogersH ℤ * (rogersH ℤ).expand 9 (by decide))) =
      (eulerProdPow ℤ 3) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X, map_expand, map_eulerProd,
      map_eulerProdPow, map_rogersG, map_rogersH] using h
  rw [← p236_id07_theta_int, map_mul, map_mul, ← eulerProdPow_eq_expand ℤ (by decide)]
  ring

/-- Catalog ID: LN_p236_id07
`G(x) G(x⁹) + x² H(x) H(x⁹) = f(-x³)² / (f(-x) f(-x⁹))` over any field `K`. -/
theorem LN_p236_id07 {K : Type*} [Field K] :
    rogersG K * (rogersG K).expand 9 (by decide) +
      X ^ 2 * (rogersH K * (rogersH K).expand 9 (by decide)) =
    (eulerProdPow K 3) ^ 2 * (eulerProd K * eulerProdPow K 9)⁻¹ :=
  eq_mul_inv_of_mul_eq
    ((isUnit_eulerProd K).mul (isUnit_eulerProdPow K (by decide)))
    (by rw [mul_comm]; exact LN_p236_id07_cleared K)

end IndexThreeIdentity

end LostNotebook
