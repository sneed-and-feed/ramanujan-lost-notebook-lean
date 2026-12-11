/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Core

/-!
# Rogers–Ramanujan Continued Fraction: Modular Equations (`rr_cf_modular`, Part 1)

Modular equations for `R(q)`: `LN_p365_eq10a`, `LN_p365_eq10b`, `LN_p365_eq10c`,
`LN_p056_qcf01`, `LN_p053_qcf01`, `LN_p205_qcf02`, `LN_p365_eq12`, `LN_p205_qcf01`,
and `LN_p365_eq13`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped ArithmeticFunction.sigma Polynomial

namespace LostNotebook

/-! ### Part 3: Modular Equations for `R(q)` (`rr_cf_modular`) -/

section RRModular

variable (R : Type*) [CommRing R]

private lemma ring_eq10_U {A : Type*} [CommRing A] (U t : A) :
    (U * (1 + t) ^ 2 - t * (1 - t) ^ 2) * (U * t * (1 - t) ^ 2 + (1 + t) ^ 2) =
      U * (1 + t - t ^ 2) * (1 - 4 * t - t ^ 2) ^ 2 -
        t * (1 - t ^ 2) ^ 2 * (1 - 11 * U - U ^ 2) := by
  ring

private lemma ring_eq10_V {A : Type*} [CommRing A] (V t : A) :
    (V * (1 - t) - t ^ 2 * (1 + t)) * (V * t ^ 2 * (1 + t) + (1 - t)) =
      V * (1 + t - t ^ 2) ^ 2 * (1 - 4 * t - t ^ 2) -
        t ^ 2 * (1 - t ^ 2) * (1 - 11 * V - V ^ 2) := by
  ring

private lemma ring_eq10b_of_k {A : Type*} [CommRing A] {U V k : A}
    (hU : U * (1 + k) ^ 2 = k * (1 - k) ^ 2)
    (hV : V * (1 - k) = k ^ 2 * (1 + k)) :
    (U * V ^ 2 * (U ^ 2 + V) + U ^ 2 - V + 10 * U * V * (U * V - U + V + 1)) *
        ((1 + k) ^ 6 * (1 - k) ^ 3) = 0 := by
  have h1 : (U * V ^ 2 * (U ^ 2 + V) + U ^ 2 - V + 10 * U * V * (U * V - U + V + 1)) *
        ((1 + k) ^ 6 * (1 - k) ^ 3) =
      (U * (1 + k) ^ 2) ^ 3 * (V * (1 - k)) ^ 2 * (1 - k) +
      (U * (1 + k) ^ 2) * (V * (1 - k)) ^ 3 * (1 + k) ^ 4 +
      (U * (1 + k) ^ 2) ^ 2 * (1 + k) ^ 2 * (1 - k) ^ 3 -
      (V * (1 - k)) * (1 + k) ^ 6 * (1 - k) ^ 2 +
      10 * (U * (1 + k) ^ 2) ^ 2 * (V * (1 - k)) ^ 2 * (1 + k) ^ 2 * (1 - k) -
      10 * (U * (1 + k) ^ 2) ^ 2 * (V * (1 - k)) * (1 + k) ^ 2 * (1 - k) ^ 2 +
      10 * (U * (1 + k) ^ 2) * (V * (1 - k)) ^ 2 * (1 + k) ^ 4 * (1 - k) +
      10 * (U * (1 + k) ^ 2) * (V * (1 - k)) * (1 + k) ^ 4 * (1 - k) ^ 2 := by ring
  rw [h1, hU, hV]
  ring

private lemma ring_p205_qcf02_fac {A : Type*} [CommRing A] (u up v : A) :
    up * (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) + u * (v - up ^ 2 + up * v ^ 2 * (v + up ^ 2)) =
      -(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) := by
  ring

private lemma ring_eq12_cb_fac {A : Type*} [CommRing A] (u up v : A) :
    (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) - (v - up ^ 2 + up * v ^ 2 * (v + up ^ 2)) =
      -(u + up) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3) := by
  ring

private lemma ring_eq12_cert {A : Type*} [CommRing A] {u up v : A}
    (hca : u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v = 0)
    (hcb : u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3 = 0) :
    u * up * (u - up) ^ 4 - u ^ 2 * up ^ 2 * (u - up) ^ 2 +
      (1 + u ^ 5 * up ^ 5) * (u - up) + 2 * u ^ 3 * up ^ 3 = 0 := by
  set C0 := -u ^ 6 * up ^ 4 + 2 * u ^ 5 * up ^ 5 - u ^ 4 * up ^ 6 + u ^ 4 * up -
      4 * u ^ 3 * up ^ 2 + 4 * u ^ 2 * up ^ 3 - u * up ^ 4 + 1
  set C1 := -u * up * (u - up) *
      (u ^ 4 * up - 3 * u ^ 3 * up ^ 2 + 3 * u ^ 2 * up ^ 3 - u * up ^ 4 + 1)
  set D0 := u ^ 2 * up ^ 2 *
      (u ^ 4 * up - 2 * u ^ 3 * up ^ 2 + 2 * u ^ 2 * up ^ 3 - u * up ^ 4 + 2)
  set D1 := u ^ 6 * up - 4 * u ^ 5 * up ^ 2 + 8 * u ^ 4 * up ^ 3 - 8 * u ^ 3 * up ^ 4 +
      4 * u ^ 2 * up ^ 5 + u ^ 2 - u * up ^ 6 + up ^ 2
  set D2 := u ^ 4 * up - 3 * u ^ 3 * up ^ 2 + 3 * u ^ 2 * up ^ 3 - u * up ^ 4 + 1
  have h : u * up * (u - up) ^ 4 - u ^ 2 * up ^ 2 * (u - up) ^ 2 +
      (1 + u ^ 5 * up ^ 5) * (u - up) + 2 * u ^ 3 * up ^ 3 =
      (C0 + C1 * v) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3) +
      (D0 + D1 * v + D2 * v ^ 2) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) := by
    dsimp [C0, C1, D0, D1, D2]
    ring
  rw [h, hca, hcb, mul_zero, mul_zero, add_zero]

private lemma ring_p205_qcf01_cert {A : Type*} [CommRing A] {u v w : A}
    (hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0)
    (hp2 : w - v ^ 2 - v * w ^ 2 * (w + v ^ 2) = 0) :
    (u * w + 1) * ((w - u ^ 2 * v) - u * w * (w + v ^ 2)) = 0 := by
  have h : (u * w + 1) * ((w - u ^ 2 * v) - u * w * (w + v ^ 2)) =
      (w ^ 3 + v + w ^ 2 * v ^ 2) * (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) +
      (1 - u ^ 3 * v - u * v ^ 2) * (w - v ^ 2 - v * w ^ 2 * (w + v ^ 2)) := by ring
  rw [h, hp1, hp2, mul_zero, mul_zero, add_zero]

private lemma ring_eq13_cert {A : Type*} [CommRing A] {u v w : A}
    (hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0)
    (ht1 : (w - u ^ 2 * v) - u * w * (w + v ^ 2) = 0) :
    u ^ 5 * w ^ 5 + u * w + (u ^ 5 + w ^ 5) * (u * w - 1) -
      5 * u ^ 2 * w ^ 2 * (u * w - 1) ^ 2 = 0 := by
  set A0 := -(u ^ 4 * w - u ^ 3 - u ^ 2 * w ^ 4 + 4 * u * w ^ 3 - w ^ 2)
  set A1 := -w * (u ^ 3 * w - u ^ 2 + w ^ 3)
  set B0 := -(u ^ 4 * w ^ 3 - 3 * u ^ 3 * w ^ 2 + 3 * u ^ 2 * w - u + w ^ 4)
  set B1 := u ^ 5 * w - u ^ 4 + 3 * u * w ^ 2 - w
  set B2 := u ^ 3 * w - u ^ 2 + w ^ 3
  have h : u ^ 5 * w ^ 5 + u * w + (u ^ 5 + w ^ 5) * (u * w - 1) -
      5 * u ^ 2 * w ^ 2 * (u * w - 1) ^ 2 =
      (A0 + A1 * v) * (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) +
      (B0 + B1 * v + B2 * v ^ 2) * ((w - u ^ 2 * v) - u * w * (w + v ^ 2)) := by
    dsimp [A0, A1, B0, B1, B2]
    ring
  rw [h, hp1, ht1, mul_zero, mul_zero, add_zero]

private lemma map_qPochhammerInf_negX {S : Type*} [CommRing S] (φ : ℤ →+* S) :
    PowerSeries.map φ (qPochhammerInf (-X : ℤ⟦X⟧) X) = qPochhammerInf (-X : S⟦X⟧) X := by
  have h1 := congrArg (PowerSeries.map φ) (eulerProd_mul_neg ℤ)
  rw [map_mul, map_eulerProd, map_eulerProdPow] at h1
  exact (isUnit_eulerProd S).mul_left_cancel (h1.trans (eulerProd_mul_neg S).symm)

/-- Level-5 theta identity `f(-q) f(-q¹⁰) (ψ(q)² - q ψ(q⁵)²) = f(-q²) f(-q⁵)³` in `ℤ⟦X⟧`,
derived directly from `LN_p237_id01_cleared` and `LN_p237_id03_cleared`. -/
private lemma psi_sq_sub_X_psi5_sq :
    eulerProd ℤ * eulerProdPow ℤ 10 *
        ((ramanujanPsi ℤ) ^ 2 - X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) =
      eulerProdPow ℤ 2 * (eulerProdPow ℤ 5) ^ 3 := by
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set f1 := eulerProd ℤ
  set fm := negSubst ℤ (eulerProd ℤ)
  set f2 := eulerProdPow ℤ 2
  set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5
  set fm5 := negSubst ℤ (eulerProdPow ℤ 5)
  set f10 := eulerProdPow ℤ 10
  set f20 := eulerProdPow ℤ 20
  set ψ2 := (ramanujanPsi ℤ).expand 2 (by decide)
  set ψ10 := (ramanujanPsi ℤ).expand 10 (by decide)
  have hsum : f2 * (G1 * Hm + Gm * H1) = 2 * ψ2 := by
    have hid1 := LN_p237_id01_cleared ℤ
    have hchi2 : (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4 = f2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanChi_mul_eulerProdPow_two ℤ)
      simpa only [map_mul, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
    have hpsi2 : f2 * ψ2 = f4 ^ 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2) :=
      (((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2).mul
        ((isUnit_eulerProdPow ℤ (k := 4) (by decide)).pow 2)
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2 *
            (f2 * (G1 * Hm + Gm * H1))
        = (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * (G1 * Hm + Gm * H1)) *
            (f4 ^ 2 * f2) := by ring
      _ = 2 * (f4 ^ 2 * f2) := by rw [hid1]
      _ = 2 * ((f2 * ψ2) * f2) := by rw [← hpsi2]
      _ = 2 * f2 ^ 2 * ψ2 := by ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4) ^ 2 * ψ2 := by rw [hchi2]
      _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2 * (2 * ψ2) := by ring
  have hdiff : f2 * (G1 * Hm - Gm * H1) = 2 * (X * ψ10) := LN_p237_id03_cleared ℤ
  have hprod4 : ((4 : ℤ) : ℤ⟦X⟧) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) =
      ((4 : ℤ) : ℤ⟦X⟧) * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by
    have hsq1 := congrArg (· ^ 2) hsum
    have hsq2 := congrArg (· ^ 2) hdiff
    have hsub : (f2 * (G1 * Hm + Gm * H1)) ^ 2 - (f2 * (G1 * Hm - Gm * H1)) ^ 2 =
        (2 * ψ2) ^ 2 - (2 * (X * ψ10)) ^ 2 := by rw [hsq1, hsq2]
    have hL : (f2 * (G1 * Hm + Gm * H1)) ^ 2 - (f2 * (G1 * Hm - Gm * H1)) ^ 2 =
        ((4 : ℤ) : ℤ⟦X⟧) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) := by norm_num; ring
    have hR : (2 * ψ2) ^ 2 - (2 * (X * ψ10)) ^ 2 =
        ((4 : ℤ) : ℤ⟦X⟧) * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by norm_num; ring
    rw [← hL, ← hR]; exact hsub
  have hprod := mul_intCast_cancel (by decide : (4 : ℤ) ≠ 0) hprod4
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
  have hGHm : Gm * Hm * fm = fm5 := by
    have h := congrArg (negSubst ℤ) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simpa only [map_mul] using h
  have hf1m : f1 * fm * f4 = f2 ^ 3 := eulerProd_mul_negSubst_eulerProd ℤ
  have hf5m : f5 * fm5 * f20 = f10 ^ 3 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
    have hfm5 : (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) = fm5 := by
      dsimp [fm5]
      rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      exact (negSubst_expand_odd ℤ (k := 5) (by decide) ⟨2, rfl⟩ (eulerProd ℤ)).symm
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 5) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), hfm5] using h
  have hexp2 : f2 * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) = f4 * f10 ^ 3 := by
    apply ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul_left_cancel
    calc f2 ^ 2 * (f2 * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2))
        = (f2 ^ 3) * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by ring
      _ = (f1 * fm * f4) * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by rw [← hf1m]
      _ = (f1 * fm * f4 * f20) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) := by rw [← hprod]
      _ = f2 ^ 2 * (f4 * ((G1 * H1 * f1) * (Gm * Hm * fm) * f20)) := by ring
      _ = f2 ^ 2 * (f4 * (f5 * fm5 * f20)) := by rw [hGH1, hGHm]
      _ = f2 ^ 2 * (f4 * f10 ^ 3) := by rw [hf5m]
  refine expand_injective (k := 2) (by decide) ?_
  have hψ10 : ((ramanujanPsi ℤ).expand 5 (by decide)).expand 2 (by decide) = ψ10 :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simpa only [map_mul, map_sub, map_pow, PowerSeries.expand_X, f1, f2, f4, f5, f10, f20, ψ2,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 2) (by decide), hψ10] using hexp2

/-- Level-5 theta identity `f(-q²) f(-q⁵) (φ(-q)² - φ(-q⁵)²) = -4 q f(-q) f(-q¹⁰)³` in `ℤ⟦X⟧`,
derived directly from `LN_p236_id02` and `LN_p236_id04_cleared`. -/
private lemma negPhi_sq_sub_negPhi5_sq :
    eulerProdPow ℤ 2 * eulerProdPow ℤ 5 *
        ((negSubst ℤ (ramanujanPhi ℤ)) ^ 2 -
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2) =
      -4 * X * eulerProd ℤ * (eulerProdPow ℤ 10) ^ 3 := by
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set G4 := G1.expand 4 (by decide)
  set H4 := H1.expand 4 (by decide)
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set f1 := eulerProd ℤ
  set fm := negSubst ℤ (eulerProd ℤ)
  set f2 := eulerProdPow ℤ 2
  set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5
  set fm5 := negSubst ℤ (eulerProdPow ℤ 5)
  set f10 := eulerProdPow ℤ 10
  set f20 := eulerProdPow ℤ 20
  have hphi_chi : (ramanujanChi ℤ) ^ 2 * f2 = ramanujanPhi ℤ := by
    have h := congrArg (negSubst ℤ) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    rw [map_mul, map_pow, negSubst_negSubst, eulerProdPow_eq_expand ℤ (k := 2) (by decide),
      negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide), negSubst_eulerProd_eq] at h
    apply (isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul_right_cancel
    calc (ramanujanChi ℤ) ^ 2 * f2 * f2 = (ramanujanChi ℤ * f2) ^ 2 := by ring
      _ = ramanujanPhi ℤ * f2 := h.symm
  have hsum : f2 * (G1 * G4 + X * (H1 * H4)) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, mul_comm, hphi_chi]
  have hdiff : f2 * (G1 * G4 - X * (H1 * H4)) = (ramanujanPhi ℤ).expand 5 (by decide) :=
    LN_p236_id04_cleared ℤ
  have hpos : (ramanujanPhi ℤ) ^ 2 - ((ramanujanPhi ℤ).expand 5 (by decide)) ^ 2 =
      4 * X * f2 ^ 2 * (G1 * H1) * (G4 * H4) := by
    have hsq1 := congrArg (· ^ 2) hsum
    have hsq2 := congrArg (· ^ 2) hdiff
    calc (ramanujanPhi ℤ) ^ 2 - ((ramanujanPhi ℤ).expand 5 (by decide)) ^ 2
        = (f2 * (G1 * G4 + X * (H1 * H4))) ^ 2 - (f2 * (G1 * G4 - X * (H1 * H4))) ^ 2 := by
            rw [hsq1, hsq2]
      _ = 4 * X * f2 ^ 2 * (G1 * H1) * (G4 * H4) := by ring
  have hneg := congrArg (negSubst ℤ) hpos
  have hf2n : negSubst ℤ f2 = f2 := by
    dsimp [f2]; rw [eulerProdPow_eq_expand ℤ (k := 2) (by decide),
      negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩]
  have hG4n : negSubst ℤ G4 = G4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
  have hH4n : negSubst ℤ H4 = H4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
  have hphi5n : negSubst ℤ ((ramanujanPhi ℤ).expand 5 (by decide)) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) :=
    negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _
  rw [map_sub, map_pow, map_pow, hphi5n, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_pow, map_ofNat, negSubst_X, hf2n, hG4n, hH4n] at hneg
  have hGHm : Gm * Hm * fm = fm5 := by
    have h := congrArg (negSubst ℤ) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simpa only [map_mul] using h
  have hGH4 : G4 * H4 * f4 = f20 := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simpa only [map_mul, expand_eulerProdPow ℤ (m := 5) (n := 4) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 4) (by decide)] using h
  have hf1m : f1 * fm * f4 = f2 ^ 3 := eulerProd_mul_negSubst_eulerProd ℤ
  have hf5m : f5 * fm5 * f20 = f10 ^ 3 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
    have hfm5 : (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) = fm5 := by
      dsimp [fm5]
      rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      exact (negSubst_expand_odd ℤ (k := 5) (by decide) ⟨2, rfl⟩ (eulerProd ℤ)).symm
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 5) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), hfm5] using h
  apply ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul_left_cancel
  calc f2 ^ 2 * (f2 * f5 * ((negSubst ℤ (ramanujanPhi ℤ)) ^ 2 -
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2))
      = (f2 ^ 3) * f5 * ((negSubst ℤ (ramanujanPhi ℤ)) ^ 2 -
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2) := by ring
    _ = (f1 * fm * f4) * f5 * (4 * -X * f2 ^ 2 * (Gm * Hm) * (G4 * H4)) := by rw [← hf1m, hneg]
    _ = f2 ^ 2 * (-4 * X * f1 * (f5 * (Gm * Hm * fm) * (G4 * H4 * f4))) := by ring
    _ = f2 ^ 2 * (-4 * X * f1 * (f5 * fm5 * f20)) := by rw [hGHm, hGH4]
    _ = f2 ^ 2 * (-4 * X * f1 * f10 ^ 3) := by rw [hf5m]

/-- Helper recursion: given `κ : ℤ⟦X⟧` with `κ.coeff 0 = 0`, constructs the unique `t : ℤ⟦X⟧`
satisfying `t = κ * (1 - t²)`. -/
private noncomputable def solveQuadKappaCoeff (κ : ℤ⟦X⟧) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
      κ.coeff (n + 1) -
        ∑ p ∈ (HasAntidiagonal.antidiagonal (n + 1)).attach,
          if h0 : p.1.1 = 0 then 0
          else
            κ.coeff p.1.1 *
              ∑ q ∈ (HasAntidiagonal.antidiagonal p.1.2).attach,
                have hp2 : p.1.2 < n + 1 := by
                  have := HasAntidiagonal.mem_antidiagonal.mp p.2; omega
                have hq1 : q.1.1 < n + 1 := by
                  have := HasAntidiagonal.mem_antidiagonal.mp q.2; omega
                have hq2 : q.1.2 < n + 1 := by
                  have := HasAntidiagonal.mem_antidiagonal.mp q.2; omega
                solveQuadKappaCoeff κ q.1.1 * solveQuadKappaCoeff κ q.1.2
termination_by n => n

private noncomputable def solveQuadKappa (κ : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk (solveQuadKappaCoeff κ)

private lemma solveQuadKappa_coeff_zero (κ : ℤ⟦X⟧) : (solveQuadKappa κ).coeff 0 = 0 := by
  simp [solveQuadKappa, solveQuadKappaCoeff]

private lemma solveQuadKappa_eq (κ : ℤ⟦X⟧) (hκ0 : κ.coeff 0 = 0) :
    solveQuadKappa κ = κ * (1 - (solveQuadKappa κ) ^ 2) := by
  ext n
  cases n with
  | zero =>
    rw [solveQuadKappa_coeff_zero, PowerSeries.coeff_mul]
    simp [HasAntidiagonal.antidiagonal_zero, hκ0]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul]
    simp only [solveQuadKappa, PowerSeries.coeff_mk]
    rw [solveQuadKappaCoeff.eq_def]
    dsimp only
    congr 1
    rw [← Finset.sum_attach (HasAntidiagonal.antidiagonal (n + 1))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h0 : p.1.1 = 0
    · simp [h0, hκ0]
    · simp only [h0, ↓reduceDIte, sq, PowerSeries.coeff_mul]
      congr 1
      rw [← Finset.sum_attach (HasAntidiagonal.antidiagonal p.1.2)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [PowerSeries.coeff_mk]

/-- Master `ℤ`-level theorem for Ramanujan's parameter `k = q R̃(q) R̃(q²)²` and degree-2 modular
relations: proves simultaneously `k / (1 - k²) = q (f(-q¹⁰)/f(-q⁵))⁵ (f(-q)/f(-q²))`,
`R(q)⁵ (1 + k)² = k (1 - k)²`, `R(q²)⁵ (1 - k) = k² (1 + k)`, `R̃(q²) (1 - k) = R̃(q)² (1 + k)`,
`(1 + k - k²) ψ(q⁵)² = R̃(q) R̃(q²)² ψ(q)²`, and
`(1 - k²) φ(-q)² = (1 - 4k - k²) φ(-q⁵)²`. -/
lemma rr_param_k_master_int :
    let R1 : ℤ⟦X⟧ := rogersCF ℤ
    let R2 : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
    let k : ℤ⟦X⟧ := X * R1 * R2 ^ 2
    let κ₁ : ℤ⟦X⟧ := (eulerProdPow ℤ 10 * PowerSeries.invOfUnit (eulerProdPow ℤ 5) 1) ^ 5 *
        (eulerProd ℤ * PowerSeries.invOfUnit (eulerProdPow ℤ 2) 1)
    let κ : ℤ⟦X⟧ := X * κ₁
    k = κ * (1 - k ^ 2) ∧
    X * R1 ^ 5 * (1 + k) ^ 2 = k * (1 - k) ^ 2 ∧
    X ^ 2 * R2 ^ 5 * (1 - k) = k ^ 2 * (1 + k) ∧
    R2 * (1 - k) = R1 ^ 2 * (1 + k) ∧
    (1 + k - k ^ 2) * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2 =
      R1 * R2 ^ 2 * (ramanujanPsi ℤ) ^ 2 ∧
    (1 - k ^ 2) * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 =
      (1 - 4 * k - k ^ 2) * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2 := by
  intro R1 R2 k κ₁ κ
  set f1 := eulerProd ℤ
  set f2 := eulerProdPow ℤ 2
  set f5 := eulerProdPow ℤ 5
  set f10 := eulerProdPow ℤ 10
  set ψ1 := ramanujanPsi ℤ
  set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set φm1 := negSubst ℤ (ramanujanPhi ℤ)
  set φm5 := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
  have hinv5 : PowerSeries.invOfUnit f5 1 * f5 = 1 :=
    PowerSeries.invOfUnit_mul f5 1 (by simp [f5])
  have hinv2 : PowerSeries.invOfUnit f2 1 * f2 = 1 :=
    PowerSeries.invOfUnit_mul f2 1 (by simp [f2])
  have hκ₁_mul : κ₁ * (f5 ^ 5 * f2) = f10 ^ 5 * f1 := by
    dsimp [κ₁]
    calc (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1) *
            (f5 ^ 5 * f2)
        = f10 ^ 5 * f1 * (PowerSeries.invOfUnit f5 1 * f5) ^ 5 *
            (PowerSeries.invOfUnit f2 1 * f2) := by ring
      _ = f10 ^ 5 * f1 := by rw [hinv5, hinv2, one_pow, mul_one, mul_one]
  have hκ₁0 : κ₁.constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff hκ₁_mul
    simp [f1, f2, f5, f10] at h
    exact h
  have hκ0 : κ.coeff 0 = 0 := by simp [κ]
  have hκ1 : κ.coeff 1 = 1 := by
    rw [show κ = X * κ₁ from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      hκ₁0]
  have hpsi1_f : f1 * ψ1 = f2 ^ 2 := ramanujanPsi_mul_eulerProd ℤ
  have hpsi5_f : f5 * ψ5 = f10 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
  have hphi1_f : φm1 * f2 = f1 ^ 2 := negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ
  have hphi5_f : φm5 * f10 = f5 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide),
      ← negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩] using h
  -- κ₁ * ψ1^2 = (1 + κ) * ψ5^2
  have hκ_psi : κ₁ * ψ1 ^ 2 = (1 + κ) * ψ5 ^ 2 := by
    have hu : IsUnit (f1 * f10 * f5 ^ 5 * f2) :=
      (((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (k := 10) (by decide))).mul
        ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 5)).mul
        (isUnit_eulerProdPow ℤ (k := 2) (by decide))
    apply hu.mul_left_cancel
    have hsub := psi_sq_sub_X_psi5_sq
    calc f1 * f10 * f5 ^ 5 * f2 * (κ₁ * ψ1 ^ 2)
        = (κ₁ * (f5 ^ 5 * f2)) * (f1 * f10 * (ψ1 ^ 2 - X * ψ5 ^ 2)) +
            f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by dsimp [κ]; ring
      _ = (f10 ^ 5 * f1) * (f2 * f5 ^ 3) + f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by
            rw [hκ₁_mul, hsub]
      _ = f1 * f10 * f5 ^ 3 * f2 * (f10 ^ 2) ^ 2 +
            f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by ring
      _ = f1 * f10 * f5 ^ 3 * f2 * (f5 * ψ5) ^ 2 +
            f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by rw [← hpsi5_f]
      _ = f1 * f10 * f5 ^ 5 * f2 * ((1 + κ) * ψ5 ^ 2) := by ring
  -- φm1^2 = (1 - 4 * κ) * φm5^2
  have hκ_phi : φm1 ^ 2 = (1 - 4 * κ) * φm5 ^ 2 := by
    have hu : IsUnit (f2 * f5 ^ 5 * f10 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul
        ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 5)).mul
        ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 2)
    apply hu.mul_left_cancel
    have hsub := negPhi_sq_sub_negPhi5_sq
    calc f2 * f5 ^ 5 * f10 ^ 2 * φm1 ^ 2
        = f5 ^ 4 * f10 ^ 2 * (f2 * f5 * (φm1 ^ 2 - φm5 ^ 2)) +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by ring
      _ = f5 ^ 4 * f10 ^ 2 * (-4 * X * f1 * f10 ^ 3) +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by rw [hsub]
      _ = -4 * X * (f10 ^ 5 * f1) * (f5 ^ 2) ^ 2 +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by ring
      _ = -4 * X * (κ₁ * (f5 ^ 5 * f2)) * (φm5 * f10) ^ 2 +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by rw [← hκ₁_mul, ← hphi5_f]
      _ = f2 * f5 ^ 5 * f10 ^ 2 * ((1 - 4 * κ) * φm5 ^ 2) := by dsimp [κ]; ring
  -- ψ1^2 * φm1^4 = f1^6 and ψ1^4 * φm1^2 = f2^6 (and similarly at q^5)
  have hf1_6 : ψ1 ^ 2 * φm1 ^ 4 = f1 ^ 6 := by
    apply (((isUnit_eulerProd ℤ).pow 2).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 4)).mul_left_cancel
    calc f1 ^ 2 * f2 ^ 4 * (ψ1 ^ 2 * φm1 ^ 4)
        = (f1 * ψ1) ^ 2 * (φm1 * f2) ^ 4 := by ring
      _ = (f2 ^ 2) ^ 2 * (f1 ^ 2) ^ 4 := by rw [hpsi1_f, hphi1_f]
      _ = f1 ^ 2 * f2 ^ 4 * f1 ^ 6 := by ring
  have hf5_6 : ψ5 ^ 2 * φm5 ^ 4 = f5 ^ 6 := by
    apply (((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 2).mul
      ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 4)).mul_left_cancel
    calc f5 ^ 2 * f10 ^ 4 * (ψ5 ^ 2 * φm5 ^ 4)
        = (f5 * ψ5) ^ 2 * (φm5 * f10) ^ 4 := by ring
      _ = (f10 ^ 2) ^ 2 * (f5 ^ 2) ^ 4 := by rw [hpsi5_f, hphi5_f]
      _ = f5 ^ 2 * f10 ^ 4 * f5 ^ 6 := by ring
  have hf2_6 : ψ1 ^ 4 * φm1 ^ 2 = f2 ^ 6 := by
    apply (((isUnit_eulerProd ℤ).pow 4).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2)).mul_left_cancel
    calc f1 ^ 4 * f2 ^ 2 * (ψ1 ^ 4 * φm1 ^ 2)
        = (f1 * ψ1) ^ 4 * (φm1 * f2) ^ 2 := by ring
      _ = (f2 ^ 2) ^ 4 * (f1 ^ 2) ^ 2 := by rw [hpsi1_f, hphi1_f]
      _ = f1 ^ 4 * f2 ^ 2 * f2 ^ 6 := by ring
  have hf10_6 : ψ5 ^ 4 * φm5 ^ 2 = f10 ^ 6 := by
    apply (((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 4).mul
      ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 2)).mul_left_cancel
    calc f5 ^ 4 * f10 ^ 2 * (ψ5 ^ 4 * φm5 ^ 2)
        = (f5 * ψ5) ^ 4 * (φm5 * f10) ^ 2 := by ring
      _ = (f10 ^ 2) ^ 4 * (f5 ^ 2) ^ 2 := by rw [hpsi5_f, hphi5_f]
      _ = f5 ^ 4 * f10 ^ 2 * f10 ^ 6 := by ring
  have hκ_f1 : κ₁ * f1 ^ 6 = (1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6 := by
    rw [← hf1_6, ← hf5_6]
    calc κ₁ * (ψ1 ^ 2 * φm1 ^ 4) = (κ₁ * ψ1 ^ 2) * (φm1 ^ 2) ^ 2 := by ring
      _ = ((1 + κ) * ψ5 ^ 2) * ((1 - 4 * κ) * φm5 ^ 2) ^ 2 := by rw [hκ_psi, hκ_phi]
      _ = (1 + κ) * (1 - 4 * κ) ^ 2 * (ψ5 ^ 2 * φm5 ^ 4) := by ring
  have hκ_f2 : κ₁ ^ 2 * f2 ^ 6 = (1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6 := by
    rw [← hf2_6, ← hf10_6]
    calc κ₁ ^ 2 * (ψ1 ^ 4 * φm1 ^ 2) = (κ₁ * ψ1 ^ 2) ^ 2 * φm1 ^ 2 := by ring
      _ = ((1 + κ) * ψ5 ^ 2) ^ 2 * ((1 - 4 * κ) * φm5 ^ 2) := by rw [hκ_psi, hκ_phi]
      _ = (1 + κ) ^ 2 * (1 - 4 * κ) * (ψ5 ^ 4 * φm5 ^ 2) := by ring
  -- Link with LN_p364_eq7b at q and q^2
  set U : ℤ⟦X⟧ := X * R1 ^ 5
  set V : ℤ⟦X⟧ := X ^ 2 * R2 ^ 5
  have h7bU : κ * (1 - 11 * U - U ^ 2) = U * (1 + κ) * (1 - 4 * κ) ^ 2 := by
    apply ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 6).mul_right_cancel
    have h7b := LN_p364_eq7b_cleared ℤ
    have h7b' : (1 - 11 * U - U ^ 2) * f5 ^ 6 = R1 ^ 5 * f1 ^ 6 := by
      have hU2 : U ^ 2 = X ^ 2 * R1 ^ 10 := by dsimp [U]; ring
      have h11 : 11 * U = 11 * X * R1 ^ 5 := by dsimp [U]; ring
      rwa [hU2, h11]
    calc κ * (1 - 11 * U - U ^ 2) * f5 ^ 6
        = X * κ₁ * ((1 - 11 * U - U ^ 2) * f5 ^ 6) := by dsimp [κ]; ring
      _ = X * κ₁ * (R1 ^ 5 * f1 ^ 6) := by rw [h7b']
      _ = U * (κ₁ * f1 ^ 6) := by dsimp [U]; ring
      _ = U * ((1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6) := by rw [hκ_f1]
      _ = U * (1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6 := by ring
  have h7bV : κ ^ 2 * (1 - 11 * V - V ^ 2) = V * (1 + κ) ^ 2 * (1 - 4 * κ) := by
    apply ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 6).mul_right_cancel
    have h7b2 := congrArg (PowerSeries.expand 2 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] at h7b2
    have h7b2' : (1 - 11 * V - V ^ 2) * f10 ^ 6 = R2 ^ 5 * f2 ^ 6 := by
      have hV2 : V ^ 2 = (X ^ 2) ^ 2 * R2 ^ 10 := by dsimp [V]; ring
      have h11 : 11 * V = 11 * X ^ 2 * R2 ^ 5 := by dsimp [V]; ring
      rwa [hV2, h11]
    calc κ ^ 2 * (1 - 11 * V - V ^ 2) * f10 ^ 6
        = X ^ 2 * κ₁ ^ 2 * ((1 - 11 * V - V ^ 2) * f10 ^ 6) := by dsimp [κ]; ring
      _ = X ^ 2 * κ₁ ^ 2 * (R2 ^ 5 * f2 ^ 6) := by rw [h7b2']
      _ = V * (κ₁ ^ 2 * f2 ^ 6) := by dsimp [V]; ring
      _ = V * ((1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6) := by rw [hκ_f2]
      _ = V * (1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6 := by ring
  -- Solve t = κ * (1 - t^2)
  set t : ℤ⟦X⟧ := solveQuadKappa κ
  have ht_eq : t = κ * (1 - t ^ 2) := solveQuadKappa_eq κ hκ0
  have ht0 : t.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact solveQuadKappa_coeff_zero κ
  have ht1_c : t.coeff 1 = 1 := by
    have h := congrArg (PowerSeries.coeff 1) ht_eq
    rw [mul_sub, mul_one, map_sub, hκ1, PowerSeries.coeff_mul] at h
    have h0' : ∑ p ∈ HasAntidiagonal.antidiagonal 1, κ.coeff p.1 * (t ^ 2).coeff p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases p with ⟨a, b⟩
      rcases a with _ | a
      · simp [hκ0]
      · have hb : b = 0 := by omega
        subst hb
        simp [sq, PowerSeries.coeff_mul, HasAntidiagonal.antidiagonal_zero, ht0]
    rw [h0', sub_zero] at h
    exact h
  have h1t2 : (1 - t ^ 2).constantCoeff = 1 := by simp [ht0]
  have hUt : U * (1 + t) ^ 2 = t * (1 - t) ^ 2 := by
    have hmul : (U * (1 + t) ^ 2 - t * (1 - t) ^ 2) * (U * t * (1 - t) ^ 2 + (1 + t) ^ 2) = 0 := by
      rw [ring_eq10_U U t]
      have h := congrArg (· * (1 - t ^ 2) ^ 3) h7bU
      have hL : κ * (1 - 11 * U - U ^ 2) * (1 - t ^ 2) ^ 3 =
          (κ * (1 - t ^ 2)) * (1 - t ^ 2) ^ 2 * (1 - 11 * U - U ^ 2) := by ring
      have hR : U * (1 + κ) * (1 - 4 * κ) ^ 2 * (1 - t ^ 2) ^ 3 =
          U * ((1 - t ^ 2) + κ * (1 - t ^ 2)) * ((1 - t ^ 2) - 4 * (κ * (1 - t ^ 2))) ^ 2 := by ring
      rw [hL, hR, ← ht_eq] at h
      have hR2 : U * (1 - t ^ 2 + t) * (1 - t ^ 2 - 4 * t) ^ 2 =
          U * (1 + t - t ^ 2) * (1 - 4 * t - t ^ 2) ^ 2 := by ring
      rw [hR2] at h
      exact sub_eq_zero.mpr h.symm
    have hu : IsUnit (U * t * (1 - t) ^ 2 + (1 + t) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [U, ht0]
    exact sub_eq_zero.mp (hu.mul_right_cancel (by simpa using hmul))
  have hVt : V * (1 - t) = t ^ 2 * (1 + t) := by
    have hmul : (V * (1 - t) - t ^ 2 * (1 + t)) * (V * t ^ 2 * (1 + t) + (1 - t)) = 0 := by
      rw [ring_eq10_V V t]
      have h := congrArg (· * (1 - t ^ 2) ^ 3) h7bV
      have hL : κ ^ 2 * (1 - 11 * V - V ^ 2) * (1 - t ^ 2) ^ 3 =
          (κ * (1 - t ^ 2)) ^ 2 * (1 - t ^ 2) * (1 - 11 * V - V ^ 2) := by ring
      have hR : V * (1 + κ) ^ 2 * (1 - 4 * κ) * (1 - t ^ 2) ^ 3 =
          V * ((1 - t ^ 2) + κ * (1 - t ^ 2)) ^ 2 * ((1 - t ^ 2) - 4 * (κ * (1 - t ^ 2))) := by ring
      rw [hL, hR, ← ht_eq] at h
      have hR2 : V * (1 - t ^ 2 + t) ^ 2 * (1 - t ^ 2 - 4 * t) =
          V * (1 + t - t ^ 2) ^ 2 * (1 - 4 * t - t ^ 2) := by ring
      rw [hR2] at h
      exact sub_eq_zero.mpr h.symm
    have hu : IsUnit (V * t ^ 2 * (1 + t) + (1 - t)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [V, ht0]
    exact sub_eq_zero.mp (hu.mul_right_cancel (by simpa using hmul))
  -- Prove t = k by 5th root!
  have hUV2 : U * V ^ 2 = t ^ 5 := by
    have hu : IsUnit ((1 + t) ^ 2 * (1 - t) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [ht0]
    apply hu.mul_right_cancel
    calc U * V ^ 2 * ((1 + t) ^ 2 * (1 - t) ^ 2)
        = (U * (1 + t) ^ 2) * (V * (1 - t)) ^ 2 := by ring
      _ = (t * (1 - t) ^ 2) * (t ^ 2 * (1 + t)) ^ 2 := by rw [hUt, hVt]
      _ = t ^ 5 * ((1 + t) ^ 2 * (1 - t) ^ 2) := by ring
  set t₁ : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ t.coeff (n + 1)
  have ht_X : t = X * t₁ := by
    ext n
    cases n with
    | zero => simp [t, solveQuadKappa_coeff_zero]
    | succ n => simp [t₁, PowerSeries.coeff_succ_X_mul]
  have ht₁0 : t₁.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [t₁] using ht1_c
  have ht₁_eq : R1 * R2 ^ 2 = t₁ := by
    have hpow : (R1 * R2 ^ 2) ^ 5 = t₁ ^ 5 := by
      refine mul_X_pow_cancel (k := 5) ?_
      calc X ^ 5 * (R1 * R2 ^ 2) ^ 5 = U * V ^ 2 := by dsimp [U, V]; ring
        _ = t ^ 5 := hUV2
        _ = X ^ 5 * t₁ ^ 5 := by rw [ht_X]; ring
    have hR120 : (R1 * R2 ^ 2).constantCoeff = 1 := by simp [R1, R2]
    exact eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (5 : ℕ) ≠ 0) hR120 ht₁0 hpow
  have htk : t = k := by
    rw [ht_X, ← ht₁_eq]; dsimp [k]; ring
  rw [htk] at ht_eq hUt hVt
  -- Prove R2 * (1 - k) = R1^2 * (1 + k) by 5th root!
  have hVU2 : R2 * (1 - k) = R1 ^ 2 * (1 + k) := by
    have hpow : (R2 * (1 - k)) ^ 5 = (R1 ^ 2 * (1 + k)) ^ 5 := by
      have hu : IsUnit ((R1 * R2 ^ 2) ^ 2) :=
        ((isUnit_rogersCF ℤ).mul (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 2)).pow 2
      apply hu.mul_left_cancel
      refine mul_X_pow_cancel (k := 4) ?_
      calc X ^ 4 * ((R1 * R2 ^ 2) ^ 2 * (R2 * (1 - k)) ^ 5)
          = k ^ 2 * (V * (1 - k)) * (1 - k) ^ 4 := by dsimp [k, V]; ring
        _ = k ^ 2 * (k ^ 2 * (1 + k)) * (1 - k) ^ 4 := by rw [hVt]
        _ = (k * (1 - k) ^ 2) ^ 2 * (k ^ 2 * (1 + k)) := by ring
        _ = (U * (1 + k) ^ 2) ^ 2 * (k ^ 2 * (1 + k)) := by rw [← hUt]
        _ = X ^ 4 * ((R1 * R2 ^ 2) ^ 2 * (R1 ^ 2 * (1 + k)) ^ 5) := by dsimp [U, k]; ring
    have hk0 : k.constantCoeff = 0 := by simp [k]
    exact eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (5 : ℕ) ≠ 0)
      (by simp [R2, hk0]) (by simp [R1, hk0]) hpow
  have hpsi_k : (1 + k - k ^ 2) * ψ5 ^ 2 = R1 * R2 ^ 2 * ψ1 ^ 2 := by
    have hκ₁_k : κ₁ * (1 - k ^ 2) = R1 * R2 ^ 2 := by
      refine mul_X_cancel ?_
      calc X * (κ₁ * (1 - k ^ 2)) = κ * (1 - k ^ 2) := by dsimp [κ]; ring
        _ = k := ht_eq.symm
        _ = X * (R1 * R2 ^ 2) := by dsimp [k]; ring
    have hu : IsUnit (1 - k ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [k]
    apply hu.mul_left_cancel
    calc (1 - k ^ 2) * ((1 + k - k ^ 2) * ψ5 ^ 2)
        = (1 - k ^ 2) * (((1 - k ^ 2) + κ * (1 - k ^ 2)) * ψ5 ^ 2) := by rw [← ht_eq]; ring
      _ = (1 - k ^ 2) ^ 2 * ((1 + κ) * ψ5 ^ 2) := by ring
      _ = (1 - k ^ 2) ^ 2 * (κ₁ * ψ1 ^ 2) := by rw [← hκ_psi]
      _ = (1 - k ^ 2) * ((κ₁ * (1 - k ^ 2)) * ψ1 ^ 2) := by ring
      _ = (1 - k ^ 2) * (R1 * R2 ^ 2 * ψ1 ^ 2) := by rw [hκ₁_k]
  have hphi_k : (1 - k ^ 2) * φm1 ^ 2 = (1 - 4 * k - k ^ 2) * φm5 ^ 2 := by
    calc (1 - k ^ 2) * φm1 ^ 2 = (1 - k ^ 2) * ((1 - 4 * κ) * φm5 ^ 2) := by rw [hκ_phi]
      _ = ((1 - k ^ 2) - 4 * (κ * (1 - k ^ 2))) * φm5 ^ 2 := by ring
      _ = ((1 - k ^ 2) - 4 * k) * φm5 ^ 2 := by rw [← ht_eq]
      _ = (1 - 4 * k - k ^ 2) * φm5 ^ 2 := by ring
  exact ⟨ht_eq, hUt, hVt, hVU2, hpsi_k, hphi_k⟩

/-- Catalog ID: LN_p365_eq10a
**Flagship Degree-2 Modular Equation Relating `R(q)` and `R(q²)`** (Book p. 365, eq. (10)(a),
cleared form over any commutative ring `R`):
`R̃(q²) - R̃(q)² = q R̃(q) R̃(q²)² * (R̃(q²) + R̃(q)²)`, equivalently `(v - u²)/(v + u²) = u v²`
for `u = R(q), v = R(q²)`. -/
theorem LN_p365_eq10a_cleared :
    (rogersCF R).expand 2 (by decide) - (rogersCF R) ^ 2 =
      X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2 *
        ((rogersCF R).expand 2 (by decide) + (rogersCF R) ^ 2) := by
  suffices hZ : (rogersCF ℤ).expand 2 (by decide) - (rogersCF ℤ) ^ 2 =
      X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2 *
        ((rogersCF ℤ).expand 2 (by decide) + (rogersCF ℤ) ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_rogersCF] using h
  have h := rr_param_k_master_int.2.2.2.1
  linear_combination h

/-- Catalog ID: LN_p365_eq10a
Field-division form of `(v - u²) / (v + u²) = u v²` over any field `K` with `2 ≠ 0`
(characteristic `≠ 2`, so `R̃(q²) + R̃(q)²` has constant term `2 ≠ 0` and is a unit in `K⟦X⟧`). -/
theorem LN_p365_eq10a {K : Type*} [Field K] [CharZero K] :
    ((rogersCF K).expand 2 (by decide) - (rogersCF K) ^ 2) *
      ((rogersCF K).expand 2 (by decide) + (rogersCF K) ^ 2)⁻¹ =
      X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 := by
  have hu : IsUnit ((rogersCF K).expand 2 (by decide) + (rogersCF K) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : ((rogersCF K).expand 2 (by decide) + (rogersCF K) ^ 2).constantCoeff = (2 : K) := by
      simp; norm_num
    rw [h0]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact (eq_mul_inv_of_mul_eq hu (LN_p365_eq10a_cleared K).symm).symm

/-- Catalog ID: LN_p365_eq10c
**Rational `k`-Parametrization of `R(q)⁵`** (Book p. 365, eq. (10)(c) & pp. 53, 56, cleared form
over any commutative ring `R`, where `k = R(q) R(q²)² = q R̃(q) R̃(q²)²`):
`q R̃(q)⁵ * (1 + k)² = k * (1 - k)²`. -/
theorem LN_p365_eq10c_cleared :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    X * (rogersCF R) ^ 5 * (1 + k) ^ 2 = k * (1 - k) ^ 2 := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      X * (rogersCF ℤ) ^ 5 * (1 + kZ) ^ 2 = kZ * (1 - kZ) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_expand,
      map_rogersCF] using h
  exact rr_param_k_master_int.2.1

/-- Catalog ID: LN_p365_eq10c
Field-division form `R(q)⁵ = k ((1 - k) / (1 + k))²` over any field `K`. -/
theorem LN_p365_eq10c {K : Type*} [Field K] :
    let k : K⟦X⟧ := X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2
    X * (rogersCF K) ^ 5 = k * ((1 - k) * (1 + k)⁻¹) ^ 2 := by
  intro k
  have hk0 : k.constantCoeff = 0 := by simp [k]
  have hu : IsUnit ((1 + k) ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  have h1 : X * (rogersCF K) ^ 5 = k * (1 - k) ^ 2 * ((1 + k) ^ 2)⁻¹ :=
    eq_mul_inv_of_mul_eq hu (LN_p365_eq10c_cleared K)
  have hinv2 : ((1 + k) ^ 2)⁻¹ = ((1 + k)⁻¹) ^ 2 := by
    apply hu.mul_left_cancel
    have h1k : (1 + k) * (1 + k)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hk0])
    have h2k : (1 + k) ^ 2 * ((1 + k) ^ 2)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [hk0])
    rw [h2k]
    symm
    calc (1 + k) ^ 2 * ((1 + k)⁻¹) ^ 2 = ((1 + k) * (1 + k)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h1k, one_pow]
  rw [h1, hinv2]
  ring

/-- Auxiliary `k`-parametrization of `V = R(q²)⁵` over any commutative ring `R`:
`q² R̃(q²)⁵ * (1 - k) = k² * (1 + k)`. -/
theorem rogersCF_expand_two_pow_five_eq_k :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    X ^ 2 * ((rogersCF R).expand 2 (by decide)) ^ 5 * (1 - k) = k ^ 2 * (1 + k) := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      X ^ 2 * ((rogersCF ℤ).expand 2 (by decide)) ^ 5 * (1 - kZ) = kZ ^ 2 * (1 + kZ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_expand,
      map_rogersCF] using h
  exact rr_param_k_master_int.2.2.1

/-- Catalog ID: LN_p365_eq10b
**Quintic-Power Degree-2 Modular Equation** (Book p. 365, eq. (10)(b)) over any commutative ring `R`:
with `U = R(q)⁵ = q R̃(q)⁵` and `V = R(q²)⁵ = q² R̃(q²)⁵`,
`U V² (U² + V) + U² - V + 10 U V (U V - U + V + 1) = 0`. -/
theorem LN_p365_eq10b :
    let U : R⟦X⟧ := X * (rogersCF R) ^ 5
    let V : R⟦X⟧ := X ^ 2 * ((rogersCF R).expand 2 (by decide)) ^ 5
    U * V ^ 2 * (U ^ 2 + V) + U ^ 2 - V + 10 * U * V * (U * V - U + V + 1) = 0 := by
  intro U V
  set k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
  have hU : U * (1 + k) ^ 2 = k * (1 - k) ^ 2 := LN_p365_eq10c_cleared R
  have hV : V * (1 - k) = k ^ 2 * (1 + k) := rogersCF_expand_two_pow_five_eq_k R
  have hmul := ring_eq10b_of_k hU hV
  have hk0 : k.constantCoeff = 0 := by simp [k]
  have hu : IsUnit ((1 + k) ^ 6 * (1 - k) ^ 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  exact hu.mul_right_cancel (by simpa using hmul)

/-- Catalog ID: LN_p056_qcf01
**Level-5 Theta Identity for `k = R(q) R(q²)²`** (Book p. 56, line 5, cleared form over any
commutative ring `R`):
`(1 + k - k²) * ψ(q⁵)² = R̃(q) R̃(q²)² * ψ(q)²`, equivalently `1/k - k + 1 = ψ(q)² / (q ψ(q⁵)²)`. -/
theorem LN_p056_qcf01_cleared :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    (1 + k - k ^ 2) * ((ramanujanPsi R).expand 5 (by decide)) ^ 2 =
      rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2 * (ramanujanPsi R) ^ 2 := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      (1 + kZ - kZ ^ 2) * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2 =
        rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2 * (ramanujanPsi ℤ) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_expand,
      map_rogersCF, map_ramanujanPsi] using h
  exact rr_param_k_master_int.2.2.2.2.1

/-- Catalog ID: LN_p056_qcf01
Field-division form of `1/k - k + 1 = ψ(q)² / (q ψ(q⁵)²)` (multiplied by `q`) over any field `K`:
`(1 + k - k²) * (R̃(q) R̃(q²)²)⁻¹ = ψ(q)² * (ψ(q⁵)²)⁻¹`. -/
theorem LN_p056_qcf01 {K : Type*} [Field K] :
    let k : K⟦X⟧ := X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2
    (1 + k - k ^ 2) * (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹ =
      (ramanujanPsi K) ^ 2 * (((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹ := by
  intro k
  have hu1 : IsUnit (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2) :=
    (isUnit_rogersCF K).mul (((isUnit_expand_iff K (by decide)).mpr (isUnit_rogersCF K)).pow 2)
  have hu2 : IsUnit (((ramanujanPsi K).expand 5 (by decide)) ^ 2) :=
    ((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K)).pow 2
  apply (hu1.mul hu2).mul_right_cancel
  have hi1 : (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2) *
      (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hi2 : ((ramanujanPsi K).expand 5 (by decide)) ^ 2 *
      (((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h := LN_p056_qcf01_cleared K
  calc (1 + k - k ^ 2) * (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹ *
          (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 *
            ((ramanujanPsi K).expand 5 (by decide)) ^ 2)
      = ((1 + k - k ^ 2) * ((ramanujanPsi K).expand 5 (by decide)) ^ 2) *
          ((rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2) *
            (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹) := by ring
    _ = (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 * (ramanujanPsi K) ^ 2) * 1 := by
          rw [h, hi1]
    _ = (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 * (ramanujanPsi K) ^ 2) *
          (((ramanujanPsi K).expand 5 (by decide)) ^ 2 *
            (((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹) := by rw [hi2]
    _ = _ := by ring

/-- Catalog ID: LN_p053_qcf01
**Level-5 Rational `k`-Identity for `q (-q; q)_∞²⁴`** (Book p. 53, cleared form over any
commutative ring `R`, where `k = R(q) R(q²)² = q R̃(q) R̃(q²)²`):
`k * (1 + k - k²)⁵ = q * (-q; q)_∞²⁴ * (1 - k²) * (1 - 4 k - k²)⁵`. -/
theorem LN_p053_qcf01_cleared :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    k * (1 + k - k ^ 2) ^ 5 =
      X * (qPochhammerInf (-X : R⟦X⟧) X) ^ 24 * (1 - k ^ 2) * (1 - 4 * k - k ^ 2) ^ 5 := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      kZ * (1 + kZ - kZ ^ 2) ^ 5 =
        X * (qPochhammerInf (-X : ℤ⟦X⟧) X) ^ 24 * (1 - kZ ^ 2) * (1 - 4 * kZ - kZ ^ 2) ^ 5 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_expand, map_rogersCF, map_qPochhammerInf_negX] using h
  set R1 := rogersCF ℤ
  set R2 := (rogersCF ℤ).expand 2 (by decide)
  set kZ : ℤ⟦X⟧ := X * R1 * R2 ^ 2
  set f1 := eulerProd ℤ
  set f2 := eulerProdPow ℤ 2
  set f5 := eulerProdPow ℤ 5
  set f10 := eulerProdPow ℤ 10
  set E := qPochhammerInf (-X : ℤ⟦X⟧) X
  set E5 := E.expand 5 (by decide)
  set ψ1 := ramanujanPsi ℤ
  set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set φm1 := negSubst ℤ (ramanujanPhi ℤ)
  set φm5 := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
  have hE1 : f1 * E = f2 := eulerProd_mul_neg ℤ
  have hE5 : f5 * E5 = f10 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_neg ℤ)
    simpa only [map_mul, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
  have hmaster := rr_param_k_master_int
  have hk_κ : kZ * E = X * E5 ^ 5 * (1 - kZ ^ 2) := by
    have h1 : kZ = X * ((f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)) *
        (1 - kZ ^ 2) := hmaster.1
    have hinv5 : PowerSeries.invOfUnit f5 1 * f5 = 1 :=
      PowerSeries.invOfUnit_mul f5 1 (by simp [f5])
    have hinv2 : PowerSeries.invOfUnit f2 1 * f2 = 1 :=
      PowerSeries.invOfUnit_mul f2 1 (by simp [f2])
    have hu : IsUnit (f5 ^ 5 * f1) :=
      ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 5).mul (isUnit_eulerProd ℤ)
    apply hu.mul_right_cancel
    calc kZ * E * (f5 ^ 5 * f1)
        = kZ * (f1 * E) * f5 ^ 5 := by ring
      _ = kZ * f2 * f5 ^ 5 := by rw [hE1]
      _ = (X * ((f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)) *
            (1 - kZ ^ 2)) * f2 * f5 ^ 5 := by conv_lhs => rw [h1]
      _ = X * f10 ^ 5 * f1 * (1 - kZ ^ 2) * (PowerSeries.invOfUnit f5 1 * f5) ^ 5 *
            (PowerSeries.invOfUnit f2 1 * f2) := by ring
      _ = X * (f5 * E5) ^ 5 * f1 * (1 - kZ ^ 2) := by
            rw [hinv5, hinv2, one_pow, mul_one, mul_one, ← hE5]
      _ = X * E5 ^ 5 * (1 - kZ ^ 2) * (f5 ^ 5 * f1) := by ring
  -- ψ1^2 = E^6 * φm1^2 and ψ5^2 = E5^6 * φm5^2
  have hψφ1 : ψ1 ^ 2 = E ^ 6 * φm1 ^ 2 := by
    have hpsi1_f : f1 * ψ1 = f2 ^ 2 := ramanujanPsi_mul_eulerProd ℤ
    have hphi1_f : φm1 * f2 = f1 ^ 2 := negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ
    apply (((isUnit_eulerProd ℤ).pow 2).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2)).mul_left_cancel
    calc f1 ^ 2 * f2 ^ 2 * ψ1 ^ 2 = (f1 * ψ1) ^ 2 * f2 ^ 2 := by ring
      _ = (f2 ^ 2) ^ 2 * f2 ^ 2 := by rw [hpsi1_f]
      _ = f2 ^ 6 := by ring
      _ = (f1 * E) ^ 6 := by rw [← hE1]
      _ = E ^ 6 * (f1 ^ 2) ^ 2 * f1 ^ 2 := by ring
      _ = E ^ 6 * (φm1 * f2) ^ 2 * f1 ^ 2 := by rw [← hphi1_f]
      _ = f1 ^ 2 * f2 ^ 2 * (E ^ 6 * φm1 ^ 2) := by ring
  have hψφ5 : ψ5 ^ 2 = E5 ^ 6 * φm5 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hψφ1
    simpa only [map_mul, map_pow, ← negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩] using h
  -- Combine: (1 + k - k^2) * E5 = E^5 * (1 - 4 k - k^2)
  have hratio : (1 + kZ - kZ ^ 2) * E5 = E ^ 5 * (1 - 4 * kZ - kZ ^ 2) := by
    have hpsi_k : (1 + kZ - kZ ^ 2) * ψ5 ^ 2 = R1 * R2 ^ 2 * ψ1 ^ 2 := hmaster.2.2.2.2.1
    have hphi_k : (1 - kZ ^ 2) * φm1 ^ 2 = (1 - 4 * kZ - kZ ^ 2) * φm5 ^ 2 := hmaster.2.2.2.2.2
    have hE0 : E.constantCoeff = 1 := by
      have h := congrArg PowerSeries.constantCoeff hE1
      simp [f1, f2] at h
      exact h
    have hE5u : IsUnit (E5 ^ 5) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [E5, hE0]
    have hφ5u : IsUnit (φm5 ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ))).pow 2
    have h1k2u : IsUnit (1 - kZ ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [kZ]
    apply ((hE5u.mul hφ5u).mul h1k2u).mul_right_cancel
    refine mul_X_cancel ?_
    calc X * ((1 + kZ - kZ ^ 2) * E5 * (E5 ^ 5 * φm5 ^ 2 * (1 - kZ ^ 2)))
        = (1 - kZ ^ 2) * X * ((1 + kZ - kZ ^ 2) * (E5 ^ 6 * φm5 ^ 2)) := by ring
      _ = (1 - kZ ^ 2) * X * ((1 + kZ - kZ ^ 2) * ψ5 ^ 2) := by rw [← hψφ5]
      _ = (1 - kZ ^ 2) * X * (R1 * R2 ^ 2 * ψ1 ^ 2) := by rw [hpsi_k]
      _ = kZ * ((1 - kZ ^ 2) * (E ^ 6 * φm1 ^ 2)) := by rw [hψφ1]; dsimp [kZ]; ring
      _ = (kZ * E) * E ^ 5 * ((1 - kZ ^ 2) * φm1 ^ 2) := by ring
      _ = (X * E5 ^ 5 * (1 - kZ ^ 2)) * E ^ 5 * ((1 - 4 * kZ - kZ ^ 2) * φm5 ^ 2) := by
            rw [hk_κ, hphi_k]
      _ = X * (E ^ 5 * (1 - 4 * kZ - kZ ^ 2) * (E5 ^ 5 * φm5 ^ 2 * (1 - kZ ^ 2))) := by ring
  -- Raise hratio to 5th power and multiply by hk_κ!
  have hE0 : E.constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff hE1
    simp [f1, f2] at h
    exact h
  have hEu : IsUnit E := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hE0]; exact isUnit_one
  have hE5u : IsUnit (E5 ^ 5) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [E5, hE0]
  apply (hEu.mul hE5u).mul_right_cancel
  calc kZ * (1 + kZ - kZ ^ 2) ^ 5 * (E * E5 ^ 5)
      = (kZ * E) * ((1 + kZ - kZ ^ 2) * E5) ^ 5 := by ring
    _ = (X * E5 ^ 5 * (1 - kZ ^ 2)) * (E ^ 5 * (1 - 4 * kZ - kZ ^ 2)) ^ 5 := by
          rw [hk_κ, hratio]
    _ = X * E ^ 24 * (1 - kZ ^ 2) * (1 - 4 * kZ - kZ ^ 2) ^ 5 * (E * E5 ^ 5) := by ring

/-- Catalog ID: LN_p053_qcf01
Field-division form `(k / (1 - k²)) * ((1 + k - k²) / (1 - 4 k - k²))⁵ = q (-q; q)_∞²⁴` over any
field `K`. -/
theorem LN_p053_qcf01 {K : Type*} [Field K] :
    let k : K⟦X⟧ := X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2
    k * (1 - k ^ 2)⁻¹ * ((1 + k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹) ^ 5 =
      X * (qPochhammerInf (-X : K⟦X⟧) X) ^ 24 := by
  intro k
  have hk0 : k.constantCoeff = 0 := by simp [k]
  have hu1 : IsUnit (1 - k ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  have hu2 : IsUnit ((1 - 4 * k - k ^ 2) ^ 5) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  apply (hu1.mul hu2).mul_right_cancel
  have hi1 : (1 - k ^ 2) * (1 - k ^ 2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hk0])
  have hi2 : (1 - 4 * k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hk0])
  have h := LN_p053_qcf01_cleared K
  calc k * (1 - k ^ 2)⁻¹ * ((1 + k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹) ^ 5 *
          ((1 - k ^ 2) * (1 - 4 * k - k ^ 2) ^ 5)
      = (k * (1 + k - k ^ 2) ^ 5) * ((1 - k ^ 2) * (1 - k ^ 2)⁻¹) *
          ((1 - 4 * k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹) ^ 5 := by ring
    _ = X * (qPochhammerInf (-X : K⟦X⟧) X) ^ 24 * (1 - k ^ 2) * (1 - 4 * k - k ^ 2) ^ 5 *
          1 * 1 ^ 5 := by rw [h, hi1, hi2]
    _ = _ := by ring

/-- Helper: `LN_p365_eq10a` in `q ↦ q⁵` variables `u = X R̃(q⁵)`, `v = X² R̃(q¹⁰)` over `ℤ⟦X⟧`. -/
lemma p12_expand5_int :
    let u : ℤ⟦X⟧ := X * (rogersCF ℤ).expand 5 (by decide)
    let v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
    v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := by
  intro u v
  have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p365_eq10a_cleared ℤ)
  have h10 : ((rogersCF ℤ).expand 2 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h10] at h
  have hmul := congrArg (X ^ 2 * ·) h
  dsimp [u, v]
  linear_combination hmul

/-- Helper: `LN_p365_eq10a` under `q ↦ -q` in `q ↦ q⁵` variables `up = X R̃(-q⁵)`, `v = X² R̃(q¹⁰)`. -/
private lemma p12_neg_expand5_int :
    let up : ℤ⟦X⟧ := X * (negSubst ℤ (rogersCF ℤ)).expand 5 (by decide)
    let v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
    v - up ^ 2 + up * v ^ 2 * (v + up ^ 2) = 0 := by
  intro up v
  have h := congrArg (negSubst ℤ) p12_expand5_int
  have h5 : negSubst ℤ ((rogersCF ℤ).expand 5 (by decide)) =
      (negSubst ℤ (rogersCF ℤ)).expand 5 (by decide) :=
    negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _
  have h10 : negSubst ℤ ((rogersCF ℤ).expand 10 (by decide)) =
      (rogersCF ℤ).expand 10 (by decide) :=
    negSubst_expand_even ℤ (by decide) ⟨5, rfl⟩ _
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, negSubst_X, h5, h10] at h
  dsimp [up, v]
  linear_combination h

/-- Catalog ID: LN_p205_qcf02
**Three-Variable Alternating-Sign Modular Relation** (Book p. 205, bottom right) over any
commutative ring `R`: with `R₁ = R̃(q)`, `R₋ = R̃(-q)`, `R₂ = R̃(q²)` (so `u = q^{1/5} R₁`,
`u' = S(q) = -R(-q) = q^{1/5} R₋`, `v = q^{2/5} R₂`),
`R₁ R₋ - R₂ = q R₁ R₋ R₂² (R₋ - R₁)`, equivalently `(u u' - v)/(u' - u) = u u' v²`. -/
theorem LN_p205_qcf02 :
    rogersCF R * negSubst R (rogersCF R) - (rogersCF R).expand 2 (by decide) =
      X * rogersCF R * negSubst R (rogersCF R) * ((rogersCF R).expand 2 (by decide)) ^ 2 *
        (negSubst R (rogersCF R) - rogersCF R) := by
  suffices hZ : rogersCF ℤ * negSubst ℤ (rogersCF ℤ) - (rogersCF ℤ).expand 2 (by decide) =
      X * rogersCF ℤ * negSubst ℤ (rogersCF ℤ) * ((rogersCF ℤ).expand 2 (by decide)) ^ 2 *
        (negSubst ℤ (rogersCF ℤ) - rogersCF ℤ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
      map_rogersCF] using h
  set R1 := rogersCF ℤ
  set Rm := negSubst ℤ (rogersCF ℤ)
  set R2 := (rogersCF ℤ).expand 2 (by decide)
  set u : ℤ⟦X⟧ := X * R1.expand 5 (by decide)
  set up : ℤ⟦X⟧ := X * Rm.expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  have he1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have he2 : v - up ^ 2 + up * v ^ 2 * (v + up ^ 2) = 0 := p12_neg_expand5_int
  have hfac : -(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) = 0 := by
    rw [← ring_p205_qcf02_fac u up v, he1, he2, mul_zero, mul_zero, add_zero]
  have hca : u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v = 0 := by
    have hsum0 : (R1.expand 5 (by decide) + Rm.expand 5 (by decide)).constantCoeff ≠ 0 := by
      simp [R1, Rm]
    refine mul_left_cancel_of_constantCoeff_ne_zero hsum0 ?_
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    have hL : X * ((R1.expand 5 (by decide) + Rm.expand 5 (by decide)) *
        (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) =
        -(-(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) := by
      dsimp [u, up]; ring
    rw [hL, hfac, neg_zero]
  refine expand_injective (k := 5) (by decide) ?_
  have h10 : R2.expand 5 (by decide) = (rogersCF ℤ).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X, h10]
  refine sub_eq_zero.mp ?_
  refine mul_X_pow_cancel (k := 2) ?_
  rw [mul_zero]
  have hEq : X ^ 2 * (R1.expand 5 (by decide) * Rm.expand 5 (by decide) -
      (rogersCF ℤ).expand 10 (by decide) -
      X ^ 5 * R1.expand 5 (by decide) * Rm.expand 5 (by decide) *
        ((rogersCF ℤ).expand 10 (by decide)) ^ 2 *
        (Rm.expand 5 (by decide) - R1.expand 5 (by decide))) =
      u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v := by
    dsimp [u, up, v]; ring
  rw [hEq, hca]

/-- Catalog ID: LN_p365_eq12
**Alternating-Sign Modular Equation Relating `R(q)` and `S(q) = -R(-q)`** (Book p. 365, eq. (12))
over any commutative ring `R`: with `R₁ = R̃(q)` and `R₋ = R̃(-q)` (so `u = q^{1/5} R₁`,
`v = S(q) = q^{1/5} R₋`),
`q R₁ R₋ (R₁ - R₋)⁴ - q R₁² R₋² (R₁ - R₋)² + (1 + q² R₁⁵ R₋⁵)(R₁ - R₋) + 2 q R₁³ R₋³ = 0`. -/
theorem LN_p365_eq12 :
    let R1 : R⟦X⟧ := rogersCF R
    let Rm : R⟦X⟧ := negSubst R (rogersCF R)
    X * R1 * Rm * (R1 - Rm) ^ 4 - X * R1 ^ 2 * Rm ^ 2 * (R1 - Rm) ^ 2 +
      (1 + X ^ 2 * R1 ^ 5 * Rm ^ 5) * (R1 - Rm) + 2 * X * R1 ^ 3 * Rm ^ 3 = 0 := by
  intro R1 Rm
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let RmZ : ℤ⟦X⟧ := negSubst ℤ (rogersCF ℤ)
      X * R1Z * RmZ * (R1Z - RmZ) ^ 4 - X * R1Z ^ 2 * RmZ ^ 2 * (R1Z - RmZ) ^ 2 +
        (1 + X ^ 2 * R1Z ^ 5 * RmZ ^ 5) * (R1Z - RmZ) + 2 * X * R1Z ^ 3 * RmZ ^ 3 = 0 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, Rm, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero,
      PowerSeries.map_X, map_negSubst, map_rogersCF] using h
  set R1Z := rogersCF ℤ
  set RmZ := negSubst ℤ (rogersCF ℤ)
  set u : ℤ⟦X⟧ := X * R1Z.expand 5 (by decide)
  set up : ℤ⟦X⟧ := X * RmZ.expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  have he1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have he2 : v - up ^ 2 + up * v ^ 2 * (v + up ^ 2) = 0 := p12_neg_expand5_int
  have hsum0 : (R1Z.expand 5 (by decide) + RmZ.expand 5 (by decide)).constantCoeff ≠ 0 := by
    simp [R1Z, RmZ]
  have hca : u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v = 0 := by
    have hfac : -(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) = 0 := by
      rw [← ring_p205_qcf02_fac u up v, he1, he2, mul_zero, mul_zero, add_zero]
    refine mul_left_cancel_of_constantCoeff_ne_zero hsum0 ?_
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    have hL : X * ((R1Z.expand 5 (by decide) + RmZ.expand 5 (by decide)) *
        (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) =
        -(-(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) := by
      dsimp [u, up]; ring
    rw [hL, hfac, neg_zero]
  have hcb : u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3 = 0 := by
    have hfac : -(u + up) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3) = 0 := by
      rw [← ring_eq12_cb_fac u up v, he1, he2, sub_self]
    refine mul_left_cancel_of_constantCoeff_ne_zero hsum0 ?_
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    have hL : X * ((R1Z.expand 5 (by decide) + RmZ.expand 5 (by decide)) *
        (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3)) =
        -(-(u + up) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3)) := by
      dsimp [u, up]; ring
    rw [hL, hfac, neg_zero]
  have heq := ring_eq12_cert hca hcb
  refine expand_injective (k := 5) (by decide) ?_
  rw [map_zero]
  refine mul_X_cancel ?_
  rw [mul_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]
  have hEq : X * (X ^ 5 * R1Z.expand 5 (by decide) * RmZ.expand 5 (by decide) *
      (R1Z.expand 5 (by decide) - RmZ.expand 5 (by decide)) ^ 4 -
      X ^ 5 * (R1Z.expand 5 (by decide)) ^ 2 * (RmZ.expand 5 (by decide)) ^ 2 *
        (R1Z.expand 5 (by decide) - RmZ.expand 5 (by decide)) ^ 2 +
      (1 + (X ^ 5) ^ 2 * (R1Z.expand 5 (by decide)) ^ 5 * (RmZ.expand 5 (by decide)) ^ 5) *
        (R1Z.expand 5 (by decide) - RmZ.expand 5 (by decide)) +
      2 * X ^ 5 * (R1Z.expand 5 (by decide)) ^ 3 * (RmZ.expand 5 (by decide)) ^ 3) =
      u * up * (u - up) ^ 4 - u ^ 2 * up ^ 2 * (u - up) ^ 2 +
        (1 + u ^ 5 * up ^ 5) * (u - up) + 2 * u ^ 3 * up ^ 3 := by
    dsimp [u, up]; ring
  rw [hEq, heq]

/-- Catalog ID: LN_p205_qcf01
**Three-Variable Degree-4 Modular Relation** (Book p. 205, bottom left, cleared form over any
commutative ring `R`): with `R₁ = R̃(q)`, `R₂ = R̃(q²)`, `R₄ = R̃(q⁴)` (so `u = R(q), v = R(q²),
w = R(q⁴)`), `R₄ - R₁² R₂ = q R₄ R₁ (R₄ + R₂²)`, equivalently `(w - u² v) / (w + v²) = w u`. -/
theorem LN_p205_qcf01_cleared :
    let R1 : R⟦X⟧ := rogersCF R
    let R2 : R⟦X⟧ := (rogersCF R).expand 2 (by decide)
    let R4 : R⟦X⟧ := (rogersCF R).expand 4 (by decide)
    R4 - R1 ^ 2 * R2 = X * R4 * R1 * (R4 + R2 ^ 2) := by
  intro R1 R2 R4
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let R2Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
      let R4Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 4 (by decide)
      R4Z - R1Z ^ 2 * R2Z = X * R4Z * R1Z * (R4Z + R2Z ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, R2, R4, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand,
      map_rogersCF] using h
  set u : ℤ⟦X⟧ := X * (rogersCF ℤ).expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  set w : ℤ⟦X⟧ := X ^ 4 * (rogersCF ℤ).expand 20 (by decide)
  have hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have hp2 : w - v ^ 2 - v * w ^ 2 * (w + v ^ 2) = 0 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) p12_expand5_int
    have h10 : ((rogersCF ℤ).expand 5 (by decide)).expand 2 (by decide) =
        (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    have h20 : ((rogersCF ℤ).expand 10 (by decide)).expand 2 (by decide) =
        (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, PowerSeries.expand_X, h10, h20] at h
    dsimp [v, w]
    linear_combination h
  have hmul := ring_p205_qcf01_cert hp1 hp2
  have hu : IsUnit (u * w + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [u, w]
  have ht1 : (w - u ^ 2 * v) - u * w * (w + v ^ 2) = 0 :=
    hu.mul_left_cancel (by simpa using hmul)
  refine expand_injective (k := 5) (by decide) ?_
  have h10 : ((rogersCF ℤ).expand 2 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  have h20 : ((rogersCF ℤ).expand 4 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h10, h20]
  refine sub_eq_zero.mp ?_
  refine mul_X_pow_cancel (k := 4) ?_
  rw [mul_zero]
  have hEq : X ^ 4 * ((rogersCF ℤ).expand 20 (by decide) -
      ((rogersCF ℤ).expand 5 (by decide)) ^ 2 * (rogersCF ℤ).expand 10 (by decide) -
      X ^ 5 * (rogersCF ℤ).expand 20 (by decide) * (rogersCF ℤ).expand 5 (by decide) *
        ((rogersCF ℤ).expand 20 (by decide) + ((rogersCF ℤ).expand 10 (by decide)) ^ 2)) =
      (w - u ^ 2 * v) - u * w * (w + v ^ 2) := by
    dsimp [u, v, w]; ring
  rw [hEq, ht1]

/-- Catalog ID: LN_p205_qcf01
Field-division form `(w - u² v) / (w + v²) = w u` over any field `K` of characteristic `0`. -/
theorem LN_p205_qcf01 {K : Type*} [Field K] [CharZero K] :
    let R1 : K⟦X⟧ := rogersCF K
    let R2 : K⟦X⟧ := (rogersCF K).expand 2 (by decide)
    let R4 : K⟦X⟧ := (rogersCF K).expand 4 (by decide)
    (R4 - R1 ^ 2 * R2) * (R4 + R2 ^ 2)⁻¹ = X * R4 * R1 := by
  intro R1 R2 R4
  have hu : IsUnit (R4 + R2 ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : (R4 + R2 ^ 2).constantCoeff = (2 : K) := by simp [R4, R2]; norm_num
    rw [h0]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact (eq_mul_inv_of_mul_eq hu (LN_p205_qcf01_cleared K).symm).symm

private lemma ring_eq13_ht1 {A : Type*} [CommRing A] {x r1 r2 r4 : A}
    (h : r4 - r1 ^ 2 * r2 = x ^ 5 * r4 * r1 * (r4 + r2 ^ 2)) :
    (x ^ 4 * r4 - (x * r1) ^ 2 * (x ^ 2 * r2)) -
      (x * r1) * (x ^ 4 * r4) * (x ^ 4 * r4 + (x ^ 2 * r2) ^ 2) = 0 := by
  linear_combination x ^ 4 * h

private lemma ring_eq13_goal {A : Type*} [CommRing A] {x r1 r4 : A}
    (heq : (x * r1) ^ 5 * (x ^ 4 * r4) ^ 5 + (x * r1) * (x ^ 4 * r4) +
        ((x * r1) ^ 5 + (x ^ 4 * r4) ^ 5) * ((x * r1) * (x ^ 4 * r4) - 1) -
        5 * (x * r1) ^ 2 * (x ^ 4 * r4) ^ 2 * ((x * r1) * (x ^ 4 * r4) - 1) ^ 2 = 0) :
    x ^ 5 * r1 ^ 5 * ((x ^ 5) ^ 4 * r4 ^ 5) + x ^ 5 * r1 * r4 +
      (x ^ 5 * r1 ^ 5 + (x ^ 5) ^ 4 * r4 ^ 5) * (x ^ 5 * r1 * r4 - 1) =
    5 * (x ^ 5 * r1 * r4) ^ 2 * (x ^ 5 * r1 * r4 - 1) ^ 2 := by
  linear_combination heq

/-- Catalog ID: LN_p365_eq13
**Quartic Modular Equation Relating `R(q)` and `R(q⁴)`** (Book p. 365, eq. (13)) over any
commutative ring `R`: with `U = R(q)⁵ = q R̃(q)⁵`, `W = R(q⁴)⁵ = q⁴ R̃(q⁴)⁵`, and
`P = R(q) R(q⁴) = q R̃(q) R̃(q⁴)`,
`U W + P + (U + W)(P - 1) = 5 P² (P - 1)²`. -/
theorem LN_p365_eq13 :
    let R1 : R⟦X⟧ := rogersCF R
    let R4 : R⟦X⟧ := (rogersCF R).expand 4 (by decide)
    let U : R⟦X⟧ := X * R1 ^ 5
    let W : R⟦X⟧ := X ^ 4 * R4 ^ 5
    let P : R⟦X⟧ := X * R1 * R4
    U * W + P + (U + W) * (P - 1) = 5 * P ^ 2 * (P - 1) ^ 2 := by
  intro R1 R4 U W P
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let R4Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 4 (by decide)
      let UZ : ℤ⟦X⟧ := X * R1Z ^ 5
      let WZ : ℤ⟦X⟧ := X ^ 4 * R4Z ^ 5
      let PZ : ℤ⟦X⟧ := X * R1Z * R4Z
      UZ * WZ + PZ + (UZ + WZ) * (PZ - 1) = 5 * PZ ^ 2 * (PZ - 1) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, R4, U, W, P, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.map_X, map_expand, map_rogersCF] using h
  set u : ℤ⟦X⟧ := X * (rogersCF ℤ).expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  set w : ℤ⟦X⟧ := X ^ 4 * (rogersCF ℤ).expand 20 (by decide)
  have hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have ht1 : (w - u ^ 2 * v) - u * w * (w + v ^ 2) = 0 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p205_qcf01_cleared ℤ)
    have h10 : ((rogersCF ℤ).expand 2 (by decide)).expand 5 (by decide) =
        (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    have h20 : ((rogersCF ℤ).expand 4 (by decide)).expand 5 (by decide) =
        (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h10, h20] at h
    exact ring_eq13_ht1 h
  have heq := ring_eq13_cert hp1 ht1
  refine expand_injective (k := 5) (by decide) ?_
  have h20 : ((rogersCF ℤ).expand 4 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, h20]
  exact ring_eq13_goal heq


end RRModular

end LostNotebook
