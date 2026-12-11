/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.FortyIdentities.ThetaDissection
public import LostNotebook.ContinuedFractions.RogersRamanujanCF

/-!
# Wave 3A: Book pp. 54 & 56 Level-5 Theta Dissections and Factorizations

Formal proofs of all 9 target catalog identities on Book pp. 54 and 56 of Ramanujan's Lost Notebook:

* **Book p. 54 linear & cubic 5-dissections (`LN_p054_mod_cub1`–`LN_p054_mod_cub4`)**:
  - `LN_p054_mod_cub1`: `f(-q⁷, -q⁸) + q f(-q², -q¹³) = (f(-q², -q³) / f(-q, -q⁴)) f(-q⁵)`.
  - `LN_p054_mod_cub3`: `f(-q⁴, -q¹¹) - q f(-q, -q¹⁴) = (f(-q, -q⁴) / f(-q², -q³)) f(-q⁵)`.
  - `level15_eta_W` & `level15_rogersG_cube_identity`:
    `(G(q) G(q³)³ + q² H(q) H(q³)³) f(-q) f(-q³) f(-q¹⁵) = f(-q⁵)³`,
    proved via the symmetric resolvent `u = -r₉ / (r₁ r₃)` of `LN_p365_eq11` + `LN_p236_id07` +
    `LN_p364_eq7b` + `eq_one_of_eq_expand`.
  - `LN_p054_mod_cub2`: `f³(-q⁷, -q⁸) + q³ f³(-q², -q¹³) = (f(-q⁶, -q⁹) / f(-q³, -q¹²)) f³(-q⁵)`.
  - `LN_p054_mod_cub4`: `f³(-q⁴, -q¹¹) - q³ f³(-q, -q¹⁴) = (f(-q³, -q¹²) / f(-q⁶, -q⁹)) f³(-q⁵)`.

* **Book p. 56 level-5 theta factorizations (`LN_p056_mod_01`–`LN_p056_mod_05`)**:
  - `LN_p056_mod_01`: `f⁶(-q) / (q f⁶(-q⁵)) = (φ⁴(-q) / φ⁴(-q⁵)) * (5 φ²(-q⁵) - φ²(-q)) / (φ²(-q⁵) - φ²(-q))`.
  - `LN_p056_mod_02`: `f⁶(-q²) / f⁶(-q¹⁰) = (ψ⁴(q) / ψ⁴(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`.
  - `LN_p056_mod_03`: `f³(-q) / f³(-q⁵) = (ψ(q) / ψ(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`.
  - `LN_p056_mod_04`: `φ(q) + φ(q⁵) = 2 f(q, q⁹) (q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞ / ((q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞)`.
  - `LN_p056_mod_05`: `φ(q) - φ(q⁵) = 2 q f(q³, q⁷) (q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞ / ((q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞)`.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook
open LostNotebook.Core.BilateralTheta

namespace LostNotebook.Wave3.Level5Dissections

/-! ### Section 1: Book p. 54 Linear 5-Dissection Identities (`LN_p054_mod_cub1`, `LN_p054_mod_cub3`) -/

section LinearDissections

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p054_mod_cub1
**Book p. 54 Linear 5-Dissection Theta Identity `A + B`** (cleared-denominator form over any
commutative ring `R`):
`f(-q, -q⁴) * (f(-q⁷, -q⁸) + q f(-q², -q¹³)) = f(-q², -q³) * f(-q⁵)`. -/
theorem LN_p054_mod_cub1_cleared :
    fTheta (-X : R⟦X⟧) (-(X ^ 4)) *
      (fTheta (-(X ^ 7)) (-(X ^ 8)) + X * fTheta (-(X ^ 2)) (-(X ^ 13))) =
    fTheta (-(X ^ 2)) (-(X ^ 3)) * eulerProdPow R 5 := by
  rw [fTheta_neg_one_four R, fTheta_neg_two_three R,
    show (8 : ℕ) = 15 - 7 by decide, jacobi_triple_product_neg_pow R (by decide) (by decide),
    show (13 : ℕ) = 15 - 2 by decide, jacobi_triple_product_neg_pow R (by decide) (by decide)]
  have hRG : rogersCF R * rogersG R = rogersH R := rogersCF_eq_rogersH_div_rogersG R
  calc eulerProd R * rogersH R * (jtpPowSeries R 15 7 + X * jtpPowSeries R 15 2)
      = eulerProd R * rogersG R *
          (rogersCF R * (jtpPowSeries R 15 7 + X * jtpPowSeries R 15 2)) := by
            rw [← hRG]; ring
    _ = eulerProd R * rogersG R * eulerProdPow R 5 := by rw [← LN_p050_top02_cleared R]

/-- Catalog ID: LN_p054_mod_cub1
Field-division form over any field `K`:
`f(-q⁷, -q⁸) + q f(-q², -q¹³) = (f(-q², -q³) / f(-q, -q⁴)) * f(-q⁵)`. -/
theorem LN_p054_mod_cub1 {K : Type*} [Field K] :
    fTheta (-(X ^ 7) : K⟦X⟧) (-(X ^ 8)) + X * fTheta (-(X ^ 2)) (-(X ^ 13)) =
      fTheta (-(X ^ 2)) (-(X ^ 3)) * (fTheta (-X) (-(X ^ 4)))⁻¹ * eulerProdPow K 5 := by
  have hu : IsUnit (fTheta (-X : K⟦X⟧) (-(X ^ 4))) := isUnit_fTheta (by simp) (by simp)
  have h := eq_mul_inv_of_mul_eq hu ((mul_comm _ _).trans (LN_p054_mod_cub1_cleared K))
  rw [h]; ring

/-- Catalog ID: LN_p054_mod_cub3
**Book p. 54 Dual Linear 5-Dissection Theta Identity `C - D`** (cleared-denominator form over any
commutative ring `R`):
`f(-q², -q³) * (f(-q⁴, -q¹¹) - q f(-q, -q¹⁴)) = f(-q, -q⁴) * f(-q⁵)`. -/
theorem LN_p054_mod_cub3_cleared :
    fTheta (-(X ^ 2) : R⟦X⟧) (-(X ^ 3)) *
      (fTheta (-(X ^ 4)) (-(X ^ 11)) - X * fTheta (-X) (-(X ^ 14))) =
    fTheta (-X) (-(X ^ 4)) * eulerProdPow R 5 := by
  have h1 : fTheta (-X : R⟦X⟧) (-(X ^ 14)) = jtpPowSeries R 15 1 := by
    simpa [pow_one] using jacobi_triple_product_neg_pow R (k := 15) (r := 1) (by decide) (by decide)
  rw [fTheta_neg_one_four R, fTheta_neg_two_three R, h1,
    show (11 : ℕ) = 15 - 4 by decide, jacobi_triple_product_neg_pow R (by decide) (by decide)]
  have hRG : rogersCF R * rogersG R = rogersH R := rogersCF_eq_rogersH_div_rogersG R
  calc eulerProd R * rogersG R * (jtpPowSeries R 15 4 - X * jtpPowSeries R 15 1)
      = eulerProd R * (rogersCF R * rogersG R) * eulerProdPow R 5 := by
          rw [← LN_p050_top01_cleared R]; ring
    _ = eulerProd R * rogersH R * eulerProdPow R 5 := by rw [hRG]

/-- Catalog ID: LN_p054_mod_cub3
Field-division form over any field `K`:
`f(-q⁴, -q¹¹) - q f(-q, -q¹⁴) = (f(-q, -q⁴) / f(-q², -q³)) * f(-q⁵)`. -/
theorem LN_p054_mod_cub3 {K : Type*} [Field K] :
    fTheta (-(X ^ 4) : K⟦X⟧) (-(X ^ 11)) - X * fTheta (-X) (-(X ^ 14)) =
      fTheta (-X) (-(X ^ 4)) * (fTheta (-(X ^ 2)) (-(X ^ 3)))⁻¹ * eulerProdPow K 5 := by
  have hu : IsUnit (fTheta (-(X ^ 2) : K⟦X⟧) (-(X ^ 3))) := isUnit_fTheta (by simp) (by simp)
  have h := eq_mul_inv_of_mul_eq hu ((mul_comm _ _).trans (LN_p054_mod_cub3_cleared K))
  rw [h]; ring

end LinearDissections

/-! ### Section 2: Level-15 Master Identity & Book p. 54 Cubic Dissections (`LN_p054_mod_cub2`, `LN_p054_mod_cub4`) -/

section CubicDissections

private lemma ring_resolvent_c2 {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (heq1 : (r3 - r1 ^ 3) * (1 + r1 * r3 ^ 3) = 3 * r1 ^ 2 * r3 ^ 2)
    (heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2)
    (hu : u * r1 * r3 = -r9) :
    r1 ^ 2 * (r3 * ((r1 ^ 2 * r3 * u - 1) *
      ((1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1)))) = 0 := by
  have hr9 : r9 = -(u * r1 * r3) := by rw [hu, neg_neg]
  rw [hr9] at heq2
  linear_combination -(u * r1 * r3) ^ 2 * heq1 + r1 ^ 2 * heq2

private lemma ring_resolvent_c1 {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (heq1 : (r3 - r1 ^ 3) * (1 + r1 * r3 ^ 3) = 3 * r1 ^ 2 * r3 ^ 2)
    (heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2)
    (hu : u * r1 * r3 = -r9) :
    r1 * (r3 * ((r1 ^ 2 * r3 * u - 1) *
      (r1 ^ 4 * r3 ^ 4 * u ^ 2 + r1 ^ 3 * r3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u ^ 3 +
        3 * r1 ^ 2 * r3 ^ 3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u + r1 * u + r3 ^ 2))) = 0 := by
  have hr9 : r9 = -(u * r1 * r3) := by rw [hu, neg_neg]
  rw [hr9] at heq2
  linear_combination -(u * r1 * r3) ^ 3 * heq1 + r1 * heq2

private lemma ring_resolvent_relR5 {A : Type*} [CommRing A] {r1 r3 u : A}
    (hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0)
    (hc1 : r1 ^ 4 * r3 ^ 4 * u ^ 2 + r1 ^ 3 * r3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u ^ 3 +
      3 * r1 ^ 2 * r3 ^ 3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u + r1 * u + r3 ^ 2 = 0) :
    r1 ^ 2 * (r3 ^ 3 * (u * ((r3 ^ 5 * u + 1) *
      (u ^ 3 * (r3 ^ 5) ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3)))) = 0 := by
  set R5 := r3 ^ 5
  set K := r1 ^ 2 * r3 * u
  have helim1 : r3 ^ 2 * ((R5 * u + 1) * (K ^ 2 + (u ^ 2 + 3 * u + 1) * K + 1) -
      (u ^ 2 + 1) * (K + 1) ^ 2) = 0 := by
    dsimp [R5, K]
    linear_combination (r3 ^ 5 * u + 1) * hc1 - (r1 ^ 2 * r3 * u + 1) * hc2
  have helim2 : R5 * (u ^ 2 + 1) ^ 2 * (K + 1) ^ 2 - u * K * (R5 * u + 1) ^ 2 = 0 := by
    dsimp [R5, K]
    linear_combination r3 * (r3 ^ 2 * (1 + u ^ 2) * (1 + u * r1 ^ 2 * r3) -
      r1 * u * (r3 ^ 5 * u + 1)) * hc2
  linear_combination R5 * (u ^ 2 + 1) ^ 2 * helim1 - r3 ^ 2 * (R5 * u - u ^ 2) * helim2

private def resolventS5 {A : Type*} [CommRing A] (u R5 : A) : A :=
  R5 * u ^ 9 + 3 * R5 * u ^ 8 + 3 * R5 * u ^ 6 - 10 * R5 * u ^ 5 +
  6 * R5 * u ^ 4 - R5 * u ^ 3 - u ^ 10 + 6 * u ^ 9 + 17 * u ^ 8 - 24 * u ^ 7 +
  44 * u ^ 6 - 66 * u ^ 5 + 45 * u ^ 4 - 39 * u ^ 3 + 28 * u ^ 2 - 9 * u + 1

private def resolventL {A : Type*} [CommRing A] (u R5 : A) : A :=
  R5 * u ^ 4 - 2 * R5 * u ^ 3 + 2 * R5 * u + R5 +
  u ^ 7 + u ^ 6 - 6 * u ^ 5 + 8 * u ^ 4 - 6 * u ^ 3 + 3 * u ^ 2 - u

private def resolventE12 {A : Type*} [CommRing A] (u R5 : A) : A :=
  -R5 * u ^ 15 + R5 * u ^ 14 + 9 * R5 * u ^ 13 - 23 * R5 * u ^ 12 +
  11 * R5 * u ^ 11 + 20 * R5 * u ^ 10 - 14 * R5 * u ^ 9 - 20 * R5 * u ^ 8 +
  11 * R5 * u ^ 7 + 23 * R5 * u ^ 6 + 9 * R5 * u ^ 5 - R5 * u ^ 4 - R5 * u ^ 3 +
  u ^ 12 - 4 * u ^ 11 + 4 * u ^ 10 + 14 * u ^ 9 + 11 * u ^ 8 + 34 * u ^ 7 +
  89 * u ^ 6 + 104 * u ^ 5 + 52 * u ^ 4 - 2 * u ^ 3 - 12 * u ^ 2 - 2 * u + 1

private lemma ring_resolvent_s5_mod {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    u ^ 9 * (-(u * R5 + 1)) ^ 5 - 5 * u ^ 8 * (1 + u ^ 2) ^ 2 * R5 * (-(u * R5 + 1)) ^ 3 +
      5 * u ^ 7 * (1 + u ^ 2) ^ 4 * R5 ^ 2 * (-(u * R5 + 1)) =
    (1 + u ^ 2) ^ 4 * R5 ^ 3 * resolventS5 u R5 := by
  unfold resolventS5
  linear_combination (-R5 ^ 3 * u ^ 11 +
    R5 ^ 2 * (u ^ 12 - 9 * u ^ 11 + 9 * u ^ 10 - 33 * u ^ 9 + 41 * u ^ 8 - 54 * u ^ 7 +
      63 * u ^ 6 - 51 * u ^ 5 + 46 * u ^ 4 - 27 * u ^ 3 + 14 * u ^ 2 - 6 * u + 1) +
    R5 * (-4 * u ^ 9 + 3 * u ^ 8 - 5 * u ^ 7 + 6 * u ^ 6 - 5 * u ^ 5 + 3 * u ^ 4 - u ^ 3) +
    u ^ 6) * hrel

private lemma ring_resolvent_E12_mod {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    u ^ 8 * (1 + u ^ 2) ^ 2 + u ^ 18 * (1 + u ^ 2) ^ 2 * R5 ^ 2 +
      123 * u ^ 13 * (1 + u ^ 2) ^ 2 * R5 + 11 * u ^ 4 * (1 + u ^ 2) * R5 * resolventS5 u R5 -
      11 * u ^ 9 * (1 + u ^ 2) * R5 ^ 2 * resolventS5 u R5 - R5 ^ 2 * (resolventS5 u R5) ^ 2 =
    u ^ 3 * (1 + u ^ 2) * R5 * (1 - u - u ^ 2) ^ 2 * resolventE12 u R5 := by
  unfold resolventS5 resolventE12
  linear_combination (R5 ^ 2 * (-u ^ 15 - 6 * u ^ 14 - 9 * u ^ 13 - 6 * u ^ 12 +
      2 * u ^ 11 + 48 * u ^ 10 - 43 * u ^ 9 + 66 * u ^ 8 - 136 * u ^ 7 + 126 * u ^ 6 -
      56 * u ^ 5 + 12 * u ^ 4 - u ^ 3) +
    R5 * (u ^ 18 - 2 * u ^ 17 - 4 * u ^ 16 + 22 * u ^ 15 - 84 * u ^ 14 + 65 * u ^ 13 -
      147 * u ^ 12 + 91 * u ^ 11 + 309 * u ^ 10 - 589 * u ^ 9 + 916 * u ^ 8 - 1167 * u ^ 7 +
      1034 * u ^ 6 - 813 * u ^ 5 + 586 * u ^ 4 - 300 * u ^ 3 + 92 * u ^ 2 - 15 * u + 1) -
    u ^ 9 - 2 * u ^ 7 - u ^ 5) * hrel

private lemma ring_resolvent_L_step1 {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    (R5 + u ^ 3) * (4 * R5 * (1 + u ^ 2) ^ 2 - u * (u * R5 + 1) ^ 2) =
      3 * (1 + u ^ 2) ^ 2 * R5 * (R5 * (1 + u) + u ^ 2 * (u - 1)) := by
  linear_combination (u - R5) * hrel

private lemma ring_resolvent_L_step2 {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    (R5 * (1 + u) + u ^ 2 * (u - 1)) ^ 2 = R5 * (1 + u ^ 2) * resolventL u R5 := by
  unfold resolventL; linear_combination (-u ^ 3 + 2 * u ^ 2 - u) * hrel

private lemma ring_resolvent_C_mod {A : Type*} [CommRing A] {u R5 : A}
    (hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0) :
    (resolventL u R5) ^ 2 * resolventE12 u R5 = u ^ 2 * (1 + u ^ 2) ^ 3 * (1 - u - u ^ 2) ^ 8 := by
  unfold resolventL resolventE12
  linear_combination (R5 * (-u ^ 20 + 5 * u ^ 19 + u ^ 18 - 59 * u ^ 17 + 149 * u ^ 16 -
      82 * u ^ 15 - 204 * u ^ 14 + 262 * u ^ 13 + 180 * u ^ 12 - 376 * u ^ 11 - 154 * u ^ 10 +
      376 * u ^ 9 + 180 * u ^ 8 - 262 * u ^ 7 - 204 * u ^ 6 + 82 * u ^ 5 + 149 * u ^ 4 +
      59 * u ^ 3 + u ^ 2 - 5 * u - 1) +
    (-u ^ 23 + 2 * u ^ 22 + 16 * u ^ 21 - 62 * u ^ 20 + 4 * u ^ 19 + 368 * u ^ 18 -
      807 * u ^ 17 + 558 * u ^ 16 + 342 * u ^ 15 - 580 * u ^ 14 - 176 * u ^ 13 + 454 * u ^ 12 +
      69 * u ^ 11 - 184 * u ^ 10 + 27 * u ^ 9 + 10 * u ^ 8 - 71 * u ^ 7 + 26 * u ^ 6 +
      46 * u ^ 5 - 16 * u ^ 4 - 19 * u ^ 3 + 2 * u)) * hrel

private lemma ring_resolvent_LHS_lin {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2)
    (hu : u * r1 * r3 = -r9)
    (hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0)
    (hrel : u ^ 3 * (r3 ^ 5) ^ 2 -
      (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3 = 0) :
    (r3 ^ 5) ^ 2 * (r3 ^ 4 * (r9 ^ 4 * ((1 + u ^ 2) ^ 5 * (9 *
      (u * (1 + u ^ 2) * ((1 + r1 * r3 ^ 3) ^ 2 * r3 * r9 ^ 3 * ((1 + r1 * r9) ^ 2) ^ 2) +
        resolventL u (r3 ^ 5) * ((1 + r3 * r9 ^ 3) ^ 2 * r1 * r3 ^ 3 * (r1 * r9) ^ 2)))))) = 0 := by
  set R5 := r3 ^ 5; set c := 1 + u ^ 2; set L_lin := resolventL u R5
  have hr9 : r9 = -(u * r1 * r3) := by rw [hu, neg_neg]
  have hWprod : (1 + r1 * r3 ^ 3) * (r9 - r3 ^ 3) * c = -r1 * r3 * (R5 + u ^ 3) := by
    rw [hr9]; dsimp [R5, c]; linear_combination -r3 * hc2
  have hJ07_eq : (1 + r1 * r9) ^ 2 * R5 * c ^ 2 =
      r1 * r9 * (4 * R5 * c ^ 2 - u * (u * R5 + 1) ^ 2) := by
    have hSn : (r1 * r9 - 1) * r3 ^ 2 * c = r1 * u * (u * R5 + 1) := by
      rw [hr9]; dsimp [R5, c]; linear_combination -hc2
    have hsq := congrArg (· ^ 2) hSn
    dsimp [R5, c]
    calc (1 + r1 * r9) ^ 2 * r3 ^ 5 * (1 + u ^ 2) ^ 2
        = r3 * ((r1 * r9 - 1) * r3 ^ 2 * (1 + u ^ 2)) ^ 2 +
            4 * r1 * r9 * r3 ^ 5 * (1 + u ^ 2) ^ 2 := by ring
      _ = r3 * (r1 * u * (u * r3 ^ 5 + 1)) ^ 2 +
            4 * r1 * r9 * r3 ^ 5 * (1 + u ^ 2) ^ 2 := by rw [hsq]
      _ = r1 * r9 * (4 * r3 ^ 5 * (1 + u ^ 2) ^ 2 - u * (u * r3 ^ 5 + 1) ^ 2) := by rw [hr9]; ring
  set W1n := (1 + r1 * r3 ^ 3) ^ 2; set W3n := (1 + r3 * r9 ^ 3) ^ 2; set J07n := (1 + r1 * r9) ^ 2
  have h1 : (W1n * r3 * r9 ^ 3 * J07n ^ 2) * (9 * R5 ^ 2 * c ^ 6) * r3 ^ 4 * r9 ^ 4 =
      ((1 + r1 * r3 ^ 3) * (r9 - r3 ^ 3) * c) ^ 2 * (J07n * R5 * c ^ 2) ^ 2 * W3n * r3 * r9 ^ 3 := by
    have h2 := congrArg (· ^ 2) heq2
    calc (W1n * r3 * r9 ^ 3 * J07n ^ 2) * (9 * R5 ^ 2 * c ^ 6) * r3 ^ 4 * r9 ^ 4
        = W1n * J07n ^ 2 * R5 ^ 2 * c ^ 6 * r3 * r9 ^ 3 * (3 * r3 ^ 2 * r9 ^ 2) ^ 2 := by ring
      _ = W1n * J07n ^ 2 * R5 ^ 2 * c ^ 6 * r3 * r9 ^ 3 * ((r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3)) ^ 2 := by
            rw [← h2]
      _ = _ := by dsimp [W1n, W3n]; ring
  rw [hWprod, hJ07_eq] at h1
  have hstep1 : ((R5 + u ^ 3) * (4 * R5 * c ^ 2 - u * (u * R5 + 1) ^ 2)) ^ 2 =
      (3 * c ^ 2 * R5 * (R5 * (1 + u) + u ^ 2 * (u - 1))) ^ 2 :=
    congrArg (· ^ 2) (ring_resolvent_L_step1 hrel)
  have hstep2 : (R5 * (1 + u) + u ^ 2 * (u - 1)) ^ 2 = R5 * c * L_lin :=
    ring_resolvent_L_step2 hrel
  calc R5 ^ 2 * (r3 ^ 4 * (r9 ^ 4 * (c ^ 5 * (9 *
          (u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) + L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2))))))
      = u * ((W1n * r3 * r9 ^ 3 * J07n ^ 2) * (9 * R5 ^ 2 * c ^ 6) * r3 ^ 4 * r9 ^ 4) +
          9 * R5 ^ 2 * c ^ 5 * r3 ^ 4 * r9 ^ 4 * L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) := by ring
    _ = u * (r1 ^ 4 * r3 ^ 3 * r9 ^ 5 * W3n) *
          ((R5 + u ^ 3) * (4 * R5 * c ^ 2 - u * (u * R5 + 1) ^ 2)) ^ 2 +
          9 * R5 ^ 2 * c ^ 5 * r3 ^ 4 * r9 ^ 4 * L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) := by
          rw [h1]; ring
    _ = u * (r1 ^ 4 * r3 ^ 3 * r9 ^ 5 * W3n) * (9 * c ^ 4 * R5 ^ 2 * (R5 * c * L_lin)) +
          9 * R5 ^ 2 * c ^ 5 * r3 ^ 4 * r9 ^ 4 * L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) := by
          rw [hstep1, mul_pow, mul_pow, mul_pow, hstep2]; ring
    _ = 9 * R5 ^ 2 * c ^ 5 * r1 ^ 3 * r3 ^ 7 * r9 ^ 5 * L_lin * W3n * (u * r1 * r3 + r9) := by
          dsimp [R5]; ring
    _ = 0 := by rw [hu]; ring

private lemma ring_resolvent_s5_eq {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (hu : u * r1 * r3 = -r9)
    (hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0)
    (hrel : u ^ 3 * (r3 ^ 5) ^ 2 -
      (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3 = 0) :
    (r3 ^ 5) ^ 3 * ((1 + u ^ 2) ^ 4 *
      ((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * (1 + u ^ 2) - r9 ^ 5 * resolventS5 u (r3 ^ 5))) = 0 := by
  set R5 := r3 ^ 5; set c := 1 + u ^ 2; set s5_lin := resolventS5 u R5
  have hr9 : r9 = -(u * r1 * r3) := by rw [hu, neg_neg]
  set T := -(u * R5 + 1)
  have hSn : (r1 * r9 - 1) * r3 ^ 2 * c = -(r1 * u * T) := by
    rw [hr9]; dsimp [R5, c, T]; linear_combination -hc2
  have hmul : (r1 ^ 5 * r9 ^ 5 - 1) * (r3 ^ 2 * c) ^ 5 =
      ((r1 * r9 - 1) * r3 ^ 2 * c) ^ 5 +
      5 * r1 * r9 * (r3 ^ 2 * c) ^ 2 * ((r1 * r9 - 1) * r3 ^ 2 * c) ^ 3 +
      5 * (r1 * r9) ^ 2 * (r3 ^ 2 * c) ^ 4 * ((r1 * r9 - 1) * r3 ^ 2 * c) := by ring
  rw [hSn] at hmul
  have hstep : (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c ^ 5 * R5 ^ 3 =
      r9 ^ 5 * (u ^ 9 * T ^ 5 - 5 * u ^ 8 * c ^ 2 * R5 * T ^ 3 + 5 * u ^ 7 * c ^ 4 * R5 ^ 2 * T) := by
    calc (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c ^ 5 * R5 ^ 3
        = u ^ 9 * r3 ^ 5 * ((r1 ^ 5 * r9 ^ 5 - 1) * (r3 ^ 2 * c) ^ 5) := by dsimp [R5]; ring
      _ = r9 ^ 5 * (u ^ 9 * T ^ 5 - 5 * u ^ 8 * c ^ 2 * R5 * T ^ 3 +
            5 * u ^ 7 * c ^ 4 * R5 ^ 2 * T) := by rw [hmul, hr9]; dsimp [R5]; ring
  calc R5 ^ 3 * (c ^ 4 * ((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c - r9 ^ 5 * s5_lin))
      = (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c ^ 5 * R5 ^ 3 - r9 ^ 5 * (c ^ 4 * R5 ^ 3 * s5_lin) := by ring
    _ = 0 := by rw [hstep, ring_resolvent_s5_mod hrel]; ring

private lemma ring_resolvent_E12_eq {A : Type*} [CommRing A] {r1 r3 r9 u : A}
    (hu : u * r1 * r3 = -r9)
    (hrel : u ^ 3 * (r3 ^ 5) ^ 2 -
      (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * r3 ^ 5 - u ^ 3 = 0)
    (hs5 : (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * (1 + u ^ 2) = r9 ^ 5 * resolventS5 u (r3 ^ 5)) :
    u ^ 8 * (r3 ^ 5 * ((1 + u ^ 2) *
      (u ^ 10 * (1 + u ^ 2) * ((1 - 11 * r1 ^ 5 - r1 ^ 10) * (1 - 11 * r9 ^ 5 - r9 ^ 10)) -
        r1 ^ 5 * r9 ^ 5 * (1 - u - u ^ 2) ^ 2 * resolventE12 u (r3 ^ 5)))) = 0 := by
  set R5 := r3 ^ 5; set c := 1 + u ^ 2; set s5_lin := resolventS5 u R5; set E12_core := resolventE12 u R5
  have hr9_5 : r9 ^ 5 = -(u ^ 5 * r1 ^ 5 * R5) := by
    have hr9 : r9 = -(u * r1 * r3) := by rw [hu, neg_neg]
    rw [hr9]; dsimp [R5]; ring
  have hE_raw : (1 - 11 * r1 ^ 5 - r1 ^ 10) * (1 - 11 * r9 ^ 5 - r9 ^ 10) * (u ^ 18 * c ^ 2) =
      ((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c) ^ 2 + 123 * r1 ^ 5 * r9 ^ 5 * (u ^ 18 * c ^ 2) -
        r1 ^ 10 * (u ^ 18 * c ^ 2) - r9 ^ 10 * (u ^ 18 * c ^ 2) +
        11 * r1 ^ 5 * (u ^ 9 * c) * ((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c) +
        11 * r9 ^ 5 * (u ^ 9 * c) * ((r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c) := by ring
  have hs5' : (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c = r9 ^ 5 * s5_lin := hs5
  rw [hs5'] at hE_raw
  have hmul : R5 * ((1 - 11 * r1 ^ 5 - r1 ^ 10) * (1 - 11 * r9 ^ 5 - r9 ^ 10) * (u ^ 18 * c ^ 2)) =
      u ^ 5 * (r1 ^ 5 * r9 ^ 5 * (u ^ 8 * c ^ 2 + u ^ 18 * c ^ 2 * R5 ^ 2 +
        123 * u ^ 13 * c ^ 2 * R5 + 11 * u ^ 4 * c * R5 * s5_lin -
        11 * u ^ 9 * c * R5 ^ 2 * s5_lin - R5 ^ 2 * s5_lin ^ 2)) := by
    rw [hE_raw]
    have h1 : R5 * (r9 ^ 5 * s5_lin) ^ 2 = -(u ^ 5 * r1 ^ 5 * r9 ^ 5 * R5 ^ 2 * s5_lin ^ 2) := by
      calc R5 * (r9 ^ 5 * s5_lin) ^ 2 = R5 * r9 ^ 5 * r9 ^ 5 * s5_lin ^ 2 := by ring
        _ = R5 * (-(u ^ 5 * r1 ^ 5 * R5)) * r9 ^ 5 * s5_lin ^ 2 := by rw [hr9_5]
        _ = _ := by ring
    have h2 : R5 * (r1 ^ 10 * (u ^ 18 * c ^ 2)) = -(u ^ 13 * c ^ 2 * r1 ^ 5 * r9 ^ 5) := by
      calc R5 * (r1 ^ 10 * (u ^ 18 * c ^ 2)) = u ^ 13 * c ^ 2 * r1 ^ 5 * (u ^ 5 * r1 ^ 5 * R5) := by ring
        _ = u ^ 13 * c ^ 2 * r1 ^ 5 * (-r9 ^ 5) := by rw [hr9_5]; ring
        _ = _ := by ring
    have h3 : R5 * (r9 ^ 10 * (u ^ 18 * c ^ 2)) = -(u ^ 23 * c ^ 2 * R5 ^ 2 * r1 ^ 5 * r9 ^ 5) := by
      calc R5 * (r9 ^ 10 * (u ^ 18 * c ^ 2)) = R5 * r9 ^ 5 * r9 ^ 5 * (u ^ 18 * c ^ 2) := by ring
        _ = R5 * (-(u ^ 5 * r1 ^ 5 * R5)) * r9 ^ 5 * (u ^ 18 * c ^ 2) := by rw [hr9_5]
        _ = _ := by ring
    have h4 : R5 * (11 * r9 ^ 5 * (u ^ 9 * c) * (r9 ^ 5 * s5_lin)) =
        -(11 * u ^ 14 * c * R5 ^ 2 * r1 ^ 5 * r9 ^ 5 * s5_lin) := by
      calc R5 * (11 * r9 ^ 5 * (u ^ 9 * c) * (r9 ^ 5 * s5_lin))
          = 11 * R5 * r9 ^ 5 * r9 ^ 5 * (u ^ 9 * c) * s5_lin := by ring
        _ = 11 * R5 * (-(u ^ 5 * r1 ^ 5 * R5)) * r9 ^ 5 * (u ^ 9 * c) * s5_lin := by rw [hr9_5]
        _ = _ := by ring
    linear_combination h1 - h2 - h3 + h4
  rw [ring_resolvent_E12_mod hrel] at hmul
  linear_combination hmul

private lemma ring_resolvent_pow6 {A : Type*} [CommRing A]
    {u c R5 r1 r3 r9 W1n W3n J07n E1n E3n E9n L_lin E12_core φu : A}
    (hLHS_lin : u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) =
      -L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2))
    (hE12_lin : u ^ 10 * c * (E1n * E9n) = r1 ^ 5 * r9 ^ 5 * φu ^ 2 * E12_core)
    (hE3 : E3n * u ^ 3 = -R5 * φu ^ 3)
    (hC : L_lin ^ 2 * E12_core = u ^ 2 * c ^ 3 * φu ^ 8) :
    u ^ 36 * (c ^ 9 *
      ((W1n * r3 * r9 ^ 3 * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 * R5 ^ 10 -
       (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * E3n ^ 10 * (r1 ^ 5 * r9 ^ 5) ^ 3)) = 0 := by
  have hL6 := congrArg (· ^ 6) hLHS_lin
  have hE3' := congrArg (· ^ 3) hE12_lin
  have hE10 := congrArg (· ^ 10) hE3
  calc _ = (u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2)) ^ 6 * (u ^ 10 * c * (E1n * E9n)) ^ 3 * R5 ^ 10 -
          u ^ 6 * c ^ 9 * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * (E3n * u ^ 3) ^ 10 *
            (r1 ^ 5 * r9 ^ 5) ^ 3 := by ring
    _ = (-L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2)) ^ 6 *
          (r1 ^ 5 * r9 ^ 5 * φu ^ 2 * E12_core) ^ 3 * R5 ^ 10 -
        u ^ 6 * c ^ 9 * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 *
          (-R5 * φu ^ 3) ^ 10 * (r1 ^ 5 * r9 ^ 5) ^ 3 := by rw [hL6, hE3', hE10]
    _ = (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * (r1 ^ 5 * r9 ^ 5) ^ 3 * R5 ^ 10 *
          φu ^ 6 * (L_lin ^ 2 * E12_core) ^ 3 -
        u ^ 6 * c ^ 9 * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 *
          R5 ^ 10 * φu ^ 30 * (r1 ^ 5 * r9 ^ 5) ^ 3 := by ring
    _ = 0 := by rw [hC]; ring

private lemma ring_resolvent_unexpand {A : Type*} [CommRing A]
    {X R1_5 R3_5 R9_5 W1n W3n J07n E1n E3n E9n : A}
    (hpow6_r : (W1n * (X ^ 3 * R3_5) * (X ^ 9 * R9_5) ^ 3 * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 *
        (X ^ 15 * R3_5 ^ 5) ^ 10 =
      (W3n * (X * R1_5) * (X ^ 3 * R3_5) ^ 3 * (X * R1_5 * (X ^ 9 * R9_5)) ^ 2) ^ 6 * E3n ^ 10 *
        ((X * R1_5) ^ 5 * (X ^ 9 * R9_5) ^ 5) ^ 3) :
    X ^ 330 * ((W1n * (R3_5 * R9_5 ^ 3) * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 * (R3_5 ^ 5) ^ 10) =
    X ^ 330 * ((W3n * (R1_5 * R3_5 ^ 3) * (R1_5 * R9_5) ^ 2) ^ 6 * E3n ^ 10 *
      (R1_5 ^ 5 * R9_5 ^ 5) ^ 3) := by
  calc X ^ 330 * ((W1n * (R3_5 * R9_5 ^ 3) * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 * (R3_5 ^ 5) ^ 10)
      = (W1n * (X ^ 3 * R3_5) * (X ^ 9 * R9_5) ^ 3 * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 *
          (X ^ 15 * R3_5 ^ 5) ^ 10 := by ring
    _ = (W3n * (X * R1_5) * (X ^ 3 * R3_5) ^ 3 * (X * R1_5 * (X ^ 9 * R9_5)) ^ 2) ^ 6 *
          E3n ^ 10 * ((X * R1_5) ^ 5 * (X ^ 9 * R9_5) ^ 5) ^ 3 := hpow6_r
    _ = X ^ 330 * ((W3n * (R1_5 * R3_5 ^ 3) * (R1_5 * R9_5) ^ 2) ^ 6 * E3n ^ 10 *
          (R1_5 ^ 5 * R9_5 ^ 5) ^ 3) := by ring

private lemma ring_resolvent_F6 {A : Type*} [CommRing A]
    {F F3 f1 f3 f5 f9 f15 f45 R1 R3 R9 A1 A3 A9 Q1 Q3 QJ : A}
    (hFW : F * (f1 * f15 ^ 5 * Q1) = f5 ^ 5 * f3 * (R1 * R3 ^ 3))
    (hFW3 : F3 * (f3 * f45 ^ 5 * Q3) = f15 ^ 5 * f9 * (R3 * R9 ^ 3))
    (h7b1 : A1 * f5 ^ 6 = R1 ^ 5 * f1 ^ 6)
    (h7b3 : A3 * f15 ^ 6 = R3 ^ 5 * f3 ^ 6)
    (h7b9 : A9 * f45 ^ 6 = R9 ^ 5 * f9 ^ 6)
    (hid07 : f1 * f5 * f9 * f45 * QJ = R1 * R9 * f3 ^ 4)
    (hpow6 : (Q1 * (R3 * R9 ^ 3) * QJ ^ 2) ^ 6 * (A1 * A9) ^ 3 * (R3 ^ 5) ^ 10 =
      (Q3 * (R1 * R3 ^ 3) * (R1 * R9) ^ 2) ^ 6 * A3 ^ 10 * (R1 ^ 5 * R9 ^ 5) ^ 3) :
    (f1 * f15 ^ 5 * Q1) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 * (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) *
        (A1 ^ 3 * A9 ^ 3 * A3 ^ 10) * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12 * F ^ 6 =
    (f1 * f15 ^ 5 * Q1) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 * (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) *
        (A1 ^ 3 * A9 ^ 3 * A3 ^ 10) * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12 * F3 ^ 6 := by
  have hL : (f1 * f15 ^ 5 * Q1) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 * (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) *
        (A1 ^ 3 * A9 ^ 3 * A3 ^ 10) * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12 * F ^ 6 =
      (f1 ^ 18 * f3 ^ 60 * f5 ^ 30 * f9 ^ 18 * f15 ^ 60 * f45 ^ 30) *
        ((Q3 * (R1 * R3 ^ 3) * (R1 * R9) ^ 2) ^ 6 * A3 ^ 10 * (R1 ^ 5 * R9 ^ 5) ^ 3) := by
    calc _ = (F * (f1 * f15 ^ 5 * Q1)) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 *
            (A1 * f5 ^ 6) ^ 3 * (A9 * f45 ^ 6) ^ 3 *
            (f1 * f5 * f9 * f45 * QJ) ^ 12 * A3 ^ 10 * f15 ^ 60 := by ring
      _ = (f5 ^ 5 * f3 * (R1 * R3 ^ 3)) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 *
            (R1 ^ 5 * f1 ^ 6) ^ 3 * (R9 ^ 5 * f9 ^ 6) ^ 3 *
            (R1 * R9 * f3 ^ 4) ^ 12 * A3 ^ 10 * f15 ^ 60 := by
            rw [hFW, h7b1, h7b9, hid07]
      _ = _ := by ring
  have hR : (f1 * f15 ^ 5 * Q1) ^ 6 * (f3 * f45 ^ 5 * Q3) ^ 6 * (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) *
        (A1 ^ 3 * A9 ^ 3 * A3 ^ 10) * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12 * F3 ^ 6 =
      (f1 ^ 18 * f3 ^ 60 * f5 ^ 30 * f9 ^ 18 * f15 ^ 60 * f45 ^ 30) *
        ((Q1 * (R3 * R9 ^ 3) * QJ ^ 2) ^ 6 * (A1 * A9) ^ 3 * (R3 ^ 5) ^ 10) := by
    calc _ = (f1 * f15 ^ 5 * Q1) ^ 6 * (F3 * (f3 * f45 ^ 5 * Q3)) ^ 6 *
            (A3 * f15 ^ 6) ^ 10 * (A1 * A9) ^ 3 * f5 ^ 18 * f45 ^ 18 * QJ ^ 12 *
            (f1 * f5 * f9 * f45) ^ 12 := by ring
      _ = (f1 * f15 ^ 5 * Q1) ^ 6 * (f15 ^ 5 * f9 * (R3 * R9 ^ 3)) ^ 6 *
            (R3 ^ 5 * f3 ^ 6) ^ 10 * (A1 * A9) ^ 3 * f5 ^ 18 * f45 ^ 18 * QJ ^ 12 *
            (f1 * f5 * f9 * f45) ^ 12 := by rw [hFW3, h7b3]
      _ = _ := by ring
  rw [hL, hR, hpow6]

/-- **Master Level-15 Eta-Quotient Identity** over any commutative ring `R`:
`f(-q⁵)⁵ * f(-q³) * R̃(q) R̃(q³)³ = f(-q) * f(-q¹⁵)⁵ * (1 + q² R̃(q) R̃(q³)³)²`. -/
theorem level15_eta_W (R : Type*) [CommRing R] :
    (eulerProdPow R 5) ^ 5 * eulerProdPow R 3 *
      (rogersCF R * ((rogersCF R).expand 3 (by decide)) ^ 3) =
    eulerProd R * (eulerProdPow R 15) ^ 5 *
      (1 + X ^ 2 * rogersCF R * ((rogersCF R).expand 3 (by decide)) ^ 3) ^ 2 := by
  suffices hZ : (eulerProdPow ℤ 5) ^ 5 * eulerProdPow ℤ 3 *
      (rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3) =
      eulerProd ℤ * (eulerProdPow ℤ 15) ^ 5 *
        (1 + X ^ 2 * rogersCF ℤ * ((rogersCF ℤ).expand 3 (by decide)) ^ 3) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, map_expand, map_eulerProd,
      map_eulerProdPow, map_rogersCF] using h
  set R1 := rogersCF ℤ
  set R3 := R1.expand 3 (by decide)
  set R9 := R1.expand 9 (by decide)
  set R1_5 := R1.expand 5 (by decide)
  set R3_5 := R3.expand 5 (by decide)
  set R9_5 := R9.expand 5 (by decide)
  set r1 : ℤ⟦X⟧ := X * R1_5
  set r3 : ℤ⟦X⟧ := X ^ 3 * R3_5
  set r9 : ℤ⟦X⟧ := X ^ 9 * R9_5
  set inv13 : ℤ⟦X⟧ := PowerSeries.invOfUnit (R1_5 * R3_5) 1
  have hinv13 : inv13 * (R1_5 * R3_5) = 1 :=
    PowerSeries.invOfUnit_mul (R1_5 * R3_5) 1 (by simp [R1_5, R3_5, R1, R3])
  set u : ℤ⟦X⟧ := -(X ^ 5 * R9_5 * inv13)
  have hu_rel : u * r1 * r3 = -r9 := by
    dsimp [u, r1, r3, r9]
    calc -(X ^ 5 * R9_5 * inv13) * (X * R1_5) * (X ^ 3 * R3_5)
        = -(X ^ 9 * R9_5 * (inv13 * (R1_5 * R3_5))) := by ring
      _ = -(X ^ 9 * R9_5) := by rw [hinv13, mul_one]
  have hR1_5u : IsUnit R1_5 := (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)
  have hR3_5u : IsUnit R3_5 :=
    (isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ))
  have hR9_5u : IsUnit R9_5 :=
    (isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ))
  have hinv13u : IsUnit inv13 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h := congrArg PowerSeries.constantCoeff hinv13
    simp [R1_5, R3_5, R1, R3] at h; rw [h]; exact isUnit_one
  have cancel_r1 : ∀ {a : ℤ⟦X⟧}, r1 * a = 0 → a = 0 := fun h ↦
    hR1_5u.mul_left_cancel (by rw [mul_zero]; exact mul_X_cancel (by simpa [r1, mul_assoc] using h))
  have cancel_r3 : ∀ {a : ℤ⟦X⟧}, r3 * a = 0 → a = 0 := fun h ↦
    hR3_5u.mul_left_cancel (by rw [mul_zero]; exact mul_X_pow_cancel (k := 3) (by simpa [r3, mul_assoc] using h))
  have cancel_r9 : ∀ {a : ℤ⟦X⟧}, r9 * a = 0 → a = 0 := fun h ↦
    hR9_5u.mul_left_cancel (by rw [mul_zero]; exact mul_X_pow_cancel (k := 9) (by simpa [r9, mul_assoc] using h))
  have cancel_u : ∀ {a : ℤ⟦X⟧}, u * a = 0 → a = 0 := fun {a} h ↦
    (hR9_5u.mul hinv13u).mul_left_cancel (by
      rw [mul_zero]
      have h' : -(X ^ 5 * (R9_5 * inv13 * a)) = 0 := by dsimp [u] at h; linear_combination h
      exact mul_X_pow_cancel (k := 5) ((neg_eq_zero.mp h').trans (mul_zero _).symm))
  have cancel_pow : ∀ {x : ℤ⟦X⟧} (_ : ∀ {a : ℤ⟦X⟧}, x * a = 0 → a = 0) (k : ℕ) {a : ℤ⟦X⟧},
      x ^ k * a = 0 → a = 0 := by
    intro x hx k
    induction k with
    | zero => intro a h; simpa using h
    | succ k ih => intro a h; exact ih (hx (by rw [pow_succ'] at h; rwa [mul_assoc] at h))
  have heq1 : (r3 - r1 ^ 3) * (1 + r1 * r3 ^ 3) = 3 * r1 ^ 2 * r3 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p365_eq11 ℤ)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h
    dsimp [r1, r3, R1_5, R3_5, R3, R1]; linear_combination X ^ 3 * h
  have heq2 : (r9 - r3 ^ 3) * (1 + r3 * r9 ^ 3) = 3 * r3 ^ 2 * r9 ^ 2 := by
    have h3 := congrArg (PowerSeries.expand 3 (by decide)) (LN_p365_eq11 ℤ)
    have hR9' : ((rogersCF ℤ).expand 3 (by decide)).expand 3 (by decide) = R9 :=
      expand_expand_eq ℤ (by decide) (by decide) (rogersCF ℤ)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, hR9'] at h3
    have h15 := congrArg (PowerSeries.expand 5 (by decide)) h3
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h15
    dsimp [r3, r9, R3_5, R9_5, R9, R3, R1]; linear_combination X ^ 9 * h15
  have hu0 : u.constantCoeff = 0 := by simp [u]
  have hr10 : r1.constantCoeff = 0 := by simp [r1]
  have hr30 : r3.constantCoeff = 0 := by simp [r3]
  have h1r19u : IsUnit (r1 ^ 2 * r3 * u - 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hr10, hr30, hu0]
  have hc2 : (1 + u * r1 ^ 2 * r3) * r3 ^ 2 * (1 + u ^ 2) + r1 * u * (r3 ^ 5 * u + 1) = 0 :=
    h1r19u.mul_left_cancel (by
      rw [mul_zero]
      exact cancel_r3 (cancel_pow cancel_r1 2 (ring_resolvent_c2 heq1 heq2 hu_rel)))
  have hc1 : r1 ^ 4 * r3 ^ 4 * u ^ 2 + r1 ^ 3 * r3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u ^ 3 +
      3 * r1 ^ 2 * r3 ^ 3 * u ^ 2 + r1 ^ 2 * r3 ^ 3 * u + r1 * u + r3 ^ 2 = 0 :=
    h1r19u.mul_left_cancel (by
      rw [mul_zero]
      exact cancel_r3 (cancel_r1 (ring_resolvent_c1 heq1 heq2 hu_rel)))
  set R5 := r3 ^ 5
  have hrel : u ^ 3 * R5 ^ 2 - (1 - 3 * u - 6 * u ^ 3 - 3 * u ^ 5 - u ^ 6) * R5 - u ^ 3 = 0 := by
    have hRu : IsUnit (R5 * u + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [R5, hr30, hu0]
    exact hRu.mul_left_cancel (by
      rw [mul_zero]
      exact cancel_u (cancel_pow cancel_r3 3 (cancel_pow cancel_r1 2 (ring_resolvent_relR5 hc2 hc1))))
  set c := 1 + u ^ 2
  have hcu : IsUnit c := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [c, hu0]
  have cancel_R5 : ∀ {a : ℤ⟦X⟧}, R5 * a = 0 → a = 0 := fun h ↦ cancel_pow cancel_r3 5 h
  set s5_lin := resolventS5 u R5
  set L_lin := resolventL u R5
  set E12_core := resolventE12 u R5
  set E1n := 1 - 11 * r1 ^ 5 - r1 ^ 10
  set E3n := 1 - 11 * r3 ^ 5 - r3 ^ 10
  set E9n := 1 - 11 * r9 ^ 5 - r9 ^ 10
  set W1n := (1 + r1 * r3 ^ 3) ^ 2
  set W3n := (1 + r3 * r9 ^ 3) ^ 2
  set J07n := (1 + r1 * r9) ^ 2
  set φu := 1 - u - u ^ 2
  have hLHS_lin : u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) =
      -L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) := by
    have h1 : (9 : ℤ⟦X⟧) * (u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) +
        L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2)) = 0 :=
      (hcu.pow 5).mul_left_cancel (by
        rw [mul_zero]
        exact cancel_pow cancel_r9 4 (cancel_pow cancel_r3 4 (cancel_pow cancel_R5 2
          (ring_resolvent_LHS_lin heq2 hu_rel hc2 hrel))))
    have h0 : u * c * (W1n * r3 * r9 ^ 3 * J07n ^ 2) +
        L_lin * (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) = 0 :=
      mul_intCast_cancel (by decide : (9 : ℤ) ≠ 0) (by simpa using h1)
    linear_combination h0
  have hs5 : (r1 ^ 5 * r9 ^ 5 - 1) * u ^ 9 * c = r9 ^ 5 * s5_lin :=
    sub_eq_zero.mp ((hcu.pow 4).mul_left_cancel (by
      rw [mul_zero]; exact cancel_pow cancel_R5 3 (ring_resolvent_s5_eq hu_rel hc2 hrel)))
  have hE12_lin : u ^ 10 * c * (E1n * E9n) = r1 ^ 5 * r9 ^ 5 * φu ^ 2 * E12_core :=
    sub_eq_zero.mp (hcu.mul_left_cancel (by
      rw [mul_zero]
      exact cancel_R5 (cancel_pow cancel_u 8 (ring_resolvent_E12_eq hu_rel hrel hs5))))
  have hE3 : E3n * u ^ 3 = -R5 * φu ^ 3 := by dsimp [E3n, R5, φu]; linear_combination -hrel
  have hC : L_lin ^ 2 * E12_core = u ^ 2 * c ^ 3 * φu ^ 8 := ring_resolvent_C_mod hrel
  have hpow6_r : (W1n * r3 * r9 ^ 3 * J07n ^ 2) ^ 6 * (E1n * E9n) ^ 3 * R5 ^ 10 =
      (W3n * r1 * r3 ^ 3 * (r1 * r9) ^ 2) ^ 6 * E3n ^ 10 * (r1 ^ 5 * r9 ^ 5) ^ 3 :=
    sub_eq_zero.mp ((hcu.pow 9).mul_left_cancel (by
      rw [mul_zero]
      exact cancel_pow cancel_u 36 (ring_resolvent_pow6 hLHS_lin hE12_lin hE3 hC)))
  -- Unexpand q^5 back to q with opaque binomial factors so `ring` never expands powers!
  set A1 := 1 - 11 * X * R1 ^ 5 - X ^ 2 * R1 ^ 10
  set A3 := 1 - 11 * X ^ 3 * R3 ^ 5 - X ^ 6 * R3 ^ 10
  set A9 := 1 - 11 * X ^ 9 * R9 ^ 5 - X ^ 18 * R9 ^ 10
  set Q1 := (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2
  set Q3 := (1 + X ^ 6 * R3 * R9 ^ 3) ^ 2
  set QJ := (1 + X ^ 2 * R1 * R9) ^ 2
  have hpow6_q :
      (Q1 * (R3 * R9 ^ 3) * QJ ^ 2) ^ 6 * (A1 * A9) ^ 3 * (R3 ^ 5) ^ 10 =
      (Q3 * (R1 * R3 ^ 3) * (R1 * R9) ^ 2) ^ 6 * A3 ^ 10 * (R1 ^ 5 * R9 ^ 5) ^ 3 := by
    refine expand_injective (k := 5) (by decide) ?_
    have hQ1 : Q1.expand 5 (by decide) = W1n := by
      dsimp [Q1, W1n, r1, r3, R1_5, R3_5]
      simp only [map_add, map_mul, map_pow, map_one, PowerSeries.expand_X]; ring
    have hQ3 : Q3.expand 5 (by decide) = W3n := by
      dsimp [Q3, W3n, r3, r9, R3_5, R9_5]
      simp only [map_add, map_mul, map_pow, map_one, PowerSeries.expand_X]; ring
    have hQJ : QJ.expand 5 (by decide) = J07n := by
      dsimp [QJ, J07n, r1, r9, R1_5, R9_5]
      simp only [map_add, map_mul, map_pow, map_one, PowerSeries.expand_X]; ring
    have hA1 : A1.expand 5 (by decide) = E1n := by
      dsimp [A1, E1n, r1, R1_5]
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]; ring
    have hA3 : A3.expand 5 (by decide) = E3n := by
      dsimp [A3, E3n, r3, R3_5]
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]; ring
    have hA9 : A9.expand 5 (by decide) = E9n := by
      dsimp [A9, E9n, r9, R9_5]
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]; ring
    simp only [map_mul, map_pow, hQ1, hQ3, hQJ, hA1, hA3, hA9]
    refine mul_X_pow_cancel (k := 330) ?_
    have hr1_p : r1 = X * R1_5 := rfl
    have hr3_p : r3 = X ^ 3 * R3_5 := rfl
    have hr9_p : r9 = X ^ 9 * R9_5 := rfl
    have hR5_p : R5 = X ^ 15 * R3_5 ^ 5 := by dsimp [R5, r3]; ring
    rw [hr1_p, hr3_p, hr9_p, hR5_p] at hpow6_r
    exact ring_resolvent_unexpand hpow6_r
  set f1 := eulerProd ℤ; set f3 := eulerProdPow ℤ 3; set f5 := eulerProdPow ℤ 5
  set f9 := eulerProdPow ℤ 9; set f15 := eulerProdPow ℤ 15; set f45 := eulerProdPow ℤ 45
  have h7b1 : A1 * f5 ^ 6 = R1 ^ 5 * f1 ^ 6 := LN_p364_eq7b_cleared ℤ
  have h7b3 : A3 * f15 ^ 6 = R3 ^ 5 * f3 ^ 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simpa only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, A3,
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide),
      show ((X : ℤ⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] using h
  have h7b9 : A9 * f45 ^ 6 = R9 ^ 5 * f9 ^ 6 := by
    have h := congrArg (PowerSeries.expand 9 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simpa only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, A9,
      expand_eulerProdPow ℤ (m := 5) (n := 9) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 9) (by decide),
      show ((X : ℤ⟦X⟧) ^ 9) ^ 2 = X ^ 18 by ring] using h
  have hid07_sq : f1 * f5 * f9 * f45 * QJ = R1 * R9 * f3 ^ 4 := by
    have hRG1 : R1 * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
    have hRG9 : R9 * (rogersG ℤ).expand 9 (by decide) = (rogersH ℤ).expand 9 (by decide) := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 9 (by decide)) hRG1
    have hG1 : (rogersG ℤ) ^ 2 * R1 * f1 = f5 := by
      have h := rogersG_mul_rogersH_mul_eulerProd ℤ; rw [← hRG1] at h; linear_combination h
    have hG9 : ((rogersG ℤ).expand 9 (by decide)) ^ 2 * R9 * f9 = f45 := by
      have h := congrArg (PowerSeries.expand 9 (by decide)) hG1
      simpa only [map_mul, map_pow, f1, f5,
        expand_eulerProdPow ℤ (m := 5) (n := 9) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 9) (by decide)] using h
    have h07' : f1 * f9 * (rogersG ℤ * (rogersG ℤ).expand 9 (by decide) *
        (1 + X ^ 2 * R1 * R9)) = f3 ^ 2 := by
      have h07 := LN_p236_id07_cleared ℤ
      calc f1 * f9 * (rogersG ℤ * (rogersG ℤ).expand 9 (by decide) * (1 + X ^ 2 * R1 * R9))
          = f1 * f9 * (rogersG ℤ * (rogersG ℤ).expand 9 (by decide) +
              X ^ 2 * ((R1 * rogersG ℤ) * (R9 * (rogersG ℤ).expand 9 (by decide)))) := by ring
        _ = f3 ^ 2 := by rw [hRG1, hRG9]; exact h07
    calc f1 * f5 * f9 * f45 * QJ
        = R1 * R9 * (f1 * f9 * (rogersG ℤ * (rogersG ℤ).expand 9 (by decide) *
            (1 + X ^ 2 * R1 * R9))) ^ 2 := by rw [← hG1, ← hG9]; dsimp [QJ]; ring
      _ = R1 * R9 * f3 ^ 4 := by rw [h07']; ring
  set W_num : ℤ⟦X⟧ := f5 ^ 5 * f3 * (R1 * R3 ^ 3)
  set W_den : ℤ⟦X⟧ := f1 * f15 ^ 5 * Q1
  have hW_den0 : W_den.constantCoeff = 1 := by simp [W_den, Q1, f1, f15]
  have hW_num0 : W_num.constantCoeff = 1 := by simp [W_num, f5, f3, R1, R3]
  set F : ℤ⟦X⟧ := W_num * PowerSeries.invOfUnit W_den 1
  have hF0 : F.constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff (PowerSeries.invOfUnit_mul W_den 1 hW_den0)
    rw [map_mul, hW_den0, mul_one, map_one] at h; simp [F, hW_num0, h]
  have hFW : F * W_den = W_num := by
    dsimp [F]; rw [mul_assoc, PowerSeries.invOfUnit_mul W_den 1 hW_den0, mul_one]
  set W_num3 : ℤ⟦X⟧ := f15 ^ 5 * f9 * (R3 * R9 ^ 3)
  set W_den3 : ℤ⟦X⟧ := f3 * f45 ^ 5 * Q3
  have hFW3 : F.expand 3 (by decide) * W_den3 = W_num3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hFW
    have hR9' : R3.expand 3 (by decide) = R9 := expand_expand_eq ℤ (by decide) (by decide) _
    simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.expand_X, W_num, W_den, Q1, Q3,
      W_num3, W_den3, f1, f3, f5, f9, f15, f45, hR9',
      expand_eulerProdPow ℤ (m := 3) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 15) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide),
      show ((X : ℤ⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] using h
  have hF6 : F ^ 6 = (F.expand 3 (by decide)) ^ 6 := by
    have hU : IsUnit (W_den ^ 6 * W_den3 ^ 6 * (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) *
        (A1 ^ 3 * A9 ^ 3 * A3 ^ 10) * QJ ^ 12 * (f1 * f5 * f9 * f45) ^ 12) := by
      have h1 : IsUnit (W_den ^ 6) := (isUnit_of_constantCoeff_eq_one hW_den0).pow 6
      have h2 : IsUnit (W_den3 ^ 6) :=
        (isUnit_of_constantCoeff_eq_one (by simp [W_den3, Q3, f3, f45])).pow 6
      have h3 : IsUnit (f5 ^ 18 * f45 ^ 18 * f15 ^ 60) :=
        (((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 18).mul
          ((isUnit_eulerProdPow ℤ (k := 45) (by decide)).pow 18)).mul
          ((isUnit_eulerProdPow ℤ (k := 15) (by decide)).pow 60)
      have ha1 : IsUnit A1 := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [A1]
      have ha3 : IsUnit A3 := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [A3]
      have ha9 : IsUnit A9 := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [A9]
      have h5 : IsUnit (QJ ^ 12) := (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [QJ] : IsUnit QJ).pow 12
      have h6 : IsUnit ((f1 * f5 * f9 * f45) ^ 12) :=
        ((((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (k := 5) (by decide))).mul
          (isUnit_eulerProdPow ℤ (k := 9) (by decide))).mul
          (isUnit_eulerProdPow ℤ (k := 45) (by decide))).pow 12
      exact ((((h1.mul h2).mul h3).mul (((ha1.pow 3).mul (ha9.pow 3)).mul (ha3.pow 10))).mul h5).mul h6
    apply hU.mul_left_cancel
    exact ring_resolvent_F6 hFW hFW3 h7b1 h7b3 h7b9 hid07_sq hpow6_q
  have hF1 : F = 1 := eq_one_of_eq_expand (by decide) hF0
    (eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (6 : ℕ) ≠ 0) hF0 (by simp [hF0]) hF6)
  rw [hF1, one_mul] at hFW
  exact hFW.symm

/-- **Level-15 Rogers–Ramanujan Cubic-Product Identity** over any commutative ring `R`:
`(G(q) G(q³)³ + q² H(q) H(q³)³) * f(-q) f(-q³) f(-q¹⁵) = f(-q⁵)³`. -/
theorem level15_rogersG_cube_identity (R : Type*) [CommRing R] :
    (rogersG R * ((rogersG R).expand 3 (by decide)) ^ 3 +
      X ^ 2 * (rogersH R * ((rogersH R).expand 3 (by decide)) ^ 3)) *
      eulerProd R * eulerProdPow R 3 * eulerProdPow R 15 =
    (eulerProdPow R 5) ^ 3 := by
  suffices hZ : (rogersG ℤ * ((rogersG ℤ).expand 3 (by decide)) ^ 3 +
      X ^ 2 * (rogersH ℤ * ((rogersH ℤ).expand 3 (by decide)) ^ 3)) *
      eulerProd ℤ * eulerProdPow ℤ 3 * eulerProdPow ℤ 15 = (eulerProdPow ℤ 5) ^ 3 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X, map_expand, map_rogersG, map_rogersH,
      map_eulerProd, map_eulerProdPow] using h
  set G1 := rogersG ℤ; set H1 := rogersH ℤ
  set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  set R1 := rogersCF ℤ; set R3 := R1.expand 3 (by decide)
  set f1 := eulerProd ℤ; set f3 := eulerProdPow ℤ 3
  set f5 := eulerProdPow ℤ 5; set f15 := eulerProdPow ℤ 15
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRG3 : R3 * G3 = H3 := by
    simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hG1 : G1 ^ 2 * R1 * f1 = f5 := by
    have h : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
    rw [← hRG1] at h; linear_combination h
  have hG3 : G3 ^ 2 * R3 * f3 = f15 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5,
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using h
  have hsq : ((G1 * G3 ^ 3 + X ^ 2 * (H1 * H3 ^ 3)) * f1 * f3 * f15) ^ 2 = (f5 ^ 3) ^ 2 := by
    have hu : IsUnit (R1 * R3 ^ 3 * f3) :=
      ((isUnit_rogersCF ℤ).mul (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 3)).mul
        (isUnit_eulerProdPow ℤ (k := 3) (by decide))
    apply hu.mul_left_cancel
    have hsum : G1 * G3 ^ 3 + X ^ 2 * (H1 * H3 ^ 3) = G1 * G3 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) := by
      rw [← hRG1, ← hRG3]; ring
    rw [hsum]
    calc R1 * R3 ^ 3 * f3 * (G1 * G3 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) * f1 * f3 * f15) ^ 2
        = (G1 ^ 2 * R1 * f1) * (G3 ^ 2 * R3 * f3) ^ 3 * f1 * f15 ^ 2 *
            (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2 := by ring
      _ = f5 * (f1 * f15 ^ 5 * (1 + X ^ 2 * R1 * R3 ^ 3) ^ 2) := by rw [hG1, hG3]; ring
      _ = f5 * (f5 ^ 5 * f3 * (R1 * R3 ^ 3)) := by rw [← level15_eta_W ℤ]
      _ = R1 * R3 ^ 3 * f3 * (f5 ^ 3) ^ 2 := by ring
  exact eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
    (by simp [G1, G3, f1, f3, f15]) (by simp [f5]) hsq

private lemma fTheta_7_8_mul_2_13 (R : Type*) [CommRing R] :
    fTheta (-(X ^ 7) : R⟦X⟧) (-(X ^ 8)) * fTheta (-(X ^ 2)) (-(X ^ 13)) *
      fTheta (-(X ^ 3)) (-(X ^ 12)) * eulerProdPow R 5 =
    fTheta (-(X ^ 2)) (-(X ^ 3)) * (eulerProdPow R 15) ^ 3 := by
  have hq5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hm2 := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 2) (q := X ^ 5) hq5 (m := 3) (by decide)
  have hm3 := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 3) (q := X ^ 5) hq5 (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
    pow_one] at hm2 hm3
  rw [show ((X : R⟦X⟧) ^ 5) ^ 3 = X ^ 15 by ring, show (X : R⟦X⟧) ^ 2 * X ^ 5 = X ^ 7 by ring,
    show (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 12 by ring] at hm2
  rw [show ((X : R⟦X⟧) ^ 5) ^ 3 = X ^ 15 by ring, show (X : R⟦X⟧) ^ 3 * X ^ 5 = X ^ 8 by ring,
    show (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 13 by ring] at hm3
  unfold fTheta
  rw [show (-((X : R⟦X⟧) ^ 7)) * (-((X : R⟦X⟧) ^ 8)) = X ^ 15 by ring,
    show (-((X : R⟦X⟧) ^ 2)) * (-((X : R⟦X⟧) ^ 13)) = X ^ 15 by ring,
    show (-((X : R⟦X⟧) ^ 3)) * (-((X : R⟦X⟧) ^ 12)) = X ^ 15 by ring,
    show (-((X : R⟦X⟧) ^ 2)) * (-((X : R⟦X⟧) ^ 3)) = X ^ 5 by ring]
  simp only [neg_neg]
  rw [show qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 15) = eulerProdPow R 15 from rfl,
    show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl, hm2, hm3]
  ring

private lemma fTheta_4_11_mul_1_14 (R : Type*) [CommRing R] :
    fTheta (-(X ^ 4) : R⟦X⟧) (-(X ^ 11)) * fTheta (-X) (-(X ^ 14)) *
      fTheta (-(X ^ 6)) (-(X ^ 9)) * eulerProdPow R 5 =
    fTheta (-X) (-(X ^ 4)) * (eulerProdPow R 15) ^ 3 := by
  have hq5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hm1 := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := X ^ 5) hq5 (m := 3) (by decide)
  have hm4 := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 4) (q := X ^ 5) hq5 (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
    pow_one] at hm1 hm4
  rw [show ((X : R⟦X⟧) ^ 5) ^ 3 = X ^ 15 by ring, show (X : R⟦X⟧) * X ^ 5 = X ^ 6 by ring,
    show (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 11 by ring] at hm1
  rw [show ((X : R⟦X⟧) ^ 5) ^ 3 = X ^ 15 by ring, show (X : R⟦X⟧) ^ 4 * X ^ 5 = X ^ 9 by ring,
    show (X : R⟦X⟧) ^ 4 * ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 14 by ring] at hm4
  unfold fTheta
  rw [show (-((X : R⟦X⟧) ^ 4)) * (-((X : R⟦X⟧) ^ 11)) = X ^ 15 by ring,
    show (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 14)) = X ^ 15 by ring,
    show (-((X : R⟦X⟧) ^ 6)) * (-((X : R⟦X⟧) ^ 9)) = X ^ 15 by ring,
    show (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 4)) = X ^ 5 by ring]
  simp only [neg_neg]
  rw [show qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 15) = eulerProdPow R 15 from rfl,
    show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl, hm1, hm4]
  ring

private lemma fTheta_neg_six_nine (R : Type*) [CommRing R] :
    fTheta (-(X ^ 6) : R⟦X⟧) (-(X ^ 9)) = eulerProdPow R 3 * (rogersG R).expand 3 (by decide) := by
  have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_two_three R)
  rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, map_pow,
    PowerSeries.expand_X, map_mul, ← eulerProdPow_eq_expand R (k := 3) (by decide)] at h
  simpa only [show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring,
    show ((X : R⟦X⟧) ^ 3) ^ 3 = X ^ 9 by ring] using h

private lemma fTheta_neg_three_twelve (R : Type*) [CommRing R] :
    fTheta (-(X ^ 3) : R⟦X⟧) (-(X ^ 12)) = eulerProdPow R 3 * (rogersH R).expand 3 (by decide) := by
  have h := congrArg (PowerSeries.expand 3 (by decide)) (fTheta_neg_one_four R)
  rw [expand_fTheta (by decide) (by simp), map_neg, map_neg, map_pow, PowerSeries.expand_X,
    map_mul, ← eulerProdPow_eq_expand R (k := 3) (by decide)] at h
  simpa only [show ((X : R⟦X⟧) ^ 3) ^ 4 = X ^ 12 by ring] using h

/-- Catalog ID: LN_p054_mod_cub2
**Book p. 54 Cubic 5-Dissection Theta Identity `A³ + B³`** (cleared-denominator form over any
commutative ring `R`):
`f(-q³, -q¹²) * (f³(-q⁷, -q⁸) + q³ f³(-q², -q¹³)) = f(-q⁶, -q⁹) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub2_cleared (R : Type*) [CommRing R] :
    fTheta (-(X ^ 3) : R⟦X⟧) (-(X ^ 12)) *
      ((fTheta (-(X ^ 7)) (-(X ^ 8))) ^ 3 + X ^ 3 * (fTheta (-(X ^ 2)) (-(X ^ 13))) ^ 3) =
    fTheta (-(X ^ 6)) (-(X ^ 9)) * (eulerProdPow R 5) ^ 3 := by
  set A := fTheta (-(X ^ 7) : R⟦X⟧) (-(X ^ 8)); set B := X * fTheta (-(X ^ 2) : R⟦X⟧) (-(X ^ 13))
  set G1 := rogersG R; set H1 := rogersH R
  set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  set R1 := rogersCF R; set R3 := R1.expand 3 (by decide)
  set f1 := eulerProd R; set f3 := eulerProdPow R 3; set f5 := eulerProdPow R 5; set f15 := eulerProdPow R 15
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG R
  have hRG3 : R3 * G3 = H3 := by simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd R
  have hGH3 : G3 * H3 * f3 = f15 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hGH1
    simpa only [map_mul, f1, f5, expand_eulerProdPow R (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (k := 3) (by decide)] using h
  have hAB_sum : R1 * (A + B) = f5 := by
    have h := LN_p054_mod_cub1_cleared R; rw [fTheta_neg_one_four, fTheta_neg_two_three] at h
    apply ((isUnit_eulerProd R).mul (isUnit_rogersG R)).mul_left_cancel
    calc f1 * G1 * (R1 * (A + B)) = f1 * (R1 * G1) * (A + B) := by ring
      _ = f1 * G1 * f5 := by rw [hRG1]; exact h
  have hAB_prod : A * B * H1 = X * f15 ^ 2 * G3 := by
    have hp := fTheta_7_8_mul_2_13 R; rw [fTheta_neg_three_twelve, fTheta_neg_two_three] at hp
    have hu : IsUnit (f3 * H3 * f5) :=
      ((isUnit_eulerProdPow R (k := 3) (by decide)).mul
        ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersH R))).mul (isUnit_eulerProdPow R (k := 5) (by decide))
    apply hu.mul_right_cancel
    calc A * B * H1 * (f3 * H3 * f5) = X * H1 * (A * fTheta (-(X ^ 2)) (-(X ^ 13)) * (f3 * H3) * f5) := by dsimp [A, B]; ring
      _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
      _ = X * f5 * f15 ^ 2 * (G3 * H3 * f3) := by rw [hGH1, ← hGH3]
      _ = X * f15 ^ 2 * G3 * (f3 * H3 * f5) := by ring
  have hmaster : (1 + X ^ 2 * R1 * R3 ^ 3) * (A * B) = X * R3 * f5 ^ 2 := by
    have hu : IsUnit (G1 * H1 * G3 ^ 3 * f1 * f3 * f15) :=
      ((((((isUnit_rogersG R).mul (isUnit_rogersH R)).mul
        (((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersG R)).pow 3)).mul
        (isUnit_eulerProd R)).mul (isUnit_eulerProdPow R (k := 3) (by decide))).mul
        (isUnit_eulerProdPow R (k := 15) (by decide)))
    apply hu.mul_left_cancel
    calc G1 * H1 * G3 ^ 3 * f1 * f3 * f15 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (A * B))
        = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (A * B * H1) := by ring
      _ = f5 ^ 3 * (X * f15 ^ 2 * G3) := by rw [hRG1, hRG3, hAB_prod, level15_rogersG_cube_identity R]
      _ = X * (G1 * H1 * f1) * (G3 * (R3 * G3) * f3) * f15 * G3 * f5 ^ 2 := by rw [hRG3, hGH1, hGH3]; ring
      _ = G1 * H1 * G3 ^ 3 * f1 * f3 * f15 * (X * R3 * f5 ^ 2) := by ring
  rw [fTheta_neg_three_twelve, fTheta_neg_six_nine]
  have hA3B3 : A ^ 3 + X ^ 3 * (fTheta (-(X ^ 2) : R⟦X⟧) (-(X ^ 13))) ^ 3 =
      (A + B) ^ 3 - 3 * (A * B) * (A + B) := by dsimp [B]; ring
  rw [hA3B3]
  have hu : IsUnit (R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3)) :=
    ((isUnit_rogersCF R).pow 3).mul (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp)
  apply hu.mul_left_cancel
  have heq11 : (R3 - R1 ^ 3) * (1 + X ^ 2 * R1 * R3 ^ 3) = 3 * X * R1 ^ 2 * R3 ^ 2 := LN_p365_eq11 R
  calc R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * H3 * ((A + B) ^ 3 - 3 * (A * B) * (A + B)))
      = f3 * G3 * (1 + X ^ 2 * R1 * R3 ^ 3) * R3 * (R1 * (A + B)) ^ 3 -
          3 * f3 * G3 * R1 ^ 2 * R3 * (R1 * (A + B)) * ((1 + X ^ 2 * R1 * R3 ^ 3) * (A * B)) := by
            rw [← hRG3]; ring
    _ = f3 * G3 * f5 ^ 3 * (R3 * (1 + X ^ 2 * R1 * R3 ^ 3) - 3 * X * R1 ^ 2 * R3 ^ 2) := by
          rw [hAB_sum, hmaster]; ring
    _ = R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * G3 * f5 ^ 3) := by
          linear_combination f3 * G3 * f5 ^ 3 * heq11

/-- Catalog ID: LN_p054_mod_cub2
Field-division form over any field `K`:
`f³(-q⁷, -q⁸) + q³ f³(-q², -q¹³) = (f(-q⁶, -q⁹) / f(-q³, -q¹²)) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub2 {K : Type*} [Field K] :
    (fTheta (-(X ^ 7) : K⟦X⟧) (-(X ^ 8))) ^ 3 + X ^ 3 * (fTheta (-(X ^ 2)) (-(X ^ 13))) ^ 3 =
      fTheta (-(X ^ 6)) (-(X ^ 9)) * (fTheta (-(X ^ 3)) (-(X ^ 12)))⁻¹ * (eulerProdPow K 5) ^ 3 := by
  have hu : IsUnit (fTheta (-(X ^ 3) : K⟦X⟧) (-(X ^ 12))) := isUnit_fTheta (by simp) (by simp)
  have h := eq_mul_inv_of_mul_eq hu ((mul_comm _ _).trans (LN_p054_mod_cub2_cleared K))
  rw [h]; ring

/-- Catalog ID: LN_p054_mod_cub4
**Book p. 54 Dual Cubic 5-Dissection Theta Identity `C³ - D³`** (cleared-denominator form over any
commutative ring `R`):
`f(-q⁶, -q⁹) * (f³(-q⁴, -q¹¹) - q³ f³(-q, -q¹⁴)) = f(-q³, -q¹²) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub4_cleared (R : Type*) [CommRing R] :
    fTheta (-(X ^ 6) : R⟦X⟧) (-(X ^ 9)) *
      ((fTheta (-(X ^ 4)) (-(X ^ 11))) ^ 3 - X ^ 3 * (fTheta (-X) (-(X ^ 14))) ^ 3) =
    fTheta (-(X ^ 3)) (-(X ^ 12)) * (eulerProdPow R 5) ^ 3 := by
  set C := fTheta (-(X ^ 4) : R⟦X⟧) (-(X ^ 11)); set D := X * fTheta (-X : R⟦X⟧) (-(X ^ 14))
  set G1 := rogersG R; set H1 := rogersH R
  set G3 := G1.expand 3 (by decide); set H3 := H1.expand 3 (by decide)
  set R1 := rogersCF R; set R3 := R1.expand 3 (by decide)
  set f1 := eulerProd R; set f3 := eulerProdPow R 3; set f5 := eulerProdPow R 5; set f15 := eulerProdPow R 15
  have hRG1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG R
  have hRG3 : R3 * G3 = H3 := by simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hRG1
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd R
  have hGH3 : G3 * H3 * f3 = f15 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hGH1
    simpa only [map_mul, f1, f5, expand_eulerProdPow R (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (k := 3) (by decide)] using h
  have hCD_diff : C - D = R1 * f5 := by
    have h := LN_p054_mod_cub3_cleared R; rw [fTheta_neg_one_four, fTheta_neg_two_three] at h
    have h' : f1 * G1 * (C - D) = f1 * H1 * f5 := h
    apply ((isUnit_eulerProd R).mul (isUnit_rogersG R)).mul_left_cancel
    calc f1 * G1 * (C - D) = f1 * (R1 * G1) * f5 := by rw [h', ← hRG1]
      _ = f1 * G1 * (R1 * f5) := by ring
  have hCD_prod : C * D * G1 = X * f15 ^ 2 * H3 := by
    have hp := fTheta_4_11_mul_1_14 R; rw [fTheta_neg_six_nine, fTheta_neg_one_four] at hp
    have hu : IsUnit (f3 * G3 * f5) :=
      ((isUnit_eulerProdPow R (k := 3) (by decide)).mul
        ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersG R))).mul (isUnit_eulerProdPow R (k := 5) (by decide))
    apply hu.mul_right_cancel
    calc C * D * G1 * (f3 * G3 * f5) = X * G1 * (C * fTheta (-X) (-(X ^ 14)) * (f3 * G3) * f5) := by dsimp [C, D]; ring
      _ = X * (G1 * H1 * f1) * f15 ^ 2 * f15 := by rw [hp]; ring
      _ = X * f5 * f15 ^ 2 * (G3 * H3 * f3) := by rw [hGH1, ← hGH3]
      _ = X * f15 ^ 2 * H3 * (f3 * G3 * f5) := by ring
  have hmaster : (1 + X ^ 2 * R1 * R3 ^ 3) * (C * D) = X * R1 * R3 ^ 2 * f5 ^ 2 := by
    have hu : IsUnit (G1 ^ 2 * G3 ^ 3 * f1 * f3 * f15) :=
      (((((isUnit_rogersG R).pow 2).mul
        (((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersG R)).pow 3)).mul
        (isUnit_eulerProd R)).mul (isUnit_eulerProdPow R (k := 3) (by decide))).mul
        (isUnit_eulerProdPow R (k := 15) (by decide))
    apply hu.mul_left_cancel
    calc G1 ^ 2 * G3 ^ 3 * f1 * f3 * f15 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (C * D))
        = ((G1 * G3 ^ 3 + X ^ 2 * ((R1 * G1) * (R3 * G3) ^ 3)) * f1 * f3 * f15) * (C * D * G1) := by ring
      _ = f5 ^ 3 * (X * f15 ^ 2 * H3) := by rw [hRG1, hRG3, hCD_prod, level15_rogersG_cube_identity R]
      _ = X * (G1 * (R1 * G1) * f1) * (G3 * (R3 * G3) * f3) * f15 * (R3 * G3) * f5 ^ 2 := by
            rw [hRG1, hRG3, hGH1, hGH3]; ring
      _ = G1 ^ 2 * G3 ^ 3 * f1 * f3 * f15 * (X * R1 * R3 ^ 2 * f5 ^ 2) := by ring
  rw [fTheta_neg_six_nine, fTheta_neg_three_twelve]
  have hC3D3 : C ^ 3 - X ^ 3 * (fTheta (-X : R⟦X⟧) (-(X ^ 14))) ^ 3 =
      (C - D) ^ 3 + 3 * (C * D) * (C - D) := by dsimp [D]; ring
  rw [hC3D3, hCD_diff]
  have hu : IsUnit (1 + X ^ 2 * R1 * R3 ^ 3) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hu.mul_left_cancel
  have heq11 : (R3 - R1 ^ 3) * (1 + X ^ 2 * R1 * R3 ^ 3) = 3 * X * R1 ^ 2 * R3 ^ 2 := LN_p365_eq11 R
  calc (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * G3 * ((R1 * f5) ^ 3 + 3 * (C * D) * (R1 * f5)))
      = f3 * G3 * f5 ^ 3 * R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) +
          3 * f3 * G3 * R1 * f5 * ((1 + X ^ 2 * R1 * R3 ^ 3) * (C * D)) := by ring
    _ = f3 * G3 * f5 ^ 3 * (R1 ^ 3 * (1 + X ^ 2 * R1 * R3 ^ 3) + 3 * X * R1 ^ 2 * R3 ^ 2) := by
          rw [hmaster]; ring
    _ = (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * (R3 * G3) * f5 ^ 3) := by
          linear_combination -f3 * G3 * f5 ^ 3 * heq11
    _ = (1 + X ^ 2 * R1 * R3 ^ 3) * (f3 * H3 * f5 ^ 3) := by rw [hRG3]

/-- Catalog ID: LN_p054_mod_cub4
Field-division form over any field `K`:
`f³(-q⁴, -q¹¹) - q³ f³(-q, -q¹⁴) = (f(-q³, -q¹²) / f(-q⁶, -q⁹)) * f³(-q⁵)`. -/
theorem LN_p054_mod_cub4 {K : Type*} [Field K] :
    (fTheta (-(X ^ 4) : K⟦X⟧) (-(X ^ 11))) ^ 3 - X ^ 3 * (fTheta (-X) (-(X ^ 14))) ^ 3 =
      fTheta (-(X ^ 3)) (-(X ^ 12)) * (fTheta (-(X ^ 6)) (-(X ^ 9)))⁻¹ * (eulerProdPow K 5) ^ 3 := by
  have hu : IsUnit (fTheta (-(X ^ 6) : K⟦X⟧) (-(X ^ 9))) := isUnit_fTheta (by simp) (by simp)
  have h := eq_mul_inv_of_mul_eq hu ((mul_comm _ _).trans (LN_p054_mod_cub4_cleared K))
  rw [h]; ring

end CubicDissections

/-! ### Section 3: Book p. 56 Rational Level-5 `φ`/`ψ`-Identities (`LN_p056_mod_01`–`LN_p056_mod_03`) -/

section Level5PhiPsi

/-- Core `κ`-parametrization bundle extracted from `rr_param_k_master_int` in `ℤ⟦X⟧`
(publicly reused by `LostNotebook.Wave3.SchlafliCore`). -/
theorem level5_kappa_bundle_int :
    let f1 : ℤ⟦X⟧ := eulerProd ℤ
    let f2 : ℤ⟦X⟧ := eulerProdPow ℤ 2
    let f5 : ℤ⟦X⟧ := eulerProdPow ℤ 5
    let f10 : ℤ⟦X⟧ := eulerProdPow ℤ 10
    let ψ1 : ℤ⟦X⟧ := ramanujanPsi ℤ
    let ψ5 : ℤ⟦X⟧ := (ramanujanPsi ℤ).expand 5 (by decide)
    let φm1 : ℤ⟦X⟧ := negSubst ℤ (ramanujanPhi ℤ)
    let φm5 : ℤ⟦X⟧ := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
    let κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
    let κ : ℤ⟦X⟧ := X * κ₁
    κ₁ * ψ1 ^ 2 = (1 + κ) * ψ5 ^ 2 ∧
    φm1 ^ 2 = (1 - 4 * κ) * φm5 ^ 2 ∧
    κ₁ * f1 ^ 6 = (1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6 ∧
    κ₁ ^ 2 * f2 ^ 6 = (1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6 := by
  intro f1 f2 f5 f10 ψ1 ψ5 φm1 φm5 κ₁ κ
  have hm := rr_param_k_master_int
  set R1 := rogersCF ℤ; set R2 := (rogersCF ℤ).expand 2 (by decide)
  set k : ℤ⟦X⟧ := X * R1 * R2 ^ 2
  have hk_eq : k = κ * (1 - k ^ 2) := hm.1
  have h1k2u : IsUnit (1 - k ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [k]
  have hκ₁_k : κ₁ * (1 - k ^ 2) = R1 * R2 ^ 2 := mul_X_cancel (by
    calc X * (κ₁ * (1 - k ^ 2)) = κ * (1 - k ^ 2) := by dsimp [κ]; ring
      _ = X * (R1 * R2 ^ 2) := hk_eq.symm.trans (by dsimp [k]; ring))
  have hκ_psi : κ₁ * ψ1 ^ 2 = (1 + κ) * ψ5 ^ 2 := (h1k2u.pow 2).mul_left_cancel (by
    calc (1 - k ^ 2) ^ 2 * (κ₁ * ψ1 ^ 2) = (1 - k ^ 2) * (R1 * R2 ^ 2 * ψ1 ^ 2) := by rw [← hκ₁_k]; ring
      _ = (1 - k ^ 2) * ((1 + k - k ^ 2) * ψ5 ^ 2) := by rw [← hm.2.2.2.2.1]
      _ = (1 - k ^ 2) ^ 2 * ((1 + κ) * ψ5 ^ 2) := by linear_combination (1 - k ^ 2) * ψ5 ^ 2 * hk_eq)
  have hκ_phi : φm1 ^ 2 = (1 - 4 * κ) * φm5 ^ 2 := h1k2u.mul_left_cancel (by
    calc (1 - k ^ 2) * φm1 ^ 2 = (1 - 4 * k - k ^ 2) * φm5 ^ 2 := hm.2.2.2.2.2
      _ = (1 - k ^ 2) * ((1 - 4 * κ) * φm5 ^ 2) := by linear_combination -4 * φm5 ^ 2 * hk_eq)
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
  have hf1_6 : ψ1 ^ 2 * φm1 ^ 4 = f1 ^ 6 :=
    (((isUnit_eulerProd ℤ).pow 2).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 4)).mul_left_cancel (by
      calc f1 ^ 2 * f2 ^ 4 * (ψ1 ^ 2 * φm1 ^ 4) = (f1 * ψ1) ^ 2 * (φm1 * f2) ^ 4 := by ring
        _ = f1 ^ 2 * f2 ^ 4 * f1 ^ 6 := by rw [hpsi1_f, hphi1_f]; ring)
  have hf5_6 : ψ5 ^ 2 * φm5 ^ 4 = f5 ^ 6 :=
    (((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 2).mul
      ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 4)).mul_left_cancel (by
      calc f5 ^ 2 * f10 ^ 4 * (ψ5 ^ 2 * φm5 ^ 4) = (f5 * ψ5) ^ 2 * (φm5 * f10) ^ 4 := by ring
        _ = f5 ^ 2 * f10 ^ 4 * f5 ^ 6 := by rw [hpsi5_f, hphi5_f]; ring)
  have hf2_6 : ψ1 ^ 4 * φm1 ^ 2 = f2 ^ 6 :=
    (((isUnit_eulerProd ℤ).pow 4).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2)).mul_left_cancel (by
      calc f1 ^ 4 * f2 ^ 2 * (ψ1 ^ 4 * φm1 ^ 2) = (f1 * ψ1) ^ 4 * (φm1 * f2) ^ 2 := by ring
        _ = f1 ^ 4 * f2 ^ 2 * f2 ^ 6 := by rw [hpsi1_f, hphi1_f]; ring)
  have hf10_6 : ψ5 ^ 4 * φm5 ^ 2 = f10 ^ 6 :=
    (((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 4).mul
      ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 2)).mul_left_cancel (by
      calc f5 ^ 4 * f10 ^ 2 * (ψ5 ^ 4 * φm5 ^ 2) = (f5 * ψ5) ^ 4 * (φm5 * f10) ^ 2 := by ring
        _ = f5 ^ 4 * f10 ^ 2 * f10 ^ 6 := by rw [hpsi5_f, hphi5_f]; ring)
  refine ⟨hκ_psi, hκ_phi, ?_, ?_⟩
  · rw [← hf1_6, ← hf5_6]
    calc κ₁ * (ψ1 ^ 2 * φm1 ^ 4) = (κ₁ * ψ1 ^ 2) * (φm1 ^ 2) ^ 2 := by ring
      _ = (1 + κ) * (1 - 4 * κ) ^ 2 * (ψ5 ^ 2 * φm5 ^ 4) := by rw [hκ_psi, hκ_phi]; ring
  · rw [← hf2_6, ← hf10_6]
    calc κ₁ ^ 2 * (ψ1 ^ 4 * φm1 ^ 2) = (κ₁ * ψ1 ^ 2) ^ 2 * φm1 ^ 2 := by ring
      _ = (1 + κ) ^ 2 * (1 - 4 * κ) * (ψ5 ^ 4 * φm5 ^ 2) := by rw [hκ_psi, hκ_phi]; ring

private lemma isUnit_level5_kappa1 :
    IsUnit (((eulerProdPow ℤ 10 * PowerSeries.invOfUnit (eulerProdPow ℤ 5) 1) ^ 5) *
      (eulerProd ℤ * PowerSeries.invOfUnit (eulerProdPow ℤ 2) 1)) := by
  have h1 : IsUnit (eulerProdPow ℤ 10 * PowerSeries.invOfUnit (eulerProdPow ℤ 5) 1) :=
    (isUnit_eulerProdPow ℤ (k := 10) (by decide)).mul (isUnit_of_constantCoeff_eq_one (by
      have h := congrArg PowerSeries.constantCoeff
        (PowerSeries.invOfUnit_mul (eulerProdPow ℤ 5) 1 (by simp))
      rw [map_mul, map_one, constantCoeff_eulerProdPow ℤ (by decide), mul_one] at h; exact h))
  have h2 : IsUnit (eulerProd ℤ * PowerSeries.invOfUnit (eulerProdPow ℤ 2) 1) :=
    (isUnit_eulerProd ℤ).mul (isUnit_of_constantCoeff_eq_one (by
      have h := congrArg PowerSeries.constantCoeff
        (PowerSeries.invOfUnit_mul (eulerProdPow ℤ 2) 1 (by simp))
      rw [map_mul, map_one, constantCoeff_eulerProdPow ℤ (by decide), mul_one] at h; exact h))
  exact (h1.pow 5).mul h2

private lemma div_eq_mul_div_of_cleared {K : Type*} [Field K] {a b c d e f : K⟦X⟧}
    (hb : IsUnit b) (hd : IsUnit d) (hf : IsUnit f) (h : a * d * f = b * c * e) :
    a * b⁻¹ = c * d⁻¹ * (e * f⁻¹) := by
  have hib : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mp hb).ne_zero
  have hid : d * d⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mp hd).ne_zero
  have hif : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mp hf).ne_zero
  apply ((hb.mul hd).mul hf).mul_right_cancel
  calc a * b⁻¹ * (b * d * f) = (b * b⁻¹) * (a * d * f) := by ring
    _ = 1 * (b * c * e) := by rw [hib, h]
    _ = b * c * e * (d * d⁻¹) * (f * f⁻¹) := by rw [hid, hif]; ring
    _ = c * d⁻¹ * (e * f⁻¹) * (b * d * f) := by ring

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p056_mod_01
**Book p. 56 Level-5 `η`-to-`φ` Rational Identity** (cleared-denominator form over any commutative
ring `R`):
`f⁶(-q) * φ⁴(-q⁵) * (φ²(-q⁵) - φ²(-q)) = q * f⁶(-q⁵) * φ⁴(-q) * (5 φ²(-q⁵) - φ²(-q))`. -/
theorem LN_p056_mod_01_cleared :
    (eulerProd R) ^ 6 * ((negSubst R (ramanujanPhi R)).expand 5 (by decide)) ^ 4 *
      (((negSubst R (ramanujanPhi R)).expand 5 (by decide)) ^ 2 -
        (negSubst R (ramanujanPhi R)) ^ 2) =
    X * (eulerProdPow R 5) ^ 6 * (negSubst R (ramanujanPhi R)) ^ 4 *
      (5 * ((negSubst R (ramanujanPhi R)).expand 5 (by decide)) ^ 2 -
        (negSubst R (ramanujanPhi R)) ^ 2) := by
  suffices hZ : (eulerProd ℤ) ^ 6 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 4 *
      (((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2 -
        (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) =
      X * (eulerProdPow ℤ 5) ^ 6 * (negSubst ℤ (ramanujanPhi ℤ)) ^ 4 *
        (5 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2 -
          (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
      map_eulerProd, map_eulerProdPow, map_ramanujanPhi] using h
  have hb := level5_kappa_bundle_int
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set φm1 := negSubst ℤ (ramanujanPhi ℤ); set φm5 := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ : ℤ⟦X⟧ := X * κ₁
  calc f1 ^ 6 * φm5 ^ 4 * (φm5 ^ 2 - φm1 ^ 2)
      = 4 * X * (κ₁ * f1 ^ 6) * φm5 ^ 6 := by rw [hb.2.1]; ring
    _ = X * f5 ^ 6 * ((1 - 4 * κ) * φm5 ^ 2) ^ 2 * (5 * φm5 ^ 2 - (1 - 4 * κ) * φm5 ^ 2) := by
          rw [hb.2.2.1]; ring
    _ = X * f5 ^ 6 * φm1 ^ 4 * (5 * φm5 ^ 2 - φm1 ^ 2) := by rw [← hb.2.1]; ring

/-- Catalog ID: LN_p056_mod_02
**Book p. 56 Level-5 `f⁶(-q²) / f⁶(-q¹⁰)` `ψ`-Identity** (cleared-denominator form over any
commutative ring `R`):
`f⁶(-q²) * ψ⁴(q⁵) * (ψ²(q) - q ψ²(q⁵)) = f⁶(-q¹⁰) * ψ⁴(q) * (ψ²(q) - 5 q ψ²(q⁵))`. -/
theorem LN_p056_mod_02_cleared :
    (eulerProdPow R 2) ^ 6 * ((ramanujanPsi R).expand 5 (by decide)) ^ 4 *
      ((ramanujanPsi R) ^ 2 - X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) =
    (eulerProdPow R 10) ^ 6 * (ramanujanPsi R) ^ 4 *
      ((ramanujanPsi R) ^ 2 - 5 * X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) := by
  suffices hZ : (eulerProdPow ℤ 2) ^ 6 * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 4 *
      ((ramanujanPsi ℤ) ^ 2 - X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) =
      (eulerProdPow ℤ 10) ^ 6 * (ramanujanPsi ℤ) ^ 4 *
        ((ramanujanPsi ℤ) ^ 2 - 5 * X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_expand,
      map_eulerProdPow, map_ramanujanPsi] using h
  have hb := level5_kappa_bundle_int
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set ψ1 := ramanujanPsi ℤ; set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ : ℤ⟦X⟧ := X * κ₁
  apply (isUnit_level5_kappa1.pow 3).mul_left_cancel
  calc κ₁ ^ 3 * (f2 ^ 6 * ψ5 ^ 4 * (ψ1 ^ 2 - X * ψ5 ^ 2))
      = (κ₁ ^ 2 * f2 ^ 6) * ψ5 ^ 4 * (κ₁ * ψ1 ^ 2 - κ * ψ5 ^ 2) := by dsimp [κ]; ring
    _ = f10 ^ 6 * ((1 + κ) * ψ5 ^ 2) ^ 2 * ((1 + κ) * ψ5 ^ 2 - 5 * κ * ψ5 ^ 2) := by
          rw [hb.2.2.2, hb.1]; ring
    _ = κ₁ ^ 3 * (f10 ^ 6 * ψ1 ^ 4 * (ψ1 ^ 2 - 5 * X * ψ5 ^ 2)) := by rw [← hb.1]; dsimp [κ]; ring

/-- Catalog ID: LN_p056_mod_02
Field-division form over any field `K`:
`f⁶(-q²) / f⁶(-q¹⁰) = (ψ⁴(q) / ψ⁴(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`. -/
theorem LN_p056_mod_02 {K : Type*} [Field K] :
    (eulerProdPow K 2) ^ 6 * ((eulerProdPow K 10) ^ 6)⁻¹ =
      (ramanujanPsi K) ^ 4 * (((ramanujanPsi K).expand 5 (by decide)) ^ 4)⁻¹ *
        (((ramanujanPsi K) ^ 2 - 5 * X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2) *
          ((ramanujanPsi K) ^ 2 - X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹) :=
  div_eq_mul_div_of_cleared
    ((isUnit_eulerProdPow K (by decide)).pow 6)
    (((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K)).pow 4)
    (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp)
    (LN_p056_mod_02_cleared K)

/-- Catalog ID: LN_p056_mod_03
**Book p. 56 Level-5 `f³(-q) / f³(-q⁵)` `ψ`-Identity** (cleared-denominator form over any
commutative ring `R`):
`f³(-q) * ψ(q⁵) * (ψ²(q) - q ψ²(q⁵)) = f³(-q⁵) * ψ(q) * (ψ²(q) - 5 q ψ²(q⁵))`. -/
theorem LN_p056_mod_03_cleared :
    (eulerProd R) ^ 3 * (ramanujanPsi R).expand 5 (by decide) *
      ((ramanujanPsi R) ^ 2 - X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) =
    (eulerProdPow R 5) ^ 3 * ramanujanPsi R *
      ((ramanujanPsi R) ^ 2 - 5 * X * ((ramanujanPsi R).expand 5 (by decide)) ^ 2) := by
  suffices hZ : (eulerProd ℤ) ^ 3 * (ramanujanPsi ℤ).expand 5 (by decide) *
      ((ramanujanPsi ℤ) ^ 2 - X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) =
      (eulerProdPow ℤ 5) ^ 3 * ramanujanPsi ℤ *
        ((ramanujanPsi ℤ) ^ 2 - 5 * X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_expand,
      map_eulerProd, map_eulerProdPow, map_ramanujanPsi] using h
  have hb := level5_kappa_bundle_int
  set f1 := eulerProd ℤ; set f2 := eulerProdPow ℤ 2; set f5 := eulerProdPow ℤ 5; set f10 := eulerProdPow ℤ 10
  set ψ1 := ramanujanPsi ℤ; set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set κ₁ : ℤ⟦X⟧ := (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)
  set κ : ℤ⟦X⟧ := X * κ₁
  have hsq : (f1 ^ 3 * ψ5 * (ψ1 ^ 2 - X * ψ5 ^ 2)) ^ 2 =
      (f5 ^ 3 * ψ1 * (ψ1 ^ 2 - 5 * X * ψ5 ^ 2)) ^ 2 := by
    apply (isUnit_level5_kappa1.pow 3).mul_left_cancel
    calc κ₁ ^ 3 * (f1 ^ 3 * ψ5 * (ψ1 ^ 2 - X * ψ5 ^ 2)) ^ 2
        = (κ₁ * f1 ^ 6) * ψ5 ^ 2 * (κ₁ * ψ1 ^ 2 - κ * ψ5 ^ 2) ^ 2 := by dsimp [κ]; ring
      _ = f5 ^ 6 * ((1 + κ) * ψ5 ^ 2) * ((1 + κ) * ψ5 ^ 2 - 5 * κ * ψ5 ^ 2) ^ 2 := by
            rw [hb.2.2.1, hb.1]; ring
      _ = κ₁ ^ 3 * (f5 ^ 3 * ψ1 * (ψ1 ^ 2 - 5 * X * ψ5 ^ 2)) ^ 2 := by rw [← hb.1]; dsimp [κ]; ring
  exact eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (2 : ℕ) ≠ 0)
    (by simp [f1, ψ1, ψ5]) (by simp [f5, ψ1, ψ5]) hsq

/-- Catalog ID: LN_p056_mod_03
Field-division form over any field `K`:
`f³(-q) / f³(-q⁵) = (ψ(q) / ψ(q⁵)) * (ψ²(q) - 5 q ψ²(q⁵)) / (ψ²(q) - q ψ²(q⁵))`. -/
theorem LN_p056_mod_03 {K : Type*} [Field K] :
    (eulerProd K) ^ 3 * ((eulerProdPow K 5) ^ 3)⁻¹ =
      ramanujanPsi K * ((ramanujanPsi K).expand 5 (by decide))⁻¹ *
        (((ramanujanPsi K) ^ 2 - 5 * X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2) *
          ((ramanujanPsi K) ^ 2 - X * ((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹) :=
  div_eq_mul_div_of_cleared
    ((isUnit_eulerProdPow K (by decide)).pow 3)
    ((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K))
    (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp)
    (LN_p056_mod_03_cleared K)

end Level5PhiPsi

/-! ### Section 4: Book p. 56 `φ(q) ± φ(q⁵)` Product Factorizations (`LN_p056_mod_04`, `LN_p056_mod_05`) -/

section PhiSumDiff

variable (R : Type*) [CommRing R]

private lemma rogersGDenom_expand4 :
    (rogersGDenom R).expand 4 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20) := by
  unfold rogersGDenom
  rw [map_mul, expand_qPochhammerInf (by decide) (by simp),
    expand_qPochhammerInf (by decide) (by simp), map_pow, map_pow, PowerSeries.expand_X]
  simp only [show ((X : R⟦X⟧) ^ 4) ^ 4 = X ^ 16 by ring, show ((X : R⟦X⟧) ^ 4) ^ 5 = X ^ 20 by ring]

private lemma rogersHDenom_expand4 :
    (rogersHDenom R).expand 4 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20) := by
  unfold rogersHDenom
  rw [map_mul, expand_qPochhammerInf (by decide) (by simp),
    expand_qPochhammerInf (by decide) (by simp), map_pow, map_pow, map_pow, PowerSeries.expand_X]
  simp only [show ((X : R⟦X⟧) ^ 4) ^ 2 = X ^ 8 by ring,
    show ((X : R⟦X⟧) ^ 4) ^ 3 = X ^ 12 by ring, show ((X : R⟦X⟧) ^ 4) ^ 5 = X ^ 20 by ring]

private lemma eulerProdPow_two_multisect5 :
    eulerProdPow R 2 =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf (X ^ 4) (X ^ 10) *
      qPochhammerInf (X ^ 6) (X ^ 10) * qPochhammerInf (X ^ 8) (X ^ 10) *
      qPochhammerInf (X ^ 10) (X ^ 10) := by
  have hf := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 2) (q := X ^ 2) (by simp) (m := 5) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one] at hf
  rw [show ((X : R⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring,
    show (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 6 by ring,
    show (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 8 by ring,
    show (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ 4 = X ^ 10 by ring] at hf
  exact hf

private lemma eulerProdPow_two_mul_rogersG_mul_rogersH4 :
    eulerProdPow R 2 * rogersG R * (rogersH R).expand 4 (by decide) =
      fTheta (X : R⟦X⟧) (X ^ 9) := by
  have h1_5 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧)) (q := X ^ 5) (by simp)
  have h4_5 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ 4) (q := X ^ 5) (by simp)
  have h2_10 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ 2) (q := X ^ 10) (by simp)
  have h8_10 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ 8) (q := X ^ 10) (by simp)
  have hneg1 := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 10) (by simp)
  have hneg9 := qPochhammerInf_neg_mul (a := (X : R⟦X⟧) ^ 9) (q := X ^ 10) (by simp)
  rw [show ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring, show (X : R⟦X⟧) * X ^ 5 = X ^ 6 by ring] at h1_5
  rw [show ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring, show (X : R⟦X⟧) ^ 4 * X ^ 5 = X ^ 9 by ring] at h4_5
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring, show (X : R⟦X⟧) ^ 2 * X ^ 10 = X ^ 12 by ring] at h2_10
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring, show (X : R⟦X⟧) ^ 8 * X ^ 10 = X ^ 18 by ring] at h8_10
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at hneg1
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring, show ((X : R⟦X⟧) ^ 9) ^ 2 = X ^ 18 by ring] at hneg9
  have hH4 : (rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersH_mul_denom R)
  apply ((isUnit_rogersGDenom R).mul
    ((isUnit_expand_iff R (k := 4) (by decide)).mpr (isUnit_rogersHDenom R))).mul_right_cancel
  calc eulerProdPow R 2 * rogersG R * (rogersH R).expand 4 (by decide) *
          (rogersGDenom R * (rogersHDenom R).expand 4 (by decide))
      = eulerProdPow R 2 * (rogersG R * rogersGDenom R) *
          ((rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide)) := by ring
    _ = eulerProdPow R 2 := by rw [rogersG_mul_denom, hH4, mul_one, mul_one]
    _ = fTheta (X : R⟦X⟧) (X ^ 9) * (rogersGDenom R * (rogersHDenom R).expand 4 (by decide)) := by
          rw [eulerProdPow_two_multisect5, h2_10, h8_10, ← hneg1, ← hneg9, rogersHDenom_expand4]
          unfold fTheta rogersGDenom
          rw [show (X : R⟦X⟧) * X ^ 9 = X ^ 10 by ring, h1_5, h4_5]; ring

private lemma eulerProdPow_two_mul_rogersH_mul_rogersG4 :
    eulerProdPow R 2 * rogersH R * (rogersG R).expand 4 (by decide) =
      fTheta ((X : R⟦X⟧) ^ 3) (X ^ 7) := by
  have h2_5 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ 2) (q := X ^ 5) (by simp)
  have h3_5 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ 3) (q := X ^ 5) (by simp)
  have h4_10 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ 4) (q := X ^ 10) (by simp)
  have h6_10 := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧) ^ 6) (q := X ^ 10) (by simp)
  have hneg3 := qPochhammerInf_neg_mul (a := (X : R⟦X⟧) ^ 3) (q := X ^ 10) (by simp)
  have hneg7 := qPochhammerInf_neg_mul (a := (X : R⟦X⟧) ^ 7) (q := X ^ 10) (by simp)
  rw [show ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring, show (X : R⟦X⟧) ^ 2 * X ^ 5 = X ^ 7 by ring] at h2_5
  rw [show ((X : R⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring, show (X : R⟦X⟧) ^ 3 * X ^ 5 = X ^ 8 by ring] at h3_5
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring, show (X : R⟦X⟧) ^ 4 * X ^ 10 = X ^ 14 by ring] at h4_10
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring, show (X : R⟦X⟧) ^ 6 * X ^ 10 = X ^ 16 by ring] at h6_10
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring, show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] at hneg3
  rw [show ((X : R⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring, show ((X : R⟦X⟧) ^ 7) ^ 2 = X ^ 14 by ring] at hneg7
  have hG4 : (rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_denom R)
  apply ((isUnit_rogersHDenom R).mul
    ((isUnit_expand_iff R (k := 4) (by decide)).mpr (isUnit_rogersGDenom R))).mul_right_cancel
  calc eulerProdPow R 2 * rogersH R * (rogersG R).expand 4 (by decide) *
          (rogersHDenom R * (rogersGDenom R).expand 4 (by decide))
      = eulerProdPow R 2 * (rogersH R * rogersHDenom R) *
          ((rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide)) := by ring
    _ = eulerProdPow R 2 := by rw [rogersH_mul_denom, hG4, mul_one, mul_one]
    _ = fTheta ((X : R⟦X⟧) ^ 3) (X ^ 7) * (rogersHDenom R * (rogersGDenom R).expand 4 (by decide)) := by
          rw [eulerProdPow_two_multisect5, h4_10, h6_10, ← hneg7, ← hneg3, rogersGDenom_expand4]
          unfold fTheta rogersHDenom
          rw [show (X : R⟦X⟧) ^ 3 * X ^ 7 = X ^ 10 by ring, h2_5, h3_5]; ring

/-- Catalog ID: LN_p056_mod_04
**Book p. 56 Level-5 Factorization of `φ(q) + φ(q⁵)`** (cleared-denominator form over any
commutative ring `R`):
`(φ(q) + φ(q⁵)) * (q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞ = 2 * f(q, q⁹) * (q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞`. -/
theorem LN_p056_mod_04_cleared :
    (ramanujanPhi R + (ramanujanPhi R).expand 5 (by decide)) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20)) =
    2 * fTheta (X : R⟦X⟧) (X ^ 9) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20)) := by
  have hsum : ramanujanPhi R = eulerProdPow R 2 *
      (rogersG R * (rogersG R).expand 4 (by decide) + X * (rogersH R * (rogersH R).expand 4 (by decide))) := by
    rw [LN_p236_id02 R, ramanujanPhi_eq_prod R]
  have hG4 : (rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_denom R)
  have hH4 : (rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersH_mul_denom R)
  rw [← rogersGDenom_expand4 R, ← rogersHDenom_expand4 R, ← LN_p236_id04_cleared R, hsum,
    ← eulerProdPow_two_mul_rogersG_mul_rogersH4 R]
  calc _ = 2 * eulerProdPow R 2 * rogersG R *
            ((rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide)) := by ring
    _ = 2 * eulerProdPow R 2 * rogersG R *
            ((rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide)) := by rw [hG4, hH4]
    _ = _ := by ring

/-- Catalog ID: LN_p056_mod_04
Field-division form over any field `K`:
`φ(q) + φ(q⁵) = 2 f(q, q⁹) * ((q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞) / ((q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞)`. -/
theorem LN_p056_mod_04 {K : Type*} [Field K] :
    ramanujanPhi K + (ramanujanPhi K).expand 5 (by decide) =
      2 * fTheta (X : K⟦X⟧) (X ^ 9) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20)) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20))⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_qPochhammerInf (by simp)).mul (isUnit_qPochhammerInf (by simp)))
    (LN_p056_mod_04_cleared K)

/-- Catalog ID: LN_p056_mod_05
**Book p. 56 Level-5 Factorization of `φ(q) - φ(q⁵)`** (cleared-denominator form over any
commutative ring `R`):
`(φ(q) - φ(q⁵)) * (q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞ = 2 q * f(q³, q⁷) * (q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞`. -/
theorem LN_p056_mod_05_cleared :
    (ramanujanPhi R - (ramanujanPhi R).expand 5 (by decide)) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20)) =
    2 * X * fTheta ((X : R⟦X⟧) ^ 3) (X ^ 7) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20)) := by
  have hsum : ramanujanPhi R = eulerProdPow R 2 *
      (rogersG R * (rogersG R).expand 4 (by decide) + X * (rogersH R * (rogersH R).expand 4 (by decide))) := by
    rw [LN_p236_id02 R, ramanujanPhi_eq_prod R]
  have hG4 : (rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_denom R)
  have hH4 : (rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide) = 1 := by
    simpa only [map_mul, map_one] using congrArg (PowerSeries.expand 4 (by decide)) (rogersH_mul_denom R)
  rw [← rogersGDenom_expand4 R, ← rogersHDenom_expand4 R, ← LN_p236_id04_cleared R, hsum,
    ← eulerProdPow_two_mul_rogersH_mul_rogersG4 R]
  calc _ = 2 * X * eulerProdPow R 2 * rogersH R *
            ((rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide)) := by ring
    _ = 2 * X * eulerProdPow R 2 * rogersH R *
            ((rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide)) := by rw [hH4, hG4]
    _ = _ := by ring

/-- Catalog ID: LN_p056_mod_05
Field-division form over any field `K`:
`φ(q) - φ(q⁵) = 2 q f(q³, q⁷) * ((q⁴; q²⁰)_∞ (q¹⁶; q²⁰)_∞) / ((q⁸; q²⁰)_∞ (q¹²; q²⁰)_∞)`. -/
theorem LN_p056_mod_05 {K : Type*} [Field K] :
    ramanujanPhi K - (ramanujanPhi K).expand 5 (by decide) =
      2 * X * fTheta ((X : K⟦X⟧) ^ 3) (X ^ 7) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf (X ^ 16) (X ^ 20)) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf (X ^ 12) (X ^ 20))⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_qPochhammerInf (by simp)).mul (isUnit_qPochhammerInf (by simp)))
    (LN_p056_mod_05_cleared K)

end PhiSumDiff

end LostNotebook.Wave3.Level5Dissections
