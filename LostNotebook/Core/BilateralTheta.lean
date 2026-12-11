/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.AppellLerch

/-!
# Canonical Bilateral Theta Function Engine (`fTheta`, `theta1D`, Positive JTP, Parity Bijections)

This module consolidates the bilateral theta-function machinery needed across the Lost Notebook
formalization into a single reusable Core engine over `R⟦X⟧` (and `ℤ⟦X⟧` for lattice-bijection
proofs via `finsum`), in the fresh namespace `LostNotebook.Core.BilateralTheta`.

## Main definitions
* `LostNotebook.Core.BilateralTheta.fTheta a b`: Ramanujan's general two-variable theta function
  `f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞`.
* `LostNotebook.Core.BilateralTheta.jtpPosPowSeries R k r`: positive bilateral JTP series
  `∑_{m ∈ ℤ} q^{k m(m+1)/2 - r m}`.
* `LostNotebook.Core.BilateralTheta.theta1D Q s`: 1D bilateral theta series `∑_{m ∈ ℤ} s(m) X^{Q(m)}`.
* Canonical quadratic exponents & signs: `qA`, `qB`, `qPent`, `qSq`, `qTri`, `qPsiNeg`,
  `sAlt`, `sANeg`, `sBNeg`.

## Main results
* `jacobi_triple_product_pos_pow`: `f(q^r, q^{k-r}) = ∑_{m ∈ ℤ} q^{k m(m+1)/2 - r m}` (`0 < r < k`).
* `jacobi_triple_product_neg_pow`: `f(-q^r, -q^{k-r}) = ∑_{m ∈ ℤ} (-1)^m q^{k m(m+1)/2 - r m}`.
* `finsum_eq_zero_of_involutive`, `finsum_split_fin`, `finsum_split_pred`,
  `finsum_eq_finsum_pred`, `finsum_pred_eq_finsum_pred`: coset-splitting, involution cancellation,
  and sublattice bijection lemmas.
* `finsum_2d_split_parity`, `finsum_even_sum_bij`, `finsum_odd_sum_bij`,
  `coeff_theta1D_mul_parity_decomp`, `coeff_theta1D_mul_add_alt`, `coeff_theta1D_mul_sub_alt`:
  universal 2D bilateral parity-bijection engine.
* `fTheta_neg_eq_theta1D`, `fTheta_pos_eq_theta1D`, and canonical `theta1D` forms of
  `G*f, H*f, f, φ, φ(-q), 2ψ, ψ(-q)`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.Core.BilateralTheta

open LostNotebook

/-! ### Section 1: Ramanujan's General Two-Variable Theta Function `fTheta` -/

section GeneralTheta

variable {R : Type*} [CommRing R]

/-- Ramanujan's general two-variable theta function:
`f(a, b) = (-a; a*b)_∞ * (-b; a*b)_∞ * (a*b; a*b)_∞`. -/
noncomputable def fTheta (a b : R⟦X⟧) : R⟦X⟧ :=
  qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) * qPochhammerInf (a * b) (a * b)

theorem fTheta_comm (a b : R⟦X⟧) : fTheta a b = fTheta b a := by
  unfold fTheta
  rw [mul_comm a b]
  ring

theorem map_fTheta {S : Type*} [CommRing S] (φ : R →+* S) (a b : R⟦X⟧) :
    PowerSeries.map φ (fTheta a b) = fTheta (PowerSeries.map φ a) (PowerSeries.map φ b) := by
  simp only [fTheta, map_mul, map_neg, map_qPochhammerInf]

theorem expand_fTheta {k : ℕ} (hk : k ≠ 0) {a b : R⟦X⟧} (hab : (a * b).constantCoeff = 0) :
    (fTheta a b).expand k hk = fTheta (a.expand k hk) (b.expand k hk) := by
  simp only [fTheta, map_mul, map_neg, expand_qPochhammerInf hk hab]

theorem negSubst_fTheta (a b : R⟦X⟧) :
    negSubst R (fTheta a b) = fTheta (negSubst R a) (negSubst R b) := by
  simp only [fTheta, map_mul, map_neg, negSubst_qPochhammerInf]

theorem constantCoeff_fTheta_eq_one {a b : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    (fTheta a b).constantCoeff = 1 := by
  have hna : (-a).constantCoeff = 0 := by simp [ha]
  have hnb : (-b).constantCoeff = 0 := by simp [hb]
  have hab : (a * b).constantCoeff = 0 := by simp [ha]
  simp only [fTheta, map_mul, constantCoeff_qPochhammerInf_eq_one hna,
    constantCoeff_qPochhammerInf_eq_one hnb, constantCoeff_qPochhammerInf_eq_one hab, mul_one]

theorem isUnit_fTheta {a b : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    IsUnit (fTheta a b) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_fTheta_eq_one ha hb)

variable (R)

/-- Alternating Jacobi Triple Product in `fTheta` form:
`f(-q^r, -q^{k-r}) = ∑_{m ∈ ℤ} (-1)^m q^{k m(m+1)/2 - r m}` for `0 < r < k`. -/
theorem jacobi_triple_product_neg_pow {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta (-((X : R⟦X⟧) ^ r)) (-((X : R⟦X⟧) ^ (k - r))) = jtpPowSeries R k r := by
  have hmul : (-((X : R⟦X⟧) ^ r)) * (-((X : R⟦X⟧) ^ (k - r))) = (X : R⟦X⟧) ^ k := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (le_of_lt hrk)]
  unfold fTheta
  rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k) = eulerProdPow R k from rfl,
    ← jacobi_triple_product_pow R hr0 hrk]
  ring

/-- `f(-q, -q²) = f(-q) = (q; q)_∞`. -/
theorem fTheta_neg_X_X_sq :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 2)) = eulerProd R := by
  have hm := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 3) (by decide)
  rw [show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl, hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  have h2 : (X : R⟦X⟧) * X = X ^ 2 := (sq _).symm
  have h3 : (X : R⟦X⟧) * X ^ 2 = X ^ 3 := by rw [← pow_succ']
  have hmul : (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 2)) = X ^ 3 := by ring
  unfold fTheta
  rw [hmul, neg_neg, neg_neg, h2, h3]

/-- `f(q, q) = φ(q)`. -/
theorem fTheta_X_X_eq_ramanujanPhi :
    fTheta (X : R⟦X⟧) X = ramanujanPhi R := by
  rw [ramanujanPhi_eq_prod]
  unfold fTheta
  have hsq : (X : R⟦X⟧) * X = X ^ 2 := (sq _).symm
  rw [hsq, show qPochhammerInf (-X : R⟦X⟧) (X ^ 2) = ramanujanChi R from rfl,
    show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl]
  ring

/-- `f(-q, -q) = φ(-q)`. -/
theorem fTheta_neg_X_neg_X_eq_negSubst_ramanujanPhi :
    fTheta (-X : R⟦X⟧) (-X) = negSubst R (ramanujanPhi R) := by
  rw [← fTheta_X_X_eq_ramanujanPhi, negSubst_fTheta, negSubst_X]

/-- `f(q, q³) = ψ(q)`. -/
theorem fTheta_X_X_cube_eq_ramanujanPsi :
    fTheta (X : R⟦X⟧) (X ^ 3) = ramanujanPsi R := by
  have hmul : (X : R⟦X⟧) * X ^ 3 = X ^ 4 := by rw [← pow_succ']
  have hsplit : qPochhammerInf (-X : R⟦X⟧) (X ^ 4) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 4) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) := by
    have hm := qPochhammerInf_multisection (a := (-X : R⟦X⟧)) (q := X ^ 2)
      (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) (m := 2) (by decide)
    rw [hm]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
    have h4 : ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by ring
    have h3 : (-X : R⟦X⟧) * X ^ 2 = -((X : R⟦X⟧) ^ 3) := by ring
    rw [h4, h3]
  have hchi_mul : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have h := ramanujanChi_mul_negSubst R
    rw [negSubst_ramanujanChi, ramanujanChi, mul_comm] at h
    exact h
  have heven2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) =
      eulerProdPow R 2 := by
    have hm := qPochhammerInf_multisection (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2)
      (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) (m := 2) (by decide)
    rw [show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl, hm]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
    have h4 : ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by ring
    have h22 : (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 := by ring
    rw [h4, h22]
  have hunit : IsUnit (qPochhammerInf (X : R⟦X⟧) (X ^ 2)) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X)
  apply hunit.mul_left_cancel
  rw [ramanujanPsi_mul_qPochhammerInf]
  unfold fTheta
  rw [hmul, hsplit, ← mul_assoc, hchi_mul, heven2]

/-- `f(-q², -q³) = f(-q) * G(q)`. -/
theorem fTheta_neg_two_three :
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) = eulerProd R * rogersG R := by
  have hmul : (-((X : R⟦X⟧) ^ 2)) * (-((X : R⟦X⟧) ^ 3)) = (X : R⟦X⟧) ^ 5 := by
    rw [neg_mul_neg, ← pow_add]
  unfold fTheta
  rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl,
    mul_comm (eulerProd R), rogersG_mul_eulerProd, rogersHDenom]
  ring

/-- `f(-q, -q⁴) = f(-q) * H(q)`. -/
theorem fTheta_neg_one_four :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) = eulerProd R * rogersH R := by
  have hmul : (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 4)) = (X : R⟦X⟧) ^ 5 := by
    rw [neg_mul_neg, ← pow_succ']
  unfold fTheta
  rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl,
    mul_comm (eulerProd R), rogersH_mul_eulerProd, rogersGDenom]
  ring

end GeneralTheta

/-! ### Section 2: Durfee-Rectangle Identity & Positive Jacobi Triple Product (`0 < r < k`) -/

section PositiveJTP

variable (R : Type*) [CommRing R]

/-- Durfee-rectangle identity over any commutative ring `R`:
for any `q` with `q.constantCoeff = 0` and any `m : ℕ`,
`(q; q)_∞ * ∑_{j ≥ 0} q^{j² + j m} / ((q; q)_{j + m} (q; q)_j) = 1`. -/
theorem durfee_sum_mul_qPochhammerInf {q : R⟦X⟧} (hq : q.constantCoeff = 0) (m : ℕ) :
    qPochhammerInf q q *
      psSum (fun j ↦ q ^ (j * j + j * m) *
        PowerSeries.invOfUnit (qPochhammer q q (j + m) * qPochhammer q q j) 1) = 1 := by
  let S : ℕ → R⟦X⟧ := fun r ↦
    psSum fun j ↦ q ^ (j * j + j * r) *
      PowerSeries.invOfUnit (qPochhammer q q (j + r) * qPochhammer q q j) 1
  have hord_S : ∀ r j d, d < j →
      (q ^ (j * j + j * r) *
        PowerSeries.invOfUnit (qPochhammer q q (j + r) * qPochhammer q q j) 1).coeff d = 0 := by
    intro r j d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
  have hrec : ∀ r : ℕ, S r - S (r + 1) = -(q ^ (r + 1)) * (S (r + 1) - S (r + 2)) := by
    intro r
    have hsplit : S r =
        psSum (fun j ↦ (1 - q ^ j) * (q ^ (j * j + j * r) *
          PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1)) +
        (1 - q ^ (r + 1)) * S (r + 1) := by
      dsimp only [S]
      rw [← psSum_mul_left (1 - q ^ (r + 1)) (hord_S (r + 1)), ← psSum_add]
      refine psSum_congr fun j ↦ ?_
      have hcc_prod : (qPochhammer q q (j + r) * qPochhammer q q j).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      have hcc_prod1 : (qPochhammer q q (j + r + 1) * qPochhammer q q j).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      have hrel : (1 - q ^ (j + r + 1)) *
          PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1 =
          PowerSeries.invOfUnit (qPochhammer q q (j + r) * qPochhammer q q j) 1 := by
        apply (isUnit_of_constantCoeff_eq_one hcc_prod).mul_left_cancel
        have hsucc : qPochhammer q q (j + r + 1) * qPochhammer q q j =
            (qPochhammer q q (j + r) * qPochhammer q q j) * (1 - q ^ (j + r + 1)) := by
          rw [qPochhammer_succ, ← pow_succ']; ring
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc_prod1, mul_invOfUnit_of_eq_one hcc_prod]
      have hid : (1 - q ^ j) + (1 - q ^ (r + 1)) * q ^ j = 1 - q ^ (j + r + 1) := by
        rw [show j + r + 1 = (r + 1) + j by omega, pow_add]; ring
      have hexp : q ^ (j * j + j * (r + 1)) = q ^ j * q ^ (j * j + j * r) := by
        rw [← pow_add]; congr 1; ring
      rw [show j + (r + 1) = j + r + 1 by omega, hexp, ← hrel]
      calc q ^ (j * j + j * r) *
            ((1 - q ^ (j + r + 1)) *
              PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1)
          = ((1 - q ^ j) + (1 - q ^ (r + 1)) * q ^ j) *
              (q ^ (j * j + j * r) *
                PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1) := by
                rw [hid]; ring
        _ = _ := by ring
    have hpart1 : psSum (fun j ↦ (1 - q ^ j) * (q ^ (j * j + j * r) *
          PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1)) =
        q ^ (r + 1) * S (r + 2) := by
      have hord1 : ∀ j d, d < j →
          ((1 - q ^ j) * (q ^ (j * j + j * r) *
            PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1)).coeff d = 0 := by
        intro j d hd
        rw [show (1 - q ^ j) * (q ^ (j * j + j * r) *
            PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1) =
          ((1 - q ^ j) * PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1) *
            q ^ (j * j + j * r) by ring]
        exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
      rw [psSum_succ hord1, pow_zero, sub_self, zero_mul, zero_add]
      dsimp only [S]
      rw [← psSum_mul_left (q ^ (r + 1)) (hord_S (r + 2))]
      refine psSum_congr fun k ↦ ?_
      have hcc_p0 : (qPochhammer q q (k + (r + 2)) * qPochhammer q q k).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      have hcc_p1 : (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      have hcancel : (1 - q ^ (k + 1)) *
          PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q k) 1 := by
        apply (isUnit_of_constantCoeff_eq_one hcc_p0).mul_left_cancel
        have hsucc : qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1) =
            (qPochhammer q q (k + (r + 2)) * qPochhammer q q k) * (1 - q ^ (k + 1)) := by
          rw [qPochhammer_succ, ← pow_succ']; ring
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc_p1, mul_invOfUnit_of_eq_one hcc_p0]
      have hexp : (k + 1) * (k + 1) + (k + 1) * r = (r + 1) + (k * k + k * (r + 2)) := by ring
      rw [show k + 1 + r + 1 = k + (r + 2) by omega, hexp, pow_add q (r + 1)]
      calc (1 - q ^ (k + 1)) * (q ^ (r + 1) * q ^ (k * k + k * (r + 2)) *
            PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)) 1)
          = q ^ (r + 1) * q ^ (k * k + k * (r + 2)) *
              ((1 - q ^ (k + 1)) *
                PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)) 1) := by ring
        _ = _ := by rw [hcancel]; ring
    rw [hpart1] at hsplit
    linear_combination hsplit
  have hconst_step : ∀ d r : ℕ, (S r - S (r + 1)).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r
      rw [hrec r, neg_mul, map_neg, neg_eq_zero]
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hq,
          zero_pow (Nat.succ_ne_zero r), zero_mul]
      | succ d' =>
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hsum : p.1 + p.2 = d' + 1 := by simpa using hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hq,
            zero_pow (Nat.succ_ne_zero r), zero_mul]
        · rw [ih p.2 (by omega) (r + 1), mul_zero]
  have hS_eq : ∀ r : ℕ, S r = S 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have h0 : S r - S (r + 1) = 0 := by ext d; rw [hconst_step d r, map_zero]
      rw [← ih]; exact (sub_eq_zero.mp h0).symm
  change qPochhammerInf q q * S m = 1
  rw [hS_eq m]
  ext d
  rw [← hS_eq (d + 1)]
  have hS_tail : ∀ j ≤ d, (S (d + 1)).coeff j =
      (PowerSeries.invOfUnit (qPochhammer q q (d + 1)) 1).coeff j := by
    intro j hj
    dsimp only [S]
    rw [coeff_psSum_eq_sum (hord_S (d + 1)) (N := d + 1) (by omega), map_sum,
      Finset.sum_eq_single 0]
    · simp [qPochhammer_zero]
    · intro k _ hk0
      rw [mul_comm]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith [Nat.pos_of_ne_zero hk0])
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hP_eq : ∀ j ≤ d, (qPochhammerInf q q).coeff j = (qPochhammer q q (d + 1)).coeff j :=
    fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
  rw [coeff_mul_eq_of_forall_coeff_eq hP_eq hS_tail,
    mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq (d + 1))]

/-- Positive bilateral Jacobi Triple Product series `∑_{m ∈ ℤ} q^{k m(m+1)/2 - r m}`. -/
noncomputable def jtpPosPowSeries (k r : ℕ) : R⟦X⟧ :=
  psBilateralSum fun m ↦ (X : R⟦X⟧) ^ jtpPowExp k r m

theorem map_jtpPosPowSeries {S : Type*} [CommRing S] (φ : R →+* S) (k r : ℕ) :
    PowerSeries.map φ (jtpPosPowSeries R k r) = jtpPosPowSeries S k r := by
  unfold jtpPosPowSeries psBilateralSum
  rw [map_add, map_psSum, map_psSum]
  congr 1 <;> refine psSum_congr fun _ ↦ by simp

/-- **Positive Jacobi Triple Product** over any commutative ring `R`:
for `0 < r < k`,
`f(q^r, q^{k-r}) = (-q^r; q^k)_∞ (-q^{k-r}; q^k)_∞ (q^k; q^k)_∞ = ∑_{m ∈ ℤ} q^{k m(m+1)/2 - r m}`. -/
theorem jacobi_triple_product_pos_pow {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta ((X : R⟦X⟧) ^ r) ((X : R⟦X⟧) ^ (k - r)) = jtpPosPowSeries R k r := by
  have hk0 : k ≠ 0 := by omega
  have hXk : ((X : R⟦X⟧) ^ k).constantCoeff = 0 := by simp [map_pow, zero_pow hk0]
  have hXr : ((X : R⟦X⟧) ^ r).constantCoeff = 0 := by simp [map_pow, zero_pow (by omega : r ≠ 0)]
  have hXkr : ((X : R⟦X⟧) ^ (k - r)).constantCoeff = 0 := by
    simp [map_pow, zero_pow (by omega : k - r ≠ 0)]
  have hmulX : (X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (k - r) = (X : R⟦X⟧) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hrk)]
  have hf_eq : fTheta ((X : R⟦X⟧) ^ r) ((X : R⟦X⟧) ^ (k - r)) =
      qPochhammerInf (X ^ k) (X ^ k) *
        (qPochhammerInf (-((X : R⟦X⟧) ^ r)) (X ^ k) *
          qPochhammerInf (-((X : R⟦X⟧) ^ (k - r))) (X ^ k)) := by
    unfold fTheta; rw [hmulX]; ring
  rw [hf_eq]
  have hE1 : qPochhammerInf (-((X : R⟦X⟧) ^ r)) (X ^ k) =
      psSum fun j ↦ (X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 := by
    rw [← euler_qBinom_alt hXk (by simp [hXr])]
    refine psSum_congr fun j ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ j * (-((X : R⟦X⟧) ^ r)) ^ j = ((X : R⟦X⟧) ^ r) ^ j := by
      rw [show -((X : R⟦X⟧) ^ r) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ r by ring, mul_pow,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    calc (-1 : R⟦X⟧) ^ j * ((X : R⟦X⟧) ^ k) ^ (j * (j - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 *
          (-((X : R⟦X⟧) ^ r)) ^ j
        = (((X : R⟦X⟧) ^ k) ^ (j * (j - 1) / 2) *
            ((-1 : R⟦X⟧) ^ j * (-((X : R⟦X⟧) ^ r)) ^ j)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 := by ring
      _ = _ := by rw [hsign, ← pow_mul, ← pow_mul, ← pow_add]
  have hE2 : qPochhammerInf (-((X : R⟦X⟧) ^ (k - r))) (X ^ k) =
      psSum fun n ↦ (X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1 := by
    rw [← euler_qBinom_alt hXk (by simp [hXkr])]
    refine psSum_congr fun n ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ n * (-((X : R⟦X⟧) ^ (k - r))) ^ n = ((X : R⟦X⟧) ^ (k - r)) ^ n := by
      rw [show -((X : R⟦X⟧) ^ (k - r)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (k - r) by ring, mul_pow,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    calc (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ k) ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1 *
          (-((X : R⟦X⟧) ^ (k - r))) ^ n
        = (((X : R⟦X⟧) ^ k) ^ (n * (n - 1) / 2) *
            ((-1 : R⟦X⟧) ^ n * (-((X : R⟦X⟧) ^ (k - r))) ^ n)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1 := by ring
      _ = _ := by rw [hsign, ← pow_mul, ← pow_mul, ← pow_add]
  have h2div : ∀ a : ℕ, 2 * (a * (a - 1) / 2) = a * (a - 1) := by
    intro a; cases a with
    | zero => rfl
    | succ t =>
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
  let A : ℕ → R⟦X⟧ := fun j ↦ (X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1
  let B : ℕ → R⟦X⟧ := fun n ↦ (X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1
  have hordA : ∀ j d, d < j → (A j).coeff d = 0 := fun j d hd ↦ by
    dsimp only [A]; rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by
      have := Nat.le_mul_of_pos_left j hr0; omega))]
  have hordB : ∀ n d, d < n → (B n).coeff d = 0 := fun n d hd ↦ by
    dsimp only [B]; rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (by
      have := Nat.le_mul_of_pos_left n (by omega : 0 < k - r); omega))]
  have hprod_split : psSum A * psSum B =
      psSum (fun m ↦ psSum fun j ↦ A j * B (j + m)) +
      psSum (fun m ↦ psSum fun n ↦ A (n + m + 1) * B n) := by
    ext d
    have hLHS : (psSum A * psSum B).coeff d =
        ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1), (A j * B n).coeff d := by
      have htr : (psSum A * psSum B).coeff d =
          ((∑ j ∈ Finset.range (d + 1), A j) * (∑ n ∈ Finset.range (d + 1), B n)).coeff d :=
        coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ coeff_psSum_eq_sum hordA (by omega))
          (fun t ht ↦ coeff_psSum_eq_sum hordB (by omega))
      rw [htr, Finset.sum_mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_sum]
    have hzero_ge : ∀ j n : ℕ, d < j ∨ d < n → (A j * B n).coeff d = 0 := by
      intro j n h
      rcases h with hj | hn
      · rw [mul_comm]; exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordA j t (by omega)
      · exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordB n t (by omega)
    have hR1 : (psSum fun m ↦ psSum fun j ↦ A j * B (j + m)).coeff d =
        ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
          if j ≤ n then (A j * B n).coeff d else 0 := by
      rw [coeff_psSum, map_sum]
      have hinner : ∀ m ∈ Finset.range (d + 1),
          (psSum fun j ↦ A j * B (j + m)).coeff d =
          ∑ j ∈ Finset.range (d + 1), (A j * B (j + m)).coeff d := fun m _ ↦ by
        rw [coeff_psSum, map_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : ∑ m ∈ Finset.range (d + 1), (A j * B (j + m)).coeff d =
          ∑ m ∈ Finset.range (d + 1 - j), (A j * B (j + m)).coeff d := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        exact hzero_ge j (j + m) (Or.inr (by omega))
      rw [hsub, ← Finset.sum_Ico_eq_sum_range (fun n ↦ (A j * B n).coeff d) j (d + 1),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    have hR2 : (psSum fun m ↦ psSum fun n ↦ A (n + m + 1) * B n).coeff d =
        ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
          if n < j then (A j * B n).coeff d else 0 := by
      rw [coeff_psSum, map_sum]
      have hinner : ∀ m ∈ Finset.range (d + 1),
          (psSum fun n ↦ A (n + m + 1) * B n).coeff d =
          ∑ n ∈ Finset.range (d + 1), (A (n + m + 1) * B n).coeff d := fun m _ ↦ by
        rw [coeff_psSum, map_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnle : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hsub : ∑ m ∈ Finset.range (d + 1), (A (n + m + 1) * B n).coeff d =
          ∑ m ∈ Finset.range (d + 1 - (n + 1)), (A ((n + 1) + m) * B n).coeff d := by
        have hcongr : ∑ m ∈ Finset.range (d + 1 - (n + 1)), (A ((n + 1) + m) * B n).coeff d =
            ∑ m ∈ Finset.range (d + 1 - (n + 1)), (A (n + m + 1) * B n).coeff d :=
          Finset.sum_congr rfl fun m _ ↦ by rw [show (n + 1) + m = n + m + 1 by omega]
        rw [hcongr]; symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        exact hzero_ge (n + m + 1) n (Or.inl (by omega))
      rw [hsub, ← Finset.sum_Ico_eq_sum_range (fun j ↦ (A j * B n).coeff d) (n + 1) (d + 1),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hLHS, map_add, hR1, hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hjn : j ≤ n
    · rw [ite_eq_left hjn, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hjn, ite_eq_left (by omega), zero_add]
  have h2triZ : ∀ a : ℕ, (2 : ℤ) * ((a * (a - 1) / 2 : ℕ) : ℤ) = (a : ℤ) * (a : ℤ) - (a : ℤ) := by
    intro a
    have h1 : (2 : ℤ) * ((a * (a - 1) / 2 : ℕ) : ℤ) = (a : ℤ) * ((a - 1 : ℕ) : ℤ) := by
      exact_mod_cast h2div a
    cases a with
    | zero => simp
    | succ t => simp only [Nat.add_sub_cancel] at h1 ⊢; push_cast at h1 ⊢; linarith
  have hdiag_pos : ∀ m : ℕ,
      qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k) * psSum (fun j ↦ A j * B (j + m)) =
        (X : R⟦X⟧) ^ jtpPowExp k r (m : ℤ) := by
    intro m
    have hterm : ∀ j : ℕ, A j * B (j + m) =
        (X : R⟦X⟧) ^ jtpPowExp k r (m : ℤ) *
          (((X : R⟦X⟧) ^ k) ^ (j * j + j * m) *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m) *
                qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1) := by
      intro j
      have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hexp : (k * (j * (j - 1) / 2) + r * j) +
            (k * ((j + m) * ((j + m) - 1) / 2) + (k - r) * (j + m)) =
          jtpPowExp k r (m : ℤ) + k * (j * j + j * m) := by
        have hc := jtpPowExp_cast hr0 hrk (m : ℤ)
        have htri := two_mul_triInt (m : ℤ)
        have h1 := h2triZ j
        have h2 := h2triZ (j + m)
        have hkr : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := by exact_mod_cast Nat.cast_sub (le_of_lt hrk)
        have h2' : 2 * (((j + m) * ((j + m) - 1) / 2 : ℕ) : ℤ) =
            ((j : ℤ) + m) * ((j : ℤ) + m) - ((j : ℤ) + m) := by
          rw [Nat.cast_add] at h2; exact h2
        have hZ2 : 2 * (((k * (j * (j - 1) / 2) + r * j) +
            (k * ((j + m) * ((j + m) - 1) / 2) + (k - r) * (j + m)) : ℕ) : ℤ) =
            2 * ((jtpPowExp k r (m : ℤ) + k * (j * j + j * m) : ℕ) : ℤ) := by
          simp only [Nat.cast_add, Nat.cast_mul, hkr]
          linear_combination (k : ℤ) * h1 + (k : ℤ) * h2' - (k : ℤ) * htri - 2 * hc
        omega
      dsimp only [A, B]
      rw [← invOfUnit_mul_invOfUnit hcc1 hcc2, ← pow_mul]
      calc (X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 *
            ((X : R⟦X⟧) ^ (k * ((j + m) * (j + m - 1) / 2) + (k - r) * (j + m)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m)) 1)
          = ((X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
              (X : R⟦X⟧) ^ (k * ((j + m) * (j + m - 1) / 2) + (k - r) * (j + m))) *
              (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m)) 1 *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1) := by ring
        _ = _ := by rw [← pow_add, hexp, pow_add]; ring
    rw [psSum_congr hterm, psSum_mul_left ((X : R⟦X⟧) ^ jtpPowExp k r (m : ℤ)) (fun j d hd ↦ by
        rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hXk (by nlinarith)),
      mul_left_comm, durfee_sum_mul_qPochhammerInf R hXk m, mul_one]
  have hdiag_neg : ∀ m : ℕ,
      qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k) * psSum (fun n ↦ A (n + m + 1) * B n) =
        (X : R⟦X⟧) ^ jtpPowExp k r (-(m + 1 : ℤ)) := by
    intro m
    have hterm : ∀ n : ℕ, A (n + m + 1) * B n =
        (X : R⟦X⟧) ^ jtpPowExp k r (-(m + 1 : ℤ)) *
          (((X : R⟦X⟧) ^ k) ^ (n * n + n * (m + 1)) *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1)) *
                qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1) := by
      intro n
      have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1))).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hexp : (k * ((n + m + 1) * ((n + m + 1) - 1) / 2) + r * (n + m + 1)) +
            (k * (n * (n - 1) / 2) + (k - r) * n) =
          jtpPowExp k r (-(m + 1 : ℤ)) + k * (n * n + n * (m + 1)) := by
        have hc := jtpPowExp_cast hr0 hrk (-(m + 1 : ℤ))
        have htri := two_mul_triInt (-(m + 1 : ℤ))
        have h1 := h2triZ (n + m + 1)
        have h2 := h2triZ n
        have hkr : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := by exact_mod_cast Nat.cast_sub (le_of_lt hrk)
        have h1' : 2 * (((n + m + 1) * ((n + m + 1) - 1) / 2 : ℕ) : ℤ) =
            ((n : ℤ) + m + 1) * ((n : ℤ) + m + 1) - ((n : ℤ) + m + 1) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h1; exact h1
        have hZ2 : 2 * (((k * ((n + m + 1) * ((n + m + 1) - 1) / 2) + r * (n + m + 1)) +
            (k * (n * (n - 1) / 2) + (k - r) * n) : ℕ) : ℤ) =
            2 * ((jtpPowExp k r (-(m + 1 : ℤ)) + k * (n * n + n * (m + 1)) : ℕ) : ℤ) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hkr]
          linear_combination (k : ℤ) * h1' + (k : ℤ) * h2 - (k : ℤ) * htri - 2 * hc
        omega
      dsimp only [A, B]
      rw [show n + m + 1 = n + (m + 1) by omega] at hexp ⊢
      rw [← invOfUnit_mul_invOfUnit hcc1 hcc2, ← pow_mul]
      calc (X : R⟦X⟧) ^ (k * ((n + (m + 1)) * (n + (m + 1) - 1) / 2) + r * (n + (m + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1))) 1 *
            ((X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1)
          = ((X : R⟦X⟧) ^ (k * ((n + (m + 1)) * (n + (m + 1) - 1) / 2) + r * (n + (m + 1))) *
              (X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n)) *
              (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1))) 1 *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1) := by ring
        _ = _ := by rw [← pow_add, hexp, pow_add]; ring
    rw [psSum_congr hterm, psSum_mul_left ((X : R⟦X⟧) ^ jtpPowExp k r (-(m + 1 : ℤ))) (fun n d hd ↦ by
        rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hXk (by nlinarith)),
      mul_left_comm, durfee_sum_mul_qPochhammerInf R hXk (m + 1), mul_one]
  have hord_pos : ∀ m d, d < m → (psSum fun j ↦ A j * B (j + m)).coeff d = 0 := by
    intro m d hd
    rw [coeff_psSum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordB (j + m) t (by omega)
  have hord_neg : ∀ m d, d < m → (psSum fun n ↦ A (n + m + 1) * B n).coeff d = 0 := by
    intro m d hd
    rw [coeff_psSum, map_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [mul_comm]; exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordA (n + m + 1) t (by omega)
  rw [hE1, hE2]
  change qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k) * (psSum A * psSum B) = jtpPosPowSeries R k r
  rw [hprod_split, mul_add, ← psSum_mul_left _ hord_pos, ← psSum_mul_left _ hord_neg,
    psSum_congr hdiag_pos, psSum_congr hdiag_neg]
  rfl

/-- Bilateral theta expansion of `f(q, q²) = ∑_{m ∈ ℤ} q^{m(3m+1)/2}` over any `CommRing R`. -/
theorem fTheta_X_X_sq_eq_bilat :
    fTheta (X : R⟦X⟧) (X ^ 2) = jtpPosPowSeries R 3 1 := by
  simpa using jacobi_triple_product_pos_pow R (k := 3) (r := 1) (by decide) (by decide)

end PositiveJTP

/-! ### Section 3: Unified `finsum`-Based 1D/2D Bilateral Theta Engine & Parity Bijections -/

section ThetaEngine

/-- A 1D bilateral theta series `∑_{m ∈ ℤ} s(m) X^{Q(m)} ∈ ℤ⟦X⟧` defined via stabilization,
valid whenever `∀ m : ℤ, m.natAbs ≤ Q m + 1`. -/
noncomputable def theta1D (Q : ℤ → ℕ) (s : ℤ → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun d ↦
    ∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ), if Q m = d then s m else 0

lemma theta1D_support_subset {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1) (s : ℤ → ℤ) (d : ℕ) :
    (Function.support fun m : ℤ ↦ if Q m = d then s m else 0) ⊆
      ↑(Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)) := by
  intro m hm
  simp only [Function.mem_support, ne_eq] at hm
  have hQm : Q m = d := by by_contra hne; exact hm (ite_eq_right hne)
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

theorem theta1D_add_sign (Q : ℤ → ℕ) (s₁ s₂ : ℤ → ℤ) :
    theta1D Q s₁ + theta1D Q s₂ = theta1D Q (fun m ↦ s₁ m + s₂ m) := by
  ext d
  simp only [map_add, theta1D, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

theorem theta1D_sub_sign (Q : ℤ → ℕ) (s₁ s₂ : ℤ → ℤ) :
    theta1D Q s₁ - theta1D Q s₂ = theta1D Q (fun m ↦ s₁ m - s₂ m) := by
  ext d
  simp only [map_sub, theta1D, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

theorem theta1D_C_mul_sign (c : ℤ) (Q : ℤ → ℕ) (s : ℤ → ℤ) :
    PowerSeries.C c * theta1D Q s = theta1D Q (fun m ↦ c * s m) := by
  ext d
  simp only [PowerSeries.coeff_C_mul, theta1D, PowerSeries.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

lemma theta2D_support_subset {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1)
    (f : ℤ × ℤ → ℤ) (c d : ℕ) :
    (Function.support fun p : ℤ × ℤ ↦ if Q₁ p.1 + Q₂ p.2 + c = d then f p else 0) ⊆
      ↑((Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)) ×ˢ (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ))) := by
  intro p hp
  simp only [Function.mem_support, ne_eq] at hp
  have hQ : Q₁ p.1 + Q₂ p.2 + c = d := by by_contra hne; exact hp (ite_eq_right hne)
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
  have h1 : ∀ k ≤ d, (theta1D Q₁ s₁).coeff k = ∑ m ∈ I, if Q₁ m = k then s₁ m else 0 := fun k hk ↦ by
    rw [coeff_theta1D_eq_finsum hQ₁]
    refine finsum_eq_sum_of_support_subset _ ((theta1D_support_subset hQ₁ s₁ k).trans fun m hm ↦ ?_)
    simp only [Finset.coe_Icc, Set.mem_Icc, I] at hm ⊢; omega
  have h2 : ∀ k ≤ d, (theta1D Q₂ s₂).coeff k = ∑ n ∈ I, if Q₂ n = k then s₂ n else 0 := fun k hk ↦ by
    rw [coeff_theta1D_eq_finsum hQ₂]
    refine finsum_eq_sum_of_support_subset _ ((theta1D_support_subset hQ₂ s₂ k).trans fun n hn ↦ ?_)
    simp only [Finset.coe_Icc, Set.mem_Icc, I] at hn ⊢; omega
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
          · rw [ite_eq_left hsum, Finset.sum_eq_single (Q₁ p.1, Q₂ p.2)]
            · simp
            · intro kl _ hne; exact ite_eq_right fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
            · intro hnot; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hsum) hnot
          · rw [ite_eq_right hsum]
            refine Finset.sum_eq_zero fun kl hkl ↦ ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hkl
            exact ite_eq_right fun h ↦ hsum (by omega)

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

/-- Reindexing a 1D bilateral theta series by an equivalence `e : ℤ ≃ ℤ`. -/
theorem theta1D_eq_theta1D_of_equiv {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ m : ℤ, m.natAbs ≤ Q₂ m + 1)
    {s₁ s₂ : ℤ → ℤ} (e : ℤ ≃ ℤ)
    (hQ : ∀ m, Q₁ (e m) = Q₂ m) (hs : ∀ m, s₁ (e m) = s₂ m) :
    theta1D Q₁ s₁ = theta1D Q₂ s₂ := by
  ext d
  rw [coeff_theta1D_eq_finsum hQ₁, coeff_theta1D_eq_finsum hQ₂, ← finsum_comp_equiv e]
  congr 1; ext m; rw [hQ m, hs m]

/-- Direct 1D bilateral theta cancellation via an exponent-preserving, sign-reversing involution. -/
theorem theta1D_eq_zero_of_involutive {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1)
    {s : ℤ → ℤ} {ι : ℤ → ℤ} (hinv : Function.Involutive ι)
    (hQinv : ∀ m, Q (ι m) = Q m) (hsinv : ∀ m, s (ι m) = -s m) :
    theta1D Q s = 0 := by
  ext d
  rw [coeff_theta1D_eq_finsum hQ, map_zero]
  refine finsum_eq_zero_of_involutive hinv fun m ↦ ?_
  rw [hQinv m, hsinv m]
  split_ifs <;> simp

/-- **Sublattice Bijection Lemma**: bijection between `α` and `{y : β | R y}`. -/
theorem finsum_eq_finsum_pred {α β : Type*} {R : β → Prop} [DecidablePred R]
    (f : α → β) (g : β → α)
    (hfR : ∀ x, R (f x)) (hleft : ∀ x, g (f x) = x) (hright : ∀ y, R y → f (g y) = y)
    (F : α → ℤ) (G : β → ℤ) (hFG : ∀ x, G (f x) = F x) :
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
        congr 1; ext y; by_cases hy : R y <;> simp [hy]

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
  congr 1; ext x; by_cases hx : P x <;> simp [hx]

/-- **Partial Sublattice Bijection Lemma**: bijection between `{x : α | P x}` and `{y : β | R y}`. -/
theorem finsum_pred_eq_finsum_pred {α β : Type*}
    {P : α → Prop} [DecidablePred P] {R : β → Prop} [DecidablePred R]
    (f : α → β) (g : β → α)
    (hfR : ∀ x, P x → R (f x)) (hgP : ∀ y, R y → P (g y))
    (hleft : ∀ x, P x → g (f x) = x) (hright : ∀ y, R y → f (g y) = y)
    (F : α → ℤ) (G : β → ℤ) (hFG : ∀ x, P x → G (f x) = F x) :
    (∑ᶠ x : α, if P x then F x else 0) = ∑ᶠ y : β, if R y then G y else 0 := by
  let e : {x : α // P x} ≃ {y : β // R y} :=
    { toFun := fun x ↦ ⟨f x.1, hfR x.1 x.2⟩
      invFun := fun y ↦ ⟨g y.1, hgP y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.1 x.2)
      right_inv := fun y ↦ Subtype.ext (hright y.1 y.2) }
  have h1 : (∑ᶠ x : α, if P x then F x else 0) = ∑ᶠ x : {x : α // P x}, F x.1 := by
    rw [finsum_subtype_eq_finsum_cond]; congr 1; ext x; by_cases hx : P x <;> simp [hx]
  have h2 : (∑ᶠ y : β, if R y then G y else 0) = ∑ᶠ y : {y : β // R y}, G y.1 := by
    rw [finsum_subtype_eq_finsum_cond]; congr 1; ext y; by_cases hy : R y <;> simp [hy]
  rw [h1, h2]
  calc ∑ᶠ x : {x : α // P x}, F x.1
      = ∑ᶠ x : {x : α // P x}, G (e x).1 := by congr 1; ext x; exact (hFG x.1 x.2).symm
    _ = ∑ᶠ y : {y : β // R y}, G y.1 := finsum_comp_equiv e (f := fun y : {y : β // R y} ↦ G y.1)

/-- **1D Parity Split**: `∑ᶠ m : ℤ, F m = (∑ᶠ k : ℤ, F (2*k)) + (∑ᶠ k : ℤ, F (2*k + 1))`. -/
theorem finsum_split_parity {F : ℤ → ℤ} (hfin : F.support.Finite) :
    (∑ᶠ m : ℤ, F m) = (∑ᶠ k : ℤ, F (2 * k)) + (∑ᶠ k : ℤ, F (2 * k + 1)) := by
  rw [finsum_split_pred (fun m : ℤ ↦ m % 2 = 0) hfin]
  congr 1
  · exact (finsum_eq_finsum_pred (R := fun m : ℤ ↦ m % 2 = 0)
      (fun k ↦ 2 * k) (fun m ↦ m / 2)
      (fun k ↦ by omega) (fun k ↦ by omega) (fun m hm ↦ by omega)
      (fun k ↦ F (2 * k)) F (fun _ ↦ rfl)).symm
  · exact (finsum_eq_finsum_pred (R := fun m : ℤ ↦ ¬ m % 2 = 0)
      (fun k ↦ 2 * k + 1) (fun m ↦ (m - 1) / 2)
      (fun k ↦ by omega) (fun k ↦ by omega) (fun m hm ↦ by omega)
      (fun k ↦ F (2 * k + 1)) F (fun _ ↦ rfl)).symm

/-- **2D Even-Sum Lattice Bijection**: `(a, b) ↦ (a + b, a - b)` bijects `ℤ × ℤ` onto
`{(m, n) ∈ ℤ × ℤ | (m + n) % 2 = 0}`. -/
theorem finsum_even_sum_bij (F : ℤ × ℤ → ℤ) :
    (∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then F p else 0) =
      ∑ᶠ q : ℤ × ℤ, F (q.1 + q.2, q.1 - q.2) :=
  (finsum_eq_finsum_pred (R := fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0)
    (fun q : ℤ × ℤ ↦ (q.1 + q.2, q.1 - q.2))
    (fun p : ℤ × ℤ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
    (fun q ↦ by omega)
    (fun q ↦ Prod.ext (by omega) (by omega))
    (fun p hp ↦ Prod.ext (by omega) (by omega))
    (fun q ↦ F (q.1 + q.2, q.1 - q.2)) F (fun _ ↦ rfl)).symm

/-- **2D Odd-Sum Lattice Bijection**: `(a, b) ↦ (a + b + 1, a - b)` bijects `ℤ × ℤ` onto
`{(m, n) ∈ ℤ × ℤ | (m + n) % 2 = 1}`. -/
theorem finsum_odd_sum_bij (F : ℤ × ℤ → ℤ) :
    (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then F p else 0) =
      ∑ᶠ q : ℤ × ℤ, F (q.1 + q.2 + 1, q.1 - q.2) :=
  (finsum_eq_finsum_pred (R := fun p : ℤ × ℤ ↦ ¬ (p.1 + p.2) % 2 = 0)
    (fun q : ℤ × ℤ ↦ (q.1 + q.2 + 1, q.1 - q.2))
    (fun p : ℤ × ℤ ↦ ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2))
    (fun q ↦ by omega)
    (fun q ↦ Prod.ext (by omega) (by omega))
    (fun p hp ↦ Prod.ext (by omega) (by omega))
    (fun q ↦ F (q.1 + q.2 + 1, q.1 - q.2)) F (fun _ ↦ rfl)).symm

/-- **Universal 2D Parity Decomposition**: split any finitely-supported sum on `ℤ × ℤ` into
`(a + b, a - b)` (same-parity) and `(a + b + 1, a - b)` (opposite-parity) sublattices. -/
theorem finsum_2d_split_parity {F : ℤ × ℤ → ℤ} (hfin : F.support.Finite) :
    (∑ᶠ p : ℤ × ℤ, F p) =
      (∑ᶠ q : ℤ × ℤ, F (q.1 + q.2, q.1 - q.2)) +
      (∑ᶠ q : ℤ × ℤ, F (q.1 + q.2 + 1, q.1 - q.2)) := by
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfin,
    finsum_even_sum_bij, finsum_odd_sum_bij]

/-- **2D Bilateral Theta Product Parity Decomposition**: expand `(theta1D Q₁ s₁ * theta1D Q₂ s₂).coeff d`
into even-sum `(a + b, a - b)` and odd-sum `(a + b + 1, a - b)` sublattices. -/
theorem coeff_theta1D_mul_parity_decomp {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1)
    (s₁ s₂ : ℤ → ℤ) (d : ℕ) :
    (theta1D Q₁ s₁ * theta1D Q₂ s₂).coeff d =
      (∑ᶠ q : ℤ × ℤ, if Q₁ (q.1 + q.2) + Q₂ (q.1 - q.2) = d then s₁ (q.1 + q.2) * s₂ (q.1 - q.2) else 0) +
      (∑ᶠ q : ℤ × ℤ, if Q₁ (q.1 + q.2 + 1) + Q₂ (q.1 - q.2) = d then
        s₁ (q.1 + q.2 + 1) * s₂ (q.1 - q.2) else 0) := by
  rw [coeff_theta1D_mul_eq_finsum hQ₁ hQ₂]
  have hfin := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ s₁ p.1 * s₂ p.2) 0 d
  simp only [add_zero] at hfin
  exact finsum_2d_split_parity hfin

end ThetaEngine

/-! ### Section 4: Canonical `theta1D` Exponents, Signs, `fTheta` Bridges & Alternating Parity Identities -/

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

lemma qSq_cast (m : ℤ) : (qSq m : ℤ) = m * m := Int.natAbs_mul_self

lemma two_mul_qTri (m : ℤ) : (2 : ℤ) * (qTri m : ℤ) = m * (m + 1) := two_mul_triInt m

lemma qPsiNeg_cast (m : ℤ) : (qPsiNeg m : ℤ) = m * (2 * m + 1) := by
  unfold qPsiNeg
  have hnn : 0 ≤ m * (2 * m + 1) := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : 2 * m + 1 ≤ -1 := by omega
      nlinarith
  exact Int.toNat_of_nonneg hnn

lemma bound_qA (m : ℤ) : m.natAbs ≤ qA m + 1 := by
  have h := two_mul_qA m; zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qB (m : ℤ) : m.natAbs ≤ qB m + 1 := by
  have h := two_mul_qB m; zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qPent (m : ℤ) : m.natAbs ≤ qPent m + 1 := by
  have h := two_mul_qPent m; zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qSq (m : ℤ) : m.natAbs ≤ qSq m + 1 := by unfold qSq; nlinarith

lemma bound_qTri (m : ℤ) : m.natAbs ≤ qTri m + 1 := by
  have h := two_mul_qTri m; zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_qPsiNeg (m : ℤ) : m.natAbs ≤ qPsiNeg m + 1 := by
  have h := qPsiNeg_cast m; zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

lemma bound_mul {Q : ℤ → ℕ} (hQ : ∀ m : ℤ, m.natAbs ≤ Q m + 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℤ, m.natAbs ≤ k * Q m + 1 := fun m ↦ by
  have := hQ m; nlinarith

lemma natAbs_le_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m := by
  have h1 := jtpPowExp_cast hr0 hrk m
  have h2 := two_mul_triInt m
  have hk_ge : (r : ℤ) + 1 ≤ k := by exact_mod_cast hrk
  have hr_ge : (1 : ℤ) ≤ r := by exact_mod_cast hr0
  have h2j : (2 : ℤ) * (jtpPowExp k r m : ℤ) = (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m := by
    nlinarith
  zify
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [abs_of_neg hm]
    have hm1 : m ≤ -1 := by omega
    nlinarith
  · simp [jtpPowExp, triInt]
  · rw [abs_of_pos hm]
    have hm1 : 1 ≤ m := by omega
    have hkr_mul : 0 ≤ ((k : ℤ) - ((r : ℤ) + 1)) * (m * (m + 1)) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    have hrm_mul : 0 ≤ (r : ℤ) * (m * (m - 1)) :=
      mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    nlinarith

lemma bound_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m + 1 :=
  Nat.le_succ_of_le (natAbs_le_jtpPowExp hr0 hrk m)

lemma sAlt_add (a b : ℤ) : sAlt (a + b) = sAlt a * sAlt b := by simp [sAlt, Int.negOnePow_add]
lemma sAlt_sub (a b : ℤ) : sAlt (a - b) = sAlt a * sAlt b := by simp [sAlt, Int.negOnePow_sub]
lemma sAlt_neg (a : ℤ) : sAlt (-a) = sAlt a := by simp [sAlt, Int.negOnePow_neg]

lemma sAlt_two_mul (a : ℤ) : sAlt (2 * a) = 1 := by
  unfold sAlt
  rw [Int.negOnePow_def, zpow_mul]
  have h2 : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
  rw [h2, one_zpow]; rfl

lemma sAlt_one : sAlt 1 = -1 := by decide
lemma sAlt_zero : sAlt 0 = 1 := by decide

lemma sAlt_eq_of_mod_two {a b : ℤ} (h : a % 2 = b % 2) : sAlt a = sAlt b := by
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ (a - b) := by omega
  have ha : a = b + 2 * k := by omega
  rw [ha, sAlt_add, sAlt_two_mul, mul_one]

lemma sAlt_eq_neg_of_mod_two {a b : ℤ} (h : (a - b) % 2 = 1) : sAlt a = -sAlt b := by
  have ha : a = b + 1 + 2 * ((a - b - 1) / 2) := by omega
  rw [ha, sAlt_add, sAlt_add, sAlt_two_mul, mul_one, sAlt_one, mul_neg_one]

/-- **Universal Sum-of-Alternating-Products Parity Lemma**:
`(theta1D Q₁ sAlt * theta1D Q₂ 1 + theta1D Q₁ 1 * theta1D Q₂ sAlt).coeff d` collapses onto the
even-sum sublattice `(a + b, a - b)` with factor `2`. -/
theorem coeff_theta1D_mul_add_alt {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1) (d : ℕ) :
    (theta1D Q₁ sAlt * theta1D Q₂ (fun _ ↦ 1) + theta1D Q₁ (fun _ ↦ 1) * theta1D Q₂ sAlt).coeff d =
      2 * ∑ᶠ q : ℤ × ℤ,
        if Q₁ (q.1 + q.2) + Q₂ (q.1 - q.2) = d then sAlt (q.1 + q.2) else 0 := by
  rw [map_add, coeff_theta1D_mul_eq_finsum hQ₁ hQ₂, coeff_theta1D_mul_eq_finsum hQ₁ hQ₂]
  have hf1 := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ sAlt p.1 * 1) 0 d
  have hf2 := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ 1 * sAlt p.2) 0 d
  simp only [add_zero] at hf1 hf2
  rw [← finsum_add_distrib hf1 hf2]
  have hcomb : (fun p : ℤ × ℤ ↦
      (if Q₁ p.1 + Q₂ p.2 = d then sAlt p.1 * 1 else 0) +
      (if Q₁ p.1 + Q₂ p.2 = d then 1 * sAlt p.2 else 0)) =
      fun p : ℤ × ℤ ↦ if Q₁ p.1 + Q₂ p.2 = d then sAlt p.1 + sAlt p.2 else 0 := by
    ext p; split_ifs <;> ring
  rw [hcomb]
  have hfin := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ sAlt p.1 + sAlt p.2) 0 d
  simp only [add_zero] at hfin
  rw [finsum_2d_split_parity hfin]
  have hodd : (∑ᶠ q : ℤ × ℤ,
      if Q₁ (q.1 + q.2 + 1) + Q₂ (q.1 - q.2) = d then
        sAlt (q.1 + q.2 + 1) + sAlt (q.1 - q.2) else 0) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
    split_ifs
    · rw [sAlt_eq_neg_of_mod_two (a := q.1 + q.2 + 1) (b := q.1 - q.2) (by omega)]; ring
    · rfl
  rw [hodd, add_zero]
  have hfinE : (Function.support fun q : ℤ × ℤ ↦
      if Q₁ (q.1 + q.2) + Q₂ (q.1 - q.2) = d then sAlt (q.1 + q.2) else 0).Finite := by
    have hinj : Function.Injective (fun q : ℤ × ℤ ↦ (q.1 + q.2, q.1 - q.2)) := by
      intro a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext (by omega) (by omega)
    have hsub := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ sAlt p.1) 0 d
    simp only [add_zero] at hsub
    exact (hsub.preimage hinj.injOn).subset fun q hq ↦ by simpa using hq
  rw [two_mul, ← finsum_add_distrib hfinE hfinE]
  congr 1; ext q
  dsimp only
  split_ifs
  · rw [sAlt_eq_of_mod_two (a := q.1 - q.2) (b := q.1 + q.2) (by omega)]
  · ring

/-- **Universal Difference-of-Alternating-Products Parity Lemma**:
`(theta1D Q₁ sAlt * theta1D Q₂ 1 - theta1D Q₁ 1 * theta1D Q₂ sAlt).coeff d` collapses onto the
odd-sum sublattice `(a + b + 1, a - b)` with factor `2`. -/
theorem coeff_theta1D_mul_sub_alt {Q₁ Q₂ : ℤ → ℕ}
    (hQ₁ : ∀ m : ℤ, m.natAbs ≤ Q₁ m + 1) (hQ₂ : ∀ n : ℤ, n.natAbs ≤ Q₂ n + 1) (d : ℕ) :
    (theta1D Q₁ sAlt * theta1D Q₂ (fun _ ↦ 1) - theta1D Q₁ (fun _ ↦ 1) * theta1D Q₂ sAlt).coeff d =
      2 * ∑ᶠ q : ℤ × ℤ,
        if Q₁ (q.1 + q.2 + 1) + Q₂ (q.1 - q.2) = d then sAlt (q.1 + q.2 + 1) else 0 := by
  rw [map_sub, coeff_theta1D_mul_eq_finsum hQ₁ hQ₂, coeff_theta1D_mul_eq_finsum hQ₁ hQ₂]
  have hf1 := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ sAlt p.1 * 1) 0 d
  have hf2 := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ 1 * sAlt p.2) 0 d
  simp only [add_zero] at hf1 hf2
  rw [← finsum_sub_distrib hf1 hf2]
  have hcomb : (fun p : ℤ × ℤ ↦
      (if Q₁ p.1 + Q₂ p.2 = d then sAlt p.1 * 1 else 0) -
      (if Q₁ p.1 + Q₂ p.2 = d then 1 * sAlt p.2 else 0)) =
      fun p : ℤ × ℤ ↦ if Q₁ p.1 + Q₂ p.2 = d then sAlt p.1 - sAlt p.2 else 0 := by
    ext p; split_ifs <;> ring
  rw [hcomb]
  have hfin := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ sAlt p.1 - sAlt p.2) 0 d
  simp only [add_zero] at hfin
  rw [finsum_2d_split_parity hfin]
  have heven : (∑ᶠ q : ℤ × ℤ,
      if Q₁ (q.1 + q.2) + Q₂ (q.1 - q.2) = d then
        sAlt (q.1 + q.2) - sAlt (q.1 - q.2) else 0) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
    split_ifs
    · rw [sAlt_eq_of_mod_two (a := q.1 + q.2) (b := q.1 - q.2) (by omega)]; ring
    · rfl
  rw [heven, zero_add]
  have hfinO : (Function.support fun q : ℤ × ℤ ↦
      if Q₁ (q.1 + q.2 + 1) + Q₂ (q.1 - q.2) = d then sAlt (q.1 + q.2 + 1) else 0).Finite := by
    have hinj : Function.Injective (fun q : ℤ × ℤ ↦ (q.1 + q.2 + 1, q.1 - q.2)) := by
      intro a b h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext (by omega) (by omega)
    have hsub := theta2D_support_finite hQ₁ hQ₂ (fun p ↦ sAlt p.1) 0 d
    simp only [add_zero] at hsub
    exact (hsub.preimage hinj.injOn).subset fun q hq ↦ by simpa using hq
  rw [two_mul, ← finsum_add_distrib hfinO hfinO]
  congr 1; ext q
  dsimp only
  split_ifs
  · rw [sAlt_eq_neg_of_mod_two (a := q.1 - q.2) (b := q.1 + q.2 + 1) (by omega)]; ring
  · ring

/-- Bridge: `f(-q^r, -q^{k-r}) = theta1D (jtpPowExp k r) sAlt` in `ℤ⟦X⟧` (`0 < r < k`). -/
theorem fTheta_neg_eq_theta1D {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta (-((X : ℤ⟦X⟧) ^ r)) (-((X : ℤ⟦X⟧) ^ (k - r))) = theta1D (jtpPowExp k r) sAlt := by
  rw [jacobi_triple_product_neg_pow ℤ hr0 hrk]
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> rfl

/-- Bridge: `f(q^r, q^{k-r}) = theta1D (jtpPowExp k r) (fun _ ↦ 1)` in `ℤ⟦X⟧` (`0 < r < k`). -/
theorem fTheta_pos_eq_theta1D {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ (k - r)) = theta1D (jtpPowExp k r) (fun _ ↦ 1) := by
  rw [jacobi_triple_product_pos_pow ℤ hr0 hrk]
  ext d
  unfold jtpPosPowSeries theta1D
  rw [coeff_psBilateralSum_eq_Icc (fun m s hs ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        have hle := natAbs_le_jtpPowExp hr0 hrk m; omega)]) (N := d + 1) (by omega),
    map_sum, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  by_cases h : jtpPowExp k r m = d
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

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
    have : (2 : ℤ) * (jtpPowExp 5 2 m : ℤ) = (2 : ℤ) * (qA m : ℤ) := by
      have : (5 : ℤ) * (m * (m + 1)) - 4 * m = m * (5 * m + 1) := by ring
      norm_num at h1; linarith
    omega
  rw [heq]; simp only [Int.cast_id]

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
    have : (2 : ℤ) * (jtpPowExp 5 1 m : ℤ) = (2 : ℤ) * (qB m : ℤ) := by
      have : (5 : ℤ) * (m * (m + 1)) - 2 * m = m * (5 * m + 3) := by ring
      norm_num at h1; linarith
    omega
  rw [heq]; simp only [Int.cast_id]

/-- `G(-q) * f(q) = theta1D qA sANeg` in `ℤ⟦X⟧`. -/
theorem negSubst_rogersG_mul_eulerProd_eq_theta1D :
    negSubst ℤ (rogersG ℤ) * negSubst ℤ (eulerProd ℤ) = theta1D qA sANeg := by
  rw [← map_mul, rogersG_mul_eulerProd_eq_theta1D, negSubst_theta1D]; rfl

/-- `H(-q) * f(q) = theta1D qB sBNeg` in `ℤ⟦X⟧`. -/
theorem negSubst_rogersH_mul_eulerProd_eq_theta1D :
    negSubst ℤ (rogersH ℤ) * negSubst ℤ (eulerProd ℤ) = theta1D qB sBNeg := by
  rw [← map_mul, rogersH_mul_eulerProd_eq_theta1D, negSubst_theta1D]; rfl

/-- `f(-q) = theta1D qPent sAlt` in `ℤ⟦X⟧`. -/
theorem eulerProd_eq_theta1D : eulerProd ℤ = theta1D qPent sAlt := by
  rw [← fTheta_neg_X_X_sq ℤ]
  have h := fTheta_neg_eq_theta1D (k := 3) (r := 1) (by decide) (by decide)
  rw [show 3 - 1 = 2 by decide, pow_one] at h
  rw [h]
  refine theta1D_eq_theta1D_of_equiv (bound_jtpPowExp (by decide) (by decide)) bound_qPent
    (Equiv.neg ℤ) (fun m ↦ ?_) (fun m ↦ by simp [sAlt, Int.negOnePow_neg])
  have h1 := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) (-m)
  have h2 := two_mul_triInt (-m)
  have h3 := two_mul_qPent m
  simp only [Equiv.neg_apply]
  have : (2 : ℤ) * (jtpPowExp 3 1 (-m) : ℤ) = (2 : ℤ) * (qPent m : ℤ) := by
    have : (3 : ℤ) * ((-m) * ((-m) + 1)) - 2 * (-m) = m * (3 * m - 1) := by ring
    norm_num at h1; linarith
  omega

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
      rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_pair (by omega : (k : ℤ) ≠ -(k : ℤ))]
      rw [ite_eq_left (by simp [qSq] : qSq (k : ℤ) = k * k),
        ite_eq_left (by simp [qSq] : qSq (-(k : ℤ)) = k * k)]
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
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_pair (by omega : (k : ℤ) ≠ -(k + 1 : ℤ))]
    rw [ite_eq_left (show qTri (k : ℤ) = triNat k from triInt_ofNat k),
      ite_eq_left (show qTri (-(k + 1 : ℤ)) = triNat k from triInt_neg_succ k)]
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
  have h1 : negSubst ℤ (ramanujanPsi ℤ) = fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 3)) := by
    rw [← fTheta_X_X_cube_eq_ramanujanPsi ℤ, negSubst_fTheta, map_pow, negSubst_X]
    congr 1; ring
  have h2 := fTheta_neg_eq_theta1D (k := 4) (r := 1) (by decide) (by decide)
  rw [show 4 - 1 = 3 by decide, pow_one] at h2
  rw [h1, h2]
  congr 1; ext m
  have hc := jtpPowExp_cast (k := 4) (r := 1) (by decide) (by decide) m
  have ht := two_mul_triInt m
  have hq := qPsiNeg_cast m
  have : (2 : ℤ) * (jtpPowExp 4 1 m : ℤ) = (2 : ℤ) * (qPsiNeg m : ℤ) := by
    have : (4 : ℤ) * (m * (m + 1)) - 2 * m = 2 * (m * (2 * m + 1)) := by ring
    norm_num at hc; linarith
  omega

end CanonicalThetas

end LostNotebook.Core.BilateralTheta
