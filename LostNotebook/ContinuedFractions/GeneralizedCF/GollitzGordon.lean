/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.GeneralizedCF.EisensteinP44

/-!
# Generalized q-Continued Fractions: Göllnitz–Gordon & Bauer–Muir (Book pp. 44, 54)

Göllnitz–Gordon sum-product identities (`LN_p044_qcf_viii`), the flagship theta-quotient identity
(`LN_p044_gg_theta`), and the Book p. 54 Bauer–Muir alternating continued fraction transformation
(`LN_p054_cf_trans`).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Section 6: Göllnitz–Gordon Sum-Product Identities (`LN_p044_qcf_viii`) and Theta Identity (`LN_p044_gg_theta`) -/

section GollitzGordon

variable (R : Type*) [CommRing R]

/-- The unit Bailey pair `(α, β)` relative to `(1, X²)` (obtained by expanding `unitBaileyPair`). -/
private noncomputable def unitBaileyAlpha2 : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => (-1 : R⟦X⟧) ^ (n + 1) * ((X : R⟦X⟧) ^ 2) ^ ((n + 1) * n / 2) * (1 + ((X : R⟦X⟧) ^ 2) ^ (n + 1))

private theorem unitBaileyPair_sq :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2) (unitBaileyAlpha2 R) (unitBaileyBeta R) := by
  intro n
  have h := congrArg (PowerSeries.expand 2 (by decide)) (unitBaileyPair R n)
  have hbeta : (unitBaileyBeta R n).expand 2 (by decide) = unitBaileyBeta R n := by
    cases n <;> simp [unitBaileyBeta]
  rw [hbeta, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have halpha : (unitBaileyAlpha R r).expand 2 (by decide) = unitBaileyAlpha2 R r := by
    cases r with
    | zero => simp [unitBaileyAlpha, unitBaileyAlpha2]
    | succ m =>
      simp [unitBaileyAlpha, unitBaileyAlpha2, map_mul, map_add, map_pow, map_neg, map_one,
        PowerSeries.expand_X]
  have hcc : (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (1 * X) X (n + r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hX]
  have hinv_exp : (PowerSeries.invOfUnit
      (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (1 * X) X (n + r)) 1).expand 2 (by decide) =
      PowerSeries.invOfUnit
        (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
          qPochhammer (1 * (X ^ 2)) (X ^ 2) (n + r)) 1 := by
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
        qPochhammer (1 * (X ^ 2)) (X ^ 2) (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hcc2).mul_right_cancel
    have hm := congrArg (PowerSeries.expand 2 (by decide)) (invOfUnit_mul_of_eq_one hcc)
    simp only [qPochhammer, map_mul, map_one, map_prod, map_sub, map_pow, PowerSeries.expand_X] at hm
    change (PowerSeries.invOfUnit
        (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (1 * X) X (n + r)) 1).expand 2 (by decide) *
        (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
          qPochhammer (1 * (X ^ 2)) (X ^ 2) (n + r)) = 1 at hm
    rw [hm, invOfUnit_mul_of_eq_one hcc2]
  rw [map_mul, halpha, hinv_exp]

/-- The unit Bailey pair `(α, β)` relative to `(X², X²)`:
`α_r = (-1)^r (X²)^{r(r-1)/2} (1 - (X²)^{2r+1}) / (1 - X²)`, `β = unitBaileyBeta R`. -/
private noncomputable def unitBaileyAlphaQQ (r : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
    (1 - ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ 2) 1

private theorem unitBaileyPair_qq :
    IsBaileyPair ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) (unitBaileyAlphaQQ R) (unitBaileyBeta R) := by
  set q : R⟦X⟧ := (X : R⟦X⟧) ^ 2
  have hq : q.constantCoeff = 0 := by simp [q]
  have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
  intro n
  cases n with
  | zero =>
    simp only [unitBaileyBeta, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      qPochhammer_zero, mul_one, invOfUnit_one_eq_one, unitBaileyAlphaQQ, pow_zero, Nat.zero_mul,
      Nat.zero_div, one_mul, zero_add]
    simp
  | succ m =>
    set n := m + 1
    simp only [unitBaileyBeta]
    -- Apply `qPochhammerHom_eq_sum_qBinom` at `x = q^{n+1}, y = 1, N = 2*n + 1`
    have hhom_zero : qPochhammerHom (q ^ (n + 1)) (1 : R⟦X⟧) q (2 * n + 1) = 0 := by
      unfold qPochhammerHom
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n + 1 < 2 * n + 1)) (by simp)
    have hqb := qPochhammerHom_eq_sum_qBinom (q ^ (n + 1)) (1 : R⟦X⟧) hq (2 * n + 1)
    rw [hhom_zero, zero_mul] at hqb
    -- Split `j ∈ range (2*n + 2)` into `j = n - r` and `j = n + 1 + r` for `r ∈ range (n + 1)`
    have hsplit_sum :
        ∑ j ∈ Finset.range (2 * n + 2),
          (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * (1 : R⟦X⟧) ^ j *
            (q ^ (n + 1)) ^ (2 * n + 1 - j) *
            PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (2 * n + 1 - j)) 1 =
        (-1 : R⟦X⟧) ^ (n + 1) * q ^ (3 * triNat n) *
          ∑ r ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)) *
              PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r + 1)) 1 := by
      have hrange : 2 * n + 2 = (n + 1) + (n + 1) := by omega
      rw [hrange, Finset.sum_range_add]
      have hfirst : ∑ j ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * (1 : R⟦X⟧) ^ j *
              (q ^ (n + 1)) ^ (2 * n + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (2 * n + 1 - j)) 1 =
          ∑ r ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ (n - r) * q ^ ((n - r) * (n - r - 1) / 2 + (n + 1) * (n + 1 + r)) *
              PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r + 1)) 1 := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub1 : n + 1 - 1 - r = n - r := by omega
        have hsub2 : 2 * n + 1 - (n - r) = n + 1 + r := by omega
        have hsub3 : n + 1 + r = n + r + 1 := by omega
        rw [hsub1, hsub2, one_pow, mul_one, ← pow_mul q (n + 1),
          mul_assoc ((-1 : R⟦X⟧) ^ (n - r)), ← pow_add, hsub3]
      have hsecond : ∑ r ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ (n + 1 + r) * q ^ ((n + 1 + r) * (n + 1 + r - 1) / 2) *
              (1 : R⟦X⟧) ^ (n + 1 + r) * (q ^ (n + 1)) ^ (2 * n + 1 - (n + 1 + r)) *
              PowerSeries.invOfUnit
                (qPochhammer q q (n + 1 + r) * qPochhammer q q (2 * n + 1 - (n + 1 + r))) 1 =
          ∑ r ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ (n + 1 + r) * q ^ ((n + 1 + r) * (n + r) / 2 + (n + 1) * (n - r)) *
              PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r + 1)) 1 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub1 : n + 1 + r - 1 = n + r := by omega
        have hsub2 : 2 * n + 1 - (n + 1 + r) = n - r := by omega
        have hcomm : qPochhammer q q (n + 1 + r) * qPochhammer q q (n - r) =
            qPochhammer q q (n - r) * qPochhammer q q (n + r + 1) := by
          rw [show n + 1 + r = n + r + 1 by omega, mul_comm]
        rw [hsub1, hsub2, one_pow, mul_one, ← pow_mul q (n + 1), hcomm,
          mul_assoc ((-1 : R⟦X⟧) ^ (n + 1 + r)), ← pow_add]
      rw [hfirst, hsecond, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h2tri := two_mul_triNat n
      have h2r : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
        cases r with
        | zero => simp
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have h2nr : 2 * ((n - r) * (n - r - 1) / 2) = (n - r) * (n - r - 1) := by
        cases h : n - r with
        | zero => simp
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have h2n1r : 2 * ((n + 1 + r) * (n + r) / 2) = (n + 1 + r) * (n + r) :=
        Nat.mul_div_cancel' (by
          rw [show n + 1 + r = (n + r) + 1 by omega, mul_comm]
          exact (Nat.even_mul_succ_self (n + r)).two_dvd)
      have hexp1 : (n - r) * (n - r - 1) / 2 + (n + 1) * (n + 1 + r) =
          3 * triNat n + r * (r - 1) / 2 + (2 * r + 1) := by
        have hpoly : (n - r) * (n - r - 1) + 2 * ((n + 1) * (n + 1 + r)) =
            3 * (n * (n + 1)) + r * (r - 1) + 2 * (2 * r + 1) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrle
          rw [hd, Nat.add_sub_cancel_left]
          cases r with
          | zero => cases d with | zero => simp | succ d' => simp; ring
          | succ r' => cases d with | zero => simp; ring | succ d' => simp; ring
        omega
      have hexp2 : (n + 1 + r) * (n + r) / 2 + (n + 1) * (n - r) =
          3 * triNat n + r * (r - 1) / 2 := by
        have hpoly : (n + 1 + r) * (n + r) + 2 * ((n + 1) * (n - r)) =
            3 * (n * (n + 1)) + r * (r - 1) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrle
          rw [hd, Nat.add_sub_cancel_left]
          cases r with
          | zero => simp; ring
          | succ r' => simp; ring
        omega
      have hsign1 : (-1 : R⟦X⟧) ^ (n - r) = -((-1 : R⟦X⟧) ^ (n + 1) * (-1 : R⟦X⟧) ^ r) := by
        have h1 : (-1 : R⟦X⟧) ^ (n - r) * (-1 : R⟦X⟧) ^ r = (-1 : R⟦X⟧) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hrle]
        have h2 : (-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        calc (-1 : R⟦X⟧) ^ (n - r)
            = (-1 : R⟦X⟧) ^ (n - r) * ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r) := by rw [h2, mul_one]
          _ = ((-1 : R⟦X⟧) ^ (n - r) * (-1 : R⟦X⟧) ^ r) * (-1 : R⟦X⟧) ^ r := by ring
          _ = (-1 : R⟦X⟧) ^ n * (-1 : R⟦X⟧) ^ r := by rw [h1]
          _ = -((-1 : R⟦X⟧) ^ (n + 1) * (-1 : R⟦X⟧) ^ r) := by rw [pow_succ]; ring
      rw [hexp1, hexp2, hsign1, pow_add, pow_add, pow_add]
      ring
    rw [hsplit_sum] at hqb
    -- Cancel `(-1)^(n+1)` and `q^(3 * triNat n) = X^(2 * (3 * triNat n))`
    have hzero_sum : ∑ r ∈ Finset.range (n + 1),
        (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)) *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r + 1)) 1 = 0 := by
      have h1 : (X : R⟦X⟧) ^ (2 * (3 * triNat n)) *
          ∑ r ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 - q ^ (2 * r + 1)) *
              PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r + 1)) 1 =
          (X : R⟦X⟧) ^ (2 * (3 * triNat n)) * 0 := by
        have hsign_sq : (-1 : R⟦X⟧) ^ (n + 1) * (-1 : R⟦X⟧) ^ (n + 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hmul := congrArg ((-1 : R⟦X⟧) ^ (n + 1) * ·) hqb.symm
        simp only [mul_zero, ← mul_assoc, hsign_sq, one_mul] at hmul
        simpa [q, ← pow_mul] using hmul
      exact X_pow_mul_cancel h1
    rw [← hzero_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    unfold unitBaileyAlphaQQ
    have hpoch : qPochhammer q q (n + r + 1) = (1 - q) * qPochhammer (q * q) q (n + r) :=
      qPochhammer_succ' q q (n + r)
    have hinv_split : PowerSeries.invOfUnit (1 - q) 1 *
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (q * q) q (n + r)) 1 =
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r + 1)) 1 := by
      rw [invOfUnit_mul_invOfUnit h1q
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
      congr 1; rw [hpoch]; ring
    rw [← hinv_split]; ring

/-- First Göllnitz–Gordon sum: `∑_{n ≥ 0} (-q; q²)_n q^{n²} / (q²; q²)_n`. -/
noncomputable def gollitzGordonSum1 : R⟦X⟧ :=
  psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1

/-- Second Göllnitz–Gordon sum: `∑_{n ≥ 0} (-q; q²)_n q^{n² + 2n} / (q²; q²)_n`. -/
noncomputable def gollitzGordonSum2 : R⟦X⟧ :=
  psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * n + 2 * n) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1

private lemma constantCoeff_gollitzGordonSum1 : (gollitzGordonSum1 R).constantCoeff = 1 := by
  rw [gollitzGordonSum1, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_psSum]
  simp [invOfUnit_one_eq_one]

/-- **First Göllnitz–Gordon Theta Identity** (proved via `bailey_lemma_weak` +
`bailey_pair_limit_one_param` + `jacobi_triple_product_pow`):
`(q²; q²)_∞ * gollitzGordonSum1 R = (-q; q²)_∞ * (q⁸; q⁸)_∞ (q⁵; q⁸)_∞ (q³; q⁸)_∞`. -/
theorem eulerProdPow_two_mul_gollitzGordonSum1 :
    eulerProdPow R 2 * gollitzGordonSum1 R =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        (eulerProdPow R 8 * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 8) *
          qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 8)) := by
  set q : R⟦X⟧ := (X : R⟦X⟧) ^ 2
  have hq : q.constantCoeff = 0 := by simp [q]
  have hpair1 := bailey_lemma_weak hq (unitBaileyPair_sq R)
  have hlim := bailey_pair_limit_one_param (a := (1 : R⟦X⟧)) (ρ := (-X : R⟦X⟧))
    (c := (-X : R⟦X⟧)) (q := q) (by simp) hq (by simp [q]; ring) hpair1
  have hLHS : psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) q k * (-(-X)) ^ k * q ^ (k * (k - 1) / 2) *
        ∑ j ∈ Finset.range (k + 1),
          (1 : R⟦X⟧) ^ j * q ^ (j * j) * PowerSeries.invOfUnit (qPochhammer q q (k - j)) 1 *
            unitBaileyBeta R j) =
      gollitzGordonSum1 R := by
    unfold gollitzGordonSum1
    refine psSum_congr fun k ↦ ?_
    have hbeta_sum : ∑ j ∈ Finset.range (k + 1),
        (1 : R⟦X⟧) ^ j * q ^ (j * j) * PowerSeries.invOfUnit (qPochhammer q q (k - j)) 1 *
          unitBaileyBeta R j = PowerSeries.invOfUnit (qPochhammer q q k) 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [unitBaileyBeta]
      · intro j _ hj0
        cases j with
        | zero => exact absurd rfl hj0
        | succ m => simp [unitBaileyBeta]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
    have hexp : k + 2 * (k * (k - 1) / 2) = k * k := by
      cases k with
      | zero => simp
      | succ t =>
        simp only [Nat.add_sub_cancel]
        have h2 : 2 * ((t + 1) * t / 2) = (t + 1) * t :=
          Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        linarith
    rw [hbeta_sum, neg_neg, show q ^ (k * (k - 1) / 2) = (X : R⟦X⟧) ^ (2 * (k * (k - 1) / 2)) by
      rw [← pow_mul]]
    calc qPochhammer (-X : R⟦X⟧) q k * X ^ k * X ^ (2 * (k * (k - 1) / 2)) *
          PowerSeries.invOfUnit (qPochhammer q q k) 1
        = qPochhammer (-X) q k * (X ^ k * X ^ (2 * (k * (k - 1) / 2))) *
            PowerSeries.invOfUnit (qPochhammer q q k) 1 := by ring
      _ = _ := by rw [← pow_add, hexp]
  have hRHS : psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) q r * (-(-X)) ^ r * q ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X) q r) 1 *
        ((1 : R⟦X⟧) ^ r * q ^ (r * r) * unitBaileyAlpha2 R r)) =
      jtpPowSeries R 8 3 := by
    rw [jtpPowSeries_eq_psBilateralSum R (by decide) (by decide), psBilateralSum]
    have hord_pos : ∀ (n d : ℕ), d < n →
        (((n : ℤ).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ jtpPowExp 8 3 (n : ℤ)).coeff d = 0 := by
      intro n d hd
      have hje : jtpPowExp 8 3 (n : ℤ) = 4 * n * n + n := by
        have h1 := jtpPowExp_cast (k := 8) (r := 3) (by decide) (by decide) (n : ℤ)
        have h2 := two_mul_triInt (n : ℤ)
        have hcast : (jtpPowExp 8 3 (n : ℤ) : ℤ) = 4 * (n : ℤ) * n + n := by
          norm_num at h1
          linarith [show (8 : ℤ) * ((n : ℤ) * ((n : ℤ) + 1)) - 6 * (n : ℤ) =
            2 * (4 * (n : ℤ) * n + n) by ring]
        exact_mod_cast hcast
      rw [hje, mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith)]
    rw [psSum_succ hord_pos]
    have h0 : ((((0 : ℕ) : ℤ).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ jtpPowExp 8 3 ((0 : ℕ) : ℤ)) = 1 := by
      have hje : jtpPowExp 8 3 (0 : ℤ) = 0 := by
        have h1 := jtpPowExp_cast (k := 8) (r := 3) (by decide) (by decide) (0 : ℤ)
        have h2 := two_mul_triInt (0 : ℤ)
        norm_num at h1; omega
      simp [hje]
    rw [h0, add_assoc, ← psSum_add]
    have hord_lhs : ∀ r d, d < r →
        (qPochhammer (-X : R⟦X⟧) q r * (-(-X)) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X) q r) 1 *
          ((1 : R⟦X⟧) ^ r * q ^ (r * r) * unitBaileyAlpha2 R r)).coeff d = 0 := by
      intro r d hd
      have hre : qPochhammer (-X : R⟦X⟧) q r * (-(-X)) ^ r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (-X) q r) 1 *
            ((1 : R⟦X⟧) ^ r * q ^ (r * r) * unitBaileyAlpha2 R r) =
          (qPochhammer (-X) q r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (-X) q r) 1 *
            ((1 : R⟦X⟧) ^ r * q ^ (r * r) * unitBaileyAlpha2 R r)) * X ^ r := by
        rw [neg_neg]; ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd
    rw [psSum_succ hord_lhs]
    have h0' : qPochhammer (-X : R⟦X⟧) q 0 * (-(-X)) ^ 0 * q ^ (0 * (0 - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X) q 0) 1 *
        ((1 : R⟦X⟧) ^ 0 * q ^ (0 * 0) * unitBaileyAlpha2 R 0) = 1 := by
      simp [unitBaileyAlpha2, invOfUnit_one_eq_one]
    rw [h0']
    congr 1
    refine psSum_congr fun m ↦ ?_
    set r := m + 1
    have hcancel := mul_invOfUnit_of_eq_one
      (constantCoeff_qPochhammer_eq_one (q := q) (a := (-X : R⟦X⟧)) (by simp) r)
    have hje_pos : jtpPowExp 8 3 ((r : ℤ)) = 4 * r * r + r := by
      have h1 := jtpPowExp_cast (k := 8) (r := 3) (by decide) (by decide) (r : ℤ)
      have h2 := two_mul_triInt (r : ℤ)
      have hcast : (jtpPowExp 8 3 (r : ℤ) : ℤ) = 4 * (r : ℤ) * r + r := by
        norm_num at h1
        linarith [show (8 : ℤ) * ((r : ℤ) * ((r : ℤ) + 1)) - 6 * (r : ℤ) =
          2 * (4 * (r : ℤ) * r + r) by ring]
      exact_mod_cast hcast
    have hje_neg : jtpPowExp 8 3 (-(r : ℤ)) = 4 * r * r - r := by
      have h1 := jtpPowExp_cast (k := 8) (r := 3) (by decide) (by decide) (-(r : ℤ))
      have h2 := two_mul_triInt (-(r : ℤ))
      have hle : r ≤ 4 * r * r := by nlinarith
      have hcast : (jtpPowExp 8 3 (-(r : ℤ)) : ℤ) = 4 * (r : ℤ) * r - r := by
        norm_num at h1
        linarith [show (8 : ℤ) * (-(r : ℤ) * (-(r : ℤ) + 1)) - 6 * -(r : ℤ) =
          2 * (4 * (r : ℤ) * r - r) by ring]
      zify [hle]
      exact hcast
    have hneg_sign1 : (((r : ℤ).negOnePow : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ r := by
      rw [Int.coe_negOnePow_natCast]; push_cast; rfl
    have hneg_sign2 : (((-(r : ℤ)).negOnePow : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ r := by
      rw [Int.negOnePow_neg, Int.coe_negOnePow_natCast]; push_cast; rfl
    have h2r : 2 * (r * m / 2) = r * m :=
      Nat.mul_div_cancel' (by simpa [r, mul_comm] using (Nat.even_mul_succ_self m).two_dvd)
    have hexp_a : r + 2 * (r * m / 2) + 2 * (r * r) + 2 * (r * m / 2) = 4 * r * r - r := by
      rw [h2r]
      have hrm : r * m + r = r * r := by simp [r]; ring
      have hle : r ≤ 4 * r * r := by nlinarith
      zify [hle]
      have hrmZ : (r : ℤ) * m + r = r * r := by exact_mod_cast hrm
      linarith
    have hexp_b : (4 * r * r - r) + 2 * r = 4 * r * r + r := by
      have hle : r ≤ 4 * r * r := by nlinarith
      omega
    have hrsub : r - 1 = m := by omega
    calc qPochhammer (-X : R⟦X⟧) q r * (-(-X)) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X) q r) 1 *
          ((1 : R⟦X⟧) ^ r * q ^ (r * r) * unitBaileyAlpha2 R r)
        = (qPochhammer (-X) q r * PowerSeries.invOfUnit (qPochhammer (-X) q r) 1) *
            ((-1 : R⟦X⟧) ^ r * (X ^ r * X ^ (2 * (r * m / 2)) * X ^ (2 * (r * r)) *
              X ^ (2 * (r * m / 2))) * (1 + X ^ (2 * r))) := by
            simp only [unitBaileyAlpha2, q, hrsub, neg_neg, one_pow, one_mul, ← pow_mul]
            ring
      _ = (-1 : R⟦X⟧) ^ r * X ^ (4 * r * r - r) * (1 + X ^ (2 * r)) := by
            rw [hcancel, one_mul, ← pow_add, ← pow_add, ← pow_add, hexp_a]
      _ = (-1 : R⟦X⟧) ^ r * X ^ (4 * r * r + r) + (-1 : R⟦X⟧) ^ r * X ^ (4 * r * r - r) := by
            rw [mul_add, mul_one, mul_assoc ((-1 : R⟦X⟧) ^ r), ← pow_add, hexp_b]; ring
      _ = _ := by
            have hm_pos : ((m + 1 : ℕ) : ℤ) = (r : ℤ) := rfl
            have hm_neg : (-(m + 1 : ℤ)) = -(r : ℤ) := by push_cast [r]; ring
            rw [hm_pos, hm_neg, hje_pos, hje_neg, hneg_sign1, hneg_sign2]
  rw [hLHS, hRHS, one_mul] at hlim
  have hjtp := jacobi_triple_product_pow R (k := 8) (r := 3) (by decide) (by decide)
  rw [show 8 - 3 = 5 by decide] at hjtp
  rw [← hjtp] at hlim
  exact hlim

/-- **Second Göllnitz–Gordon Theta Identity** (proved via `bailey_lemma_weak` +
`bailey_pair_limit_one_param` + `jacobi_triple_product_pow`):
`(q²; q²)_∞ * gollitzGordonSum2 R = (-q; q²)_∞ * (q⁸; q⁸)_∞ (q⁷; q⁸)_∞ (q; q⁸)_∞`. -/
theorem eulerProdPow_two_mul_gollitzGordonSum2 :
    eulerProdPow R 2 * gollitzGordonSum2 R =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        (eulerProdPow R 8 * qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 8) *
          qPochhammerInf (X : R⟦X⟧) (X ^ 8)) := by
  set q : R⟦X⟧ := (X : R⟦X⟧) ^ 2
  have hq : q.constantCoeff = 0 := by simp [q]
  have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
  have hpair1 := bailey_lemma_weak hq (unitBaileyPair_qq R)
  have hlim := bailey_pair_limit_one_param (a := q) (ρ := (-X : R⟦X⟧))
    (c := -((X : R⟦X⟧) ^ 3)) (q := q) (by simp) hq (by simp [q]; ring) hpair1
  have hLHS : psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) q k * (-(-((X : R⟦X⟧) ^ 3))) ^ k *
        q ^ (k * (k - 1) / 2) *
        ∑ j ∈ Finset.range (k + 1),
          q ^ j * q ^ (j * j) * PowerSeries.invOfUnit (qPochhammer q q (k - j)) 1 *
            unitBaileyBeta R j) =
      gollitzGordonSum2 R := by
    unfold gollitzGordonSum2
    refine psSum_congr fun k ↦ ?_
    have hbeta_sum : ∑ j ∈ Finset.range (k + 1),
        q ^ j * q ^ (j * j) * PowerSeries.invOfUnit (qPochhammer q q (k - j)) 1 *
          unitBaileyBeta R j = PowerSeries.invOfUnit (qPochhammer q q k) 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [unitBaileyBeta]
      · intro j _ hj0
        cases j with
        | zero => exact absurd rfl hj0
        | succ m => simp [unitBaileyBeta]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
    have hexp : 3 * k + 2 * (k * (k - 1) / 2) = k * k + 2 * k := by
      cases k with
      | zero => simp
      | succ t =>
        simp only [Nat.add_sub_cancel]
        have h2 : 2 * ((t + 1) * t / 2) = (t + 1) * t :=
          Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        linarith
    rw [hbeta_sum, neg_neg, ← pow_mul, show q ^ (k * (k - 1) / 2) = (X : R⟦X⟧) ^ (2 * (k * (k - 1) / 2)) by
      rw [← pow_mul]]
    calc qPochhammer (-X : R⟦X⟧) q k * X ^ (3 * k) * X ^ (2 * (k * (k - 1) / 2)) *
          PowerSeries.invOfUnit (qPochhammer q q k) 1
        = qPochhammer (-X) q k * (X ^ (3 * k) * X ^ (2 * (k * (k - 1) / 2))) *
            PowerSeries.invOfUnit (qPochhammer q q k) 1 := by ring
      _ = _ := by rw [← pow_add, hexp]
  have hRHS : (1 - q) * (qPochhammerInf (-((X : R⟦X⟧) ^ 3)) q *
        psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) q r * (-(-((X : R⟦X⟧) ^ 3))) ^ r *
          q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) q r) 1 *
          (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r))) =
      qPochhammerInf (-X : R⟦X⟧) q * jtpPowSeries R 8 1 := by
    have hshift : qPochhammerInf (-X : R⟦X⟧) q = (1 + X) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) q := by
      have h := qPochhammerInf_shift (a := (-X : R⟦X⟧)) hq
      have h1 : 1 - (-X : R⟦X⟧) = 1 + X := by ring
      have h2 : (-X : R⟦X⟧) * q = -(X ^ 3) := by simp [q]; ring
      rwa [h1, h2] at h
    have hord_r : ∀ r d, d < r →
        (qPochhammer (-X : R⟦X⟧) q r * (-(-((X : R⟦X⟧) ^ 3))) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) q r) 1 *
          (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r)).coeff d = 0 := by
      intro r d hd
      have hre : qPochhammer (-X : R⟦X⟧) q r * (-(-((X : R⟦X⟧) ^ 3))) ^ r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) q r) 1 *
            (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r) =
          (qPochhammer (-X) q r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (-(X ^ 3)) q r) 1 *
            (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r)) * ((X : R⟦X⟧) ^ 3) ^ r := by
        rw [neg_neg]; ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt (by simp : ((X : R⟦X⟧) ^ 3).constantCoeff = 0) hd
    have hterm_simp : psSum (fun r ↦ (1 - q) *
          (qPochhammer (-X : R⟦X⟧) q r * (-(-((X : R⟦X⟧) ^ 3))) ^ r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) q r) 1 *
            (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r))) =
        (1 + X) * jtpPowSeries R 8 1 := by
      rw [jtpPowSeries_eq_psBilateralSum R (by decide) (by decide), psBilateralSum,
        ← psSum_add, ← psSum_mul_left (1 + X)]
      · refine psSum_congr fun r ↦ ?_
        have hp_ratio : qPochhammer (-X : R⟦X⟧) q r * (1 + X ^ (2 * r + 1)) =
            (1 + X) * qPochhammer (-((X : R⟦X⟧) ^ 3)) q r := by
          have h1 := qPochhammer_succ (-X : R⟦X⟧) q r
          have h2 := qPochhammer_succ' (-X : R⟦X⟧) q r
          have h3 : 1 - (-X : R⟦X⟧) * q ^ r = 1 + X ^ (2 * r + 1) := by
            simp only [q, ← pow_mul]; rw [show 2 * r + 1 = 1 + 2 * r by omega, pow_add, pow_one]
            ring
          have h4 : 1 - (-X : R⟦X⟧) = 1 + X := by ring
          have h5 : (-X : R⟦X⟧) * q = -(X ^ 3) := by simp [q]; ring
          rw [h3] at h1; rw [h4, h5] at h2
          exact h1.symm.trans h2
        have hfac_sq : (1 : R⟦X⟧) - q ^ (2 * r + 1) =
            (1 + X ^ (2 * r + 1)) * (1 - X ^ (2 * r + 1)) := by
          have h : q ^ (2 * r + 1) = (X ^ (2 * r + 1)) ^ 2 := by
            simp only [q, ← pow_mul]; congr 1; ring
          rw [h]; ring
        have hinv_c := mul_invOfUnit_of_eq_one
          (constantCoeff_qPochhammer_eq_one (q := q) (a := -((X : R⟦X⟧) ^ 3)) (by simp) r)
        have hinv_1q := mul_invOfUnit_of_eq_one h1q
        have h2r : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
          cases r with
          | zero => simp
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have hexp_a : 3 * r + 2 * (r * (r - 1) / 2) + 2 * r + 2 * (r * r) + 2 * (r * (r - 1) / 2) =
            4 * r * r + 3 * r := by
          cases r with
          | zero => simp
          | succ t =>
            simp only [Nat.add_sub_cancel] at h2r ⊢
            linarith
        have hje_pos : jtpPowExp 8 1 (r : ℤ) = 4 * r * r + 3 * r := by
          have h1 := jtpPowExp_cast (k := 8) (r := 1) (by decide) (by decide) (r : ℤ)
          have h2 := two_mul_triInt (r : ℤ)
          have hcast : (jtpPowExp 8 1 (r : ℤ) : ℤ) = 4 * (r : ℤ) * r + 3 * r := by
            norm_num at h1
            linarith [show (8 : ℤ) * ((r : ℤ) * ((r : ℤ) + 1)) - 2 * (r : ℤ) =
              2 * (4 * (r : ℤ) * r + 3 * r) by ring]
          exact_mod_cast hcast
        have hje_neg : jtpPowExp 8 1 (-(r + 1 : ℤ)) = 4 * r * r + 5 * r + 1 := by
          have h1 := jtpPowExp_cast (k := 8) (r := 1) (by decide) (by decide) (-(r + 1 : ℤ))
          have h2 := two_mul_triInt (-(r + 1 : ℤ))
          have hcast : (jtpPowExp 8 1 (-(r + 1 : ℤ)) : ℤ) = 4 * (r : ℤ) * r + 5 * r + 1 := by
            have hpoly : (8 : ℤ) * (-(r + 1 : ℤ) * (-(r + 1 : ℤ) + 1)) - 2 * -(r + 1 : ℤ) =
                2 * (4 * (r : ℤ) * r + 5 * r + 1) := by ring
            have h1' : (jtpPowExp 8 1 (-(r + 1 : ℤ)) : ℤ) =
                8 * (triInt (-(r + 1 : ℤ)) : ℤ) - 1 * -(r + 1 : ℤ) := by
              simpa using h1
            linarith
          exact_mod_cast hcast
        have hexp_b : (4 * r * r + 3 * r) + (2 * r + 1) = 4 * r * r + 5 * r + 1 := by ring
        have hsign_neg : ((-(r + 1 : ℤ)).negOnePow : R⟦X⟧) = -((-1 : R⟦X⟧) ^ r) := by
          rw [show -(r + 1 : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.negOnePow_neg, Int.coe_negOnePow_natCast]
          push_cast; rw [pow_succ]; ring
        have hsign_pos : ((r : ℤ).negOnePow : R⟦X⟧) = (-1 : R⟦X⟧) ^ r := by
          rw [Int.coe_negOnePow_natCast]; push_cast; rfl
        calc (1 - q) * (qPochhammer (-X : R⟦X⟧) q r * (-(-((X : R⟦X⟧) ^ 3))) ^ r *
              q ^ (r * (r - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) q r) 1 *
              (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r))
            = ((1 - q) * PowerSeries.invOfUnit (1 - q) 1) *
                ((qPochhammer (-X) q r * (1 + X ^ (2 * r + 1))) *
                  PowerSeries.invOfUnit (qPochhammer (-(X ^ 3)) q r) 1) *
                ((-1 : R⟦X⟧) ^ r *
                  (X ^ (3 * r) * X ^ (2 * (r * (r - 1) / 2)) * X ^ (2 * r) *
                    X ^ (2 * (r * r)) * X ^ (2 * (r * (r - 1) / 2))) *
                  (1 - X ^ (2 * r + 1))) := by
                unfold unitBaileyAlphaQQ
                rw [neg_neg, hfac_sq]
                simp only [q, ← pow_mul]
                ring
          _ = (1 + X) * (qPochhammer (-(X ^ 3)) q r *
                PowerSeries.invOfUnit (qPochhammer (-(X ^ 3)) q r) 1) *
                ((-1 : R⟦X⟧) ^ r * X ^ (4 * r * r + 3 * r) * (1 - X ^ (2 * r + 1))) := by
                rw [hinv_1q, one_mul, hp_ratio, ← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp_a]
                ring
          _ = (1 + X) * ((-1 : R⟦X⟧) ^ r * X ^ (4 * r * r + 3 * r) -
                (-1 : R⟦X⟧) ^ r * X ^ (4 * r * r + 5 * r + 1)) := by
                rw [hinv_c, mul_one, mul_sub, mul_one, mul_assoc ((-1 : R⟦X⟧) ^ r), ← pow_add, hexp_b]
          _ = _ := by
                rw [hje_pos, hje_neg, hsign_pos, hsign_neg]; ring
      · intro r d hd
        have hje_pos : jtpPowExp 8 1 (r : ℤ) = 4 * r * r + 3 * r := by
          have h1 := jtpPowExp_cast (k := 8) (r := 1) (by decide) (by decide) (r : ℤ)
          have h2 := two_mul_triInt (r : ℤ)
          have hcast : (jtpPowExp 8 1 (r : ℤ) : ℤ) = 4 * (r : ℤ) * r + 3 * r := by
            norm_num at h1
            linarith [show (8 : ℤ) * ((r : ℤ) * ((r : ℤ) + 1)) - 2 * (r : ℤ) =
              2 * (4 * (r : ℤ) * r + 3 * r) by ring]
          exact_mod_cast hcast
        have hje_neg : jtpPowExp 8 1 (-(r + 1 : ℤ)) = 4 * r * r + 5 * r + 1 := by
          have h1 := jtpPowExp_cast (k := 8) (r := 1) (by decide) (by decide) (-(r + 1 : ℤ))
          have h2 := two_mul_triInt (-(r + 1 : ℤ))
          have hcast : (jtpPowExp 8 1 (-(r + 1 : ℤ)) : ℤ) = 4 * (r : ℤ) * r + 5 * r + 1 := by
            have hpoly : (8 : ℤ) * (-(r + 1 : ℤ) * (-(r + 1 : ℤ) + 1)) - 2 * -(r + 1 : ℤ) =
                2 * (4 * (r : ℤ) * r + 5 * r + 1) := by ring
            have h1' : (jtpPowExp 8 1 (-(r + 1 : ℤ)) : ℤ) =
                8 * (triInt (-(r + 1 : ℤ)) : ℤ) - 1 * -(r + 1 : ℤ) := by
              simpa using h1
            linarith
          exact_mod_cast hcast
        rw [map_add, hje_pos, hje_neg, mul_comm _ (X ^ _), mul_comm _ (X ^ _),
          PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), add_zero]
    calc (1 - q) * (qPochhammerInf (-((X : R⟦X⟧) ^ 3)) q *
            psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) q r * (-(-((X : R⟦X⟧) ^ 3))) ^ r *
              q ^ (r * (r - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) q r) 1 *
              (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r)))
        = qPochhammerInf (-(X ^ 3)) q *
            ((1 - q) * psSum (fun r ↦ qPochhammer (-X) q r * (-(-(X ^ 3))) ^ r *
              q ^ (r * (r - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-(X ^ 3)) q r) 1 *
              (q ^ r * q ^ (r * r) * unitBaileyAlphaQQ R r))) := by ring
      _ = qPochhammerInf (-(X ^ 3)) q * ((1 + X) * jtpPowSeries R 8 1) := by
            rw [← psSum_mul_left (1 - q) hord_r, hterm_simp]
      _ = qPochhammerInf (-X) q * jtpPowSeries R 8 1 := by rw [hshift]; ring
  rw [hLHS] at hlim
  have hmul := congrArg ((1 - q) * ·) hlim
  rw [hRHS] at hmul
  have hshift_q : (1 - q) * qPochhammerInf (q * q) q = eulerProdPow R 2 :=
    (qPochhammerInf_shift hq).symm
  have hjtp := jacobi_triple_product_pow R (k := 8) (r := 1) (by decide) (by decide)
  rw [show 8 - 1 = 7 by decide, pow_one] at hjtp
  rw [← mul_assoc, hshift_q, ← hjtp] at hmul
  exact hmul

private lemma p44Series_1_0_zero : p44Series R 1 0 0 = gollitzGordonSum1 R := by
  unfold p44Series gollitzGordonSum1
  refine psSum_congr fun n ↦ ?_
  unfold p44Term
  have hrA : p44rA 0 = 1 := rfl
  have hrB : p44rB 0 = 0 := rfl
  rw [hrA, hrB, map_one, map_zero, Finset.prod_mul_distrib]
  have hA : ∏ j ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (1 + 2 * j)) =
      qPochhammer (-X) (X ^ 2) n := by
    unfold qPochhammer
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_one, pow_mul]; ring
  have hB : ∏ j ∈ Finset.range n, (0 + (X : R⟦X⟧) ^ (0 + 2 * j)) = X ^ (n * (n - 1)) := by
    simp only [zero_add, Finset.prod_pow_eq_pow_sum]
    congr 1
    clear hA
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      cases k with
      | zero => simp
      | succ t => simp; ring
  have hexp : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ t => simp; ring
  rw [hA, hB]
  calc qPochhammer (-X : R⟦X⟧) (X ^ 2) n * X ^ (n * (n - 1)) * X ^ n *
        PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1
      = qPochhammer (-X) (X ^ 2) n * (X ^ (n * (n - 1)) * X ^ n) *
          PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 := by ring
    _ = _ := by rw [← pow_add, hexp]

private lemma p44Series_1_0_one : p44Series R 1 0 1 = gollitzGordonSum2 R := by
  unfold p44Series gollitzGordonSum2
  refine psSum_congr fun n ↦ ?_
  unfold p44Term
  have hrA : p44rA 1 = 1 := rfl
  have hrB : p44rB 1 = 2 := rfl
  rw [hrA, hrB, map_one, map_zero, Finset.prod_mul_distrib]
  have hA : ∏ j ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (1 + 2 * j)) =
      qPochhammer (-X) (X ^ 2) n := by
    unfold qPochhammer
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_one, pow_mul]; ring
  have hB : ∏ j ∈ Finset.range n, (0 + (X : R⟦X⟧) ^ (2 + 2 * j)) = X ^ (n * n + n) := by
    simp only [zero_add, Finset.prod_pow_eq_pow_sum]
    congr 1
    clear hA
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hexp : (n * n + n) + n = n * n + 2 * n := by ring
  rw [hA, hB]
  calc qPochhammer (-X : R⟦X⟧) (X ^ 2) n * X ^ (n * n + n) * X ^ n *
        PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1
      = qPochhammer (-X) (X ^ 2) n * (X ^ (n * n + n) * X ^ n) *
          PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 := by ring
    _ = _ := by rw [← pow_add, hexp]

/-- Catalog ID: LN_p044_qcf_viii
**Book p. 44, Order 8 Case (viii)** (`a = 1, b = 0`) over any commutative ring `R`:
$$\cfrac{1}{1 + \cfrac{q^2 + q}{1 + \cfrac{q^4}{1 + \cfrac{q^6 + q^3}{1 + \cfrac{q^8}{1 + \cdots}}}}}
  \cdot (q^3; q^8)_{\infty} (q^5; q^8)_{\infty} = (q; q^8)_{\infty} (q^7; q^8)_{\infty}.$$ -/
theorem LN_p044_qcf_viii :
    qcfP44 R 1 0 *
        (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 8)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 8) * qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 8) := by
  have hcf := p44Series_zero_mul_qcfP44 R 1 0
  rw [p44Series_1_0_zero R, p44Series_1_0_one R] at hcf
  have h1 := eulerProdPow_two_mul_gollitzGordonSum1 R
  have h2 := eulerProdPow_two_mul_gollitzGordonSum2 R
  have hunit : IsUnit (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * eulerProdPow R 8) :=
    (isUnit_qPochhammerInf (by simp)).mul (isUnit_eulerProdPow R (by decide))
  apply hunit.mul_left_cancel
  calc qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * eulerProdPow R 8 *
        (qcfP44 R 1 0 *
          (qPochhammerInf (X ^ 3) (X ^ 8) * qPochhammerInf (X ^ 5) (X ^ 8)))
      = (qPochhammerInf (-X) (X ^ 2) *
          (eulerProdPow R 8 * qPochhammerInf (X ^ 5) (X ^ 8) * qPochhammerInf (X ^ 3) (X ^ 8))) *
          qcfP44 R 1 0 := by ring
    _ = eulerProdPow R 2 * (gollitzGordonSum1 R * qcfP44 R 1 0) := by rw [← h1]; ring
    _ = eulerProdPow R 2 * gollitzGordonSum2 R := by rw [hcf]
    _ = qPochhammerInf (-X) (X ^ 2) *
          (eulerProdPow R 8 * qPochhammerInf (X ^ 7) (X ^ 8) * qPochhammerInf X (X ^ 8)) := h2
    _ = _ := by ring

/-- Field division form of `LN_p044_qcf_viii`. -/
theorem LN_p044_qcf_viii_div {K : Type*} [Field K] :
    qcfP44 K 1 0 =
      (qPochhammerInf (X : K⟦X⟧) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 7) (X ^ 8)) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 5) (X ^ 8))⁻¹ := by
  have h1 := LN_p044_qcf_viii K
  have h2 : (qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 5) (X ^ 8)) *
      (qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 5) (X ^ 8))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc qcfP44 K 1 0
      = qcfP44 K 1 0 *
          ((qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 5) (X ^ 8)) *
            (qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 5) (X ^ 8))⁻¹) := by
          rw [h2, mul_one]
    _ = (qcfP44 K 1 0 *
          (qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 5) (X ^ 8))) *
          (qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 8) * qPochhammerInf ((X : K⟦X⟧) ^ 5) (X ^ 8))⁻¹ := by
          ring
    _ = _ := by rw [h1]

/-- Generalized Göllnitz–Gordon series `H_k(q) = ∑_{n ≥ 0} (-q; q²)_n q^{n² + 2 k n} / (q²; q²)_n`. -/
private noncomputable def ggGenTerm (k n : ℕ) : R⟦X⟧ :=
  qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * n + 2 * k * n) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1

private noncomputable def ggGenSeries (k : ℕ) : R⟦X⟧ :=
  psSum (ggGenTerm R k)

private lemma coeff_ggGenTerm_eq_zero_of_lt (k n d : ℕ) (hd : d < n) :
    (ggGenTerm R k n).coeff d = 0 := by
  unfold ggGenTerm
  have hre : qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * n + 2 * k * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
      (qPochhammer (-X) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1) * X ^ (n * n + 2 * k * n) := by
    ring
  rw [hre]
  exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)

private lemma ggGenSeries_recurrence (k : ℕ) :
    ggGenSeries R k =
      (1 + (X : R⟦X⟧) ^ (2 * k + 1)) * ggGenSeries R (k + 1) +
        (X : R⟦X⟧) ^ (2 * (k + 1)) * ggGenSeries R (k + 2) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hsub : ggGenSeries R k - ggGenSeries R (k + 1) =
      (X : R⟦X⟧) ^ (2 * k + 1) * ggGenSeries R (k + 1) +
        (X : R⟦X⟧) ^ (2 * (k + 1)) * ggGenSeries R (k + 2) := by
    rw [ggGenSeries, ggGenSeries, ggGenSeries]
    conv_lhs =>
      rw [psSum_succ (coeff_ggGenTerm_eq_zero_of_lt R k),
        psSum_succ (coeff_ggGenTerm_eq_zero_of_lt R (k + 1))]
    have h0k : ggGenTerm R k 0 = 1 := by simp [ggGenTerm, invOfUnit_one_eq_one]
    have h0k1 : ggGenTerm R (k + 1) 0 = 1 := by simp [ggGenTerm, invOfUnit_one_eq_one]
    rw [h0k, h0k1, add_sub_add_left_eq_sub, ← psSum_sub,
      ← psSum_mul_left _ (coeff_ggGenTerm_eq_zero_of_lt R (k + 1)),
      ← psSum_mul_left _ (coeff_ggGenTerm_eq_zero_of_lt R (k + 2)),
      ← psSum_add]
    refine psSum_congr fun m ↦ ?_
    unfold ggGenTerm
    have hu : IsUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hX2 (m + 1))
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one
      (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 (m + 1))
    have hinv0 := invOfUnit_mul_of_eq_one
      (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 m)
    have hpq : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) =
        qPochhammer (X ^ 2) (X ^ 2) m * (1 - X ^ (2 * (m + 1))) := by
      rw [qPochhammer_succ, ← pow_succ', ← pow_mul]
    have hpneg : qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) =
        qPochhammer (-X) (X ^ 2) m * (1 + X ^ (2 * m + 1)) := by
      rw [qPochhammer_succ, ← pow_mul]
      have : -(-X : R⟦X⟧) * X ^ (2 * m) = X ^ (2 * m + 1) := by
        rw [show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_one]; ring
      linear_combination qPochhammer (-X : R⟦X⟧) (X ^ 2) m * this
    have hexp1 : (m + 1) * (m + 1) + 2 * (k + 1) * (m + 1) =
        ((m + 1) * (m + 1) + 2 * k * (m + 1)) + 2 * (m + 1) := by ring
    have hexp2 : (m + 1) * (m + 1) + 2 * k * (m + 1) =
        (2 * k + 1) + (m * m + 2 * (k + 1) * m) := by ring
    have hexp3 : (2 * k + 1) + (2 * m + 1) + (m * m + 2 * (k + 1) * m) =
        2 * (k + 1) + (m * m + 2 * (k + 2) * m) := by ring
    calc (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) * X ^ ((m + 1) * (m + 1) + 2 * k * (m + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 -
          qPochhammer (-X) (X ^ 2) (m + 1) * X ^ ((m + 1) * (m + 1) + 2 * (k + 1) * (m + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1) *
          qPochhammer (X ^ 2) (X ^ 2) (m + 1)
        = qPochhammer (-X) (X ^ 2) (m + 1) *
            (X ^ ((m + 1) * (m + 1) + 2 * k * (m + 1)) -
              X ^ ((m + 1) * (m + 1) + 2 * (k + 1) * (m + 1))) *
            (PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 *
              qPochhammer (X ^ 2) (X ^ 2) (m + 1)) := by ring
      _ = qPochhammer (-X) (X ^ 2) m * (1 + X ^ (2 * m + 1)) *
            (X ^ (2 * k + 1) * X ^ (m * m + 2 * (k + 1) * m)) * (1 - X ^ (2 * (m + 1))) := by
            rw [hinv1, mul_one, hexp1, pow_add, hpneg, hexp2, pow_add]; ring
      _ = qPochhammer (-X) (X ^ 2) m *
            (X ^ (2 * k + 1) * X ^ (m * m + 2 * (k + 1) * m) +
              X ^ (2 * (k + 1)) * X ^ (m * m + 2 * (k + 2) * m)) *
            (PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1 *
              qPochhammer (X ^ 2) (X ^ 2) m) * (1 - X ^ (2 * (m + 1))) := by
            rw [hinv0, mul_one]
            have hsum_pow : (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
                (X ^ (2 * k + 1) * X ^ (m * m + 2 * (k + 1) * m)) =
                X ^ (2 * k + 1) * X ^ (m * m + 2 * (k + 1) * m) +
                  X ^ (2 * (k + 1)) * X ^ (m * m + 2 * (k + 2) * m) := by
              rw [add_mul, one_mul]
              congr 1
              calc (X : R⟦X⟧) ^ (2 * m + 1) * (X ^ (2 * k + 1) * X ^ (m * m + 2 * (k + 1) * m))
                  = X ^ ((2 * k + 1) + (2 * m + 1) + (m * m + 2 * (k + 1) * m)) := by
                      rw [pow_add, pow_add]; ring
                _ = X ^ (2 * (k + 1) + (m * m + 2 * (k + 2) * m)) := by rw [hexp3]
                _ = X ^ (2 * (k + 1)) * X ^ (m * m + 2 * (k + 2) * m) := pow_add _ _ _
            rw [mul_assoc (qPochhammer (-X : R⟦X⟧) (X ^ 2) m), hsum_pow]
      _ = _ := by rw [hpq]; ring
  linear_combination hsub

/-- Equivalence of the canonical Ramanujan–Göllnitz–Gordon continued fraction with
Book p. 44 Case (viii): `gollitzGordonCF R = qcfP44 R 1 0`. -/
theorem gollitzGordonCF_eq_qcfP44 : gollitzGordonCF R = qcfP44 R 1 0 := by
  have ha : ∀ k : ℕ, ((X : R⟦X⟧) ^ (2 * (k + 1))).constantCoeff = 0 := fun k ↦ by
    simp [map_pow, zero_pow (by omega : 2 * (k + 1) ≠ 0)]
  have hb : ∀ k : ℕ, ((1 : R⟦X⟧) + X ^ (2 * k + 1)).constantCoeff = 1 := fun k ↦ by
    simp [map_pow, zero_pow (by omega : 2 * k + 1 ≠ 0)]
  have hcf := cfLimit_of_recurrence
    (a := fun k ↦ (X : R⟦X⟧) ^ (2 * k))
    (b := fun k ↦ (1 : R⟦X⟧) + X ^ (2 * k + 1))
    (G := ggGenSeries R) ha hb (ggGenSeries_recurrence R)
  change ggGenSeries R 0 * gollitzGordonCF R = (X : R⟦X⟧) ^ (2 * 0) * ggGenSeries R 1 at hcf
  have h0 : ggGenSeries R 0 = gollitzGordonSum1 R := by
    unfold ggGenSeries gollitzGordonSum1
    refine psSum_congr fun n ↦ by simp [ggGenTerm]
  have h1 : ggGenSeries R 1 = gollitzGordonSum2 R := by
    unfold ggGenSeries gollitzGordonSum2
    refine psSum_congr fun n ↦ by simp [ggGenTerm]
  rw [h0, h1, Nat.mul_zero, pow_zero, one_mul] at hcf
  have hp44 := p44Series_zero_mul_qcfP44 R 1 0
  rw [p44Series_1_0_zero R, p44Series_1_0_one R] at hp44
  have hu : IsUnit (gollitzGordonSum1 R) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_gollitzGordonSum1 R)
  exact hu.mul_left_cancel (hcf.trans hp44.symm)

/-! #### Proof of `LN_p044_gg_theta` via 2D Theta Bijection -/

private def qGG1 (m : ℤ) : ℕ := (4 * m * m + m).toNat
private def qGG2 (m : ℤ) : ℕ := (4 * m * m + 3 * m).toNat

private lemma qGG1_cast (m : ℤ) : (qGG1 m : ℤ) = 4 * m * m + m := by
  unfold qGG1
  have hnn : 0 ≤ 4 * m * m + m := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : 4 * m + 1 ≤ -3 := by omega
      nlinarith
  exact Int.toNat_of_nonneg hnn

private lemma qGG2_cast (m : ℤ) : (qGG2 m : ℤ) = 4 * m * m + 3 * m := by
  unfold qGG2
  have hnn : 0 ≤ 4 * m * m + 3 * m := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : 4 * m + 3 ≤ -1 := by omega
      nlinarith
  exact Int.toNat_of_nonneg hnn

private lemma bound_qGG1 (m : ℤ) : m.natAbs ≤ qGG1 m + 1 := by
  have h := qGG1_cast m
  zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

private lemma bound_qGG2 (m : ℤ) : m.natAbs ≤ qGG2 m + 1 := by
  have h := qGG2_cast m
  zify
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]; nlinarith
  · rw [abs_of_neg hm]; nlinarith

private lemma jtpPowSeries_8_3_eq_theta1D :
    jtpPowSeries ℤ 8 3 = theta1D qGG1 sAlt := by
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt, Int.cast_id]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 := jtpPowExp_cast (k := 8) (r := 3) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := qGG1_cast m
  have heq : jtpPowExp 8 3 m = qGG1 m := by
    have hcast : (jtpPowExp 8 3 m : ℤ) = (qGG1 m : ℤ) := by
      norm_num at h1
      linarith [show (8 : ℤ) * (m * (m + 1)) - 6 * m = 2 * (4 * m * m + m) by ring]
    exact_mod_cast hcast
  rw [heq]

private lemma jtpPowSeries_8_1_eq_theta1D :
    jtpPowSeries ℤ 8 1 = theta1D qGG2 sAlt := by
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt, Int.cast_id]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 := jtpPowExp_cast (k := 8) (r := 1) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := qGG2_cast m
  have heq : jtpPowExp 8 1 m = qGG2 m := by
    have hcast : (jtpPowExp 8 1 m : ℤ) = (qGG2 m : ℤ) := by
      norm_num at h1
      linarith [show (8 : ℤ) * (m * (m + 1)) - 2 * m = 2 * (4 * m * m + 3 * m) by ring]
    exact_mod_cast hcast
  rw [heq]

private lemma ramanujanPhi_expand_two_eq_theta1D :
    (ramanujanPhi ℤ).expand 2 (by decide) = theta1D (fun m ↦ 2 * qSq m) (fun _ ↦ 1) := by
  rw [ramanujanPhi_eq_theta1D]
  ext d
  rw [coeff_theta1D_eq_finsum (bound_mul bound_qSq (by decide))]
  by_cases hd : 2 ∣ d
  · obtain ⟨k, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, coeff_theta1D_eq_finsum bound_qSq]
    congr 1; ext m
    have : 2 * qSq m = 2 * k ↔ qSq m = k := by omega
    simp [this]
  · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hd]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    exact ite_eq_right (by omega)

/-- Key 2D theta identity over `ℤ` (and hence any `CommRing R`):
`A² - q B² = ψ(-q) φ(q²)`, where `A = jtpPowSeries 8 3`, `B = jtpPowSeries 8 1`. -/
private lemma gg_theta_diff_eq_Z :
    (jtpPowSeries ℤ 8 3) ^ 2 - X * (jtpPowSeries ℤ 8 1) ^ 2 =
      negSubst ℤ (ramanujanPsi ℤ) * (ramanujanPhi ℤ).expand 2 (by decide) := by
  rw [sq, sq, jtpPowSeries_8_3_eq_theta1D, jtpPowSeries_8_1_eq_theta1D,
    negSubst_ramanujanPsi_eq_theta1D, ramanujanPhi_expand_two_eq_theta1D]
  ext d
  rw [map_sub, coeff_theta1D_mul_eq_finsum bound_qGG1 bound_qGG1,
    show (X : ℤ⟦X⟧) * (theta1D qGG2 sAlt * theta1D qGG2 sAlt) =
      X ^ 1 * (theta1D qGG2 sAlt * theta1D qGG2 sAlt) by simp,
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qGG2 bound_qGG2,
    coeff_theta1D_mul_eq_finsum bound_qPsiNeg (bound_mul bound_qSq (by decide))]
  -- Split RHS by parity of `k + v`
  have hfin : (Function.support fun p : ℤ × ℤ ↦
      if qPsiNeg p.1 + 2 * qSq p.2 = d then sAlt p.1 * 1 else 0).Finite := by
    refine ((Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) ×ˢ
      Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)).finite_toSet).subset fun p hp ↦ ?_
    simp only [Function.mem_support, ne_eq] at hp
    have hsum : qPsiNeg p.1 + 2 * qSq p.2 = d := by by_contra hne; exact hp (ite_eq_right hne)
    have b1 := bound_qPsiNeg p.1
    have b2 := bound_qSq p.2
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    omega
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfin]
  -- Even part `(k + v) % 2 = 0` matches `A²` via `(m, n) ↦ (m + n, m - n)`
  have heven : (∑ᶠ p : ℤ × ℤ, if qGG1 p.1 + qGG1 p.2 = d then sAlt p.1 * sAlt p.2 else 0) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        (if qPsiNeg p.1 + 2 * qSq p.2 = d then sAlt p.1 * 1 else 0) else 0 := by
    refine finsum_eq_finsum_pred
      (fun p : ℤ × ℤ ↦ (p.1 + p.2, p.1 - p.2))
      (fun q : ℤ × ℤ ↦ ((q.1 + q.2) / 2, (q.1 - q.2) / 2))
      (fun p ↦ by dsimp only; omega)
      (fun p ↦ by ext <;> dsimp only <;> omega)
      (fun q hq ↦ by ext <;> dsimp only <;> omega)
      _ _ (fun p ↦ ?_)
    dsimp only
    have hq1 := qGG1_cast p.1
    have hq2 := qGG1_cast p.2
    have hpsi := qPsiNeg_cast (p.1 + p.2)
    have hsq := qSq_cast (p.1 - p.2)
    have hexp : qPsiNeg (p.1 + p.2) + 2 * qSq (p.1 - p.2) = qGG1 p.1 + qGG1 p.2 := by
      have : (qPsiNeg (p.1 + p.2) : ℤ) + 2 * (qSq (p.1 - p.2) : ℤ) =
          (qGG1 p.1 : ℤ) + (qGG1 p.2 : ℤ) := by linarith [show (p.1 + p.2) * (2 * (p.1 + p.2) + 1) +
            2 * ((p.1 - p.2) * (p.1 - p.2)) = (4 * p.1 * p.1 + p.1) + (4 * p.2 * p.2 + p.2) by ring]
      omega
    rw [hexp, sAlt_add, mul_one]
  -- Odd part `(k + v) % 2 ≠ 0` matches `- X * B²` via `(m, n) ↦ (-(m + n + 1), m - n)`
  have hodd : -(∑ᶠ p : ℤ × ℤ, if qGG2 p.1 + qGG2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0) =
      ∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        (if qPsiNeg p.1 + 2 * qSq p.2 = d then sAlt p.1 * 1 else 0) else 0 := by
    rw [← finsum_neg_distrib]
    refine finsum_eq_finsum_pred
      (fun p : ℤ × ℤ ↦ (-(p.1 + p.2 + 1), p.1 - p.2))
      (fun q : ℤ × ℤ ↦ ((-q.1 - 1 + q.2) / 2, (-q.1 - 1 - q.2) / 2))
      (fun p ↦ by dsimp only; omega)
      (fun p ↦ by ext <;> dsimp only <;> omega)
      (fun q hq ↦ by ext <;> dsimp only <;> omega)
      _ _ (fun p ↦ ?_)
    dsimp only
    have hq1 := qGG2_cast p.1
    have hq2 := qGG2_cast p.2
    have hpsi := qPsiNeg_cast (-(p.1 + p.2 + 1))
    have hsq := qSq_cast (p.1 - p.2)
    have hexp : qPsiNeg (-(p.1 + p.2 + 1)) + 2 * qSq (p.1 - p.2) = qGG2 p.1 + qGG2 p.2 + 1 := by
      have : (qPsiNeg (-(p.1 + p.2 + 1)) : ℤ) + 2 * (qSq (p.1 - p.2) : ℤ) =
          (qGG2 p.1 : ℤ) + (qGG2 p.2 : ℤ) + 1 := by
        linarith [show (-(p.1 + p.2 + 1)) * (2 * (-(p.1 + p.2 + 1)) + 1) +
            2 * ((p.1 - p.2) * (p.1 - p.2)) =
            (4 * p.1 * p.1 + 3 * p.1) + (4 * p.2 * p.2 + 3 * p.2) + 1 by ring]
      omega
    have hsign : sAlt (-(p.1 + p.2 + 1)) = -(sAlt p.1 * sAlt p.2) := by
      rw [sAlt_neg, sAlt_add, sAlt_add, sAlt_one]; ring
    rw [hexp, hsign, mul_one]
    split_ifs <;> ring
  linarith

private lemma gg_theta_diff_eq :
    (jtpPowSeries R 8 3) ^ 2 - X * (jtpPowSeries R 8 1) ^ 2 =
      negSubst R (ramanujanPsi R) * (ramanujanPhi R).expand 2 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) gg_theta_diff_eq_Z
  have hmap_jtp : ∀ r, PowerSeries.map (Int.castRingHom R) (jtpPowSeries ℤ 8 r) =
      jtpPowSeries R 8 r := fun r ↦ by
    ext d
    simp only [PowerSeries.coeff_map, jtpPowSeries, PowerSeries.coeff_mk, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  rw [map_sub, map_mul, map_pow, map_pow, map_mul, PowerSeries.map_X, hmap_jtp 3, hmap_jtp 1,
    map_negSubst, map_ramanujanPsi, map_expand, map_ramanujanPhi] at h
  exact h

/-- Product link `ψ(q⁴) * ψ(-q) = jtpPowSeries R 8 3 * jtpPowSeries R 8 1`. -/
private lemma ramanujanPsi_expand_four_mul_negSubst :
    (ramanujanPsi R).expand 4 (by decide) * negSubst R (ramanujanPsi R) =
      jtpPowSeries R 8 3 * jtpPowSeries R 8 1 := by
  have hj3 := jacobi_triple_product_pow R (k := 8) (r := 3) (by decide) (by decide)
  have hj1 := jacobi_triple_product_pow R (k := 8) (r := 1) (by decide) (by decide)
  rw [show 8 - 3 = 5 by decide] at hj3
  rw [show 8 - 1 = 7 by decide, pow_one] at hj1
  have hpsi4 : eulerProdPow R 4 * (ramanujanPsi R).expand 4 (by decide) = (eulerProdPow R 8) ^ 2 := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) (ramanujanPsi_mul_eulerProd R)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand R (by decide),
      expand_eulerProdPow R (by decide) (by decide)] at h
    exact h
  have hneg : negSubst R (ramanujanPsi R) =
      eulerProdPow R 4 * qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    rw [negSubst_ramanujanPsi_eq_jtpPowSeries]
    have hj4 := jacobi_triple_product_pow R (k := 4) (r := 1) (by decide) (by decide)
    rw [show 4 - 1 = 3 by decide, pow_one] at hj4
    have hsplit := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧)) (q := X ^ 2) (by simp)
    rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by rw [← pow_succ']] at hsplit
    rw [← hj4, hsplit]; ring
  have hodd8 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 8) * qPochhammerInf (X ^ 3) (X ^ 8) *
        qPochhammerInf (X ^ 5) (X ^ 8) * qPochhammerInf (X ^ 7) (X ^ 8) := by
    have hm := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := X ^ 2) (by simp) (m := 4) (by decide)
    rw [hm]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one, ← pow_mul,
      pow_zero, mul_zero]
    rw [show (2 * 4 : ℕ) = 8 by decide, show (2 * 2 : ℕ) = 4 by decide,
      show (2 * 3 : ℕ) = 6 by decide,
      show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring,
      show (X : R⟦X⟧) * X ^ 4 = X ^ 5 by ring,
      show (X : R⟦X⟧) * X ^ 6 = X ^ 7 by ring]
  calc (ramanujanPsi R).expand 4 (by decide) * negSubst R (ramanujanPsi R)
      = (eulerProdPow R 4 * (ramanujanPsi R).expand 4 (by decide)) *
          qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by rw [hneg]; ring
    _ = (eulerProdPow R 8) ^ 2 *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 8) * qPochhammerInf (X ^ 3) (X ^ 8) *
            qPochhammerInf (X ^ 5) (X ^ 8) * qPochhammerInf (X ^ 7) (X ^ 8)) := by
          rw [hpsi4, hodd8]
    _ = (eulerProdPow R 8 * qPochhammerInf (X ^ 5) (X ^ 8) * qPochhammerInf (X ^ 3) (X ^ 8)) *
          (eulerProdPow R 8 * qPochhammerInf (X ^ 7) (X ^ 8) * qPochhammerInf X (X ^ 8)) := by ring
    _ = jtpPowSeries R 8 3 * jtpPowSeries R 8 1 := by rw [hj3, hj1]

/-- Catalog ID: LN_p044_gg_theta
**Book p. 44 Flagship Ramanujan–Göllnitz–Gordon Theta-Quotient Identity** over any
commutative ring `R`:
`ψ(q⁴) * (1 - q * gollitzGordonCF(q)²) = φ(q²) * gollitzGordonCF(q)`,
i.e., `1 / v(q) - v(q) = φ(q²) / (q^{1/2} ψ(q⁴))` with `v(q) = q^{1/2} gollitzGordonCF(q)`. -/
theorem LN_p044_gg_theta :
    (ramanujanPsi R).expand 4 (by decide) * (1 - X * gollitzGordonCF R ^ 2) =
      (ramanujanPhi R).expand 2 (by decide) * gollitzGordonCF R := by
  set A := jtpPowSeries R 8 3
  set B := jtpPowSeries R 8 1
  have hA_unit : IsUnit A := by
    have hj3 := jacobi_triple_product_pow R (k := 8) (r := 3) (by decide) (by decide)
    rw [show 8 - 3 = 5 by decide] at hj3
    rw [show A = jtpPowSeries R 8 3 from rfl, ← hj3]
    exact ((isUnit_eulerProdPow R (by decide)).mul (isUnit_qPochhammerInf (by simp))).mul
      (isUnit_qPochhammerInf (by simp))
  have hAg : A * gollitzGordonCF R = B := by
    have hj3 := jacobi_triple_product_pow R (k := 8) (r := 3) (by decide) (by decide)
    have hj1 := jacobi_triple_product_pow R (k := 8) (r := 1) (by decide) (by decide)
    rw [show 8 - 3 = 5 by decide] at hj3
    rw [show 8 - 1 = 7 by decide, pow_one] at hj1
    have h8 := LN_p044_qcf_viii R
    rw [← gollitzGordonCF_eq_qcfP44 R] at h8
    rw [show A = jtpPowSeries R 8 3 from rfl, show B = jtpPowSeries R 8 1 from rfl, ← hj3, ← hj1]
    calc eulerProdPow R 8 * qPochhammerInf (X ^ 5) (X ^ 8) * qPochhammerInf (X ^ 3) (X ^ 8) *
          gollitzGordonCF R
        = eulerProdPow R 8 *
            (gollitzGordonCF R *
              (qPochhammerInf (X ^ 3) (X ^ 8) * qPochhammerInf (X ^ 5) (X ^ 8))) := by ring
      _ = eulerProdPow R 8 * (qPochhammerInf X (X ^ 8) * qPochhammerInf (X ^ 7) (X ^ 8)) := by
            rw [h8]
      _ = _ := by ring
  apply (hA_unit.pow 2).mul_left_cancel
  calc A ^ 2 * ((ramanujanPsi R).expand 4 (by decide) * (1 - X * gollitzGordonCF R ^ 2))
      = (ramanujanPsi R).expand 4 (by decide) * (A ^ 2 - X * (A * gollitzGordonCF R) ^ 2) := by
          ring
    _ = (ramanujanPsi R).expand 4 (by decide) * (A ^ 2 - X * B ^ 2) := by rw [hAg]
    _ = (ramanujanPsi R).expand 4 (by decide) *
          (negSubst R (ramanujanPsi R) * (ramanujanPhi R).expand 2 (by decide)) := by
          rw [gg_theta_diff_eq R]
    _ = ((ramanujanPsi R).expand 4 (by decide) * negSubst R (ramanujanPsi R)) *
          (ramanujanPhi R).expand 2 (by decide) := by ring
    _ = (A * B) * (ramanujanPhi R).expand 2 (by decide) := by
          rw [ramanujanPsi_expand_four_mul_negSubst R]
    _ = A * (A * gollitzGordonCF R) * (ramanujanPhi R).expand 2 (by decide) := by rw [← hAg]
    _ = A ^ 2 * ((ramanujanPhi R).expand 2 (by decide) * gollitzGordonCF R) := by ring

/-- Field division form of `LN_p044_gg_theta`:
`(gollitzGordonCF K)⁻¹ - q * gollitzGordonCF K = φ(q²) / ψ(q⁴)`. -/
theorem LN_p044_gg_theta_div {K : Type*} [Field K] :
    (gollitzGordonCF K)⁻¹ - X * gollitzGordonCF K =
      (ramanujanPhi K).expand 2 (by decide) * ((ramanujanPsi K).expand 4 (by decide))⁻¹ := by
  have h := LN_p044_gg_theta K
  have hg : gollitzGordonCF K * (gollitzGordonCF K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hpsi : (ramanujanPsi K).expand 4 (by decide) *
      ((ramanujanPsi K).expand 4 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc (gollitzGordonCF K)⁻¹ - X * gollitzGordonCF K
      = ((ramanujanPsi K).expand 4 (by decide) * (1 - X * gollitzGordonCF K ^ 2)) *
          ((gollitzGordonCF K)⁻¹ * ((ramanujanPsi K).expand 4 (by decide))⁻¹) := by
          calc (gollitzGordonCF K)⁻¹ - X * gollitzGordonCF K
              = ((ramanujanPsi K).expand 4 (by decide) *
                  ((ramanujanPsi K).expand 4 (by decide))⁻¹) *
                  ((gollitzGordonCF K)⁻¹ -
                    X * gollitzGordonCF K * (gollitzGordonCF K * (gollitzGordonCF K)⁻¹)) := by
                  rw [hpsi, hg, one_mul, mul_one]
            _ = _ := by ring
    _ = ((ramanujanPhi K).expand 2 (by decide) * gollitzGordonCF K) *
          ((gollitzGordonCF K)⁻¹ * ((ramanujanPsi K).expand 4 (by decide))⁻¹) := by rw [h]
    _ = (ramanujanPhi K).expand 2 (by decide) * (gollitzGordonCF K * (gollitzGordonCF K)⁻¹) *
          ((ramanujanPsi K).expand 4 (by decide))⁻¹ := by ring
    _ = _ := by rw [hg, mul_one]

end GollitzGordon

/-! ### Section 7: Book p. 54 Bauer–Muir Alternating CF Transformation (`LN_p054_cf_trans`) -/

section BauerMuirP54

variable (R : Type*) [CommRing R]

private noncomputable def alt54Series (k : ℕ) : R⟦X⟧ :=
  if k % 2 = 0 then
    (rogersGenSeries R (k / 2)).expand 4 (by decide)
  else
    (rogersGenSeries R (k / 2)).expand 4 (by decide) +
      (X : R⟦X⟧) ^ k * (rogersGenSeries R (k / 2 + 1)).expand 4 (by decide)

private lemma alt54Series_recurrence (k : ℕ) :
    alt54Series R k =
      1 * alt54Series R (k + 1) +
        (if k + 1 = 0 then (1 : R⟦X⟧)
          else if (k + 1) % 2 = 1 then -((X : R⟦X⟧) ^ (k + 1))
          else (X : R⟦X⟧) ^ (k + 1 - 1)) *
        alt54Series R (k + 2) := by
  simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : (m + m) % 2 = 0 := by omega
    have hodd : (m + m + 1) % 2 = 1 := by omega
    have hev2 : (m + m + 2) % 2 = 0 := by omega
    have hd0 : (m + m) / 2 = m := by omega
    have hd1 : (m + m + 1) / 2 = m := by omega
    have hd2 : (m + m + 2) / 2 = m + 1 := by omega
    simp only [alt54Series, hev, hodd, hev2, hd0, hd1, hd2, ↓reduceIte,
      show ¬ (1 = 0) by decide]
    ring
  · have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hev : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hodd2 : (2 * m + 1 + 2) % 2 = 1 := by omega
    have hd0 : (2 * m + 1) / 2 = m := by omega
    have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hd2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
    have hsub : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
    simp only [alt54Series, hodd, hev, hodd2, hd0, hd1, hd2, hsub, ↓reduceIte,
      show ¬ (1 = 0) by decide, show ¬ (0 = 1) by decide]
    have hrec := congrArg (PowerSeries.expand 4 (by decide)) (rogersGenSeries_recurrence R m)
    rw [map_add, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul] at hrec
    have hpow : (X : R⟦X⟧) ^ (2 * m + 1) * X ^ (2 * m + 1 + 2) = X ^ (4 * (m + 1)) := by
      rw [← pow_add]; congr 1; ring
    calc (rogersGenSeries R m).expand 4 (by decide) +
          X ^ (2 * m + 1) * (rogersGenSeries R (m + 1)).expand 4 (by decide)
        = (rogersGenSeries R (m + 1)).expand 4 (by decide) +
            X ^ (4 * (m + 1)) * (rogersGenSeries R (m + 2)).expand 4 (by decide) +
            X ^ (2 * m + 1) * (rogersGenSeries R (m + 1)).expand 4 (by decide) := by rw [hrec]
      _ = (rogersGenSeries R (m + 1)).expand 4 (by decide) +
            X ^ (2 * m + 1) * ((rogersGenSeries R (m + 1)).expand 4 (by decide) +
              X ^ (2 * m + 1 + 2) * (rogersGenSeries R (m + 1 + 1)).expand 4 (by decide)) := by
            conv_rhs => rw [mul_add, ← mul_assoc, hpow]
            ring

/-- Catalog ID: LN_p054_cf_trans
**Book p. 54 Bottom Bauer–Muir Alternating Continued Fraction Transformation** over any
commutative ring `R`:
$$\cfrac{1}{1 - \cfrac{q}{1 + \cfrac{q}{1 - \cfrac{q^3}{1 + \cfrac{q^3}{1 - \cdots}}}}}
  = 1 + \cfrac{q}{1 + \cfrac{q^4}{1 + \cfrac{q^8}{1 + \cfrac{q^{12}}{1 + \cdots}}}}
  = 1 + q \cdot R(q^4).$$ -/
theorem LN_p054_cf_trans :
    qcfAlt54 R = 1 + X * (rogersCF R).expand 4 (by decide) := by
  have hcf := cfLimit_of_recurrence
    (a := fun k ↦ if k = 0 then (1 : R⟦X⟧)
      else if k % 2 = 1 then -(X ^ k) else X ^ (k - 1))
    (b := fun _ ↦ (1 : R⟦X⟧))
    (G := alt54Series R)
    (qcfAlt54_ha R) (fun _ ↦ map_one _) (alt54Series_recurrence R)
  change alt54Series R 0 * qcfAlt54 R =
    (if (0 : ℕ) = 0 then (1 : R⟦X⟧) else if 0 % 2 = 1 then -(X ^ 0) else X ^ (0 - 1)) *
      alt54Series R 1 at hcf
  simp only [↓reduceIte, one_mul] at hcf
  have h0 : alt54Series R 0 = (rogersG R).expand 4 (by decide) := by
    simp [alt54Series, rogersGenSeries_zero, rogersGSum_eq_rogersG]
  have h1 : alt54Series R 1 =
      (rogersG R).expand 4 (by decide) + X * (rogersH R).expand 4 (by decide) := by
    simp [alt54Series, rogersGenSeries_zero, rogersGenSeries_one,
      rogersGSum_eq_rogersG, rogersHSum_eq_rogersH]
  have hrr : (rogersCF R).expand 4 (by decide) * (rogersG R).expand 4 (by decide) =
      (rogersH R).expand 4 (by decide) := by
    rw [← map_mul, rogersCF_eq_rogersH_div_rogersG]
  rw [h0, h1, ← hrr] at hcf
  have hu : IsUnit ((rogersG R).expand 4 (by decide)) :=
    (isUnit_expand_iff R (by decide)).mpr (isUnit_rogersG R)
  apply hu.mul_left_cancel
  calc (rogersG R).expand 4 (by decide) * qcfAlt54 R
      = (rogersG R).expand 4 (by decide) +
          X * ((rogersCF R).expand 4 (by decide) * (rogersG R).expand 4 (by decide)) := hcf
    _ = (rogersG R).expand 4 (by decide) * (1 + X * (rogersCF R).expand 4 (by decide)) := by ring

end BauerMuirP54

end LostNotebook
