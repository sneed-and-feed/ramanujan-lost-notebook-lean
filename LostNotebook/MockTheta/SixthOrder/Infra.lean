/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements

/-!
# Sixth-Order `γ₆` Appell–Lerch Representation, Lambert Bridge, and Hecke 3-Dissections

Watson's 1-parameter Bailey pair for `γ₆(q)` (`eulerProd_mul_gamma6`), Lambert series bridges
for `LN_p006_mt6_01`, and Hecke double-sum 3-dissections (`LN_p013_mt6_05_iff_hecke_d0`).
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Watson's 1-Parameter Bailey Pair and Appell–Lerch Representation of 6th-Order `γ₆(q)` -/

section Gamma6AppellLerch

section UniversalAtX

variable {R : Type*} [CommRing R]

private lemma univ_r0_kernel_X {z u : R⟦X⟧} (hzu : z * u = X) (n : ℕ) :
    1 + ∑ m ∈ Finset.range n,
        qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * (X : R⟦X⟧) ^ m *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 =
      qPochhammer (z * X) X n * qPochhammer u X n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n ^ 2) 1 := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  induction n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hu : IsUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) :=
      isUnit_of_constantCoeff_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one
      (u := qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hinv0 := invOfUnit_mul_of_eq_one
      (u := qPochhammer (X : R⟦X⟧) X n ^ 2) (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hpq : qPochhammer (X : R⟦X⟧) X (n + 1) = qPochhammer X X n * (1 - X ^ (n + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hpz1 : qPochhammer z X (n + 1) = (1 - z) * qPochhammer (z * X) X n :=
      qPochhammer_succ' z X n
    have hpz2 : qPochhammer (z * X) X (n + 1) = qPochhammer (z * X) X n * (1 - z * X ^ (n + 1)) := by
      rw [qPochhammer_succ, mul_assoc, ← pow_succ']
    have hpu : qPochhammer u X (n + 1) = qPochhammer u X n * (1 - u * X ^ n) :=
      qPochhammer_succ u X n
    have hbr : (1 - (X : R⟦X⟧) ^ (n + 1)) ^ 2 + (1 - z) * (X - u) * X ^ n =
        (1 - z * X ^ (n + 1)) * (1 - u * X ^ n) := by
      have hq1 : (X : R⟦X⟧) ^ (n + 1) = X * X ^ n := pow_succ' X n
      rw [hq1]
      linear_combination ((X : R⟦X⟧) ^ n - X * ((X : R⟦X⟧) ^ n) ^ 2) * hzu
    rw [add_mul]
    calc qPochhammer (z * X) X n * qPochhammer u X n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n ^ 2) 1 *
            qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2 +
          qPochhammer z X (n + 1) * (X - u) * qPochhammer u X n * X ^ n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) 1 *
            qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2
        = qPochhammer (z * X) X n * qPochhammer u X n * (1 - X ^ (n + 1)) ^ 2 *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n ^ 2) 1 *
              qPochhammer (X : R⟦X⟧) X n ^ 2) +
          qPochhammer z X (n + 1) * (X - u) * qPochhammer u X n * X ^ n *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) 1 *
              qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) := by
            rw [hpq]; ring
      _ = qPochhammer (z * X) X n * qPochhammer u X n *
            ((1 - X ^ (n + 1)) ^ 2 + (1 - z) * (X - u) * X ^ n) := by
            rw [hinv0, hinv1, hpz1]; ring
      _ = qPochhammer (z * X) X (n + 1) * qPochhammer u X (n + 1) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) 1 *
              qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) := by
            rw [hinv1, mul_one, hbr, hpz2, hpu]; ring
      _ = _ := by ring

private noncomputable def univAlphaX (z u : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 =>
      (1 - z) * (X - u) * (-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((r + 1) * (r + 2) / 2 - 1) *
        (1 + X ^ (r + 1)) *
        PowerSeries.invOfUnit ((1 - z * X ^ (r + 1)) * (1 - u * X ^ r)) 1

private noncomputable def univBetaX (z u : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.invOfUnit (qPochhammer (z * X) X n * qPochhammer u X n) 1

private theorem univBaileyPairX {z u : R⟦X⟧}
    (hu : u.constantCoeff = 0) (hzu : z * u = X) :
    IsBaileyPair (1 : R⟦X⟧) (X : R⟦X⟧) (univAlphaX z u) (univBetaX z u) := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hunit := unitBaileyPair R
  intro n
  have hzq : (z * X).constantCoeff = 0 := by simp [hq]
  have hcc_den : (qPochhammer (z * X) X n * qPochhammer u X n).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hzq, constantCoeff_qPochhammer_eq_one hu]
  have h0_sum : ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (1 : R⟦X⟧)
       else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
      qPochhammer (X : R⟦X⟧) X (n - k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
      unitBaileyBeta R k = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [unitBaileyBeta, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq n)]
    · intro k _ hk0
      cases k with
      | zero => exact absurd rfl hk0
      | succ m => simp [unitBaileyBeta]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hsub : ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (1 : R⟦X⟧)
       else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
      qPochhammer (X : R⟦X⟧) X (n - k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
      unitBaileyBeta R k =
      ∑ r ∈ Finset.range (n + 1),
        unitBaileyAlpha R r *
          ∑ k ∈ Finset.Ico r (n + 1),
            (if k = 0 then (1 : R⟦X⟧)
             else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
            qPochhammer (X : R⟦X⟧) X (n - k) *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
                qPochhammer (X : R⟦X⟧) X (k + r)) 1 := by
    have hstep1 : ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 : R⟦X⟧)
         else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
        qPochhammer (X : R⟦X⟧) X (n - k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
        unitBaileyBeta R k =
        ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          if r ≤ k then
            unitBaileyAlpha R r *
              ((if k = 0 then (1 : R⟦X⟧)
                else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
                qPochhammer (X : R⟦X⟧) X (n - k) *
                PowerSeries.invOfUnit
                  (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
                    qPochhammer (X : R⟦X⟧) X (k + r)) 1)
          else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hunit k, one_mul, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
        have hinv : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (k - r) * qPochhammer (X : R⟦X⟧) X (k + r)) 1 =
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
                qPochhammer (X : R⟦X⟧) X (k + r)) 1 := by
          rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [constantCoeff_qPochhammer_eq_one hq])]
          congr 1; ring
        rw [← hinv]; ring
      · intro r _ hnot
        rw [Finset.mem_range, not_lt] at hnot
        rw [ite_eq_right (by omega)]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h0_sum] at hsub
  have heval : ∀ r ∈ Finset.range (n + 1),
      unitBaileyAlpha R r *
        ∑ k ∈ Finset.Ico r (n + 1),
          (if k = 0 then (1 : R⟦X⟧)
           else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - k) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
              qPochhammer (X : R⟦X⟧) X (k + r)) 1 =
      (qPochhammer (z * X) X n * qPochhammer u X n) *
        (univAlphaX z u r *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    cases r with
    | zero =>
      simp only [unitBaileyAlpha, univAlphaX, one_mul, Nat.sub_zero, add_zero, Nat.Ico_zero_eq_range]
      rw [Finset.sum_range_succ']
      have h0term : (if (0 : ℕ) = 0 then (1 : R⟦X⟧)
          else qPochhammer z X 0 * (X - u) * qPochhammer u X (0 - 1) * X ^ (0 - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - 0) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - 0) * qPochhammer (X : R⟦X⟧) X (0 - 0) *
              qPochhammer (X : R⟦X⟧) X (0 + 0)) 1 = 1 := by
        simp [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq n)]
      rw [h0term, add_comm]
      have hsucc : ∑ m ∈ Finset.range n,
          (if m + 1 = 0 then (1 : R⟦X⟧)
           else qPochhammer z X (m + 1) * (X - u) * qPochhammer u X (m + 1 - 1) * X ^ (m + 1 - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - (m + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - (m + 1)) * qPochhammer (X : R⟦X⟧) X (m + 1) *
              qPochhammer (X : R⟦X⟧) X (m + 1)) 1 =
          ∑ m ∈ Finset.range n,
            qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * X ^ m *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hinv : PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - (m + 1)) * qPochhammer (X : R⟦X⟧) X (m + 1) *
                qPochhammer (X : R⟦X⟧) X (m + 1)) 1 =
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - (m + 1))) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 := by
          rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [constantCoeff_qPochhammer_eq_one hq])]
          congr 1; ring
        rw [hinv]
        have hc := mul_invOfUnit_of_eq_one
          (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hq (n - (m + 1)))
        calc qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * X ^ m *
              qPochhammer (X : R⟦X⟧) X (n - (m + 1)) *
              (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - (m + 1))) 1 *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1)
            = qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * X ^ m *
                (qPochhammer (X : R⟦X⟧) X (n - (m + 1)) *
                  PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - (m + 1))) 1) *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 := by ring
          _ = _ := by rw [hc, mul_one]
      rw [hsucc, univ_r0_kernel_X hzu n, sq]
    | succ s =>
      set r := s + 1
      rw [Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
      have hreind : ∑ m ∈ Finset.range (n - r + 1),
          (if r + m = 0 then (1 : R⟦X⟧)
           else qPochhammer z X (r + m) * (X - u) * qPochhammer u X (r + m - 1) * X ^ (r + m - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - (r + m)) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - (r + m)) * qPochhammer (X : R⟦X⟧) X (r + m - r) *
              qPochhammer (X : R⟦X⟧) X (r + m + r)) 1 =
          (qPochhammer z X r * (X - u) * qPochhammer u X s * X ^ s *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) *
          ∑ m ∈ Finset.range (n - r + 1),
            qPochhammer (z * X ^ r) X m * qPochhammer (u * X ^ s) X m *
              qPochhammer (X : R⟦X⟧) X (n - r - m) * X ^ m *
              PowerSeries.invOfUnit
                (qPochhammer (X : R⟦X⟧) X m * qPochhammer (X : R⟦X⟧) X (n - r - m) *
                  qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X m) 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hne0 : r + m ≠ 0 := by omega
        rw [ite_eq_right hne0]
        have h1 : r + m - 1 = s + m := by omega
        have h2 : n - (r + m) = n - r - m := by omega
        have h3 : r + m - r = m := by omega
        have h4 : r + m + r = 2 * r + m := by omega
        have hprod : (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * X ^ (2 * r) := by
          have hex : (X : R⟦X⟧) ^ r * X ^ s * X = X ^ (2 * r) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          calc (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * (z * u) * (X ^ r * X ^ s) := by ring
            _ = X * (X ^ r * X ^ s * X) := by rw [hzu]; ring
            _ = X * X ^ (2 * r) := by rw [hex]
        have hpoch_q : qPochhammer (X : R⟦X⟧) X (2 * r + m) =
            qPochhammer X X (2 * r) * qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X m := by
          rw [qPochhammer_add, hprod]
        have hinv : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X m * qPochhammer (X : R⟦X⟧) X (n - r - m) *
                qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X m) 1 =
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - r - m) * qPochhammer (X : R⟦X⟧) X m *
                qPochhammer (X : R⟦X⟧) X (2 * r + m)) 1 := by
          have hcc_prod : (qPochhammer ((X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s)) X m).constantCoeff = 1 := by
            rw [hprod]
            exact constantCoeff_qPochhammer_eq_one (by simp [hq]) m
          rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [constantCoeff_qPochhammer_eq_one hq, hcc_prod])]
          congr 1; rw [hpoch_q]; ring
        rw [h1, h2, h3, h4, qPochhammer_add z X r m, qPochhammer_add u X s m,
          pow_add (X : R⟦X⟧) s m, ← hinv]
        ring
      rw [hreind]
      have hpf := qPfaffSaalschutz (u := (X : R⟦X⟧)) (v := z * X ^ r) (d := u * X ^ s) (q := X)
        (by simp [hq]) (by simp [hu]) hq (n - r)
      rw [hpf]
      have hprod : (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * X ^ (2 * r) := by
        have hex : (X : R⟦X⟧) ^ r * X ^ s * X = X ^ (2 * r) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * (z * u) * (X ^ r * X ^ s) := by ring
          _ = X * (X ^ r * X ^ s * X) := by rw [hzu]; ring
          _ = X * X ^ (2 * r) := by rw [hex]
      have hpoch_q : qPochhammer (X : R⟦X⟧) X (n + r) =
          qPochhammer X X (2 * r) * qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X (n - r) := by
        have hadd : n + r = 2 * r + (n - r) := by omega
        rw [hadd, qPochhammer_add, hprod]
      have hinv_q : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1 *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - r) *
              qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X (n - r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1 := by
        have hcc_prod : (qPochhammer ((X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s)) X (n - r)).constantCoeff = 1 := by
          rw [hprod]
          exact constantCoeff_qPochhammer_eq_one (by simp [hq]) (n - r)
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, hcc_prod])]
        congr 1; rw [hpoch_q]; ring
      have hpoch_z_n : qPochhammer (z * X) X n =
          qPochhammer (z * X) X r * qPochhammer (X * (z * X ^ r)) X (n - r) := by
        have hadd : n = r + (n - r) := by omega
        conv_lhs => rw [hadd, qPochhammer_add]
        congr 2; ring
      have hpoch_u_n : qPochhammer u X n =
          qPochhammer u X r * qPochhammer (u * X ^ s * X) X (n - r) := by
        have hadd : n = r + (n - r) := by omega
        conv_lhs => rw [hadd, qPochhammer_add]
        congr 2; rw [pow_succ]; ring
      have hpoch_z_r : qPochhammer (z * X) X r * (1 - z) =
          qPochhammer z X r * (1 - z * X ^ r) := by
        conv_rhs => rw [← qPochhammer_succ, qPochhammer_succ']
        ring
      have hpoch_u_r : qPochhammer u X r = qPochhammer u X s * (1 - u * X ^ s) :=
        qPochhammer_succ u X s
      have hcc_fac : ((1 - z * X ^ r) * (1 - u * X ^ s)).constantCoeff = 1 := by
        simp [hq, hu, map_pow]
      have hinv_fac := mul_invOfUnit_of_eq_one hcc_fac
      have hexp : (s + 1) * s / 2 + s = (s + 1) * (s + 2) / 2 - 1 := by
        have h2a : 2 ∣ (s + 1) * s := by simpa [mul_comm] using (Nat.even_mul_succ_self s).two_dvd
        have h2b : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
        have hmul : (s + 1) * (s + 2) = (s + 1) * s + 2 * (s + 1) := by ring
        omega
      dsimp only [unitBaileyAlpha, univAlphaX]
      have hqpow : (X : R⟦X⟧) ^ (r * s / 2) * X ^ s = X ^ (r * (s + 2) / 2 - 1) := by
        rw [← pow_add, hexp]
      set I1 := PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1
      set I2 := PowerSeries.invOfUnit
        (qPochhammer (X : R⟦X⟧) X (n - r) *
          qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X (n - r)) 1
      set I3 := PowerSeries.invOfUnit
        (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1
      set Ifac := PowerSeries.invOfUnit ((1 - z * X ^ r) * (1 - u * X ^ s)) 1
      have hI12 : I1 * I2 = I3 := hinv_q
      have hfac1 : (1 - z * X ^ r) * (1 - u * X ^ s) * Ifac = 1 := hinv_fac
      set Pz1 := qPochhammer z X r
      set Pz2 := qPochhammer (z * X) X r
      set Pz3 := qPochhammer (X * (z * X ^ r)) X (n - r)
      set Pu1 := qPochhammer u X s
      set Pu2 := qPochhammer u X r
      set Pu3 := qPochhammer (u * X ^ s * X) X (n - r)
      rw [hpoch_z_n, hpoch_u_n]
      have hstep : Pz1 * (1 - z * X ^ r) * (Pu1 * (1 - u * X ^ s)) = Pz2 * (1 - z) * Pu2 := by
        rw [← hpoch_z_r, ← hpoch_u_r]
      calc (-1 : R⟦X⟧) ^ r * X ^ (r * s / 2) * (1 + X ^ r) *
            (Pz1 * (X - u) * Pu1 * X ^ s * I1 * (Pu3 * Pz3 * I2))
          = ((1 - z * X ^ r) * (1 - u * X ^ s) * Ifac) *
              ((-1 : R⟦X⟧) ^ r * (X ^ (r * s / 2) * X ^ s) * (1 + X ^ r) * (X - u) *
                Pz1 * Pu1 * Pu3 * Pz3 * (I1 * I2)) := by
              rw [hfac1, one_mul]; ring
        _ = (Pz1 * (1 - z * X ^ r) * (Pu1 * (1 - u * X ^ s))) *
              ((-1 : R⟦X⟧) ^ r * X ^ (r * (s + 2) / 2 - 1) * (1 + X ^ r) * (X - u) *
                Ifac * Pu3 * Pz3 * I3) := by
              rw [hqpow, hI12]; ring
        _ = (Pz2 * (1 - z) * Pu2) *
              ((-1 : R⟦X⟧) ^ r * X ^ (r * (s + 2) / 2 - 1) * (1 + X ^ r) * (X - u) *
                Ifac * Pu3 * Pz3 * I3) := by rw [hstep]
        _ = (Pz2 * Pz3 * (Pu2 * Pu3)) *
              ((1 - z) * (X - u) * (-1 : R⟦X⟧) ^ r * X ^ (r * (s + 2) / 2 - 1) * (1 + X ^ r) *
                Ifac * I3) := by ring
  rw [Finset.sum_congr rfl heval, ← Finset.mul_sum] at hsub
  have h1 : univBetaX z u n * (qPochhammer (z * X) X n * qPochhammer u X n) = 1 :=
    invOfUnit_mul_of_eq_one hcc_den
  apply (isUnit_of_constantCoeff_eq_one hcc_den).mul_left_cancel
  rw [mul_comm (qPochhammer (z * X) X n * qPochhammer u X n), h1, one_mul]
  simpa [one_mul] using hsub

end UniversalAtX

variable (R : Type*) [CommRing R]

/-- The `α`-sequence of the 6th-order `γ₆` Bailey pair relative to `(1, q)`:
`α₀ = 1`, `α_r = 3 (-1)^r q^{r(r+1)/2} (1 + q^r) / (1 + q^r + q^{2r})` (`r ≥ 1`). -/
noncomputable def gamma6BaileyAlpha : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 =>
      3 * (-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((r + 1) * (r + 2) / 2) *
        (1 + X ^ (r + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (r + 1) + X ^ (2 * (r + 1))) 1

/-- The `β`-sequence of the 6th-order `γ₆` Bailey pair relative to `(1, q)`:
`β_n = (q; q)_n / (q³; q³)_n`. -/
noncomputable def gamma6BaileyBeta (n : ℕ) : R⟦X⟧ :=
  qPochhammer (X : R⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 3) n) 1

private lemma map_gamma6BaileyAlpha {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ) :
    PowerSeries.map φ (gamma6BaileyAlpha R r) = gamma6BaileyAlpha S r := by
  cases r with
  | zero => simp [gamma6BaileyAlpha]
  | succ m =>
    have hcc : (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))).constantCoeff = 1 := by
      have h2 : 2 * (m + 1) ≠ 0 := by omega
      simp [map_pow, zero_pow h2]
    simp [gamma6BaileyAlpha, map_invOfUnit_of_eq_one φ hcc, map_ofNat]

private lemma map_gamma6BaileyBeta {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    PowerSeries.map φ (gamma6BaileyBeta R n) = gamma6BaileyBeta S n := by
  have hcc : (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 3) n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  simp [gamma6BaileyBeta, map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

/-- **6th-Order `γ₆` Bailey Pair** relative to `(1, q)` over any commutative ring `R`:
`β_n = (q; q)_n / (q³; q³)_n`,
`α₀ = 1`, `α_r = 3 (-1)^r q^{r(r+1)/2} (1 + q^r) / (1 + q^r + q^{2r})`. -/
theorem gamma6_bailey_pair :
    IsBaileyPair (1 : R⟦X⟧) (X : R⟦X⟧) (gamma6BaileyAlpha R) (gamma6BaileyBeta R) := by
  suffices hZ : IsBaileyPair (1 : ℤ⟦X⟧) (X : ℤ⟦X⟧) (gamma6BaileyAlpha ℤ) (gamma6BaileyBeta ℤ) by
    intro n
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) (hZ n)
    rw [map_gamma6BaileyBeta, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcc : (qPochhammer (X : ℤ⟦X⟧) X (n - r) *
        qPochhammer ((1 : ℤ⟦X⟧) * X) X (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
    rw [map_mul, map_gamma6BaileyAlpha, map_invOfUnit_of_eq_one _ hcc, map_mul, map_qPochhammer,
      map_qPochhammer, map_mul, map_one, PowerSeries.map_X]
  suffices hC : IsBaileyPair (1 : ℂ⟦X⟧) (X : ℂ⟦X⟧) (gamma6BaileyAlpha ℂ) (gamma6BaileyBeta ℂ) by
    intro n
    ext d
    apply Int.cast_injective (α := ℂ)
    have hmap : PowerSeries.map (Int.castRingHom ℂ) (gamma6BaileyBeta ℤ n) =
        PowerSeries.map (Int.castRingHom ℂ)
          (∑ r ∈ Finset.range (n + 1),
            gamma6BaileyAlpha ℤ r *
              PowerSeries.invOfUnit
                (qPochhammer (X : ℤ⟦X⟧) X (n - r) * qPochhammer ((1 : ℤ⟦X⟧) * X) X (n + r)) 1) := by
      rw [map_gamma6BaileyBeta, map_sum, hC n]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcc : (qPochhammer (X : ℤ⟦X⟧) X (n - r) *
          qPochhammer ((1 : ℤ⟦X⟧) * X) X (n + r)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
      rw [map_mul, map_gamma6BaileyAlpha, map_invOfUnit_of_eq_one _ hcc, map_mul, map_qPochhammer,
      map_qPochhammer, map_mul, map_one, PowerSeries.map_X]
    have hd := congrArg (PowerSeries.coeff d) hmap
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd
    exact hd
  -- Specialize `univBaileyPairX` over `ℂ` at `z = C w`, `u = C (w^2) * X`
  let w : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hw : w ^ 2 + w + 1 = 0 := by
    apply Complex.ext
    · simp only [w, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    · simp only [w, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  set z : ℂ⟦X⟧ := PowerSeries.C w
  set u : ℂ⟦X⟧ := PowerSeries.C (w ^ 2) * X
  have hu : u.constantCoeff = 0 := by simp [u]
  have hzu : z * u = X := by
    simp only [z, u, ← mul_assoc, ← map_mul, show w * w ^ 2 = 1 by linear_combination hw3,
      map_one, one_mul]
  have hpair := univBaileyPairX hu hzu
  have hsum_w : z + PowerSeries.C (w ^ 2) = -1 := by
    rw [show z = PowerSeries.C w from rfl, ← map_add,
      show w + w ^ 2 = -1 by linear_combination hw, map_neg, map_one]
  have hprod_w : z * PowerSeries.C (w ^ 2) = 1 := by
    rw [show z = PowerSeries.C w from rfl, ← map_mul,
      show w * w ^ 2 = 1 by linear_combination hw3, map_one]
  have hprod3 : (1 - z) * (1 - PowerSeries.C (w ^ 2)) = 3 := by
    calc (1 - z) * (1 - PowerSeries.C (w ^ 2))
        = 1 - (z + PowerSeries.C (w ^ 2)) + z * PowerSeries.C (w ^ 2) := by ring
      _ = 1 - (-1) + 1 := by rw [hsum_w, hprod_w]
      _ = 3 := by ring
  have hcyc : ∀ y : ℂ⟦X⟧, (1 - z * y) * (1 - PowerSeries.C (w ^ 2) * y) = 1 + y + y ^ 2 := by
    intro y
    calc (1 - z * y) * (1 - PowerSeries.C (w ^ 2) * y)
        = 1 - (z + PowerSeries.C (w ^ 2)) * y + (z * PowerSeries.C (w ^ 2)) * y ^ 2 := by ring
      _ = 1 - (-1) * y + 1 * y ^ 2 := by rw [hsum_w, hprod_w]
      _ = 1 + y + y ^ 2 := by ring
  have halpha_eq : ∀ r : ℕ, univAlphaX z u r = gamma6BaileyAlpha ℂ r := by
    intro r
    cases r with
    | zero => rfl
    | succ m =>
      simp only [univAlphaX, gamma6BaileyAlpha]
      have hXu : (X : ℂ⟦X⟧) - u = X * (1 - PowerSeries.C (w ^ 2)) := by simp [u]; ring
      have hden : (1 - z * (X : ℂ⟦X⟧) ^ (m + 1)) * (1 - u * X ^ m) =
          1 + X ^ (m + 1) + X ^ (2 * (m + 1)) := by
        have huX : u * (X : ℂ⟦X⟧) ^ m = PowerSeries.C (w ^ 2) * X ^ (m + 1) := by
          simp only [u, mul_assoc, ← pow_succ']
        rw [huX, hcyc, ← pow_mul, mul_comm (m + 1) 2]
      have hexp : (m + 1) * (m + 2) / 2 - 1 + 1 = (m + 1) * (m + 2) / 2 := by
        have hpos : 1 ≤ (m + 1) * (m + 2) / 2 := by
          have : 2 ≤ (m + 1) * (m + 2) := by nlinarith
          omega
        omega
      rw [hXu, hden]
      calc (1 - z) * (X * (1 - PowerSeries.C (w ^ 2))) * (-1 : ℂ⟦X⟧) ^ (m + 1) *
              X ^ ((m + 1) * (m + 2) / 2 - 1) * (1 + X ^ (m + 1)) *
              PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1
          = ((1 - z) * (1 - PowerSeries.C (w ^ 2))) * (-1 : ℂ⟦X⟧) ^ (m + 1) *
              (X ^ ((m + 1) * (m + 2) / 2 - 1) * X) * (1 + X ^ (m + 1)) *
              PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1 := by ring
        _ = 3 * (-1 : ℂ⟦X⟧) ^ (m + 1) * X ^ ((m + 1) * (m + 2) / 2) * (1 + X ^ (m + 1)) *
              PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1 := by
              rw [hprod3, ← pow_succ, hexp]
  have hbeta_eq : ∀ n : ℕ, univBetaX z u n = gamma6BaileyBeta ℂ n := by
    intro n
    have hpoch_eq : qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) n =
        qPochhammer (X : ℂ⟦X⟧) X n * (qPochhammer (z * X) X n * qPochhammer u X n) := by
      unfold qPochhammer
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h1 : (X : ℂ⟦X⟧) ^ 3 * (X ^ 3) ^ k = (X ^ (k + 1)) ^ 3 := by
        rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      have h2 : (X : ℂ⟦X⟧) * X ^ k = X ^ (k + 1) := (pow_succ' _ _).symm
      have h3 : z * X * (X : ℂ⟦X⟧) ^ k = z * X ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
      have h4 : u * (X : ℂ⟦X⟧) ^ k = PowerSeries.C (w ^ 2) * X ^ (k + 1) := by
        simp only [u, mul_assoc, ← pow_succ']
      rw [h1, h2, h3, h4, hcyc]
      ring
    have hcc1 : (qPochhammer (X : ℂ⟦X⟧) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n
    have hcc2 : (qPochhammer (z * X) X n * qPochhammer u X n).constantCoeff = 1 := by
      have hzx : (z * X).constantCoeff = 0 := by rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
      rw [map_mul, constantCoeff_qPochhammer_eq_one hzx n, constantCoeff_qPochhammer_eq_one hu n,
        mul_one]
    unfold univBetaX gamma6BaileyBeta
    rw [hpoch_eq, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hcancel := mul_invOfUnit_of_eq_one hcc1
    calc PowerSeries.invOfUnit (qPochhammer (z * X) X n * qPochhammer u X n) 1
        = (qPochhammer (X : ℂ⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (X : ℂ⟦X⟧) X n) 1) *
            PowerSeries.invOfUnit (qPochhammer (z * X) X n * qPochhammer u X n) 1 := by
            rw [hcancel, one_mul]
      _ = _ := by ring
  intro n
  simpa only [halpha_eq, hbeta_eq] using hpair n

/-- **Appell–Lerch / Lambert Series Representation of 6th-Order `γ₆(q)`** over any commutative ring `R`:
$$(q; q)_\infty \gamma_6(q) = 1 + 3 \sum_{r=1}^{\infty} (-1)^r q^{r(3r+1)/2} \frac{1 + q^r}{1 + q^r + q^{2r}}.$$ -/
theorem eulerProd_mul_gamma6 :
    eulerProd R * gamma6 R =
      1 + 3 * psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) *
        (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
        (1 + X ^ (m + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1 := by
  have hlim := bailey_pair_limit PowerSeries.constantCoeff_X (gamma6_bailey_pair R)
  simp only [one_mul, one_pow] at hlim
  have hLHS : psSum (fun k ↦ (X : R⟦X⟧) ^ (k * k) * gamma6BaileyBeta R k) = gamma6 R := by
    unfold gamma6 gamma6BaileyBeta
    refine psSum_congr fun k ↦ ?_
    ring
  have hord_r : ∀ r d, d < r → ((X : R⟦X⟧) ^ (r * r) * gamma6BaileyAlpha R r).coeff d = 0 := by
    intro r d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hord_m : ∀ m d, d < m →
      ((-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
        (1 + X ^ (m + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
          (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1 =
        ((-1 : R⟦X⟧) ^ (m + 1) * (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1) *
          X ^ ((m + 1) * (3 * (m + 1) + 1) / 2) := by ring
    rw [hre]
    have hlt : d < (m + 1) * (3 * (m + 1) + 1) / 2 := by
      have : 2 * (m + 1) ≤ (m + 1) * (3 * (m + 1) + 1) := by nlinarith
      omega
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
  rw [hLHS] at hlim
  change eulerProd R * gamma6 R = _ at hlim
  rw [hlim, psSum_succ hord_r]
  have h0 : (X : R⟦X⟧) ^ (0 * 0) * gamma6BaileyAlpha R 0 = 1 := by simp [gamma6BaileyAlpha]
  rw [h0, ← psSum_mul_left (3 : R⟦X⟧) hord_m]
  congr 1
  refine psSum_congr fun m ↦ ?_
  dsimp only [gamma6BaileyAlpha]
  have hexp : (m + 1) * (m + 1) + (m + 1) * (m + 2) / 2 =
      (m + 1) * (3 * (m + 1) + 1) / 2 := by
    have h2a : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h2b : 2 ∣ (m + 1) * (3 * (m + 1) + 1) := by
      rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have hmul : 2 * ((m + 1) * (m + 1)) + (m + 1) * (m + 2) = (m + 1) * (3 * (m + 1) + 1) := by ring
    omega
  calc (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
        (3 * (-1 : R⟦X⟧) ^ (m + 1) * X ^ ((m + 1) * (m + 2) / 2) * (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1)
      = 3 * ((-1 : R⟦X⟧) ^ (m + 1) *
          (X ^ ((m + 1) * (m + 1)) * X ^ ((m + 1) * (m + 2) / 2)) * (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1) := by ring
    _ = _ := by rw [← pow_add, hexp]

end Gamma6AppellLerch

/-! ### Lambert Series & Prefactor Bridges for `LN_p006_mt6_01` (Book pp. 6 & 16) -/

section LambertBridge

variable (R : Type*) [CommRing R]

/-- **Lambert-to-divisor-sum bridge** over any commutative ring `R`:
`legendreLambert3 R = ∑_{n ≥ 1} (n/3) · q^n / (1 - q^n)`.
Confirms that `legendreLambert3` matches Ramanujan's Legendre–Lambert series on Lost Notebook
pp. 6 and 16 identically. -/
theorem legendreLambert3_eq_lambert_psSum :
    legendreLambert3 R =
      psSum fun k ↦ (cubicSign (k + 1) : R) •
        ((X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1) := by
  have hgeom : ∀ (k : ℕ) (m : ℕ),
      ((X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff m =
        if k + 1 ∣ m ∧ m ≠ 0 then (1 : R) else 0 := by
    intro k m
    have hcc : (1 - (X : R⟦X⟧) ^ (k + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero k)]
    have hmul := mul_invOfUnit_of_eq_one hcc
    have hinv_coeff : ∀ t : ℕ,
        (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff t =
          if k + 1 ∣ t then (1 : R) else 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        have hstep := congrArg (PowerSeries.coeff t) hmul
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at hstep
        by_cases hlt : t < k + 1
        · rw [ite_eq_right (not_le.mpr hlt), sub_zero] at hstep
          rw [hstep]
          cases t with
          | zero => simp
          | succ s =>
            rw [ite_eq_right (Nat.succ_ne_zero s), ite_eq_right]
            intro hdvd
            have hle := Nat.le_of_dvd (Nat.succ_pos s) hdvd
            omega
        · push Not at hlt
          rw [ite_eq_left hlt, ite_eq_right (by omega : t ≠ 0)] at hstep
          have heq : (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff t =
              (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff (t - (k + 1)) :=
            sub_eq_zero.mp hstep
          rw [heq, ih (t - (k + 1)) (by omega)]
          have hiff : k + 1 ∣ t - (k + 1) ↔ k + 1 ∣ t := by
            have hsub := Nat.sub_add_cancel hlt
            constructor
            · rintro ⟨c, hc⟩; exact ⟨c + 1, by rw [← hsub, hc]; ring⟩
            · rintro ⟨c, hc⟩
              cases c with
              | zero => omega
              | succ c' =>
                refine ⟨c', ?_⟩
                have hmul : (k + 1) * (c' + 1) = (k + 1) * c' + (k + 1) := by ring
                omega
          by_cases hd : k + 1 ∣ t
          · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
          · rw [ite_eq_right (fun h ↦ hd (hiff.mp h)), ite_eq_right hd]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hle : k + 1 ≤ m
    · rw [ite_eq_left hle, hinv_coeff (m - (k + 1))]
      have hiff : k + 1 ∣ m - (k + 1) ↔ k + 1 ∣ m ∧ m ≠ 0 := by
        have hsub := Nat.sub_add_cancel hle
        constructor
        · rintro ⟨c, hc⟩; exact ⟨⟨c + 1, by rw [← hsub, hc]; ring⟩, by omega⟩
        · rintro ⟨⟨c, hc⟩, hm0⟩
          cases c with
          | zero => omega
          | succ c' =>
            refine ⟨c', ?_⟩
            have hmul : (k + 1) * (c' + 1) = (k + 1) * c' + (k + 1) := by ring
            omega
      by_cases h : k + 1 ∣ m ∧ m ≠ 0
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]
    · rw [ite_eq_right hle, ite_eq_right]
      rintro ⟨hdvd, hm0⟩
      exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)
  ext m
  rw [legendreLambert3, PowerSeries.coeff_mk, coeff_psSum, map_sum]
  simp_rw [PowerSeries.coeff_smul, smul_eq_mul, hgeom]
  cases m with
  | zero => simp
  | succ m' =>
    have hdiv_eq : (m' + 1).divisors =
        ((Finset.range (m' + 1 + 1)).filter (fun k ↦ k + 1 ∣ m' + 1)).image (fun k ↦ k + 1) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hd, _⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos m')
        have hdle : d ≤ m' + 1 := Nat.le_of_dvd (Nat.succ_pos m') hd
        exact ⟨d - 1, ⟨by omega, by rwa [Nat.sub_add_cancel hdpos]⟩, Nat.sub_add_cancel hdpos⟩
      · rintro ⟨k, ⟨_, hdvd⟩, rfl⟩
        exact ⟨hdvd, Nat.succ_ne_zero m'⟩
    rw [hdiv_eq, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

/-- **Prefactor equivalence between Lost Notebook p. 6 and p. 16**:
`(-q; q²)_∞ / φ(-q²) = 1 / (q; q)_∞` (cleared form: `(-q; q²)_∞ · (q; q)_∞ = φ(-q²)`). -/
theorem ramanujanChi_mul_eulerProd_eq_phiNeg_expand_two :
    ramanujanChi R * eulerProd R = (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
  have hphi := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_eq_prod R)
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hL : (eulerProd R).expand 2 (by decide) = eulerProdPow R 2 := by
    rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 2 (by decide) PowerSeries.constantCoeff_X]
    simp
  have hR : (qPochhammerInf (X : R⟦X⟧) (X ^ 2)).expand 2 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    rw [expand_qPochhammerInf' 2 (by decide) hq2]
    simp [map_pow, ← pow_mul]
  rw [map_mul, hL, hR] at hphi
  rw [hphi, eulerProd_split_even_odd R, ← ramanujanChi_mul_negSubst R, negSubst_ramanujanChi R]
  ring

end LambertBridge

/-! ### Hecke Double-Sum 3-Dissection and Exact Reduction of `LN_p013_mt6_05` -/

section HeckeDissections

variable (R : Type*) [CommRing R]

private lemma dissect_three_one_heckePsi6Term (r : ℕ) :
    dissect 3 1 ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r) =
      (-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ (r * r + r) +
        2 * ∑ m ∈ Finset.range (r / 3),
          (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) := by
  have hS := heckeSPoly_eq_sum (X : R⟦X⟧) r
  have hexp_term : (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r =
      (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1) +
        2 * ∑ j ∈ Finset.range r,
          (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) := by
    rw [hS, mul_add, mul_assoc ((-1 : R⟦X⟧) ^ r), ← pow_add,
      show 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 by ring]
    congr 1
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
        (2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
        2 * (((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1)) *
          ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
    have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
    have hpow : 2 * r * r + 3 * r + 1 + (r * r - (j + 1) * (j + 1)) =
        3 * (r * r + r) + 1 - (j + 1) * (j + 1) := by
      have : 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 := by ring
      omega
    calc (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
          ((-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1)))
        = ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ (j + 1)) *
            ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) := by ring
      _ = (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) := by
            rw [← pow_add, ← pow_add, hpow, show r + (j + 1) = r + j + 1 by omega]
  have hneg_pow : ∀ (k : ℕ) (f : R⟦X⟧) (d : ℕ), ((-1 : R⟦X⟧) ^ k * f).coeff d = (-1 : R) ^ k * f.coeff d := by
    intro k f d
    have h1 : (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) := by rw [map_pow, map_neg, map_one]
    rw [h1, PowerSeries.coeff_C_mul]
  have htwo_mul : ∀ (f : R⟦X⟧) (d : ℕ), ((2 : R⟦X⟧) * f).coeff d = 2 * f.coeff d := by
    intro f d
    have h2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat (PowerSeries.C (R := R)) 2).symm
    rw [h2, PowerSeries.coeff_C_mul]
  ext n
  rw [coeff_dissect, hexp_term, map_add, hneg_pow, PowerSeries.coeff_X_pow, htwo_mul, map_sum]
  conv_rhs => rw [mul_add, map_add, hneg_pow, PowerSeries.coeff_X_pow]
  have h0 : (if 3 * n + 1 = 3 * (r * r + r) + 1 then (1 : R) else 0) =
      if n = r * r + r then 1 else 0 := by
    congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [h0]
  congr 1
  rw [show (-1 : R⟦X⟧) ^ r * (2 * ∑ m ∈ Finset.range (r / 3),
      (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) =
      2 * ∑ m ∈ Finset.range (r / 3),
        (-1 : R⟦X⟧) ^ (r + m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1)) by
    rw [show (-1 : R⟦X⟧) ^ r * (2 * ∑ m ∈ Finset.range (r / 3),
        (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) =
        2 * ((-1 : R⟦X⟧) ^ r * ∑ m ∈ Finset.range (r / 3),
          (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, ← pow_add, show r + (m + 1) = r + m + 1 by omega]]
  rw [htwo_mul, map_sum]
  congr 1
  have hsum_filter : ∑ j ∈ Finset.range r,
      ((-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1))).coeff (3 * n + 1) =
      ∑ j ∈ (Finset.range r).filter (fun j ↦ 3 ∣ j + 1),
        ((-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1))).coeff (3 * n + 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hjlt : j < r := Finset.mem_range.mp hj
    have hndvd : ¬ 3 ∣ j + 1 := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hj, hd⟩)
    rw [hneg_pow, PowerSeries.coeff_X_pow]
    have hsq_le : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjlt hjlt
    have hmod : ((j + 1) * (j + 1)) % 3 = 1 := by
      have hm : (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2 := by omega
      rcases hm with hm | hm
      · rw [Nat.mul_mod, hm]
      · rw [Nat.mul_mod, hm]
    have hne : 3 * n + 1 ≠ 3 * (r * r + r) + 1 - (j + 1) * (j + 1) := by omega
    rw [ite_eq_right hne, mul_zero]
  rw [hsum_filter]
  have himg : (Finset.range r).filter (fun j ↦ 3 ∣ j + 1) =
      (Finset.range (r / 3)).image (fun m ↦ 3 * m + 2) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjr, ⟨t, ht⟩⟩
      cases t with
      | zero => omega
      | succ m => exact ⟨m, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨by omega, ⟨m + 1, by omega⟩⟩
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmlt : m < r / 3 := Finset.mem_range.mp hm
  have h3m_le : 3 * (m + 1) ≤ r := by omega
  have hsq_le : 3 * (m + 1) * (m + 1) ≤ r * r + r := by nlinarith
  rw [hneg_pow, hneg_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have hsign : (-1 : R) ^ (r + (3 * m + 2) + 1) = (-1 : R) ^ (r + m + 1) := by
    have hadd : r + (3 * m + 2) + 1 = (r + m + 1) + 2 * (m + 1) := by ring
    rw [hadd, pow_add, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow, mul_one]
  have hexp : 3 * (r * r + r) + 1 - (3 * m + 2 + 1) * (3 * m + 2 + 1) =
      3 * (r * r + r - 3 * (m + 1) * (m + 1)) + 1 := by
    have h9 : (3 * m + 2 + 1) * (3 * m + 2 + 1) = 3 * (3 * (m + 1) * (m + 1)) := by ring
    omega
  rw [hsign, hexp]
  congr 1
  congr 1
  exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

lemma ramanujanPsi_mul_phi6_eq_hecke_S :
    ramanujanPsi R * phi6 R =
      psSum fun a ↦ (-1 : R⟦X⟧) ^ a *
        ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) * heckeSPoly (X : R⟦X⟧) a := by
  rw [ramanujanPsi_mul_phi6_eq_hecke R]
  have h1 : psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
      (heckeCPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r - 1) * heckeCPoly X (r - 1))) =
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) * heckeCPoly (X : R⟦X⟧) r) -
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly X (r - 1))) := by
    rw [← psSum_sub]
    refine psSum_congr fun r ↦ ?_
    ring
  rw [h1]
  have hord2 : ∀ r d, d < r →
      ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly (X : R⟦X⟧) (r - 1))).coeff d = 0 := by
    intro r d hd
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly (X : R⟦X⟧) (r - 1)) =
        ((-1 : R⟦X⟧) ^ r * (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly X (r - 1))) *
        X ^ (r * r) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [psSum_succ hord2]
  simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel]
  rw [← psSum_sub]
  refine psSum_congr fun a ↦ ?_
  unfold heckeCPoly
  have hexp1 : a * a + a * (a + 1) = 2 * a * a + a := by ring
  have hexp2 : (a + 1) * (a + 1) + (2 * (a + 1) - 1) + a * (a + 1) = 2 * a * a + 5 * a + 2 := by
    have : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
    rw [this]; ring
  calc (-1 : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (a * a) * (X ^ (a * (a + 1)) * heckeSPoly X a) -
        (-1 : R⟦X⟧) ^ (a + 1) * X ^ ((a + 1) * (a + 1)) *
          (X ^ (2 * (a + 1) - 1) * (X ^ (a * (a + 1)) * heckeSPoly X a))
      = (-1 : R⟦X⟧) ^ a * (X ^ (a * a) * X ^ (a * (a + 1))) * heckeSPoly X a +
        (-1 : R⟦X⟧) ^ a * (X ^ ((a + 1) * (a + 1)) * X ^ (2 * (a + 1) - 1) * X ^ (a * (a + 1))) *
          heckeSPoly X a := by rw [pow_succ]; ring
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, hexp1, hexp2]; ring

/-- **3-Dissection Vanishing of `ψ(q) ψ₆(q)`** over any commutative ring `R`:
all coefficients of `q^{3n+2}` in `ψ(q) ψ₆(q)` vanish identically. -/
theorem dissect_three_two_ramanujanPsi_mul_psi6 :
    dissect 3 2 (ramanujanPsi R * psi6 R) = 0 := by
  rw [ramanujanPsi_mul_psi6_eq_hecke R]
  have hneg_pow : ∀ (k : ℕ) (f : R⟦X⟧) (d : ℕ), ((-1 : R⟦X⟧) ^ k * f).coeff d = (-1 : R) ^ k * f.coeff d := by
    intro k f d
    have h1 : (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) := by rw [map_pow, map_neg, map_one]
    rw [h1, PowerSeries.coeff_C_mul]
  have htwo_mul : ∀ (f : R⟦X⟧) (d : ℕ), ((2 : R⟦X⟧) * f).coeff d = 2 * f.coeff d := by
    intro f d
    have h2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat (PowerSeries.C (R := R)) 2).symm
    rw [h2, PowerSeries.coeff_C_mul]
  ext n
  rw [coeff_dissect, map_zero, coeff_psSum, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [heckeSPoly_eq_sum, mul_add, mul_assoc ((-1 : R⟦X⟧) ^ r), ← pow_add,
    show 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 by ring, map_add, hneg_pow,
    PowerSeries.coeff_X_pow, ite_eq_right (by omega : 3 * n + 2 ≠ 3 * (r * r + r) + 1), mul_zero,
    zero_add]
  rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
      (2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
      2 * ∑ j ∈ Finset.range r,
        (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) by
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
        (2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
        2 * (((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1)) *
          ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
    have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
    have hpow : 2 * r * r + 3 * r + 1 + (r * r - (j + 1) * (j + 1)) =
        3 * (r * r + r) + 1 - (j + 1) * (j + 1) := by
      have : 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 := by ring
      omega
    calc (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
          ((-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1)))
        = ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ (j + 1)) *
            ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) := by ring
      _ = (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) := by
            rw [← pow_add, ← pow_add, hpow, show r + (j + 1) = r + j + 1 by omega]]
  rw [htwo_mul, map_sum]
  convert mul_zero (2 : R)
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
  have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
  have hmod : ((j + 1) * (j + 1)) % 3 = 0 ∨ ((j + 1) * (j + 1)) % 3 = 1 := by
    have hm : (j + 1) % 3 = 0 ∨ (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · left; rw [Nat.mul_mod, hm]
    · right; rw [Nat.mul_mod, hm]
    · right; rw [Nat.mul_mod, hm]
  rw [hneg_pow, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- **Exact `q^{3n+1}` 3-Dissection Identity for `ψ(q) ψ₆(q)`** over any commutative ring `R`:
$$q \cdot \operatorname{dissect}_{3,1}\bigl(\psi(q)\,\psi_6(q)\bigr)
  = q\,\psi(q^3)\,\phi_6(q^3) - \psi(q^3)\,\psi_6(q^3).$$
Proved purely algebraically by grouping `r = 3a, 3a+1, 3a+2` in the Hecke double sums of `ψ₆` and `φ₆`. -/
theorem X_mul_dissect_three_one_ramanujanPsi_mul_psi6 :
    (X : R⟦X⟧) * dissect 3 1 (ramanujanPsi R * psi6 R) =
      X * (ramanujanPsi R * phi6 R).expand 3 (by decide) -
        (ramanujanPsi R * psi6 R).expand 3 (by decide) := by
  let T : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r
  let U : ℕ → R⟦X⟧ := fun a ↦
    (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
      heckeSPoly (X : R⟦X⟧) a
  have hT_ord : ∀ r d, d < r → (T r).coeff d = 0 := by
    intro r d hd
    dsimp only [T]
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r =
        ((-1 : R⟦X⟧) ^ r * heckeSPoly (X : R⟦X⟧) r) * X ^ (2 * r * r + 3 * r + 1) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hU_ord : ∀ a d, d < a → (U a).coeff d = 0 := by
    intro a d hd
    dsimp only [U]
    have hre : (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
          heckeSPoly (X : R⟦X⟧) a =
        ((-1 : R⟦X⟧) ^ a * (1 + X ^ (4 * a + 2)) * heckeSPoly (X : R⟦X⟧) a) *
          X ^ (2 * a * a + a) := by
      have hexp : (X : R⟦X⟧) ^ (2 * a * a + 5 * a + 2) = X ^ (4 * a + 2) * X ^ (2 * a * a + a) := by
        rw [← pow_add]; congr 1; ring
      rw [hexp]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hgroup : ∀ a : ℕ,
      (X : R⟦X⟧) * (dissect 3 1 (T (3 * a)) + dissect 3 1 (T (3 * a + 1)) +
        dissect 3 1 (T (3 * a + 2))) =
      X * (U a).expand 3 (by decide) - (T a).expand 3 (by decide) := by
    intro a
    dsimp only [T, U]
    rw [dissect_three_one_heckePsi6Term R (3 * a),
      dissect_three_one_heckePsi6Term R (3 * a + 1),
      dissect_three_one_heckePsi6Term R (3 * a + 2)]
    have hd0 : (3 * a) / 3 = a := by omega
    have hd1 : (3 * a + 1) / 3 = a := by omega
    have hd2 : (3 * a + 2) / 3 = a := by omega
    have hs0 : (-1 : R⟦X⟧) ^ (3 * a) = (-1 : R⟦X⟧) ^ a := by
      rw [show 3 * a = a + 2 * a by ring, pow_add, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring,
        one_pow, mul_one]
    have hs1 : (-1 : R⟦X⟧) ^ (3 * a + 1) = -(-1 : R⟦X⟧) ^ a := by
      rw [pow_succ, hs0]; ring
    have hs2 : (-1 : R⟦X⟧) ^ (3 * a + 2) = (-1 : R⟦X⟧) ^ a := by
      rw [pow_succ, hs1]; ring
    rw [hd0, hd1, hd2, hs0, hs1, hs2]
    have hRHS_expand :
        (X : R⟦X⟧) * (((-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) -
          (((-1 : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (2 * a * a + 3 * a + 1) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
        (-1 : R⟦X⟧) ^ a * (X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + a)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + a) - 3 * (m + 1) * (m + 1))) +
          X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2) - 3 * (m + 1) * (m + 1))) -
          ((X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1) - 3 * (m + 1) * (m + 1)))) := by
      have hterm_exp : ∀ (E : ℕ),
          (((X : R⟦X⟧) ^ E * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
            (X : R⟦X⟧) ^ (3 * (E + a * a)) +
              2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
                (X : R⟦X⟧) ^ (3 * (E + a * a) - 3 * (m + 1) * (m + 1)) := by
        intro E
        rw [heckeSPoly_eq_sum, mul_add, ← pow_add, map_add, map_pow, PowerSeries.expand_X,
          ← pow_mul]
        congr 1
        rw [show (X : R⟦X⟧) ^ E * (2 * ∑ m ∈ Finset.range a,
              (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (a * a - (m + 1) * (m + 1))) =
            2 * ∑ m ∈ Finset.range a,
              (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (E + a * a - (m + 1) * (m + 1)) by
          rw [show (X : R⟦X⟧) ^ E * (2 * ∑ m ∈ Finset.range a,
                (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (a * a - (m + 1) * (m + 1))) =
              2 * ((X : R⟦X⟧) ^ E * ∑ m ∈ Finset.range a,
                (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (a * a - (m + 1) * (m + 1))) by ring]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hle : m + 1 ≤ a := Finset.mem_range.mp hm
          have hsq : (m + 1) * (m + 1) ≤ a * a := Nat.mul_le_mul hle hle
          rw [mul_left_comm, ← pow_add, show E + (a * a - (m + 1) * (m + 1)) =
            E + a * a - (m + 1) * (m + 1) by omega]]
        rw [map_mul, map_ofNat, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hle : m + 1 ≤ a := Finset.mem_range.mp hm
        have hsq : (m + 1) * (m + 1) ≤ a * a := Nat.mul_le_mul hle hle
        rw [map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
          show 3 * (E + a * a - (m + 1) * (m + 1)) =
            3 * (E + a * a) - 3 * (m + 1) * (m + 1) by
              have : 3 * (m + 1) * (m + 1) = 3 * ((m + 1) * (m + 1)) := by ring
              omega]
      have hL1 : (((-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
          (-1 : R⟦X⟧) ^ a * (((X : R⟦X⟧) ^ (2 * a * a + a) * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide) +
            ((X : R⟦X⟧) ^ (2 * a * a + 5 * a + 2) * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) := by
        rw [show (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
              heckeSPoly (X : R⟦X⟧) a =
            (-1 : R⟦X⟧) ^ a * ((X ^ (2 * a * a + a) * heckeSPoly X a) +
              (X ^ (2 * a * a + 5 * a + 2) * heckeSPoly X a)) by ring,
          map_mul, map_pow, map_neg, map_one, map_add]
      have hL2 : (((-1 : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (2 * a * a + 3 * a + 1) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
          (-1 : R⟦X⟧) ^ a * (((X : R⟦X⟧) ^ (2 * a * a + 3 * a + 1) * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) := by
        rw [mul_assoc, map_mul, map_pow, map_neg, map_one]
      rw [hL1, hL2, hterm_exp (2 * a * a + a), hterm_exp (2 * a * a + 5 * a + 2),
        hterm_exp (2 * a * a + 3 * a + 1)]
      have he1 : 2 * a * a + a + a * a = 3 * a * a + a := by ring
      have he2 : 2 * a * a + 5 * a + 2 + a * a = 3 * a * a + 5 * a + 2 := by ring
      have he3 : 2 * a * a + 3 * a + 1 + a * a = 3 * a * a + 3 * a + 1 := by ring
      rw [he1, he2, he3]
      ring
    rw [hRHS_expand]
    have h0_eq : 3 * a * (3 * a) + 3 * a = 3 * (3 * a * a + a) := by ring
    have h1_eq : (3 * a + 1) * (3 * a + 1) + (3 * a + 1) + 1 = 3 * (3 * a * a + 3 * a + 1) := by ring
    have h2_eq : (3 * a + 2) * (3 * a + 2) + (3 * a + 2) = 3 * (3 * a * a + 5 * a + 2) := by ring
    have hmid_X : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1)) +
        2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
          (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) =
        (X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1)) +
          2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
            (X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1) - 3 * (m + 1) * (m + 1)) := by
      rw [mul_add, ← pow_succ', h1_eq]
      congr 1
      rw [show (X : R⟦X⟧) * (2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
            (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) =
          2 * ((X : R⟦X⟧) * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
            (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) by ring]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m + 1 ≤ a := Finset.mem_range.mp hm
      have hsq : 3 * (m + 1) * (m + 1) ≤ (3 * a + 1) * (3 * a + 1) + (3 * a + 1) := by nlinarith
      rw [mul_left_comm, ← pow_succ']
      congr 2; omega
    rw [h0_eq, h2_eq]
    calc (X : R⟦X⟧) * ((-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (3 * (3 * a * a + a)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + a) - 3 * (m + 1) * (m + 1))) +
          -(-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) +
          (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2) - 3 * (m + 1) * (m + 1))))
        = (-1 : R⟦X⟧) ^ a * (X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + a)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + a) - 3 * (m + 1) * (m + 1))) +
          X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2) - 3 * (m + 1) * (m + 1))) -
          X * ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1)))) := by ring
      _ = _ := by rw [hmid_X]
  have hsum3 : ∀ (M : ℕ) (f : ℕ → R⟦X⟧),
      ∑ r ∈ Finset.range (3 * M), f r =
        ∑ a ∈ Finset.range M, (f (3 * a) + f (3 * a + 1) + f (3 * a + 2)) := by
    intro M f
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring
  ext d
  set M := d + 1
  have hLHS : ((X : R⟦X⟧) * dissect 3 1 (ramanujanPsi R * psi6 R)).coeff d =
      ((X : R⟦X⟧) * ∑ a ∈ Finset.range M,
        (dissect 3 1 (T (3 * a)) + dissect 3 1 (T (3 * a + 1)) + dissect 3 1 (T (3 * a + 2)))).coeff d := by
    rw [← hsum3 M (fun r ↦ dissect 3 1 (T r)), ← dissect_sum, ramanujanPsi_mul_psi6_eq_hecke R]
    cases d with
    | zero => simp
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_dissect, coeff_dissect]
      have hN : 3 * d' + 1 < 3 * (d' + 1 + 1) := by omega
      exact coeff_psSum_eq_sum hT_ord hN
  have hRHS : ((X : R⟦X⟧) * (ramanujanPsi R * phi6 R).expand 3 (by decide) -
      (ramanujanPsi R * psi6 R).expand 3 (by decide)).coeff d =
      (∑ a ∈ Finset.range M, ((X : R⟦X⟧) * (U a).expand 3 (by decide) - (T a).expand 3 (by decide))).coeff d := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, ← map_sum, map_sub, map_sub]
    congr 1
    · rw [ramanujanPsi_mul_phi6_eq_hecke_S R]
      cases d with
      | zero => simp
      | succ d' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        by_cases h3 : 3 ∣ d'
        · obtain ⟨k, rfl⟩ := h3
          rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
          exact coeff_psSum_eq_sum hU_ord (by omega)
        · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
            PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    · rw [ramanujanPsi_mul_psi6_eq_hecke R]
      by_cases h3 : 3 ∣ d
      · obtain ⟨k, rfl⟩ := h3
        rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
        exact coeff_psSum_eq_sum hT_ord (by omega)
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
          PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  rw [hLHS, hRHS, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ hgroup a

theorem expand_expand_eq {R : Type*} [CommRing R] (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (f : R⟦X⟧) :
    (f.expand m hm).expand n hn = f.expand (m * n) (mul_ne_zero hm hn) := by
  ext d
  by_cases hmn : m * n ∣ d
  · obtain ⟨k, rfl⟩ := hmn
    rw [PowerSeries.coeff_expand_mul, show m * n * k = n * (m * k) by ring,
      PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (m * n) (mul_ne_zero hm hn) f hmn]
    by_cases hn' : n ∣ d
    · obtain ⟨t, rfl⟩ := hn'
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_of_not_dvd m hm f]
      intro ⟨k, hk⟩
      exact hmn ⟨k, by rw [hk]; ring⟩
    · exact PowerSeries.coeff_expand_of_not_dvd n hn _ hn'

/-- **Complete Algebraic Reduction of `LN_p013_mt6_05`** over any commutative ring `R`:
using the 3-dissection of `ψ(q)` (`ramanujanPsi_dissect_three`) and the Hecke-sum 3-dissection of
`ψ(q) ψ₆(q)` (`dissect_three_two_ramanujanPsi_mul_psi6`, `X_mul_dissect_three_one_ramanujanPsi_mul_psi6`),
`LN_p013_mt6_05` is equivalent to the single `q^{3n}` Hecke-theta identity
`dissect 3 0 (ψ(q)) · dissect 3 1 (ψ(q) ψ₆(q)) - ψ(q³) · dissect 3 0 (ψ(q) ψ₆(q)) = ψ(q) · f(-q²)²`. -/
theorem LN_p013_mt6_05_iff_hecke_d0 :
    LN_p013_mt6_05_statement R ↔
      dissect 3 0 (ramanujanPsi R) * dissect 3 1 (ramanujanPsi R * psi6 R) -
        (ramanujanPsi R).expand 3 (by decide) * dissect 3 0 (ramanujanPsi R * psi6 R) =
      ramanujanPsi R * ((eulerProd R).expand 2 (by decide)) ^ 2 := by
  have hpsi_cc : (ramanujanPsi R).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ramanujanPsi]
    exact ite_eq_left ⟨0, rfl⟩
  have hpsi9_cc : ((ramanujanPsi R).expand 9 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, hpsi_cc]
  have hden_cc : (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)).constantCoeff = 1 := by
    rw [map_mul, hpsi_cc, hpsi9_cc, mul_one]
  have hpsi_split : ramanujanPsi R =
      (dissect 3 0 (ramanujanPsi R)).expand 3 (by decide) +
        X * (ramanujanPsi R).expand 9 (by decide) := ramanujanPsi_dissect_three R
  have hprod_split : ramanujanPsi R * psi6 R =
      (dissect 3 0 (ramanujanPsi R * psi6 R)).expand 3 (by decide) +
        X * (dissect 3 1 (ramanujanPsi R * psi6 R)).expand 3 (by decide) := by
    have hsum := sum_dissect_expand (m := 3) (by decide) (ramanujanPsi R * psi6 R)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      dissect_three_two_ramanujanPsi_mul_psi6 R, map_zero, mul_zero, add_zero, pow_zero, one_mul,
      pow_one] at hsum
    exact hsum
  have hd1_exp : (X : R⟦X⟧) ^ 3 * (dissect 3 1 (ramanujanPsi R * psi6 R)).expand 3 (by decide) =
      X ^ 3 * ((ramanujanPsi R).expand 9 (by decide) * (phi6 R).expand 9 (by decide)) -
        (ramanujanPsi R).expand 9 (by decide) * (psi6 R).expand 9 (by decide) := by
    have hex := congrArg (PowerSeries.expand 3 (by decide))
      (X_mul_dissect_three_one_ramanujanPsi_mul_psi6 R)
    simp only [map_mul, map_sub, PowerSeries.expand_X, expand_expand_eq] at hex
    exact hex
  have hLHS_id : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
      (X ^ 3 * (phi6 R).expand 9 (by decide) - X ^ 3 * psi6 R - (psi6 R).expand 9 (by decide)) =
      X ^ 3 * ((dissect 3 0 (ramanujanPsi R) * dissect 3 1 (ramanujanPsi R * psi6 R) -
        (ramanujanPsi R).expand 3 (by decide) * dissect 3 0 (ramanujanPsi R * psi6 R)).expand 3
          (by decide)) := by
    have hre : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
        (X ^ 3 * (phi6 R).expand 9 (by decide) - X ^ 3 * psi6 R - (psi6 R).expand 9 (by decide)) =
        ramanujanPsi R * (X ^ 3 * ((ramanujanPsi R).expand 9 (by decide) * (phi6 R).expand 9 (by decide)) -
          (ramanujanPsi R).expand 9 (by decide) * (psi6 R).expand 9 (by decide)) -
        X ^ 3 * (ramanujanPsi R).expand 9 (by decide) * (ramanujanPsi R * psi6 R) := by ring
    rw [hre, ← hd1_exp]
    conv_lhs => arg 2; arg 2; rw [hprod_split]
    conv_lhs => arg 1; arg 1; rw [hpsi_split]
    simp only [map_sub, map_mul, expand_expand_eq]
    ring
  have hRHS_id : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
      (X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2 *
        PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1)) =
      X ^ 3 * ((ramanujanPsi R * ((eulerProd R).expand 2 (by decide)) ^ 2).expand 3 (by decide)) := by
    have hcancel : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
        PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1 = 1 :=
      mul_invOfUnit_of_eq_one hden_cc
    calc _ = (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
              PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1) *
              (X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) *
                ((eulerProd R).expand 6 (by decide)) ^ 2)) := by ring
      _ = X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2) := by
            rw [hcancel, one_mul]
      _ = _ := by
            simp only [map_mul, map_pow, expand_expand_eq]
  unfold LN_p013_mt6_05_statement
  constructor
  · intro h
    have hm := congrArg (fun f ↦ ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) * f) h
    rw [hLHS_id, hRHS_id] at hm
    have h3 := X_pow_mul_left_cancel hm
    ext n
    have hn := congrArg (PowerSeries.coeff (3 * n)) h3
    simpa only [PowerSeries.coeff_expand_mul] using hn
  · intro h
    apply (isUnit_of_constantCoeff_eq_one hden_cc).mul_left_cancel
    rw [hLHS_id, hRHS_id, h]

/-- **Theta Product Prefactor Identity for `LN_p013_mt6_01` and `LN_p013_mt6_02`**:
`(-q; q²)²_∞ · φ(-q) · ψ(q²) = (q²; q²)²_∞`. -/
theorem ramanujanChi_sq_mul_negSubst_ramanujanPhi_mul_psi_expand_two :
    ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R) * (ramanujanPsi R).expand 2 (by decide) =
      ((eulerProd R).expand 2 (by decide)) ^ 2 := by
  have h1 := ramanujanChi_mul_eulerProd_eq_phiNeg_expand_two R
  have h2 := negSubst_ramanujanPhi_eq_prod R
  have h3 := ramanujanPsi_mul_qPochhammerInf R
  have hpsi2 : (ramanujanPsi R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) =
      eulerProdPow R 4 := by
    have hex := congrArg (PowerSeries.expand 2 (by decide)) h3
    have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    unfold eulerProdPow at hex ⊢
    rw [map_mul, expand_qPochhammerInf' 2 (by decide) hq2,
      expand_qPochhammerInf' 2 (by decide) hq2] at hex
    simpa [map_pow, ← pow_mul, mul_comm] using hex
  have he2 : (eulerProd R).expand 2 (by decide) = eulerProdPow R 2 := by
    rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 2 (by decide) PowerSeries.constantCoeff_X]
    simp
  have hsplit2 : eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 := by
    have hex := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_split_even_odd R)
    have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    rw [map_mul, he2] at hex
    unfold eulerProdPow at hex ⊢
    rw [expand_qPochhammerInf' 2 (by decide) hq2,
      expand_qPochhammerInf' 2 (by decide) hq2] at hex
    simpa [map_pow, ← pow_mul] using hex
  have hunit : IsUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))
  apply hunit.mul_right_cancel
  rw [he2]
  have hchi_sq : ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
    have hne : ramanujanChi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
      rw [← ramanujanChi_mul_negSubst R, negSubst_ramanujanChi R]
    calc ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R)
        = (ramanujanChi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) *
            (ramanujanChi R * eulerProd R) := by rw [h2]; ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
            rw [hne, h1]
  have hphi2 : (negSubst R (ramanujanPhi R)).expand 2 (by decide) =
      eulerProdPow R 2 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have hex := congrArg (PowerSeries.expand 2 (by decide)) h2
    have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    rw [map_mul, he2, expand_qPochhammerInf' 2 (by decide) hq2] at hex
    simpa [map_pow, ← pow_mul] using hex
  calc ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R) * (ramanujanPsi R).expand 2 (by decide) *
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)
      = (ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R)) *
          ((ramanujanPsi R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) := by ring
    _ = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (eulerProdPow R 2 *
          qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4))) * eulerProdPow R 4 := by
            rw [hchi_sq, hphi2, hpsi2]
    _ = eulerProdPow R 2 * (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4) *
          qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by ring
    _ = eulerProdPow R 2 ^ 2 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
            rw [← hsplit2]; ring

end HeckeDissections


end LostNotebook.MockTheta.SixthOrder
