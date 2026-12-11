/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrder.Helpers
public import LostNotebook.MockTheta.FifthOrder.Group0
public import LostNotebook.MockTheta.FifthOrder.Group1

/-!
# Fifth-Order `χ` Telescoping Identities and Last Letter p. 131 Slips

Formal proofs of `LN_p131_mt5_01`, `LN_p025_mt5_01`, and formal disproofs + corrected proofs
of Ramanujan's two Last Letter p. 131 sign slips (`LN_p131_mt5_02_slip`, `LN_p131_mt5_03_slip`).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.MockTheta

/-! ### Part 6: Unified Telescoping Proof of `LN_p131_mt5_01` and `LN_p025_mt5_01` -/

section ChiIdentities

variable (R : Type*) [CommRing R]

/-- Auxiliary series `K r = ∑_{n ≥ 0} X^{r*n} / (-X; X)_n` (exact for `r ≥ 1`). -/
private noncomputable def chiAuxK (r : ℕ) : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (r * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- Auxiliary finite sum `S m = ∑_{n=0}^m (-1)^n X^{n²} (X²; X²)_m / (X²; X²)_{m-n}`. -/
private noncomputable def chiAuxS (m : ℕ) : R⟦X⟧ :=
  ∑ n ∈ Finset.range (m + 1),
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1

private lemma chiAuxK_step_tele (n : ℕ) :
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1 =
    (X : R⟦X⟧) ^ (n + 1) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1 := by
  have hcc1 : (qPochhammer (-X : R⟦X⟧) X (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (n + 1)
  have hcc0 : (qPochhammer (-X : R⟦X⟧) X n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  apply (isUnit_of_constantCoeff_eq_one hcc1).mul_left_cancel
  have hsucc : qPochhammer (-X : R⟦X⟧) X (n + 1) =
      qPochhammer (-X : R⟦X⟧) X n * (1 + (X : R⟦X⟧) ^ (n + 1)) := by
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, pow_succ']
  rw [mul_sub, mul_invOfUnit_of_eq_one hcc1, mul_left_comm, mul_invOfUnit_of_eq_one hcc1, mul_one]
  calc qPochhammer (-X : R⟦X⟧) X (n + 1) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 - 1
      = (qPochhammer (-X : R⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) *
          (1 + (X : R⟦X⟧) ^ (n + 1)) - 1 := by rw [hsucc]; ring
    _ = (X : R⟦X⟧) ^ (n + 1) := by rw [mul_invOfUnit_of_eq_one hcc0]; ring

private lemma chiAuxK_one :
    chiAuxK R 1 = 2 - qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  rw [chiAuxK, psSum_succ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by simp; omega))]
  simp only [pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, one_mul]
  suffices htail : psSum (fun n ↦ (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) =
      1 - qPochhammerInf (X : R⟦X⟧) (X ^ 2) by
    linear_combination htail
  have hcongr : psSum (fun n ↦ (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) :=
    psSum_congr fun n ↦ (chiAuxK_step_tele R n).symm
  rw [hcongr]
  ext d
  rw [coeff_psSum]
  let g : ℕ → R⟦X⟧ := fun k ↦ PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k) 1
  have htele : ∑ n ∈ Finset.range (d + 1), (g n - g (n + 1)) = g 0 - g (d + 1) := by
    induction (d + 1) with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  change (∑ n ∈ Finset.range (d + 1), (g n - g (n + 1))).coeff d =
    (1 - qPochhammerInf (X : R⟦X⟧) (X ^ 2)).coeff d
  rw [htele, map_sub, map_sub]
  have hg0 : g 0 = 1 := by simp [g, invOfUnit_one_eq_one]
  rw [hg0]
  congr 1
  -- Show `(g (d + 1)).coeff d = (qPochhammerInf X (X^2)).coeff d`
  have hmul : (qPochhammerInf (-X : R⟦X⟧) X * (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2))).coeff d = 0 := by
    have h1 : ∀ j ≤ d, (qPochhammerInf (-X : R⟦X⟧) X * g (d + 1)).coeff j = (1 : R⟦X⟧).coeff j := by
      intro j hj
      have hpeq : ∀ s ≤ j, (qPochhammerInf (-X : R⟦X⟧) X).coeff s =
          (qPochhammer (-X : R⟦X⟧) X (d + 1)).coeff s :=
        fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm
      rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
        mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnegX (d + 1))]
    rw [mul_sub, map_sub, h1 d le_rfl, mul_comm (qPochhammerInf (-X : R⟦X⟧) X),
      euler_odd_distinct R, sub_self]
  have hdiff_zero : ∀ j ≤ d, (qPochhammerInf (-X : R⟦X⟧) X * (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2))).coeff j = 0 := by
    intro j hj
    have h1 : ∀ s ≤ j, (qPochhammerInf (-X : R⟦X⟧) X * g (d + 1)).coeff s = (1 : R⟦X⟧).coeff s := by
      intro s hs
      have hpeq : ∀ t ≤ s, (qPochhammerInf (-X : R⟦X⟧) X).coeff t =
          (qPochhammer (-X : R⟦X⟧) X (d + 1)).coeff t :=
        fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm
      rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
        mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnegX (d + 1))]
    rw [mul_sub, map_sub, h1 j le_rfl, mul_comm (qPochhammerInf (-X : R⟦X⟧) X),
      euler_odd_distinct R, sub_self]
  have h0 : (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2)).coeff d = 0 := by
    have hre : g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          (qPochhammerInf (-X : R⟦X⟧) X * (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2))) := by
      rw [← mul_assoc, euler_odd_distinct R, one_mul]
    rw [hre]
    exact coeff_mul_eq_zero_of_right_forall_le hdiff_zero
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

private lemma chiAuxK_succ {r : ℕ} (hr : 1 ≤ r) :
    chiAuxK R (r + 1) = 2 - (1 - (X : R⟦X⟧) ^ r) * chiAuxK R r := by
  have hord_r : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ (r * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  have hord_r1 : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ ((r + 1) * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  have hK_r1 : chiAuxK R (r + 1) = 1 + psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
      (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1)) := by
    rw [chiAuxK, psSum_succ hord_r1]
    simp only [Nat.mul_zero, pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, one_mul]
    congr 1
    refine psSum_congr fun n ↦ ?_
    rw [chiAuxK_step_tele R n, ← mul_assoc, ← pow_add, show r * (n + 1) + (n + 1) = (r + 1) * (n + 1) by ring]
  have hK_r : chiAuxK R r = 1 + psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) := by
    rw [chiAuxK, psSum_succ hord_r]
    simp only [Nat.mul_zero, pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, one_mul]
  have hpart1 : psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) =
      (X : R⟦X⟧) ^ r * chiAuxK R r := by
    rw [chiAuxK, ← psSum_mul_left ((X : R⟦X⟧) ^ r) hord_r]
    refine psSum_congr fun n ↦ ?_
    rw [← mul_assoc, ← pow_add, show r + r * n = r * (n + 1) by ring]
  have hsplit : psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
        (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1)) =
      (X : R⟦X⟧) ^ r * chiAuxK R r - (chiAuxK R r - 1) := by
    have hsub : psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1)) =
        psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) -
          psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) := by
      rw [← psSum_sub]; refine psSum_congr fun n ↦ by ring
    rw [hsub, hpart1]
    linear_combination hK_r
  rw [hK_r1, hsplit]; ring

private lemma chiAuxS_succ (m : ℕ) :
    chiAuxS R (m + 1) =
      (X : R⟦X⟧) ^ (2 * m + 2) +
        (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * chiAuxS R m := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hpoch_succ : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) := by
    rw [qPochhammer_succ, ← pow_succ', ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
  have hS1 : chiAuxS R (m + 1) =
      1 - (1 - (X : R⟦X⟧) ^ (2 * m + 2)) *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 := by
    unfold chiAuxS
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, Nat.mul_zero, one_mul,
      mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX2 (m + 1))]
    rw [Finset.mul_sum, add_comm]
    suffices hsum : ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ (k + 1) * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1 - (k + 1))) 1 =
        -(∑ k ∈ Finset.range (m + 1),
          (1 - (X : R⟦X⟧) ^ (2 * m + 2)) *
            ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1)) by
      linear_combination hsum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, hpoch_succ, pow_succ]; ring
  -- Telescoping sum: `∑_{k=0}^m (-1)^k X^{k^2} (1 - X^{2m+1} + X^{2k+1}) (X^2;X^2)_m / (X^2;X^2)_{m-k} = 1`
  have htele_sum :
      (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * chiAuxS R m +
        ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 = 1 := by
    unfold chiAuxS
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    let T : ℕ → R⟦X⟧ := fun k ↦
      (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1
    have hsplit : ∑ k ∈ Finset.range (m + 1),
        ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) * T k +
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1) =
        ∑ k ∈ Finset.range (m + 1), (T k - if k < m then T (k + 1) else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfactor : (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * T k +
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 =
          T k + (X : R⟦X⟧) ^ (2 * k + 1) * (1 - (X : R⟦X⟧) ^ (2 * (m - k))) * T k := by
        dsimp only [T]
        have h1 : (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) = (X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (k * k) := by
          rw [← pow_add]; congr 1; ring
        have h2 : (X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (2 * (m - k)) = (X : R⟦X⟧) ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1]; linear_combination h2 * ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1)
      rw [hfactor]
      by_cases hlt : k < m
      · rw [ite_eq_left hlt]
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        have hinv_cancel : (1 - (X : R⟦X⟧) ^ (2 * (m - k))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 =
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - (k + 1))) 1 := by
          rw [hsub]
          have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) ((m - (k + 1)) + 1)).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one hX2 _
          have hcc0 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - (k + 1))).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one hX2 _
          apply (isUnit_of_constantCoeff_eq_one hcc0).mul_left_cancel
          have hsucc : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) ((m - (k + 1)) + 1) =
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - (k + 1)) *
                (1 - (X : R⟦X⟧) ^ (2 * ((m - (k + 1)) + 1))) := by
            rw [qPochhammer_succ, ← pow_succ', ← pow_mul]
          rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc1, mul_invOfUnit_of_eq_one hcc0]
        dsimp only [T]
        have h1 : (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) = (X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (k * k) := by
          rw [← pow_add]; congr 1; ring
        rw [h1, pow_succ]
        calc (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 +
            (X : R⟦X⟧) ^ (2 * k + 1) * (1 - (X : R⟦X⟧) ^ (2 * (m - k))) *
              ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1)
            = (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 +
              (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (k * k)) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                ((1 - (X : R⟦X⟧) ^ (2 * (m - k))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1) := by ring
          _ = _ := by rw [hinv_cancel]; ring_nf
      · rw [ite_eq_right hlt, sub_zero]
        have hkm : m - k = 0 := by omega
        rw [hkm, Nat.mul_zero, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
    change ∑ k ∈ Finset.range (m + 1), _ = 1
    rw [hsplit, Finset.sum_sub_distrib,
      Finset.sum_range_succ (fun x ↦ if x < m then T (x + 1) else 0),
      ite_eq_right (lt_irrefl m), add_zero, Finset.sum_range_succ']
    have hshift : ∑ x ∈ Finset.range m, (if x < m then T (x + 1) else 0) =
        ∑ x ∈ Finset.range m, T (x + 1) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx)
    rw [hshift]
    have hT0 : T 0 = 1 := by
      simp [T, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX2 m)]
    rw [hT0]; ring
  rw [hS1]
  linear_combination -(1 - (X : R⟦X⟧) ^ (2 * m + 2)) * htele_sum

/-- Core inductive identity for `χ₀` and `χ₁`:
`2 * S m - K (2m + 1) = (X; X)_{2m} * (X; X²)_∞`. -/
private lemma two_mul_chiAuxS_sub_chiAuxK (m : ℕ) :
    2 * chiAuxS R m - chiAuxK R (2 * m + 1) =
      qPochhammer (X : R⟦X⟧) X (2 * m) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  induction m with
  | zero =>
    have hS0 : chiAuxS R 0 = 1 := by simp [chiAuxS, invOfUnit_one_eq_one]
    rw [hS0, Nat.mul_zero, zero_add, qPochhammer_zero, one_mul, chiAuxK_one R]
    ring
  | succ m ih =>
    have hK2 : chiAuxK R (2 * m + 2) = 2 - (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * chiAuxK R (2 * m + 1) :=
      chiAuxK_succ R (by omega)
    have hK3 : chiAuxK R (2 * m + 3) = 2 - (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * chiAuxK R (2 * m + 2) :=
      chiAuxK_succ R (by omega)
    have hpoch : qPochhammer (X : R⟦X⟧) X (2 * (m + 1)) =
        (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) *
          qPochhammer (X : R⟦X⟧) X (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, qPochhammer_succ, qPochhammer_succ,
        ← pow_succ', ← pow_succ']
      ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, hK3, hK2, chiAuxS_succ R m, hpoch]
    linear_combination (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * ih

/-- Unified master theorem for both `LN_p131_mt5_01` (`s = 0`) and `LN_p025_mt5_01` (`s = 1`):
for any `s : ℕ`,
`2 * ∑_{n ≥ 0} X^{2n² + 2sn} / (X; X²)_{n+s} - ∑_{n ≥ 0} X^n / ((X; X²)_{n+s} (-X; X)_n)
  = ∑_{m ≥ 0} (-1)^m X^{m² + 2sm} (X; X²)_m`. -/
private lemma chi_master_identity (s : ℕ) :
    2 * psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1) -
      psSum (fun n ↦ (X : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s) *
            qPochhammer (-X : R⟦X⟧) X n) 1) =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) m := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
  -- Express RHS as `psSum` of `(-1)^m X^{m^2 + 2sm} / (X^2; X^2)_m * (2 S_m - K_{2m+1})`!
  have hRHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) m) =
      2 * psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) -
        psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxK R (2 * m + 1)) := by
    rw [← psSum_mul_left _ (fun m d hd ↦ by
      rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m =
        (X : R⟦X⟧) ^ (m * m + 2 * s * m) * ((-1 : R⟦X⟧) ^ m * qPochhammer (X : R⟦X⟧) (X ^ 2) m) by ring]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      ← psSum_mul_left 2 (fun m d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m =
          (X : R⟦X⟧) ^ (m * m + 2 * s * m) * ((-1 : R⟦X⟧) ^ m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      ← psSum_sub]
    refine psSum_congr fun m ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * m) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) m * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m := by
      have h := qPochhammer_two_mul (X : R⟦X⟧) X m; rw [← sq] at h; exact h
    have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 m)
    have hid := two_mul_chiAuxS_sub_chiAuxK R m
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m)
        = (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            (qPochhammer (X : R⟦X⟧) (X ^ 2) m *
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1)) *
            qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by rw [hinv, mul_one]; ring
      _ = (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            (qPochhammer (X : R⟦X⟧) X (2 * m) * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) := by
            rw [hsplit]; ring
      _ = _ := by rw [← hid]; ring
  -- Part 1: evaluate the `chiAuxS` sum via `psSum_diagonal` + `euler_qBinom_alt`
  have hPart1 : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1) := by
    have hdiag_lhs : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) =
        psSum (fun m ↦ ∑ n ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ (m - n) * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + (m - n) * (m - n) +
              2 * (n + s) * (m - n)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1) := by
      refine psSum_congr fun m ↦ ?_
      unfold chiAuxS
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnle : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 m)
      have hsign : (-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ n = (-1 : R⟦X⟧) ^ (m - n) := by
        have hadd : m = (m - n) + n := (Nat.sub_add_cancel hnle).symm
        conv_lhs => rw [hadd]
        rw [pow_add, mul_assoc, ← pow_add, show n + n = 2 * n by ring, pow_mul, neg_one_sq,
          one_pow, mul_one]
      have hexp : m * m + 2 * s * m + n * n =
          2 * n * n + 2 * s * n + (m - n) * (m - n) + 2 * (n + s) * (m - n) := by
        zify [hnle]; ring
      calc (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1)
          = ((-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ n) *
              ((X : R⟦X⟧) ^ (m * m + 2 * s * m) * (X : R⟦X⟧) ^ (n * n)) *
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1 := by ring
        _ = _ := by rw [hsign, ← pow_add, hexp, hinv, mul_one]
    rw [hdiag_lhs, ← psSum_diagonal (F := fun j n ↦
        (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1) (fun j n d hd ↦ by
      rw [show (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1 =
        (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) * ((-1 : R⟦X⟧) ^ j *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1) by ring]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)), psSum_swap,
      ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    refine psSum_congr fun n ↦ ?_
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (n + s)
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1) =
        (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * (n + s) + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun j d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun j ↦ ?_
    have hexp : 2 * n * n + 2 * s * n + 2 * (j * (j - 1) / 2) + (2 * (n + s) + 1) * j =
        2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j := by
      have h2j : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
        cases j with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hj1 : j * (j - 1) + j = j * j := by
        cases j with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    calc (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1
        = (-1 : R⟦X⟧) ^ j * ((X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
            (((X : R⟦X⟧) ^ 2) ^ (j * (j - 1) / 2) * ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) ^ j)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1 := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc, hexp]
      _ = _ := by ring
  -- Part 2: evaluate the `chiAuxK` sum via `psSum_swap` + `euler_qBinom_alt`
  have hPart2 : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxK R (2 * m + 1)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun n ↦ (X : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s) *
            qPochhammer (-X : R⟦X⟧) X n) 1) := by
    have hopen : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxK R (2 * m + 1)) =
        psSum (fun m ↦ psSum (fun n ↦
          (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            ((X : R⟦X⟧) ^ ((2 * m + 1) * n) *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1))) := by
      refine psSum_congr fun m ↦ ?_
      rw [chiAuxK, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    rw [hopen, psSum_swap, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ hd)]
    refine psSum_congr fun n ↦ ?_
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX (n + s)
    have hcc2 : (qPochhammer (-X : R⟦X⟧) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX n
    rw [← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (n + s)
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ n *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1 *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1)) =
        ((X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * (n + s) + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun m ↦ ?_
    have hexp : m * m + 2 * s * m + (2 * m + 1) * n =
        n + 2 * (m * (m - 1) / 2) + (2 * (n + s) + 1) * m := by
      have h2m : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
        cases m with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hm1 : m * (m - 1) + m = m * m := by
        cases m with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    calc (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          ((X : R⟦X⟧) ^ ((2 * m + 1) * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1)
        = (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ (m * m + 2 * s * m) * (X : R⟦X⟧) ^ ((2 * m + 1) * n)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 := by ring
      _ = (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ n *
            (((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) ^ m)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 := by
          rw [← pow_add, hexp, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc]
      _ = _ := by ring
  rw [hRHS, hPart1, hPart2]; ring

/-- Catalog ID: LN_p131_mt5_01
Last Letter Book p. 131, line 2; Lost Notebook Book p. 25, lines 1–3 (over any `CommRing R`):
`φ₀(-q) + χ₀(q) = 2 F₀(q)`. -/
theorem LN_p131_mt5_01 :
    negSubst R (phi0_5 R) + chi0_5 R = 2 * F0_5 R := by
  have h := chi_master_identity R 0
  have hF0 : psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * 0 * n) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 0)) 1) = F0_5 R := by
    unfold F0_5; refine psSum_congr fun n ↦ by simp
  have hchi0 : psSum (fun n ↦ (X : R⟦X⟧) ^ n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 0) *
        qPochhammer (-X : R⟦X⟧) X n) 1) = chi0_5 R := by
    unfold chi0_5
    refine psSum_congr fun n ↦ by rw [Nat.add_zero, ← qPochhammer_chi0_denom]
  have hphi0 : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 0 * m) *
      qPochhammer (X : R⟦X⟧) (X ^ 2) m) = negSubst R (phi0_5 R) := by
    rw [phi0_5, negSubst_psSum]
    refine psSum_congr fun m ↦ ?_
    rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
      map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
    simp [neg_one_pow_mul_self]
  rw [hF0, hchi0, hphi0] at h
  linear_combination -h

/-- Catalog ID: LN_p025_mt5_01
Lost Notebook Book p. 25, lines 4–6 (division-free over any `CommRing R`):
`q χ₁(q) - φ₁(-q) = 2 q F₁(q)`. -/
theorem LN_p025_mt5_01 :
    X * chi1_5 R - negSubst R (phi1_5 R) = 2 * X * F1_5 R := by
  have h := congrArg (X * ·) (chi_master_identity R 1)
  have hF1 : psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * 1 * n) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) = F1_5 R := by
    unfold F1_5; refine psSum_congr fun n ↦ by congr 2
  have hchi1 : psSum (fun n ↦ (X : R⟦X⟧) ^ n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) *
        qPochhammer (-X : R⟦X⟧) X n) 1) = chi1_5 R := by
    unfold chi1_5
    refine psSum_congr fun n ↦ by rw [← qPochhammer_chi1_denom]
  have hphi1 : X * psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) *
      qPochhammer (X : R⟦X⟧) (X ^ 2) m) = -negSubst R (phi1_5 R) := by
    rw [phi1_5, negSubst_psSum, ← psSum_neg, ← psSum_mul_left X (fun m d hd ↦ by
      rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m =
        (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) * ((-1 : R⟦X⟧) ^ m * qPochhammer (X : R⟦X⟧) (X ^ 2) m) by ring]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    refine psSum_congr fun m ↦ ?_
    rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
      map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
    have hpar : -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1))) = (-1 : R⟦X⟧) ^ m := by
      rw [neg_one_pow_mul_self, pow_succ]; ring
    have hexp : (X : R⟦X⟧) * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) = (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) := by
      rw [← pow_succ']; congr 1; ring
    calc X * ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m)
        = (-1 : R⟦X⟧) ^ m * (X * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) m := by ring
      _ = _ := by rw [hexp, ← hpar]; ring
  rw [hF1, hchi1, hphi1] at h
  linear_combination -h

end ChiIdentities

/-! ### Part 7: Formal Disproofs and Corrected Forms of Both Last Letter p. 131 Slips
    (`LN_p131_mt5_02_slip`, `LN_p131_mt5_03_slip`) -/

section LastLetterSlips

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p131_mt5_02_slip
Exact degree-1 discrepancy of Ramanujan's Last Letter p. 131, lines 3–4 sign slip:
`(f₀(q) + 2 F₀(q²) - 2) - φ(-q) G(q)` has `q¹`-coefficient identically equal to `2` over any
commutative ring `R`. -/
theorem LN_p131_mt5_02_slip_coeff_one :
    ((f0_5 R + 2 * (F0_5 R).expand 2 (by decide) - 2) -
      negSubst R (ramanujanPhi R) * rogersG R).coeff 1 = 2 := by
  have hdiff : (f0_5 R + 2 * (F0_5 R).expand 2 (by decide) - 2) -
      negSubst R (ramanujanPhi R) * rogersG R =
      2 * (X * ((ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide))) := by
    have h1 := LN_p022_mt5_01 R
    have h2 := theta_T0 R
    linear_combination h1 + h2
  rw [hdiff, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    constantCoeff_ramanujanPsi, constantCoeff_rogersH, mul_one, mul_one]

/-- Catalog ID: LN_p131_mt5_02_slip
Formal disproof of Ramanujan's Last Letter p. 131, lines 3–4 sign slip over `ℤ`:
`f₀(q) + 2 F₀(q²) - 2 ≠ φ(-q) G(q)`. -/
theorem LN_p131_mt5_02_slip_disproof :
    f0_5 ℤ + 2 * (F0_5 ℤ).expand 2 (by decide) - 2 ≠
      negSubst ℤ (ramanujanPhi ℤ) * rogersG ℤ := by
  intro h
  have h1 := LN_p131_mt5_02_slip_coeff_one ℤ
  rw [h, sub_self, map_zero] at h1
  norm_num at h1

/-- Catalog ID: LN_p131_mt5_02_slip
Exact corrected form of Last Letter p. 131, lines 3–4 (replacing `q ↦ -q` in `LN_p022_mt5_01`):
`f₀(-q) + 2 F₀(q²) - 2 = φ(-q) G(q)` over any commutative ring `R`. -/
theorem LN_p131_mt5_02_corrected :
    negSubst R (f0_5 R) + 2 * (F0_5 R).expand 2 (by decide) - 2 =
      negSubst R (ramanujanPhi R) * rogersG R := by
  have h := congrArg (negSubst R) (LN_p022_mt5_01 R)
  rw [map_add, map_mul, map_sub, map_one, map_ofNat, map_mul, negSubst_negSubst,
    negSubst_expand_even R (by decide) ⟨1, rfl⟩] at h
  linear_combination h

/-- Catalog ID: LN_p131_mt5_03_slip
Exact degree-1 discrepancy of Ramanujan's companion Last Letter p. 131, lines 3–4 sign slip:
`(φ₀(-q²) + ψ₀(q)) - φ(-q) G(q)` has `q¹`-coefficient identically equal to `2` over any
commutative ring `R`. -/
theorem LN_p131_mt5_03_slip_coeff_one :
    (((negSubst R (phi0_5 R)).expand 2 (by decide) + psi0_5 R) -
      negSubst R (ramanujanPhi R) * rogersG R).coeff 1 = 2 := by
  have hdiff : ((negSubst R (phi0_5 R)).expand 2 (by decide) + psi0_5 R) -
      negSubst R (ramanujanPhi R) * rogersG R =
      2 * (X * ((ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide))) := by
    have h1 := LN_p022_mt5_01_psi0 R
    have h2 := theta_T0 R
    linear_combination h1 + h2
  rw [hdiff, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    constantCoeff_ramanujanPsi, constantCoeff_rogersH, mul_one, mul_one]

/-- Catalog ID: LN_p131_mt5_03_slip
Formal disproof of Ramanujan's companion Last Letter p. 131, lines 3–4 sign slip over `ℤ`:
`φ₀(-q²) + ψ₀(q) ≠ φ(-q) G(q)`. -/
theorem LN_p131_mt5_03_slip_disproof :
    (negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) + psi0_5 ℤ ≠
      negSubst ℤ (ramanujanPhi ℤ) * rogersG ℤ := by
  intro h
  have h1 := LN_p131_mt5_03_slip_coeff_one ℤ
  rw [h, sub_self, map_zero] at h1
  norm_num at h1

/-- Catalog ID: LN_p131_mt5_03_slip
Exact corrected form of Last Letter p. 131, lines 3–4 (replacing `q ↦ -q` in `LN_p022_mt5_01_psi0`):
`φ₀(-q²) + ψ₀(-q) = φ(-q) G(q)` over any commutative ring `R`. -/
theorem LN_p131_mt5_03_corrected :
    (negSubst R (phi0_5 R)).expand 2 (by decide) + negSubst R (psi0_5 R) =
      negSubst R (ramanujanPhi R) * rogersG R := by
  have h := congrArg (negSubst R) (LN_p022_mt5_01_psi0 R)
  rw [map_add, map_mul, negSubst_negSubst, negSubst_expand_even R (by decide) ⟨1, rfl⟩] at h
  exact h

end LastLetterSlips


end LostNotebook.MockTheta
