/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrder.Helpers
public import LostNotebook.MockTheta.FifthOrder.Group0

/-!
# Bilateral Euler Swaps and Fifth-Order Group 0 / Group 1 Linear Identities

Formal proofs of `LN_p022_mt5_01`, `LN_p022_mt5_04`, `LN_p131_mt5_04`, `LN_p022_mt5_05`,
and `LN_p022_mt5_03`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.MockTheta

/-! ### Part 5: Bilateral Euler Swaps and Group 0 / Group 1 Linear Identities
    (`LN_p022_mt5_01`, `LN_p131_mt5_04`, `LN_p022_mt5_03`, `LN_p022_mt5_04`, `LN_p022_mt5_05`) -/

section BilateralGroupIdentities

variable (R : Type*) [CommRing R]

private lemma psBilateralSum_swap {F : ℤ → ℕ → R⟦X⟧} :
    psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := by
  unfold psBilateralSum
  rw [psSum_swap (F := fun n k ↦ F (n : ℤ) k),
    psSum_swap (F := fun n k ↦ F (-(n + 1 : ℤ)) k), ← psSum_add]

private lemma ramanujanPhi_expand_two_bilat :
    (ramanujanPhi R).expand 2 (by decide) =
      psBilateralSum fun m ↦ (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs)) := by
  rw [ramanujanPhi_eq_psBilateralSum R, psBilateralSum, psBilateralSum, map_add,
    expand_psSum (by decide) (fun n d hd ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        simp only [Int.natAbs_natCast] at h; nlinarith)]),
    expand_psSum (by decide) (fun m d hd ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        have : (-(m + 1 : ℤ)).natAbs = m + 1 := by omega
        nlinarith)])]
  congr 1 <;> refine psSum_congr fun n ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul]

private lemma ramanujanPsi_eq_psSum_triNat :
    ramanujanPsi R = psSum fun n ↦ (X : R⟦X⟧) ^ triNat n := by
  classical
  ext d
  rw [coeff_ramanujanPsi, coeff_psSum, map_sum]
  simp_rw [PowerSeries.coeff_X_pow]
  by_cases hex : ∃ k : ℕ, triNat k = d
  · rw [ite_eq_left hex]
    obtain ⟨k, rfl⟩ := hex
    have hkle : k ≤ triNat k := by have := two_mul_triNat k; nlinarith
    rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hne; rw [ite_eq_right (fun h ↦ hne (triNat_injective h.symm))]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hex]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hex ⟨n, h.symm⟩)]

private lemma two_mul_X_mul_ramanujanPsi_expand_two_bilat :
    2 * X * (ramanujanPsi R).expand 2 (by decide) =
      psBilateralSum fun m ↦ (X : R⟦X⟧) ^ (2 * triInt m + 1) := by
  rw [ramanujanPsi_eq_psSum_triNat R, expand_psSum (by decide) (fun n d hd ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)]),
    mul_assoc, ← psSum_mul_left X (fun n d hd ↦ by
      rw [map_pow, PowerSeries.expand_X, ← pow_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)])]
  unfold psBilateralSum
  have h1 : psSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * triInt (n : ℤ) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 2 (by decide)) :=
    psSum_congr fun n ↦ by
      rw [triInt_ofNat, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  have h2 : psSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ (2 * triInt (-(m + 1 : ℤ)) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 2 (by decide)) :=
    psSum_congr fun m ↦ by
      rw [triInt_neg_succ, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  rw [h1, h2, two_mul]

private lemma two_mul_X_mul_ramanujanPsi_expand_four_bilat :
    2 * X * (ramanujanPsi R).expand 4 (by decide) =
      psBilateralSum fun m ↦ (X : R⟦X⟧) ^ (4 * triInt m + 1) := by
  rw [ramanujanPsi_eq_psSum_triNat R, expand_psSum (by decide) (fun n d hd ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)]),
    mul_assoc, ← psSum_mul_left X (fun n d hd ↦ by
      rw [map_pow, PowerSeries.expand_X, ← pow_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)])]
  unfold psBilateralSum
  have h1 : psSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (4 * triInt (n : ℤ) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 4 (by decide)) :=
    psSum_congr fun n ↦ by
      rw [triInt_ofNat, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  have h2 : psSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ (4 * triInt (-(m + 1 : ℤ)) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 4 (by decide)) :=
    psSum_congr fun m ↦ by
      rw [triInt_neg_succ, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  rw [h1, h2, two_mul]

private lemma natAbs_le_two_triInt_add_one (m : ℤ) : m.natAbs ≤ 2 * triInt m + 1 := by
  have h := two_mul_triInt m
  zify
  rcases abs_cases m with ⟨hm, _⟩ | ⟨hm, _⟩ <;> nlinarith

/-- Nonnegative quadratic exponent `n² + n*k + k(k+1)/2 ∈ ℕ` for `n : ℤ, k : ℕ`. -/
private def bilatExp1 (n : ℤ) (k : ℕ) : ℕ :=
  (n * n + n * (k : ℤ) + (triNat k : ℤ)).toNat

private lemma bilatExp1_cast (n : ℤ) (k : ℕ) :
    (bilatExp1 n k : ℤ) = n * n + n * (k : ℤ) + (triNat k : ℤ) := by
  apply Int.toNat_of_nonneg
  have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_triNat k
  have hnn : 0 ≤ (2 * n + (k : ℤ)) ^ 2 + (k : ℤ) ^ 2 + 2 * (k : ℤ) := by positivity
  nlinarith

private lemma bilatExp1_ge (n : ℤ) (k : ℕ) :
    n.natAbs ≤ bilatExp1 n k ∧ k ≤ bilatExp1 n k := by
  have hc := bilatExp1_cast n k
  have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_triNat k
  constructor
  · have hquad : (2 : ℤ) * (bilatExp1 n k : ℤ) =
        n * n + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) := by nlinarith
    have hnn : 0 ≤ (n + (k : ℤ)) * (n + (k : ℤ)) := mul_self_nonneg _
    have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
      rcases Int.natAbs_eq n with h | h <;> nlinarith
    have hbound : 2 * (n.natAbs : ℤ) ≤ n * n + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) := by
      rcases le_or_gt (n.natAbs : ℤ) 1 with hle | hgt
      · have h01 : n = 0 ∨ n = 1 ∨ n = -1 := by omega
        rcases h01 with rfl | rfl | rfl <;> nlinarith
      · nlinarith
    omega
  · have h4 : (4 : ℤ) * ((bilatExp1 n k : ℤ) - (k : ℤ)) =
        (2 * n + (k : ℤ)) * (2 * n + (k : ℤ)) + (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) := by nlinarith
    have hnn : 0 ≤ (2 * n + (k : ℤ)) * (2 * n + (k : ℤ)) + (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) := by
      cases k with
      | zero => simp; exact mul_self_nonneg (2 * n)
      | succ k' =>
        cases k' with
        | zero =>
          have hne : 2 * n + 1 ≠ 0 := by omega
          have hge1 : 1 ≤ (2 * n + 1) * (2 * n + 1) := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          push_cast
          nlinarith
        | succ k'' =>
          have hsq := mul_self_nonneg (2 * n + ((k'' + 2 : ℕ) : ℤ))
          have hkk : 0 ≤ ((k'' + 2 : ℕ) : ℤ) * ((k'' + 2 : ℕ) : ℤ) - 2 * ((k'' + 2 : ℕ) : ℤ) := by
            push_cast; nlinarith
          nlinarith
    omega

/-- Negative-half induction for `f₀ + 2 ψ₀`:
`∑_{k ≥ 0} X^{m² - m k + k(k+1)/2} / (X; X)_k = 2 X^{m(m+1)/2} (-X; X)_{m-1} (-X; X)_∞` (`m ≥ 1`). -/
private lemma bilat1_neg_half (m : ℕ) :
    psSum (fun k ↦ (X : R⟦X⟧) ^ bilatExp1 (-(m + 1 : ℤ)) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) =
      2 * (X : R⟦X⟧) ^ triNat (m + 1) * qPochhammer (-X : R⟦X⟧) X m *
        qPochhammerInf (-X : R⟦X⟧) X := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  let L : ℕ → R⟦X⟧ := fun r ↦
    psSum fun k ↦ (X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) k *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
  have hL0 : L 0 = qPochhammerInf (-X : R⟦X⟧) X := by
    dsimp only [L]
    rw [← euler_qBinom_alt hX hnegX]
    refine psSum_congr fun k ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ k * (-X : R⟦X⟧) ^ k = (X : R⟦X⟧) ^ k := by
      rw [show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul]
    have hexp : bilatExp1 0 k = triNat k := by
      have hc := bilatExp1_cast 0 k; omega
    have htri : k * (k - 1) / 2 + k = triNat k := by
      have h1 := two_mul_triNat k
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      cases k with
      | zero => rfl
      | succ t => simp only [Nat.add_sub_cancel] at h2k ⊢; nlinarith
    rw [show -((0 : ℕ) : ℤ) = 0 by simp, hexp]
    calc (X : R⟦X⟧) ^ triNat k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
        = ((X : R⟦X⟧) ^ (k * (k - 1) / 2) * (X : R⟦X⟧) ^ k) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by rw [← pow_add, htri]
      _ = _ := by rw [← hsign]; ring
  have hstep : ∀ r : ℕ, L (r + 1) = (X : R⟦X⟧) ^ (r + 1) * (1 + (X : R⟦X⟧) ^ r) * L r := by
    intro r
    have hord_r : ∀ k d, d < k →
        ((X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1).coeff d = 0 :=
      fun k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge (-(r : ℤ)) k).2)
    have hord_1 : ∀ k d, d < k →
        ((1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)).coeff d = 0 := by
      intro k d hd
      have hre : (1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) =
          (X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
            ((1 - (X : R⟦X⟧) ^ k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) := by ring
      rw [hre]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge (-((r + 1 : ℕ) : ℤ)) k).2)
    have hsplit : L (r + 1) =
        psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) +
        psSum (fun k ↦ (X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) := by
      dsimp only [L]; rw [← psSum_add]
      refine psSum_congr fun k ↦ by ring
    have hpart1 : psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) = (X : R⟦X⟧) ^ (r + 1) * L r := by
      rw [psSum_succ hord_1, pow_zero, sub_self, zero_mul, zero_add]
      dsimp only [L]
      rw [← psSum_mul_left ((X : R⟦X⟧) ^ (r + 1)) hord_r]
      refine psSum_congr fun j ↦ ?_
      have hinv_cancel : (1 - (X : R⟦X⟧) ^ (j + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (j + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X j) 1 := by
        have hcc1 : (qPochhammer (X : R⟦X⟧) X (j + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX (j + 1)
        have hcc0 : (qPochhammer (X : R⟦X⟧) X j).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX j
        apply (isUnit_of_constantCoeff_eq_one hcc0).mul_left_cancel
        have hsucc : qPochhammer (X : R⟦X⟧) X (j + 1) =
            qPochhammer (X : R⟦X⟧) X j * (1 - (X : R⟦X⟧) ^ (j + 1)) := by
          rw [qPochhammer_succ, ← pow_succ']
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc1, mul_invOfUnit_of_eq_one hcc0]
      have hexp : bilatExp1 (-((r + 1 : ℕ) : ℤ)) (j + 1) = (r + 1) + bilatExp1 (-(r : ℤ)) j := by
        have hc1 := bilatExp1_cast (-((r + 1 : ℕ) : ℤ)) (j + 1)
        have hc2 := bilatExp1_cast (-(r : ℤ)) j
        have htri : (triNat (j + 1) : ℤ) = (triNat j : ℤ) + (j : ℤ) + 1 := by
          have h1 := two_mul_triNat (j + 1); have h2 := two_mul_triNat j
          zify at h1 h2; nlinarith
        push_cast at hc1
        nlinarith
      rw [hexp, pow_add (X : R⟦X⟧) (r + 1)]
      calc (1 - (X : R⟦X⟧) ^ (j + 1)) *
            ((X : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) j *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (j + 1)) 1)
          = (X : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) j *
              ((1 - (X : R⟦X⟧) ^ (j + 1)) *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (j + 1)) 1) := by ring
        _ = _ := by rw [hinv_cancel]; ring
    have hpart2 : psSum (fun k ↦ (X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) = (X : R⟦X⟧) ^ (2 * r + 1) * L r := by
      dsimp only [L]
      rw [← psSum_mul_left ((X : R⟦X⟧) ^ (2 * r + 1)) hord_r]
      refine psSum_congr fun k ↦ ?_
      have hexp : k + bilatExp1 (-((r + 1 : ℕ) : ℤ)) k = (2 * r + 1) + bilatExp1 (-(r : ℤ)) k := by
        have hc1 := bilatExp1_cast (-((r + 1 : ℕ) : ℤ)) k
        have hc2 := bilatExp1_cast (-(r : ℤ)) k
        push_cast at hc1; nlinarith
      rw [← mul_assoc, ← pow_add, hexp, pow_add]; ring
    rw [hsplit, hpart1, hpart2, mul_add, mul_one, ← pow_add, show (r + 1) + r = 2 * r + 1 by ring]
    ring
  have hmain : ∀ m : ℕ, L (m + 1) =
      2 * (X : R⟦X⟧) ^ triNat (m + 1) * qPochhammer (-X : R⟦X⟧) X m *
        qPochhammerInf (-X : R⟦X⟧) X := by
    intro m
    induction m with
    | zero =>
      rw [hstep 0, hL0, pow_one, pow_zero, qPochhammer_zero, show triNat 1 = 1 by rfl, pow_one]
      ring
    | succ m ih =>
      rw [hstep (m + 1), ih, qPochhammer_succ]
      have htri : triNat (m + 2) = triNat (m + 1) + (m + 2) := by
        have h1 := two_mul_triNat (m + 2); have h2 := two_mul_triNat (m + 1); nlinarith
      have hneg : 1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ m = 1 + (X : R⟦X⟧) ^ (m + 1) := by
        rw [neg_mul, sub_neg_eq_add, pow_succ']
      rw [htri, pow_add, hneg]; ring
  simpa [L] using hmain m

/-- Bilateral sum `∑_{n ∈ ℤ} q^{n²}/(-q; q)_n = f₀(q) + 2 ψ₀(q) = φ(q) G(-q) + 2 q ψ(q²) H(q⁴)`. -/
lemma bilateral_f0_add_two_psi0 :
    f0_5 R + 2 * psi0_5 R =
      ramanujanPhi R * negSubst R (rogersG R) +
        2 * X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  apply (isUnit_qPochhammerInf (a := (-X : R⟦X⟧)) (q := X) hnegX).mul_left_cancel
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (X : R⟦X⟧) ^ bilatExp1 n k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge n k).2)
  have hLHS : qPochhammerInf (-X : R⟦X⟧) X * (f0_5 R + 2 * psi0_5 R) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    rw [mul_add, psBilateralSum]
    congr 1
    · rw [f0_5, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (-X : R⟦X⟧) X *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 =
          qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X) hnegX hX n
        rw [neg_mul, ← pow_succ'] at h; exact h
      have hre : qPochhammerInf (-X : R⟦X⟧) X *
            ((X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) =
          (X : R⟦X⟧) ^ (n * n) * qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        rw [← hshift]; ring
      have hz : (-((X : R⟦X⟧) ^ (n + 1))).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k = ((X : R⟦X⟧) ^ (n + 1)) ^ k := by
        rw [show -((X : R⟦X⟧) ^ (n + 1)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) by ring,
          mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      have hexp : n * n + k * (k - 1) / 2 + (n + 1) * k = bilatExp1 (n : ℤ) k := by
        have hc := bilatExp1_cast (n : ℤ) k
        have htri := two_mul_triNat k
        have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          cases k with
          | zero => rfl
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have hk1 : k * (k - 1) + 2 * k = k * (k + 1) := by
          cases k with
          | zero => rfl
          | succ t => simp only [Nat.add_sub_cancel]; ring
        zify at htri h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (n * n) * ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            (-((X : R⟦X⟧) ^ (n + 1))) ^ k)
          = ((X : R⟦X⟧) ^ (n * n) * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by ring
        _ = _ := by rw [hsign, ← pow_mul, ← pow_add, ← pow_add, hexp]
    · rw [psi0_5, show qPochhammerInf (-X : R⟦X⟧) X * (2 * psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) *
            qPochhammer (-X : R⟦X⟧) X n) =
          (2 * qPochhammerInf (-X : R⟦X⟧) X) *
            psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) * qPochhammer (-X : R⟦X⟧) X n by ring,
        ← psSum_mul_left (2 * qPochhammerInf (-X : R⟦X⟧) X)
          (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by have := two_mul_triNat (m + 1); nlinarith))]
      refine psSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [bilat1_neg_half R m]; ring
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hRHS : psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) =
      qPochhammerInf (-X : R⟦X⟧) X *
        (ramanujanPhi R * negSubst R (rogersG R) +
          2 * X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide)) := by
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have hphi_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        ramanujanPhi R * ((X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, m.natAbs * m.natAbs + r * (r + 1) = bilatExp1 (m + -(r : ℤ)) (2 * r) := by
        intro m
        have hc := bilatExp1_cast (m + -(r : ℤ)) (2 * r)
        have htri : triNat (2 * r) = r * (2 * r + 1) := by
          have h := two_mul_triNat (2 * r); nlinarith
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify at htri ⊢; push_cast at hc; nlinarith
      conv_rhs => rw [ramanujanPhi_eq_psBilateralSum R, mul_comm,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add]; ring
    have hpsi_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        2 * (ramanujanPsi R).expand 2 (by decide) * ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (2 * triInt m + 1) + r * (r + 2) = bilatExp1 (m + -(r : ℤ)) (2 * r + 1) := by
        intro m
        have hc := bilatExp1_cast (m + -(r : ℤ)) (2 * r + 1)
        have htri1 : triNat (2 * r + 1) = (2 * r + 1) * (r + 1) := by
          have h := two_mul_triNat (2 * r + 1); nlinarith
        have htri2 := two_mul_triInt m
        zify at htri1 ⊢; push_cast at hc; nlinarith
      have hrhs_re : 2 * (ramanujanPsi R).expand 2 (by decide) * ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
          ((X : R⟦X⟧) ^ (r * (r + 2)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) *
          (2 * X * (ramanujanPsi R).expand 2 (by decide)) := by
        rw [show (r + 1) * (r + 1) = r * (r + 2) + 1 by ring, pow_succ]; ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_two_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add]; ring
    simp_rw [hphi_eq, hpsi_eq]
    rw [psSum_mul_left (ramanujanPhi R) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (2 * (ramanujanPsi R).expand 2 (by decide))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    have hS1 : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * negSubst R (rogersG R) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S1 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    have hS2 : psSum (fun r ↦ (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * (X * (rogersH R).expand 4 (by decide)) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S2 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    rw [hS1, hS2]; ring
  rw [hLHS, hswap, hRHS]

/-- Catalog ID: LN_p022_mt5_01
Lost Notebook Book p. 22, lines 8–10 (over any `CommRing R`):
`f₀(q) + 2 (F₀(q²) - 1) = φ(q) G(-q)`. -/
theorem LN_p022_mt5_01 :
    f0_5 R + 2 * ((F0_5 R).expand 2 (by decide) - 1) =
      ramanujanPhi R * negSubst R (rogersG R) := by
  have h1 := bilateral_f0_add_two_psi0 R
  have h2 := LN_p131_mt5_05 R
  linear_combination h1 - 2 * h2

/-- Bilateral sum `∑_{n ∈ ℤ} q^{n(n+1)}/(-q; q)_n = f₁(q) + 2 ψ₁(q) = 2 ψ(q²) G(q⁴) + φ(q) H(-q)`. -/
lemma bilateral_f1_add_two_psi1 :
    f1_5 R + 2 * psi1_5 R =
      2 * (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) +
        ramanujanPhi R * negSubst R (rogersH R) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  apply (isUnit_qPochhammerInf (a := (-X : R⟦X⟧)) (q := X) hnegX).mul_left_cancel
  apply X_pow_mul_left_cancel (k := 1)
  rw [pow_one]
  -- Exponent `1 + n(n+1) + n*k + k(k+1)/2 = bilatExp1 n (k + 1)`!
  -- Wait: check `1 + n(n+1) + n*k + k(k+1)/2`:
  -- `bilatExp1 n (k+1) = n^2 + n(k+1) + (k+1)(k+2)/2 = n^2 + n + n*k + k(k+1)/2 + k + 1` (extra `+k`).
  -- Define `bilatExp2 n k = 1 + n*(n+1) + n*k + triNat k` directly!
  let E2 : ℤ → ℕ → ℕ := fun n k ↦ (1 + n * (n + 1) + n * (k : ℤ) + (triNat k : ℤ)).toNat
  have hE2_cast : ∀ n k, (E2 n k : ℤ) = 1 + n * (n + 1) + n * (k : ℤ) + (triNat k : ℤ) := by
    intro n k
    apply Int.toNat_of_nonneg
    have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast two_mul_triNat k
    have hsq := sq_nonneg (2 * n + (k : ℤ) + 1)
    have hsq2 := sq_nonneg ((k : ℤ) - 1)
    nlinarith
  have hE2_ge : ∀ n k, n.natAbs ≤ E2 n k ∧ k ≤ E2 n k := by
    intro n k
    have hc := hE2_cast n k
    have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast two_mul_triNat k
    constructor
    · have hquad : (2 : ℤ) * (E2 n k : ℤ) =
          (n + 1) * (n + 1) + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) + 1 := by nlinarith
      have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
        rcases Int.natAbs_eq n with h | h <;> nlinarith
      have hnn := mul_self_nonneg (n + (k : ℤ))
      have hbound : 2 * (n.natAbs : ℤ) ≤
          (n + 1) * (n + 1) + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) + 1 := by
        rcases le_or_gt (n.natAbs : ℤ) 3 with hle | hgt
        · have hcases : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hsq3 : 0 ≤ (-3 + (k : ℤ)) * (-3 + (k : ℤ)) := mul_self_nonneg _
            have hcasesk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
            rcases hcasesk with rfl | rfl | rfl | hk3
            · norm_num
            · norm_num
            · norm_num
            · norm_num; nlinarith
          all_goals (norm_num; nlinarith)
        · have hnp1 : 2 * (n.natAbs : ℤ) ≤ (n + 1) * (n + 1) + 1 := by
            rcases Int.natAbs_eq n with h | h <;> nlinarith
          nlinarith
      omega
    · have h4 : (4 : ℤ) * ((E2 n k : ℤ) - (k : ℤ)) =
          (2 * n + (k : ℤ) + 1) ^ 2 + ((k : ℤ) - 2) ^ 2 - 1 := by nlinarith
      have hnn : 0 ≤ (2 * n + (k : ℤ) + 1) ^ 2 + ((k : ℤ) - 2) ^ 2 - 1 := by
        cases k with
        | zero =>
          have hsq := sq_nonneg (2 * n + 1)
          norm_num; nlinarith
        | succ k' =>
          cases k' with
          | zero =>
            have hsq := sq_nonneg (2 * n + 2)
            push_cast; nlinarith
          | succ k'' =>
            cases k'' with
            | zero =>
              have hne : 2 * n + 3 ≠ 0 := by omega
              have hsq : 1 ≤ (2 * n + 3) ^ 2 := by
                rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
              push_cast; nlinarith
            | succ k''' =>
              have hsq := sq_nonneg (2 * n + ((k''' + 3 : ℕ) : ℤ) + 1)
              have hk3 : (1 : ℤ) ≤ (((k''' + 3 : ℕ) : ℤ) - 2) ^ 2 := by
                push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k''']
              nlinarith
      omega
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (X : R⟦X⟧) ^ E2 n k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE2_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE2_ge n k).2)
  have hLHS : X * (qPochhammerInf (-X : R⟦X⟧) X * (f1_5 R + 2 * psi1_5 R)) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    rw [mul_add, mul_add, psBilateralSum]
    congr 1
    · rw [f1_5, ← mul_assoc, ← psSum_mul_left (X * qPochhammerInf (-X : R⟦X⟧) X)
        (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (-X : R⟦X⟧) X *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 =
          qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X) hnegX hX n
        rw [neg_mul, ← pow_succ'] at h; exact h
      have hre : X * qPochhammerInf (-X : R⟦X⟧) X *
            ((X : R⟦X⟧) ^ (n * (n + 1)) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) =
          (X : R⟦X⟧) ^ (1 + n * (n + 1)) * qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        rw [← hshift, pow_add, pow_one]; ring
      have hz : (-((X : R⟦X⟧) ^ (n + 1))).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k = ((X : R⟦X⟧) ^ (n + 1)) ^ k := by
        rw [show -((X : R⟦X⟧) ^ (n + 1)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) by ring,
          mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      have hexp : 1 + n * (n + 1) + k * (k - 1) / 2 + (n + 1) * k = E2 (n : ℤ) k := by
        have hc := hE2_cast (n : ℤ) k
        have htri := two_mul_triNat k
        have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          cases k with
          | zero => rfl
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have hk1 : k * (k - 1) + 2 * k = k * (k + 1) := by
          cases k with
          | zero => rfl
          | succ t => simp only [Nat.add_sub_cancel]; ring
        zify at htri h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (1 + n * (n + 1)) *
            ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
              (-((X : R⟦X⟧) ^ (n + 1))) ^ k)
          = ((X : R⟦X⟧) ^ (1 + n * (n + 1)) * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by ring
        _ = _ := by rw [hsign, ← pow_mul, ← pow_add, ← pow_add, hexp]
    · rw [psi1_5, show X * (qPochhammerInf (-X : R⟦X⟧) X * (2 * psSum fun n ↦ (X : R⟦X⟧) ^ triNat n *
          qPochhammer (-X : R⟦X⟧) X n)) =
          (2 * X * qPochhammerInf (-X : R⟦X⟧) X) *
            psSum (fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n) by ring,
        ← psSum_mul_left _ (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by
          have := two_mul_triNat m; nlinarith))]
      refine psSum_congr fun m ↦ ?_
      apply X_pow_mul_left_cancel (k := m)
      have hmul_sum : (X : R⟦X⟧) ^ m * psSum (fun k ↦ F (-(m + 1 : ℤ)) k) =
          psSum (fun k ↦ (X : R⟦X⟧) ^ bilatExp1 (-(m + 1 : ℤ)) k *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) := by
        rw [← psSum_mul_left ((X : R⟦X⟧) ^ m) (fun k d hd ↦ hF_k (-(m + 1 : ℤ)) k d hd)]
        refine psSum_congr fun k ↦ ?_
        have hexp : m + E2 (-(m + 1 : ℤ)) k = bilatExp1 (-(m + 1 : ℤ)) k := by
          have hc1 := hE2_cast (-(m + 1 : ℤ)) k
          have hc2 := bilatExp1_cast (-(m + 1 : ℤ)) k
          zify; nlinarith
        dsimp only [F]
        rw [← mul_assoc, ← pow_add, hexp]
      rw [hmul_sum, bilat1_neg_half R m]
      have hxpow : (X : R⟦X⟧) ^ m * (X : R⟦X⟧) * (X : R⟦X⟧) ^ triNat m =
          (X : R⟦X⟧) ^ triNat (m + 1) := by
        have h1 := two_mul_triNat m; have h2 := two_mul_triNat (m + 1)
        rw [← pow_succ, ← pow_add]
        congr 1; nlinarith
      calc (X : R⟦X⟧) ^ m * (2 * X * qPochhammerInf (-X : R⟦X⟧) X *
            ((X : R⟦X⟧) ^ triNat m * qPochhammer (-X : R⟦X⟧) X m))
          = 2 * ((X : R⟦X⟧) ^ m * X * (X : R⟦X⟧) ^ triNat m) *
              qPochhammer (-X : R⟦X⟧) X m * qPochhammerInf (-X : R⟦X⟧) X := by ring
        _ = _ := by rw [hxpow]
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hRHS : psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) =
      X * (qPochhammerInf (-X : R⟦X⟧) X *
        (2 * (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) +
          ramanujanPhi R * negSubst R (rogersH R))) := by
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have heven_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        X * (2 * (ramanujanPsi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (r * r) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (2 * triInt m + 1) + r * r = E2 (m + -(r : ℤ)) (2 * r) := by
        intro m
        have hc := hE2_cast (m + -(r : ℤ)) (2 * r)
        have htri1 : triNat (2 * r) = r * (2 * r + 1) := by
          have h := two_mul_triNat (2 * r); nlinarith
        have htri2 := two_mul_triInt m
        zify at htri1 ⊢; push_cast at hc; nlinarith
      have hrhs_re : X * (2 * (ramanujanPsi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (r * r) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
          ((X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) *
          (2 * X * (ramanujanPsi R).expand 2 (by decide)) := by ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_two_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add]; ring
    have hodd_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        X * ramanujanPhi R * ((X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, m.natAbs * m.natAbs + r * (r + 1) + 1 = E2 (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1) := by
        intro m
        have hc := hE2_cast (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1)
        have htri1 : triNat (2 * r + 1) = (2 * r + 1) * (r + 1) := by
          have h := two_mul_triNat (2 * r + 1); nlinarith
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify at htri1 ⊢; push_cast at hc; nlinarith
      have hrhs_re : X * ramanujanPhi R * ((X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
          (X * (X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) *
          ramanujanPhi R := by ring
      rw [hrhs_re, ramanujanPhi_eq_psBilateralSum R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -((r + 1 : ℕ) : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add, pow_add, pow_one]; ring
    simp_rw [heven_eq, hodd_eq]
    rw [psSum_mul_left (X * (2 * (ramanujanPsi R).expand 2 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (X * ramanujanPhi R)
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    have hS3 : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * (rogersG R).expand 4 (by decide) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S3 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    have hS4 : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * negSubst R (rogersH R) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S4 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    rw [hS3, hS4]; ring
  rw [hLHS, hswap, hRHS]

/-- Catalog ID: LN_p022_mt5_04
Lost Notebook Book p. 22, lines 1–3 (over any `CommRing R`):
`f₁(q) + 2 q F₁(q²) = φ(q) H(-q)`. -/
theorem LN_p022_mt5_04 :
    f1_5 R + 2 * X * (F1_5 R).expand 2 (by decide) =
      ramanujanPhi R * negSubst R (rogersH R) := by
  have h1 := bilateral_f1_add_two_psi1 R
  have h2 := LN_p022_mt5_06 R
  linear_combination h1 - 2 * h2

/-- Negative-half induction for `F₀(q) + φ₀(-q) - 1`:
`∑_{k ≥ 0} (-1)^k X^{2m² - 2mk + k²} / (X²; X²)_k = (-1)^m X^{m²} (X; X²)_m (X; X²)_∞`. -/
private lemma bilat3_neg_half (m : ℕ) :
    psSum (fun k ↦ (-1 : R⟦X⟧) ^ k *
        (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m *
        qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hge_k : ∀ r k : ℕ, 2 * r * k ≤ 2 * r * r + k * k ∧ k ≤ 2 * r * r + k * k - 2 * r * k := by
    intro r k
    have h1 : 2 * r * k ≤ 2 * r * r + k * k := by
      have : (0 : ℤ) ≤ ((r : ℤ) - (k : ℤ)) ^ 2 + (r : ℤ) ^ 2 := by positivity
      zify; nlinarith
    have h2 : k + 2 * r * k ≤ 2 * r * r + k * k := by
      zify
      have h4 : (2 * ((r : ℤ) - (k : ℤ)) ^ 2 + 2 * (r : ℤ) ^ 2) =
          2 * (2 * (r : ℤ) * (r : ℤ) + (k : ℤ) * (k : ℤ) - 2 * (r : ℤ) * (k : ℤ)) := by ring
      cases k with
      | zero => simp; nlinarith [mul_self_nonneg (r : ℤ)]
      | succ k' =>
        cases k' with
        | zero =>
          have hne : (2 * (r : ℤ) - 1) ≠ 0 := by omega
          have hsq : 1 ≤ (2 * (r : ℤ) - 1) * (2 * (r : ℤ) - 1) := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          push_cast; nlinarith
        | succ k'' =>
          have hsq := sq_nonneg (2 * (r : ℤ) - ((k'' + 2 : ℕ) : ℤ))
          push_cast at hsq ⊢; nlinarith
    exact ⟨h1, by omega⟩
  let M : ℕ → R⟦X⟧ := fun r ↦
    psSum fun k ↦ (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hM0 : M 0 = qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    dsimp only [M]
    rw [← euler_qBinom_alt hX2 hX]
    refine psSum_congr fun k ↦ ?_
    have hexp : 2 * (k * (k - 1) / 2) + k = k * k := by
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      cases k with
      | zero => rfl
      | succ t => simp only [Nat.add_sub_cancel] at h2k ⊢; nlinarith
    simp only [Nat.mul_zero, Nat.zero_mul, zero_add, Nat.sub_zero]
    calc (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
        = (-1 : R⟦X⟧) ^ k * (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * (X : R⟦X⟧) ^ k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
          rw [← pow_mul, ← pow_add, hexp]
      _ = _ := by ring
  have hstep : ∀ r : ℕ, M (r + 1) = -((X : R⟦X⟧) ^ (2 * r + 1)) * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * M r := by
    intro r
    have hord_r : ∀ k d, d < k →
        ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff d = 0 := by
      intro k d hd
      have hre : (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
          (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) * ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      rw [hre]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hge_k r k).2)
    have hord_1 : ∀ k d, d < k →
        ((1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)).coeff d = 0 := by
      intro k d hd
      have hre : (1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
            (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
            ((1 - (X : R⟦X⟧) ^ (2 * k)) * (-1 : R⟦X⟧) ^ k *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      rw [hre]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hge_k (r + 1) k).2)
    have hsplit : M (r + 1) =
        psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) +
        psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) := by
      dsimp only [M]; rw [← psSum_add]
      refine psSum_congr fun k ↦ by ring
    have hpart1 : psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) =
        -((X : R⟦X⟧) ^ (2 * r + 1)) * M r := by
      rw [psSum_succ hord_1, Nat.mul_zero, pow_zero, sub_self, zero_mul, zero_add]
      dsimp only [M]
      rw [← psSum_mul_left (-((X : R⟦X⟧) ^ (2 * r + 1))) hord_r]
      refine psSum_congr fun j ↦ ?_
      have hinv_cancel : (1 - (X : R⟦X⟧) ^ (2 * (j + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1 := by
        have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX2 (j + 1)
        have hcc0 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX2 j
        apply (isUnit_of_constantCoeff_eq_one hcc0).mul_left_cancel
        have hsucc : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1) =
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j * (1 - (X : R⟦X⟧) ^ (2 * (j + 1))) := by
          rw [qPochhammer_succ, ← pow_succ', ← pow_mul]
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc1, mul_invOfUnit_of_eq_one hcc0]
      have hexp : 2 * (r + 1) * (r + 1) + (j + 1) * (j + 1) - 2 * (r + 1) * (j + 1) =
          (2 * r + 1) + (2 * r * r + j * j - 2 * r * j) := by
        have h1 := (hge_k (r + 1) (j + 1)).1
        have h2 := (hge_k r j).1
        zify [h1, h2]; ring
      rw [hexp, pow_add (X : R⟦X⟧) (2 * r + 1), pow_succ (-1 : R⟦X⟧) j]
      calc (1 - (X : R⟦X⟧) ^ (2 * (j + 1))) *
            ((-1 : R⟦X⟧) ^ j * -1 *
              ((X : R⟦X⟧) ^ (2 * r + 1) * (X : R⟦X⟧) ^ (2 * r * r + j * j - 2 * r * j)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)) 1)
          = -((X : R⟦X⟧) ^ (2 * r + 1)) * ((-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * r * r + j * j - 2 * r * j)) *
              ((1 - (X : R⟦X⟧) ^ (2 * (j + 1))) *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)) 1) := by ring
        _ = _ := by rw [hinv_cancel]; ring
    have hpart2 : psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) =
        (X : R⟦X⟧) ^ (4 * r + 2) * M r := by
      dsimp only [M]
      rw [← psSum_mul_left ((X : R⟦X⟧) ^ (4 * r + 2)) hord_r]
      refine psSum_congr fun k ↦ ?_
      have hexp : 2 * k + (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) =
          (4 * r + 2) + (2 * r * r + k * k - 2 * r * k) := by
        have h1 := (hge_k (r + 1) k).1
        have h2 := (hge_k r k).1
        zify [h1, h2]; ring
      calc (X : R⟦X⟧) ^ (2 * k) * ((-1 : R⟦X⟧) ^ k *
            (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * k) *
              (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (4 * r + 2) *
              (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
              rw [← pow_add, hexp, pow_add]
        _ = _ := by ring
    rw [hsplit, hpart1, hpart2]
    have hpow : (X : R⟦X⟧) ^ (4 * r + 2) = (X : R⟦X⟧) ^ (2 * r + 1) * (X : R⟦X⟧) ^ (2 * r + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]; ring
  induction m with
  | zero => simpa [M] using hM0
  | succ m ih =>
    change M (m + 1) = _
    change M m = _ at ih
    rw [hstep m, ih, qPochhammer_succ, ← pow_mul, ← pow_succ', pow_succ (-1 : R⟦X⟧) m]
    have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
    rw [hsq, pow_add]; ring

/-- Bilateral sum `F₀(q) + φ₀(-q) - 1`:
`f(-q) (F₀(q) + φ₀(-q) - 1) = f(-q⁴) (φ(q²) G(q⁸) - 2 q ψ(q⁴) H(-q²))`. -/
lemma bilateral_F0_add_phi0 :
    eulerProd R * (F0_5 R + negSubst R (phi0_5 R) - 1) =
      eulerProdPow R 4 *
        ((ramanujanPhi R).expand 2 (by decide) * (rogersG R).expand 8 (by decide) -
          2 * X * (ramanujanPsi R).expand 4 (by decide) *
            (negSubst R (rogersH R)).expand 2 (by decide)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  -- Multiply by `qPochhammerInf X (X^2)` and cancel `eulerProdPow R 4` later:
  -- First prove `(X; X²)_∞ * (F₀(q) + φ₀(-q) - 1) = φ(q²) S₃(q²) - 2 q ψ(q⁴) S₄(q²)`.
  let E3 : ℤ → ℕ → ℕ := fun n k ↦ (2 * n * n + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ)).toNat
  have hE3_cast : ∀ n k, (E3 n k : ℤ) = 2 * n * n + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) := by
    intro n k
    apply Int.toNat_of_nonneg
    have : 2 * n * n + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) = n * n + (n + (k : ℤ)) ^ 2 := by ring
    rw [this]; exact add_nonneg (mul_self_nonneg n) (sq_nonneg _)
  have hE3_ge : ∀ n k, n.natAbs ≤ E3 n k ∧ k ≤ E3 n k := by
    intro n k
    have hc := hE3_cast n k
    have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
      rcases Int.natAbs_eq n with h | h <;> nlinarith
    have hnn := sq_nonneg (n + (k : ℤ))
    constructor
    · have hle : (n.natAbs : ℤ) ≤ n * n := by
        rcases eq_or_ne n.natAbs 0 with h0 | hne
        · simp [h0] at hna ⊢; nlinarith
        · have : (1 : ℤ) ≤ n.natAbs := by omega
          nlinarith
      have hgeZ : (n.natAbs : ℤ) ≤ (E3 n k : ℤ) := by nlinarith
      omega
    · cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          have hne : 2 * n + 1 ≠ 0 := by omega
          have hsq : 1 ≤ (2 * n + 1) * (2 * n + 1) := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          have : 2 * (E3 n 1 : ℤ) = (2 * n + 1) ^ 2 + 1 := by simp at hc; nlinarith
          have hgeZ : (1 : ℤ) ≤ (E3 n 1 : ℤ) := by nlinarith
          exact_mod_cast hgeZ
        | succ k'' =>
          have hsq := sq_nonneg (2 * n + ((k'' + 2 : ℕ) : ℤ))
          have h2 : 2 * (E3 n (k'' + 2) : ℤ) =
              (2 * n + ((k'' + 2 : ℕ) : ℤ)) ^ 2 + ((k'' + 2 : ℕ) : ℤ) ^ 2 := by nlinarith
          have hkge : 2 * ((k'' + 2 : ℕ) : ℤ) ≤ ((k'' + 2 : ℕ) : ℤ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k'']
          have hgeZ : ((k'' + 2 : ℕ) : ℤ) ≤ (E3 n (k'' + 2) : ℤ) := by nlinarith
          exact_mod_cast hgeZ
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ E3 n k *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ E3 n k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ E3 n k * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE3_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ E3 n k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ E3 n k * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE3_ge n k).2)
  have hLHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (F0_5 R + negSubst R (phi0_5 R) - 1) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    have hphi0_sub : negSubst R (phi0_5 R) - 1 =
        psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
          qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) := by
      have hneg : negSubst R (phi0_5 R) =
          psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer (X : R⟦X⟧) (X ^ 2) n := by
        rw [phi0_5, negSubst_psSum]
        refine psSum_congr fun n ↦ ?_
        rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
          map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
        rw [neg_one_pow_mul_self]
      rw [hneg, psSum_succ (fun n d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer (X : R⟦X⟧) (X ^ 2) n =
          (X : R⟦X⟧) ^ (n * n) * ((-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      simp
    rw [add_sub_assoc, mul_add, psBilateralSum]
    congr 1
    · rw [F0_5, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1 =
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 1)) (X ^ 2) := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 n
        rw [← pow_mul, ← pow_succ'] at h; exact h
      have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            ((X : R⟦X⟧) ^ (2 * n * n) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1) =
          (X : R⟦X⟧) ^ (2 * n * n) * qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 1)) (X ^ 2) := by
        rw [← hshift]; ring
      have hz : ((X : R⟦X⟧) ^ (2 * n + 1)).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX2 hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hexp : 2 * n * n + 2 * (k * (k - 1) / 2) + (2 * n + 1) * k = E3 (n : ℤ) k := by
        have hc := hE3_cast (n : ℤ) k
        have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          cases k with
          | zero => rfl
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have hk1 : k * (k - 1) + k = k * k := by
          cases k with
          | zero => rfl
          | succ t => simp only [Nat.add_sub_cancel]; ring
        zify at h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (2 * n * n) * ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * n * n) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc, hexp]
    · rw [hphi0_sub, ← psSum_mul_left _ (fun m d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) =
          (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * ((-1 : R⟦X⟧) ^ (m + 1) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun m ↦ ?_
      have hmul : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            ((-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
              qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) =
          (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by ring
      rw [hmul, ← bilat3_neg_half R (m + 1)]
      refine psSum_congr fun k ↦ ?_
      dsimp only [F]
      have hexp : 2 * (m + 1) * (m + 1) + k * k - 2 * (m + 1) * k = E3 (-(m + 1 : ℤ)) k := by
        have hc := hE3_cast (-(m + 1 : ℤ)) k
        have hle : 2 * (m + 1) * k ≤ 2 * (m + 1) * (m + 1) + k * k := by
          have hpos : (0 : ℤ) ≤ (((m + 1 : ℕ) : ℤ) - (k : ℤ)) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 := by positivity
          zify; push_cast at hpos; nlinarith
        zify [hle]; nlinarith
      rw [hexp]
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hmid : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (F0_5 R + negSubst R (phi0_5 R) - 1) =
      (ramanujanPhi R).expand 2 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * r)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) -
      2 * X * (ramanujanPsi R).expand 4 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
    rw [hLHS, hswap]
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have heven_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        (ramanujanPhi R).expand 2 (by decide) * ((X : R⟦X⟧) ^ (2 * (r * r)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, 2 * (m.natAbs * m.natAbs) + 2 * (r * r) = E3 (m + -(r : ℤ)) (2 * r) := by
        intro m
        have hc := hE3_cast (m + -(r : ℤ)) (2 * r)
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify; push_cast at hc; nlinarith
      conv_rhs => rw [ramanujanPhi_expand_two_bilat R, mul_comm,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r) * (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * (r * r)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1 =
            (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * (r * r)) * ((-1 : R⟦X⟧) ^ (2 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) by ring]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    have hodd_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        -(2 * X * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (4 * triInt m + 1) + 2 * (r * (r + 1)) = E3 (m + -(r : ℤ)) (2 * r + 1) := by
        intro m
        have hc := hE3_cast (m + -(r : ℤ)) (2 * r + 1)
        have htri := two_mul_triInt m
        zify; push_cast at hc; nlinarith
      have hrhs_re : -(2 * X * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
          (-((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1)) *
          (2 * X * (ramanujanPsi R).expand 4 (by decide)) := by ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_four_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r + 1) * (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1 =
            (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) * ((-1 : R⟦X⟧) ^ (2 * r + 1) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) by ring]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    simp_rw [heven_eq, hodd_eq]
    rw [psSum_mul_left ((ramanujanPhi R).expand 2 (by decide))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (-(2 * X * (ramanujanPsi R).expand 4 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    ring
  -- Now multiply `hmid` by `(X²; X⁴)_∞ * f(-q⁴) = f(-q²)`!
  have hS3_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * r)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) =
      (rogersG R).expand 8 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S3 R)
    rw [map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_expand_eq,
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hS4_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
      (negSubst R (rogersH R)).expand 2 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S4 R)
    rw [map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r + 1)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hprod_eul : eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) = eulerProd R := by
    have h2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 = eulerProdPow R 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_split_even_odd R).symm
      rw [map_mul, ← eulerProdPow_eq_expand R (by decide), expand_eulerProdPow R (by decide) (by decide),
        expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      exact h
    calc eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (X : R⟦X⟧) (X ^ 2)
        = qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4) := by ring
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by rw [h2]
      _ = eulerProd R := (eulerProd_split_even_odd R).symm
  calc eulerProd R * (F0_5 R + negSubst R (phi0_5 R) - 1)
      = eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (F0_5 R + negSubst R (phi0_5 R) - 1)) := by
            rw [← hprod_eul]; ring
    _ = eulerProdPow R 4 *
          ((ramanujanPhi R).expand 2 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * r)) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1)) -
            2 * X * (ramanujanPsi R).expand 4 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1))) := by
            rw [hmid]; ring
    _ = _ := by rw [hS3_2, hS4_2]

/-- Catalog ID: LN_p131_mt5_04
Last Letter Book p. 131, line 4; Lost Notebook Book p. 22, lines 11–12 (over any `CommRing R`):
`2 φ₀(-q²) - f₀(q) = φ(-q) G(q)`. -/
theorem LN_p131_mt5_04 :
    2 * (negSubst R (phi0_5 R)).expand 2 (by decide) - f0_5 R =
      negSubst R (ramanujanPhi R) * rogersG R := by
  have h1 := congrArg (PowerSeries.expand 2 (by decide)) (bilateral_F0_add_phi0 R)
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat,
    PowerSeries.expand_X, expand_expand_eq] at h1
  rw [← eulerProdPow_eq_expand R (by decide : (2 : ℕ) ≠ 0),
    expand_eulerProdPow R (by decide : (4 : ℕ) ≠ 0) (by decide : (2 : ℕ) ≠ 0)] at h1
  have h2 := theta_T0_even R
  have hsum : 2 * ((F0_5 R).expand 2 (by decide) + (negSubst R (phi0_5 R)).expand 2 (by decide) - 1) =
      ramanujanPhi R * negSubst R (rogersG R) + negSubst R (ramanujanPhi R) * rogersG R := by
    apply (isUnit_eulerProdPow R (by decide : (2 : ℕ) ≠ 0)).mul_left_cancel
    linear_combination 2 * h1 - h2
  have h3 := LN_p022_mt5_01 R
  linear_combination hsum - h3

/-- Lost Notebook Book p. 22, lines 8–10 companion identity (over any `CommRing R`):
`φ₀(-q²) + ψ₀(q) = φ(q) G(-q)`. -/
theorem LN_p022_mt5_01_psi0 :
    (negSubst R (phi0_5 R)).expand 2 (by decide) + psi0_5 R =
      ramanujanPhi R * negSubst R (rogersG R) := by
  suffices hZ : (negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) + psi0_5 ℤ =
      ramanujanPhi ℤ * negSubst ℤ (rogersG ℤ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_expand, map_negSubst, map_phi0_5, map_psi0_5,
      map_ramanujanPhi, map_rogersG] using h
  have h2 : 2 * ((negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) + psi0_5 ℤ) =
      2 * (ramanujanPhi ℤ * negSubst ℤ (rogersG ℤ)) := by
    linear_combination LN_p131_mt5_04 ℤ + LN_p022_mt5_01 ℤ + 2 * LN_p131_mt5_05 ℤ - theta_T0 ℤ
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Bilateral sum `q F₁(q) - φ₁(-q)`:
`f(-q) (q F₁(q) - φ₁(-q)) = q f(-q⁴) (2 ψ(q⁴) G(-q²) - q φ(q²) H(q⁸))`. -/
lemma bilateral_F1_sub_phi1 :
    eulerProd R * (X * F1_5 R - negSubst R (phi1_5 R)) =
      X * eulerProdPow R 4 *
        (2 * (ramanujanPsi R).expand 4 (by decide) * (negSubst R (rogersG R)).expand 2 (by decide) -
          X * (ramanujanPhi R).expand 2 (by decide) * (rogersH R).expand 8 (by decide)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  let E4 : ℤ → ℕ → ℕ := fun n k ↦
    (2 * n * (n + 1) + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) + 2 * (k : ℤ)).toNat
  have hE4_cast : ∀ n k, (E4 n k : ℤ) =
      2 * n * (n + 1) + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) := by
    intro n k
    apply Int.toNat_of_nonneg
    have h2 : 2 * (2 * n * (n + 1) + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) + 2 * (k : ℤ)) =
        (2 * n + (k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 + 2 * (k : ℤ) - 1 := by ring
    cases k with
    | zero =>
      have hne : 2 * n + 1 ≠ 0 := by omega
      have hsq : 1 ≤ (2 * n + 1) ^ 2 := by
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      simp at h2; nlinarith
    | succ k' =>
      have hsq := sq_nonneg (2 * n + ((k' + 1 : ℕ) : ℤ) + 1)
      push_cast at h2 hsq ⊢; nlinarith
  have hE4_ge : ∀ n k, n.natAbs ≤ E4 n k + 1 ∧ k ≤ E4 n k := by
    intro n k
    have hc := hE4_cast n k
    constructor
    · have hquad : (2 : ℤ) * (E4 n k : ℤ) + 2 =
          (2 * n + (k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 + 2 * (k : ℤ) + 1 := by nlinarith
      have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
        rcases Int.natAbs_eq n with h | h <;> nlinarith
      have hnn := sq_nonneg (n + (k : ℤ) + 1)
      have halt : (E4 n k : ℤ) + 1 = n * n + (n + (k : ℤ) + 1) ^ 2 := by nlinarith
      have hle : (n.natAbs : ℤ) ≤ n * n := by
        rcases eq_or_ne n.natAbs 0 with h0 | hne
        · simp [h0] at hna ⊢; nlinarith
        · have : (1 : ℤ) ≤ n.natAbs := by omega
          nlinarith
      have hgeZ : (n.natAbs : ℤ) ≤ (E4 n k : ℤ) + 1 := by nlinarith
      omega
    · have h2 : (2 : ℤ) * ((E4 n k : ℤ) - (k : ℤ)) =
          (2 * n + (k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 - 1 := by nlinarith
      cases k with
      | zero => omega
      | succ k' =>
        have hsq := sq_nonneg (2 * n + ((k' + 1 : ℕ) : ℤ) + 1)
        have hkk : (1 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k']
        have hgeZ : ((k' + 1 : ℕ) : ℤ) ≤ (E4 n (k' + 1) : ℤ) := by nlinarith
        exact_mod_cast hgeZ
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (E4 n k + 1) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (E4 n k + 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ (E4 n k + 1) * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE4_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (E4 n k + 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ (E4 n k + 1) * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by have := (hE4_ge n k).2; omega)
  have hLHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (X * F1_5 R - negSubst R (phi1_5 R)) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    have hphi1_neg : -negSubst R (phi1_5 R) =
        psSum fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
          qPochhammer (X : R⟦X⟧) (X ^ 2) m := by
      rw [phi1_5, negSubst_psSum, ← psSum_neg]
      refine psSum_congr fun m ↦ ?_
      rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
        map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
      have hpar : -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1))) = (-1 : R⟦X⟧) ^ m := by
        rw [neg_one_pow_mul_self, pow_succ]; ring
      calc -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1)) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) m)
          = -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1))) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
              qPochhammer (X : R⟦X⟧) (X ^ 2) m := by ring
        _ = _ := by rw [hpar]
    rw [sub_eq_add_neg, mul_add, psBilateralSum]
    congr 1
    · rw [F1_5, ← mul_assoc, ← psSum_mul_left (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * X)
        (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 3)) (X ^ 2) := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (n + 1)
        rw [← pow_mul, ← pow_succ', show 2 * (n + 1) + 1 = 2 * n + 3 by ring] at h; exact h
      have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * X *
            ((X : R⟦X⟧) ^ (2 * n * (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) =
          (X : R⟦X⟧) ^ (2 * n * (n + 1) + 1) * qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 3)) (X ^ 2) := by
        rw [← hshift, pow_succ]; ring
      have hz : ((X : R⟦X⟧) ^ (2 * n + 3)).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX2 hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hexp : 2 * n * (n + 1) + 1 + 2 * (k * (k - 1) / 2) + (2 * n + 3) * k = E4 (n : ℤ) k + 1 := by
        have hc := hE4_cast (n : ℤ) k
        have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          cases k with
          | zero => rfl
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have hk1 : k * (k - 1) + 3 * k = k * k + 2 * k := by
          cases k with
          | zero => rfl
          | succ t => simp only [Nat.add_sub_cancel]; ring
        zify at h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (2 * n * (n + 1) + 1) * ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * n + 3)) ^ k)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * n * (n + 1) + 1) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 3)) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc, hexp]
    · rw [hphi1_neg, ← psSum_mul_left _ (fun m d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) m =
          (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * ((-1 : R⟦X⟧) ^ m * qPochhammer (X : R⟦X⟧) (X ^ 2) m) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun m ↦ ?_
      have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) m) =
          (X : R⟦X⟧) ^ (2 * m + 1) *
            ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m *
              qPochhammerInf (X : R⟦X⟧) (X ^ 2)) := by
        rw [show (m + 1) * (m + 1) = (2 * m + 1) + m * m by ring, pow_add]; ring
      rw [hre, ← bilat3_neg_half R m, ← psSum_mul_left ((X : R⟦X⟧) ^ (2 * m + 1)) (fun k d hd ↦ by
        have hle : 2 * m * k ≤ 2 * m * m + k * k := by
          have hpos : (0 : ℤ) ≤ ((m : ℤ) - (k : ℤ)) ^ 2 + (m : ℤ) ^ 2 := by positivity
          zify; nlinarith
        have hge : k ≤ 2 * m * m + k * k - 2 * m * k := by
          zify [hle]
          cases k with
          | zero => nlinarith
          | succ k' =>
            cases k' with
            | zero =>
              have hne : (2 * (m : ℤ) - 1) ≠ 0 := by omega
              have hsq : 1 ≤ (2 * (m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
                rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
              push_cast; nlinarith
            | succ k'' =>
              have hsq := sq_nonneg (2 * (m : ℤ) - ((k'' + 2 : ℕ) : ℤ))
              push_cast at hsq ⊢; nlinarith
        rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
          (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) * ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd hge))]
      refine psSum_congr fun k ↦ ?_
      dsimp only [F]
      have hexp : (2 * m + 1) + (2 * m * m + k * k - 2 * m * k) = E4 (-(m + 1 : ℤ)) k + 1 := by
        have hc := hE4_cast (-(m + 1 : ℤ)) k
        have hle : 2 * m * k ≤ 2 * m * m + k * k := by
          have hpos : (0 : ℤ) ≤ ((m : ℤ) - (k : ℤ)) ^ 2 + (m : ℤ) ^ 2 := by positivity
          zify; nlinarith
        zify [hle]; nlinarith
      calc (X : R⟦X⟧) ^ (2 * m + 1) * ((-1 : R⟦X⟧) ^ k *
            (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * m + 1) *
              (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = _ := by rw [← pow_add, hexp]
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hmid : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (X * F1_5 R - negSubst R (phi1_5 R)) =
      X * (2 * (ramanujanPsi R).expand 4 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1)) -
      (ramanujanPhi R).expand 2 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
    rw [hLHS, hswap]
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have heven_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        X * (2 * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (4 * triInt m + 1) + 2 * (r * (r + 1)) = E4 (m + -(r : ℤ)) (2 * r) + 1 := by
        intro m
        have hc := hE4_cast (m + -(r : ℤ)) (2 * r)
        have htri := two_mul_triInt m
        zify; push_cast at hc; nlinarith
      have hrhs_re : X * (2 * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) =
          ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) *
          (2 * X * (ramanujanPsi R).expand 4 (by decide)) := by ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_four_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r) * (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1 =
            (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) * ((-1 : R⟦X⟧) ^ (2 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) by ring]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    have hodd_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        -((ramanujanPhi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, 2 * (m.natAbs * m.natAbs) + 2 * ((r + 1) * (r + 1)) =
          E4 (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1) + 1 := by
        intro m
        have hc := hE4_cast (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1)
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify; push_cast at hc; nlinarith
      have hrhs_re : -((ramanujanPhi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
          (-((X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1)) *
          (ramanujanPhi R).expand 2 (by decide) := by ring
      rw [hrhs_re, ramanujanPhi_expand_two_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -((r + 1 : ℕ) : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r + 1) *
              (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * ((r + 1) * (r + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1 =
            (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * ((r + 1) * (r + 1))) *
              ((-1 : R⟦X⟧) ^ (2 * r + 1) *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) by ring]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    simp_rw [heven_eq, hodd_eq]
    rw [psSum_mul_left (X * (2 * (ramanujanPsi R).expand 4 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (-((ramanujanPhi R).expand 2 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    ring
  have hS1_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) =
      (negSubst R (rogersG R)).expand 2 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S1 R)
    rw [map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hS2_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
      X ^ 2 * (rogersH R).expand 8 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S2 R)
    rw [map_mul, map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_expand_eq,
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r + 1)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hprod_eul : eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) = eulerProd R := by
    have h2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 = eulerProdPow R 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_split_even_odd R).symm
      rw [map_mul, ← eulerProdPow_eq_expand R (by decide), expand_eulerProdPow R (by decide) (by decide),
        expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      exact h
    calc eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (X : R⟦X⟧) (X ^ 2)
        = qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4) := by ring
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by rw [h2]
      _ = eulerProd R := (eulerProd_split_even_odd R).symm
  calc eulerProd R * (X * F1_5 R - negSubst R (phi1_5 R))
      = eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (X * F1_5 R - negSubst R (phi1_5 R))) := by
            rw [← hprod_eul]; ring
    _ = eulerProdPow R 4 *
          (X * (2 * (ramanujanPsi R).expand 4 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1))) -
            (ramanujanPhi R).expand 2 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1))) := by
            rw [hmid]; ring
    _ = _ := by rw [hS1_2, hS2_2]; ring

/-- Catalog ID: LN_p022_mt5_05
Lost Notebook Book p. 22, lines 4–5 (division-free over any `CommRing R`):
`q f₁(q) + 2 φ₁(-q²) = q φ(-q) H(q)`. -/
theorem LN_p022_mt5_05 :
    X * f1_5 R + 2 * (negSubst R (phi1_5 R)).expand 2 (by decide) =
      X * (negSubst R (ramanujanPhi R) * rogersH R) := by
  have h1 := congrArg (PowerSeries.expand 2 (by decide)) (bilateral_F1_sub_phi1 R)
  simp only [map_mul, map_sub, map_ofNat, PowerSeries.expand_X, expand_expand_eq] at h1
  rw [← eulerProdPow_eq_expand R (by decide : (2 : ℕ) ≠ 0),
    expand_eulerProdPow R (by decide : (4 : ℕ) ≠ 0) (by decide : (2 : ℕ) ≠ 0)] at h1
  have h2 := theta_T1_odd R
  have hdiff : 2 * (X ^ 2 * (F1_5 R).expand 2 (by decide) - (negSubst R (phi1_5 R)).expand 2 (by decide)) =
      X * (ramanujanPhi R * negSubst R (rogersH R) - negSubst R (ramanujanPhi R) * rogersH R) := by
    apply (isUnit_eulerProdPow R (by decide : (2 : ℕ) ≠ 0)).mul_left_cancel
    linear_combination 2 * h1 - X * h2
  have h3 := LN_p022_mt5_04 R
  linear_combination X * h3 - hdiff

/-- Catalog ID: LN_p022_mt5_03
Lost Notebook Book p. 22, lines 1–3 (division-free over any `CommRing R`):
`q ψ₁(q) - φ₁(-q²) = q φ(q) H(-q)`. -/
theorem LN_p022_mt5_03 :
    X * psi1_5 R - (negSubst R (phi1_5 R)).expand 2 (by decide) =
      X * (ramanujanPhi R * negSubst R (rogersH R)) := by
  suffices hZ : X * psi1_5 ℤ - (negSubst ℤ (phi1_5 ℤ)).expand 2 (by decide) =
      X * (ramanujanPhi ℤ * negSubst ℤ (rogersH ℤ)) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_psi1_5, map_phi1_5,
      map_ramanujanPhi, map_rogersH] using h
  have h2 : 2 * (X * psi1_5 ℤ - (negSubst ℤ (phi1_5 ℤ)).expand 2 (by decide)) =
      2 * (X * (ramanujanPhi ℤ * negSubst ℤ (rogersH ℤ))) := by
    linear_combination X * LN_p022_mt5_04 ℤ - LN_p022_mt5_05 ℤ + 2 * X * LN_p022_mt5_06 ℤ -
      X * theta_T1 ℤ
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

end BilateralGroupIdentities


end LostNotebook.MockTheta
