/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta

/-!
# Rogers–Fine & Flagship Partial Theta Identities (Wave 3A, Slice 1 — Part 1)

This module formalizes 8 of the 9 Rogers–Fine and partial-theta identities from Ramanujan's
Lost Notebook (`catalog/pages/lost_notebook_partial_theta.json`, pp. 28, 29, 36, 37) over
any commutative ring `R`, without field division or analytic convergence hypotheses.

## Main results
* `LN_p028_pt_sq`: `∑_{n ≥ 0} a^n q^{n²} = 1 + ∑_{n ≥ 0} a^{n+1} q^{(n+1)(n+2)/2} (-q; q)_n / (-a q²; q²)_{n+1}`.
* `LN_p028_pt_tri`: `∑_{n ≥ 0} (-a)^n q^{n(n+1)/2} = ∑_{n ≥ 0} (-1)^n a^{2n} q^{n(n+1)} (q; q²)_n / (-a q; q)_{2n+1}`.
* `LN_p029_pt_01`: `∑_{n ≥ 0} (-a q)^n (-a q; q²)_n / (-a q²; q²)_n = ∑_{n ≥ 0} (-a)^n q^{n(n+1)/2}`.
* `LN_p036_pt_rf1`: `∑_{n ≥ 0} (-a)^n q^{n(n+1)/2} / (-a q; q)_n = ∑_{n ≥ 0} (-a q)^n / (-a q²; q²)_n`.
* `LN_p037_pt_01`: `∑_{n ≥ 0} (a^{3n} q^{n(3n+1)/2} - a^{3n+2} q^{(n+1)(3n+2)/2}) = ∑_{n ≥ 0} (-1)^n a^{2n} q^{n(n+1)/2} / (-a q; q)_n`.
* `LN_p036_pt_rf2`: `∑_{n ≥ 0} (-q)^n / (-q²; q²)_n = ∑_{n ≥ 0} (q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2})`.
* `LN_p037_pt_02a`: `∑_{n ≥ 0} (q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}) = ∑_{n ≥ 0} q^{n(2n+1)} / (-q; q)_{2n+1}`.
* `LN_p037_pt_02b`: `∑_{n ≥ 0} (q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}) = 1 - ∑_{n ≥ 0} q^{(n+1)(2n+1)} / (-q; q)_{2n+2}`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook.Wave3.PartialThetaRF

open LostNotebook

/-! ### Section 1: Formal Telescoping, Pairing, and Contraction Uniqueness Helpers -/

section Helpers

variable {R : Type*} [CommRing R]

private lemma psSum_telescope {T : ℕ → R⟦X⟧} (hT : ∀ n d, d < n → (T n).coeff d = 0) :
    psSum (fun n ↦ T n - T (n + 1)) = T 0 := by
  ext d
  rw [coeff_psSum, Finset.sum_range_sub', map_sub, hT (d + 1) d (by omega), sub_zero]

private lemma psSum_telescope_neg {T : ℕ → R⟦X⟧} (hT : ∀ n d, d < n → (T n).coeff d = 0) :
    psSum (fun n ↦ T (n + 1) - T n) = -T 0 := by
  have h := psSum_telescope hT
  calc psSum (fun n ↦ T (n + 1) - T n)
      = psSum (fun n ↦ -(T n - T (n + 1))) := psSum_congr fun n ↦ by ring
    _ = -psSum (fun n ↦ T n - T (n + 1)) := psSum_neg _
    _ = -T 0 := by rw [h]

private lemma psSum_pair_even_odd {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = psSum (fun m ↦ f (2 * m) + f (2 * m + 1)) := by
  ext d
  rw [coeff_psSum_eq_sum hf (N := 2 * (d + 1)) (by omega), coeff_psSum]
  congr 1
  induction (d + 1) with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma psSum_pair_odd_even {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = f 0 + psSum (fun m ↦ f (2 * m + 1) + f (2 * m + 2)) := by
  rw [psSum_succ hf, psSum_pair_even_odd (fun n d hd ↦ hf (n + 1) d (by omega))]

private lemma eq_of_qdiff_eq {q s : R⟦X⟧} (hq : q.constantCoeff = 0)
    (c m F G : R⟦X⟧ → R⟦X⟧)
    (hF : ∀ a, F a = c a + m a * q * F (a * s))
    (hG : ∀ a, G a = c a + m a * q * G (a * s)) :
    ∀ a, F a = G a := by
  have hdiff : ∀ d : ℕ, ∀ a : R⟦X⟧, (F a - G a).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a
      have hsub : F a - G a = m a * (q * (F (a * s) - G (a * s))) := by
        rw [hF a, hG a]; ring
      rw [hsub]
      refine coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ ?_
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsum : p.1 + p.2 = j := HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hq, zero_mul]
      · rw [ih p.2 (by omega) (a * s), mul_zero]
  intro a
  ext d
  exact sub_eq_zero.mp (by rw [← map_sub, hdiff d a])

private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  have h2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  omega

private lemma tri3_succ (n : ℕ) : (n + 1) * (n + 4) / 2 = n * (n + 3) / 2 + (n + 2) := by
  have h1 : (n + 1) * (n + 4) = n * (n + 3) + 2 * (n + 2) := by ring
  have h2 : 2 ∣ n * (n + 3) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
  omega

private lemma pent_succ (n : ℕ) :
    (n + 1) * (3 * n + 4) / 2 = n * (3 * n + 1) / 2 + (3 * n + 2) := by
  have h1 : (n + 1) * (3 * n + 4) = n * (3 * n + 1) + 2 * (3 * n + 2) := by ring
  have h2 : 2 ∣ n * (3 * n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  omega

private lemma pent_comp (n : ℕ) :
    (n + 1) * (3 * n + 2) / 2 = n * (3 * n + 1) / 2 + (2 * n + 1) := by
  have h1 : (n + 1) * (3 * n + 2) = n * (3 * n + 1) + 2 * (2 * n + 1) := by ring
  have h2 : 2 ∣ n * (3 * n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  omega

private lemma le_pent (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have : 2 * (k + 1) ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
    omega

private lemma le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    omega

private lemma le_tri3 (n : ℕ) : n ≤ n * (n + 3) / 2 := by
  have : 2 * n ≤ n * (n + 3) := by nlinarith
  omega

private lemma tri_succ_eq_tri3_add_one (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 3) / 2 + 1 := by
  have h1 : (n + 1) * (n + 2) = n * (n + 3) + 2 := by ring
  have h2 : 2 ∣ n * (n + 3) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
  omega

private lemma cc_neg_qPochhammer {q : R⟦X⟧} (hq : q.constantCoeff = 0) (a : R⟦X⟧) (n : ℕ) :
    (qPochhammer (-a * q) q n).constantCoeff = 1 :=
  constantCoeff_qPochhammer_eq_one (by simp [hq]) n

end Helpers

/-! ### Section 2: Flagship Partial Theta Identities (`LN_p028_pt_sq`, `LN_p028_pt_tri`, `LN_p029_pt_01`) -/

section FlagshipPartialTheta

variable {R : Type*} [CommRing R]

/-- Catalog ID: LN_p028_pt_sq
Lost Notebook p. 28 (Andrews & Berndt, Part II, Entry 6.3.1), flagship square-exponent partial theta
expansion over any commutative ring `R`:
$$\sum_{n=0}^{\infty} a^n q^{n^2}
  = 1 + \sum_{n=0}^{\infty} \frac{a^{n+1} q^{(n+1)(n+2)/2} (-q; q)_n}{(-a q^2; q^2)_{n+1}}.$$ -/
theorem LN_p028_pt_sq (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ a ^ n * q ^ (n * n)) =
      1 + psSum (fun n ↦ a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) *
        qPochhammer (-q) q n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) (n + 1)) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum (fun n ↦ b ^ n * q ^ (n * n))
  let S : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ b ^ n * q ^ (n * (n + 3) / 2) * qPochhammer (-q) q n *
      PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (n + 1)) 1)
  let RHS : R⟦X⟧ → R⟦X⟧ := fun b ↦ 1 + b * q * S b
  have hRHS_eq : ∀ b, RHS b =
      1 + psSum (fun n ↦ b ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) *
        qPochhammer (-q) q n *
        PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (n + 1)) 1) := by
    intro b
    dsimp only [RHS, S]
    congr 1
    rw [← psSum_mul_left (b * q) (fun n d hd ↦ by
      rw [show b ^ n * q ^ (n * (n + 3) / 2) * qPochhammer (-q) q n *
          PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (n + 1)) 1 =
        (b ^ n * qPochhammer (-q) q n *
          PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) (n + 1)) 1) *
          q ^ (n * (n + 3) / 2) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri3 n)))]
    refine psSum_congr fun n ↦ ?_
    rw [tri_succ_eq_tri3_add_one, pow_add, pow_one, pow_succ']
    ring
  have hL_fe : ∀ b, L b = 1 + b * q * L (b * q ^ 2) := by
    intro b
    dsimp only [L]
    rw [psSum_succ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)),
      pow_zero, Nat.mul_zero, pow_zero, mul_one,
      ← psSum_mul_left (b * q) (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (by nlinarith))]
    congr 1
    refine psSum_congr fun n ↦ ?_
    rw [mul_pow, ← pow_mul]
    have hexp : (n + 1) * (n + 1) = 1 + (2 * n + n * n) := by ring
    rw [hexp, pow_add, pow_add, pow_one, pow_succ']
    ring
  have hS_fe : ∀ b, S b = 1 + b * q ^ 3 * S (b * q ^ 2) := by
    intro b
    have h1bq2 : (1 + b * q ^ 2).constantCoeff = 1 := by simp [hq]
    have hmul : (1 + b * q ^ 2) * (S b - b * q ^ 3 * S (b * q ^ 2)) = 1 + b * q ^ 2 := by
      have hordS : ∀ c : R⟦X⟧, ∀ n d, d < n →
          (c ^ n * q ^ (n * (n + 3) / 2) * qPochhammer (-q) q n *
            PowerSeries.invOfUnit (qPochhammer (-c * q ^ 2) (q ^ 2) (n + 1)) 1).coeff d = 0 := by
        intro c n d hd
        rw [show c ^ n * q ^ (n * (n + 3) / 2) * qPochhammer (-q) q n *
            PowerSeries.invOfUnit (qPochhammer (-c * q ^ 2) (q ^ 2) (n + 1)) 1 =
          (c ^ n * qPochhammer (-q) q n *
            PowerSeries.invOfUnit (qPochhammer (-c * q ^ 2) (q ^ 2) (n + 1)) 1) *
            q ^ (n * (n + 3) / 2) by ring]
        exact coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri3 n))
      let T : ℕ → R⟦X⟧ := fun m ↦
        b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m *
          PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) m) 1
      have hT_ord : ∀ m d, d < m → (T m).coeff d = 0 := by
        intro m d hd
        dsimp only [T]
        rw [show b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m *
            PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) m) 1 =
          (b ^ (m + 1) * qPochhammer (-q) q m *
            PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) m) 1) *
            q ^ ((m + 1) * (m + 4) / 2) by ring]
        have hle : m + 1 ≤ (m + 1) * (m + 4) / 2 := by
          have : 2 * (m + 1) ≤ (m + 1) * (m + 4) := by nlinarith
          omega
        exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
      have hT0 : T 0 = b * q ^ 2 := by
        dsimp only [T]
        simp [invOfUnit_one_eq_one]
      have hSb_split : (1 + b * q ^ 2) * S b =
          1 + psSum (fun m ↦ b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
            PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) := by
        dsimp only [S]
        rw [psSum_succ (hordS b), mul_add]
        congr 1
        · simp only [pow_zero, Nat.zero_mul, Nat.zero_div, zero_add, qPochhammer_zero,
            qPochhammer_one, mul_one, one_mul, neg_mul, sub_neg_eq_add]
          exact mul_invOfUnit_of_eq_one h1bq2
        · rw [← psSum_mul_left (1 + b * q ^ 2) (fun m d hd ↦ hordS b (m + 1) d (by omega))]
          refine psSum_congr fun m ↦ ?_
          have hpoch : qPochhammer (-b * q ^ 2) (q ^ 2) (m + 2) =
              (1 + b * q ^ 2) * qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) := by
            rw [qPochhammer_succ', neg_mul, sub_neg_eq_add]
            congr 2; ring
          have hcc : (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one (by simp [hq]) (m + 1)
          rw [show m + 1 + 1 = m + 2 by omega, hpoch, ← invOfUnit_mul_invOfUnit h1bq2 hcc,
            show m + 1 + 3 = m + 4 by omega]
          calc (1 + b * q ^ 2) *
                (b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
                  (PowerSeries.invOfUnit (1 + b * q ^ 2) 1 *
                    PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1))
              = ((1 + b * q ^ 2) * PowerSeries.invOfUnit (1 + b * q ^ 2) 1) *
                  (b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
                    PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) := by ring
            _ = _ := by rw [mul_invOfUnit_of_eq_one h1bq2, one_mul]
      have hSq_eq : (1 + b * q ^ 2) * (b * q ^ 3 * S (b * q ^ 2)) =
          psSum (fun m ↦ (1 + b * q ^ 2) * b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2 + (m + 1)) *
            qPochhammer (-q) q m *
            PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) := by
        dsimp only [S]
        rw [← mul_assoc, ← psSum_mul_left ((1 + b * q ^ 2) * (b * q ^ 3)) (hordS (b * q ^ 2))]
        refine psSum_congr fun m ↦ ?_
        have hba : -(b * q ^ 2) * q ^ 2 = -b * q ^ 4 := by ring
        have hexp : 3 + (2 * m + m * (m + 3) / 2) = (m + 1) * (m + 4) / 2 + (m + 1) := by
          have := tri3_succ m; omega
        rw [hba, mul_pow, ← pow_mul]
        calc (1 + b * q ^ 2) * (b * q ^ 3) *
              (b ^ m * q ^ (2 * m) * q ^ (m * (m + 3) / 2) * qPochhammer (-q) q m *
                PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1)
            = (1 + b * q ^ 2) * (b * b ^ m) * (q ^ 3 * (q ^ (2 * m) * q ^ (m * (m + 3) / 2))) *
                qPochhammer (-q) q m *
                PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1 := by ring
          _ = _ := by rw [← pow_succ', ← pow_add, ← pow_add, hexp]
      rw [mul_sub, hSb_split, hSq_eq, add_sub_assoc, ← psSum_sub]
      have hcongr : psSum (fun m ↦
            b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
              PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1 -
            (1 + b * q ^ 2) * b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2 + (m + 1)) *
              qPochhammer (-q) q m *
              PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1) =
          psSum (fun m ↦ T m - T (m + 1)) := by
        refine psSum_congr fun m ↦ ?_
        dsimp only [T]
        have hcc_m1 : (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp [hq]) (m + 1)
        have hcc_m : (qPochhammer (-b * q ^ 4) (q ^ 2) m).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp [hq]) m
        apply (isUnit_of_constantCoeff_eq_one hcc_m1).mul_right_cancel
        have hinv1 := invOfUnit_mul_of_eq_one hcc_m1
        have hinv0 := invOfUnit_mul_of_eq_one hcc_m
        have hpsucc : qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) =
            qPochhammer (-b * q ^ 4) (q ^ 2) m * (1 + b * q ^ (2 * m + 4)) := by
          rw [qPochhammer_succ, ← pow_mul, show (-b * q ^ 4) * q ^ (2 * m) = -(b * q ^ (2 * m + 4)) by
            rw [show 2 * m + 4 = 4 + 2 * m by omega, pow_add]; ring, sub_neg_eq_add]
        have hqsucc : qPochhammer (-q) q (m + 1) = qPochhammer (-q) q m * (1 + q ^ (m + 1)) := by
          rw [qPochhammer_succ, neg_mul, ← pow_succ', sub_neg_eq_add]
        have hexp1 : (m + 1 + 1) * (m + 1 + 4) / 2 = (m + 1) * (m + 4) / 2 + (m + 3) :=
          tri3_succ (m + 1)
        rw [sub_mul, sub_mul]
        have hL1 : b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q (m + 1) *
              PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1 *
              qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) =
            b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m * (1 + q ^ (m + 1)) := by
          rw [mul_assoc, hinv1, mul_one, hqsucc]; ring
        have hL2 : (1 + b * q ^ 2) * b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2 + (m + 1)) *
              qPochhammer (-q) q m *
              PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1 *
              qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) =
            (1 + b * q ^ 2) * b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * q ^ (m + 1) *
              qPochhammer (-q) q m := by
          rw [mul_assoc, hinv1, mul_one, pow_add]; ring
        have hR1 : b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m *
              PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) m) 1 *
              qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) =
            b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m *
              (1 + b * q ^ (2 * m + 4)) := by
          rw [hpsucc, ← mul_assoc, mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv0, mul_one]
        have hR2 : b ^ (m + 1 + 1) * q ^ ((m + 1 + 1) * (m + 1 + 4) / 2) * qPochhammer (-q) q (m + 1) *
              PowerSeries.invOfUnit (qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1)) 1 *
              qPochhammer (-b * q ^ 4) (q ^ 2) (m + 1) =
            b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m *
              (b * q ^ (m + 3) * (1 + q ^ (m + 1))) := by
          rw [mul_assoc, hinv1, mul_one, hexp1, pow_add, pow_succ, hqsucc]; ring
        rw [hL1, hL2, hR1, hR2]
        have hq24 : q ^ (2 * m + 4) = q ^ (m + 3) * q ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hq23 : q ^ 2 * q ^ (m + 1) = q ^ (m + 3) := by
          rw [← pow_add]; congr 1; omega
        rw [hq24]
        linear_combination -(b ^ (m + 1) * q ^ ((m + 1) * (m + 4) / 2) * qPochhammer (-q) q m * b) * hq23
      rw [hcongr, psSum_telescope hT_ord, hT0]
    have hunit : IsUnit (1 + b * q ^ 2) := isUnit_of_constantCoeff_eq_one h1bq2
    have hsub1 : S b - b * q ^ 3 * S (b * q ^ 2) = 1 :=
      hunit.mul_left_cancel (by rw [hmul, mul_one])
    linear_combination hsub1
  have hRHS_fe : ∀ b, RHS b = 1 + b * q * RHS (b * q ^ 2) := by
    intro b
    dsimp only [RHS]
    rw [hS_fe b]
    ring
  rw [← hRHS_eq a]
  exact eq_of_qdiff_eq hq (fun _ ↦ 1) (fun b ↦ b) L RHS hL_fe hRHS_fe a

/-- Catalog ID: LN_p028_pt_tri
Lost Notebook p. 28 (Andrews & Berndt, Part II, Ch. 6), flagship triangular-exponent partial theta
expansion over any commutative ring `R`:
$$\sum_{n=0}^{\infty} (-a)^n q^{n(n+1)/2}
  = \sum_{n=0}^{\infty} \frac{(-1)^n a^{2n} q^{n(n+1)} (q; q^2)_n}{(-a q; q)_{2n+1}}.$$ -/
theorem LN_p028_pt_tri (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2)) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) *
        qPochhammer q (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * n + 1)) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum (fun n ↦ (-b) ^ n * q ^ (n * (n + 1) / 2))
  let RHS : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) *
      qPochhammer q (q ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1)
  have hL_fe : ∀ b, L b = 1 + (-b) * q * L (b * q) := by
    intro b
    dsimp only [L]
    rw [psSum_succ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n))),
      pow_zero, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one,
      ← psSum_mul_left ((-b) * q) (fun n d hd ↦
        coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n)))]
    congr 1
    refine psSum_congr fun n ↦ ?_
    rw [tri_succ, pow_add q, show -(b * q) = (-b) * q by ring, mul_pow, pow_succ (-b) n, pow_succ q n]
    ring
  have hRHS_fe : ∀ b, RHS b = 1 + (-b) * q * RHS (b * q) := by
    intro b
    have hordR : ∀ c : R⟦X⟧, ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * c ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q (2 * n + 1)) 1).coeff d = 0 := by
      intro c n d hd
      rw [show (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q (2 * n + 1)) 1 =
        ((-1 : R⟦X⟧) ^ n * c ^ (2 * n) * qPochhammer q (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q (2 * n + 1)) 1) * q ^ (n * (n + 1)) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    let U : ℕ → R⟦X⟧ := fun n ↦
      (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n)) 1
    have hU_ord : ∀ n d, d < n → (U n).coeff d = 0 := by
      intro n d hd
      dsimp only [U]
      rw [show (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n)) 1 =
        ((-1 : R⟦X⟧) ^ n * b ^ (2 * n) * qPochhammer q (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n)) 1) * q ^ (n * (n + 1)) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    have hU0 : U 0 = 1 := by simp [U, invOfUnit_one_eq_one]
    have hsum : RHS b + b * q * RHS (b * q) = 1 := by
      dsimp only [RHS]
      rw [← psSum_mul_left (b * q) (hordR (b * q)), ← psSum_add]
      have hcongr : psSum (fun n ↦
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1 +
            b * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1)) *
              qPochhammer q (q ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q (2 * n + 1)) 1)) =
          psSum (fun n ↦ U n - U (n + 1)) := by
        refine psSum_congr fun n ↦ ?_
        dsimp only [U]
        have hcc2 : (qPochhammer (-b * q) q (2 * n + 2)).constantCoeff = 1 :=
          cc_neg_qPochhammer hq b (2 * n + 2)
        have hcc1 : (qPochhammer (-b * q) q (2 * n + 1)).constantCoeff = 1 :=
          cc_neg_qPochhammer hq b (2 * n + 1)
        have hcc0 : (qPochhammer (-b * q) q (2 * n)).constantCoeff = 1 :=
          cc_neg_qPochhammer hq b (2 * n)
        have hcc1' : (qPochhammer (-(b * q) * q) q (2 * n + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * n + 1)
        apply (isUnit_of_constantCoeff_eq_one hcc2).mul_right_cancel
        have hinv2 := invOfUnit_mul_of_eq_one hcc2
        have hinv1 := invOfUnit_mul_of_eq_one hcc1
        have hinv0 := invOfUnit_mul_of_eq_one hcc0
        have hinv1' := invOfUnit_mul_of_eq_one hcc1'
        have hp_21 : qPochhammer (-b * q) q (2 * n + 2) =
            qPochhammer (-b * q) q (2 * n + 1) * (1 + b * q ^ (2 * n + 2)) := by
          rw [qPochhammer_succ, show (-b * q) * q ^ (2 * n + 1) = -(b * q ^ (2 * n + 2)) by
            rw [pow_succ']; ring, sub_neg_eq_add]
        have hp_20 : qPochhammer (-b * q) q (2 * n + 2) =
            qPochhammer (-b * q) q (2 * n) * ((1 + b * q ^ (2 * n + 1)) * (1 + b * q ^ (2 * n + 2))) := by
          rw [hp_21, qPochhammer_succ, show (-b * q) * q ^ (2 * n) = -(b * q ^ (2 * n + 1)) by
            rw [pow_succ']; ring, sub_neg_eq_add, mul_assoc]
        have hp_2s : qPochhammer (-b * q) q (2 * n + 2) =
            qPochhammer (-(b * q) * q) q (2 * n + 1) * (1 + b * q) := by
          rw [qPochhammer_succ', neg_mul, sub_neg_eq_add, mul_comm]
        have hq_odd : qPochhammer q (q ^ 2) (n + 1) = qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
          rw [qPochhammer_succ, ← pow_mul, ← pow_succ']
        rw [add_mul, sub_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
        have hT1 : (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 1)) 1 *
              qPochhammer (-b * q) q (2 * n + 2) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
              (1 + b * q ^ (2 * n + 2)) := by
          rw [hp_21, ← mul_assoc, mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv1, mul_one]
        have hT2 : b * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1)) *
              qPochhammer q (q ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q (2 * n + 1)) 1) *
              qPochhammer (-b * q) q (2 * n + 2) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
              (b * q ^ (2 * n + 1) * (1 + b * q)) := by
          rw [hp_2s]
          calc b * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1)) *
                qPochhammer q (q ^ 2) n *
                PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q (2 * n + 1)) 1) *
                (qPochhammer (-(b * q) * q) q (2 * n + 1) * (1 + b * q))
              = (PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q (2 * n + 1)) 1 *
                  qPochhammer (-(b * q) * q) q (2 * n + 1)) *
                  ((-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
                    (b * (q * q ^ (2 * n)) * (1 + b * q))) := by rw [mul_pow]; ring
            _ = _ := by rw [hinv1', one_mul, ← pow_succ']
        have hU1 : (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n)) 1 *
              qPochhammer (-b * q) q (2 * n + 2) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
              ((1 + b * q ^ (2 * n + 1)) * (1 + b * q ^ (2 * n + 2))) := by
          rw [hp_20, ← mul_assoc, mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv0, mul_one]
        have hU2 : (-1 : R⟦X⟧) ^ (n + 1) * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 1 + 1)) *
              qPochhammer q (q ^ 2) (n + 1) *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q (2 * n + 2)) 1 *
              qPochhammer (-b * q) q (2 * n + 2) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n *
              (-b ^ 2 * q ^ (2 * n + 2) * (1 - q ^ (2 * n + 1))) := by
          rw [mul_assoc, hinv2, mul_one, hq_odd,
            show (n + 1) * (n + 1 + 1) = n * (n + 1) + (2 * n + 2) by ring,
            pow_add, pow_add b (2 * n) 2, pow_succ]
          ring
        rw [hT1, hT2, hU1, hU2]
        have hqmul : q ^ (2 * n + 1) * q = q ^ (2 * n + 2) := (pow_succ q (2 * n + 1)).symm
        linear_combination
          ((-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1)) * qPochhammer q (q ^ 2) n * b ^ 2) * hqmul
      rw [hcongr, psSum_telescope hU_ord, hU0]
    linear_combination hsum
  exact eq_of_qdiff_eq hq (fun _ ↦ 1) (fun b ↦ -b) L RHS hL_fe hRHS_fe a

/-- Division-free 1-step Rogers–Fine functional equation for
`G(A, B, Q, t) = ∑_{n ≥ 0} (A; Q)_n / (B; Q)_n * t^n`, requiring only
`B.constantCoeff = 0`, `Q.constantCoeff = 0`, `t.constantCoeff = 0`. -/
private lemma rogersFineGen_functional_eq (A : R⟦X⟧) {B Q t : R⟦X⟧}
    (hB : B.constantCoeff = 0) (hQ : Q.constantCoeff = 0) (ht : t.constantCoeff = 0) :
    (1 - t) * psSum (fun n ↦ qPochhammer A Q n * PowerSeries.invOfUnit (qPochhammer B Q n) 1 * t ^ n) =
      (1 - A * t) +
        (1 - A) * (B - A * t * Q) * t * PowerSeries.invOfUnit (1 - B) 1 *
          psSum (fun n ↦ qPochhammer (A * Q) Q n *
            PowerSeries.invOfUnit (qPochhammer (B * Q) Q n) 1 * (t * Q) ^ n) := by
  let term : R⟦X⟧ → R⟦X⟧ → R⟦X⟧ → ℕ → R⟦X⟧ := fun A' B' t' n ↦
    qPochhammer A' Q n * PowerSeries.invOfUnit (qPochhammer B' Q n) 1 * t' ^ n
  have hBQ : (B * Q).constantCoeff = 0 := by simp [hB]
  have htQ : (t * Q).constantCoeff = 0 := by simp [ht]
  have h1B : (1 - B).constantCoeff = 1 := by simp [hB]
  have hf : ∀ n d, d < n → (term A B t n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt ht hd
  have hfQ : ∀ n d, d < n → (term (A * Q) (B * Q) (t * Q) n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt htQ hd
  have hshift_term : ∀ m : ℕ,
      (1 - A) * t * PowerSeries.invOfUnit (1 - B) 1 * term (A * Q) (B * Q) (t * Q) m =
        term A B t (m + 1) * Q ^ m := by
    intro m
    dsimp only [term]
    have hinv_split : PowerSeries.invOfUnit (1 - B) 1 *
        PowerSeries.invOfUnit (qPochhammer (B * Q) Q m) 1 =
        PowerSeries.invOfUnit (qPochhammer B Q (m + 1)) 1 := by
      rw [invOfUnit_mul_invOfUnit h1B (constantCoeff_qPochhammer_eq_one hBQ m), ← qPochhammer_succ']
    calc (1 - A) * t * PowerSeries.invOfUnit (1 - B) 1 *
          (qPochhammer (A * Q) Q m * PowerSeries.invOfUnit (qPochhammer (B * Q) Q m) 1 * (t * Q) ^ m)
        = ((1 - A) * qPochhammer (A * Q) Q m) *
            (PowerSeries.invOfUnit (1 - B) 1 * PowerSeries.invOfUnit (qPochhammer (B * Q) Q m) 1) *
            (t * t ^ m) * Q ^ m := by rw [mul_pow]; ring
      _ = _ := by rw [← qPochhammer_succ', hinv_split, ← pow_succ']
  have hLHS_exp : (1 - t) * psSum (term A B t) =
      1 + psSum (fun m ↦ term A B t (m + 1) - t * term A B t m) := by
    rw [sub_mul, one_mul]
    conv_lhs => arg 1; rw [psSum_succ hf]
    rw [← psSum_mul_left t hf,
      show term A B t 0 = 1 by simp [term, invOfUnit_one_eq_one],
      add_sub_assoc, ← psSum_sub]
  have hRHS_exp : (1 - A * t) +
      (1 - A) * (B - A * t * Q) * t * PowerSeries.invOfUnit (1 - B) 1 *
        psSum (term (A * Q) (B * Q) (t * Q)) =
      1 + psSum (fun m ↦ B * (term A B t (m + 1) * Q ^ m) -
        A * (term A B t m * t * Q ^ m)) := by
    have hmul_sum : (1 - A) * t * PowerSeries.invOfUnit (1 - B) 1 *
        psSum (term (A * Q) (B * Q) (t * Q)) =
        psSum (fun m ↦ term A B t (m + 1) * Q ^ m) := by
      rw [← psSum_mul_left _ hfQ]
      exact psSum_congr hshift_term
    have hord_shifted : ∀ m d, d < m → (term A B t (m + 1) * Q ^ m).coeff d = 0 :=
      fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hQ hd
    have hord_A : ∀ m d, d < m → (term A B t m * t * Q ^ m).coeff d = 0 :=
      fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hQ hd
    have hA : A * t + A * t * Q * psSum (fun m ↦ term A B t (m + 1) * Q ^ m) =
        A * psSum (fun m ↦ term A B t m * t * Q ^ m) := by
      rw [psSum_succ hord_A,
        show term A B t 0 = 1 by simp [term, invOfUnit_one_eq_one],
        one_mul, pow_zero, mul_one, mul_add,
        ← psSum_mul_left (A * t * Q) hord_shifted,
        ← psSum_mul_left A (fun m d hd ↦ hord_A (m + 1) d (by omega))]
      congr 1
      refine psSum_congr fun m ↦ ?_
      rw [pow_succ']
      ring
    calc (1 - A * t) +
          (1 - A) * (B - A * t * Q) * t * PowerSeries.invOfUnit (1 - B) 1 *
            psSum (term (A * Q) (B * Q) (t * Q))
        = (1 - A * t) + (B - A * t * Q) *
            ((1 - A) * t * PowerSeries.invOfUnit (1 - B) 1 *
              psSum (term (A * Q) (B * Q) (t * Q))) := by ring
      _ = 1 + B * psSum (fun m ↦ term A B t (m + 1) * Q ^ m) -
            (A * t + A * t * Q * psSum (fun m ↦ term A B t (m + 1) * Q ^ m)) := by
            rw [hmul_sum]; ring
      _ = 1 + (B * psSum (fun m ↦ term A B t (m + 1) * Q ^ m) -
            A * psSum (fun m ↦ term A B t m * t * Q ^ m)) := by rw [hA]; ring
      _ = 1 + psSum (fun m ↦ B * (term A B t (m + 1) * Q ^ m) -
            A * (term A B t m * t * Q ^ m)) := by
            rw [← psSum_mul_left B hord_shifted, ← psSum_mul_left A hord_A, ← psSum_sub]
  change (1 - t) * psSum (term A B t) =
    (1 - A * t) + (1 - A) * (B - A * t * Q) * t * PowerSeries.invOfUnit (1 - B) 1 *
      psSum (term (A * Q) (B * Q) (t * Q))
  rw [hLHS_exp, hRHS_exp]
  congr 1
  refine psSum_congr fun m ↦ ?_
  dsimp only [term]
  have hu : IsUnit (qPochhammer B Q (m + 1)) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hB (m + 1))
  apply hu.mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := Q) hB (m + 1))
  have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := Q) hB m)
  have hpA : qPochhammer A Q (m + 1) = qPochhammer A Q m * (1 - A * Q ^ m) :=
    qPochhammer_succ A Q m
  have hpB : qPochhammer B Q (m + 1) = qPochhammer B Q m * (1 - B * Q ^ m) :=
    qPochhammer_succ B Q m
  calc (qPochhammer A Q (m + 1) * PowerSeries.invOfUnit (qPochhammer B Q (m + 1)) 1 * t ^ (m + 1) -
        t * (qPochhammer A Q m * PowerSeries.invOfUnit (qPochhammer B Q m) 1 * t ^ m)) *
        qPochhammer B Q (m + 1)
      = qPochhammer A Q (m + 1) * t ^ (m + 1) *
          (PowerSeries.invOfUnit (qPochhammer B Q (m + 1)) 1 * qPochhammer B Q (m + 1)) -
        qPochhammer A Q m * t ^ (m + 1) *
          (PowerSeries.invOfUnit (qPochhammer B Q m) 1 * qPochhammer B Q m) * (1 - B * Q ^ m) := by
          rw [sub_mul]; congr 1
          · ring
          · rw [hpB, pow_succ']; ring
    _ = qPochhammer A Q m * t ^ (m + 1) * Q ^ m * (B - A) := by
          rw [hinv1, hinv0, mul_one, mul_one, hpA]; ring
    _ = B * (qPochhammer A Q (m + 1) * t ^ (m + 1) * Q ^ m) *
          (PowerSeries.invOfUnit (qPochhammer B Q (m + 1)) 1 * qPochhammer B Q (m + 1)) -
        A * (qPochhammer A Q m * t ^ (m + 1) * Q ^ m) *
          (PowerSeries.invOfUnit (qPochhammer B Q m) 1 * qPochhammer B Q m) * (1 - B * Q ^ m) := by
          rw [hinv1, hinv0, mul_one, mul_one, hpA]; ring
    _ = (B * (qPochhammer A Q (m + 1) * PowerSeries.invOfUnit (qPochhammer B Q (m + 1)) 1 *
            t ^ (m + 1) * Q ^ m) -
          A * (qPochhammer A Q m * PowerSeries.invOfUnit (qPochhammer B Q m) 1 * t ^ m * t * Q ^ m)) *
          qPochhammer B Q (m + 1) := by
          rw [sub_mul]; congr 1
          · ring
          · rw [hpB, pow_succ']; ring

/-- Catalog ID: LN_p029_pt_01
Lost Notebook p. 29 (Andrews & Berndt, Part II, Ch. 6), top parametric partial theta identity
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} (-a q)^n \frac{(-a q; q^2)_n}{(-a q^2; q^2)_n}
  = \sum_{n=0}^{\infty} (-a)^n q^{n(n+1)/2}.$$ -/
theorem LN_p029_pt_01 (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a * q) ^ n * qPochhammer (-a * q) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) n) 1) =
      psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2)) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let F : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ (-b * q) ^ n * qPochhammer (-b * q) (q ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2) (q ^ 2) n) 1)
  let G : R⟦X⟧ → R⟦X⟧ := fun b ↦ psSum (fun n ↦ (-b) ^ n * q ^ (n * (n + 1) / 2))
  have hF_fe : ∀ b, F b = (1 - b * q) + b ^ 2 * q ^ 2 * q * F (b * q ^ 2) := by
    intro b
    have h1bq : (1 + b * q).constantCoeff = 1 := by simp [hq]
    have h1bq2 : (1 + b * q ^ 2).constantCoeff = 1 := by simp [hq]
    have hgen := rogersFineGen_functional_eq (-b * q) (B := -b * q ^ 2) (Q := q ^ 2) (t := -b * q)
      (by simp [hq]) hq2 (by simp [hq])
    have hF_rw : ∀ c : R⟦X⟧,
        psSum (fun n ↦ qPochhammer (-c * q) (q ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer (-c * q ^ 2) (q ^ 2) n) 1 * (-c * q) ^ n) = F c :=
      fun c ↦ psSum_congr fun n ↦ by ring
    have hshift : psSum (fun n ↦ qPochhammer (-b * q * q ^ 2) (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-b * q ^ 2 * q ^ 2) (q ^ 2) n) 1 *
        (-b * q * q ^ 2) ^ n) = F (b * q ^ 2) := by
      rw [← hF_rw (b * q ^ 2)]
      refine psSum_congr fun n ↦ ?_
      have h1 : -b * q * q ^ 2 = -(b * q ^ 2) * q := by ring
      have h2 : -b * q ^ 2 * q ^ 2 = -(b * q ^ 2) * q ^ 2 := by ring
      rw [h1, h2]
    rw [hF_rw b, hshift] at hgen
    apply (isUnit_of_constantCoeff_eq_one h1bq).mul_left_cancel
    have hcoeff : (1 - -b * q) * (-b * q ^ 2 - -b * q * (-b * q) * q ^ 2) * (-b * q) *
        PowerSeries.invOfUnit (1 - -b * q ^ 2) 1 = (1 + b * q) * (b ^ 2 * q ^ 2 * q) := by
      have hinv := mul_invOfUnit_of_eq_one h1bq2
      calc (1 - -b * q) * (-b * q ^ 2 - -b * q * (-b * q) * q ^ 2) * (-b * q) *
            PowerSeries.invOfUnit (1 - -b * q ^ 2) 1
          = (1 + b * q) * (b ^ 2 * q ^ 2 * q) *
              ((1 + b * q ^ 2) * PowerSeries.invOfUnit (1 + b * q ^ 2) 1) := by
              rw [show (1 : R⟦X⟧) - -b * q ^ 2 = 1 + b * q ^ 2 by ring]; ring
        _ = (1 + b * q) * (b ^ 2 * q ^ 2 * q) := by rw [hinv, mul_one]
    have h1t : (1 : R⟦X⟧) - -b * q = 1 + b * q := by ring
    have h1at : (1 : R⟦X⟧) - -b * q * (-b * q) = (1 + b * q) * (1 - b * q) := by ring
    rw [hcoeff, h1t, h1at] at hgen
    rw [hgen]
    ring
  have hG_step : ∀ b, G b = 1 - b * q * G (b * q) := by
    intro b
    dsimp only [G]
    rw [psSum_succ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n))),
      pow_zero, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one,
      ← psSum_mul_left (b * q) (fun n d hd ↦
        coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n))),
      sub_eq_add_neg, ← psSum_neg]
    congr 1
    refine psSum_congr fun n ↦ ?_
    rw [tri_succ, pow_add q, show -(b * q) = (-b) * q by ring, mul_pow, pow_succ (-b) n, pow_succ q n]
    ring
  have hG_fe : ∀ b, G b = (1 - b * q) + b ^ 2 * q ^ 2 * q * G (b * q ^ 2) := by
    intro b
    have h1 := hG_step b
    have h2 := hG_step (b * q)
    rw [h2, show b * q * q = b * q ^ 2 by ring] at h1
    rw [h1]
    ring
  exact eq_of_qdiff_eq hq (fun b ↦ 1 - b * q) (fun b ↦ b ^ 2 * q ^ 2) F G hF_fe hG_fe a

end FlagshipPartialTheta

/-! ### Section 3: Rogers–Fine Transformation & Pentagonal Partial Theta Chain
(`LN_p036_pt_rf1`, `LN_p037_pt_01`, `LN_p036_pt_rf2`, `LN_p037_pt_02a`, `LN_p037_pt_02b`) -/

section RogersFinePentagonal

variable {R : Type*} [CommRing R]

private lemma rf1_lhs_eq_odd_chain (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1) =
      psSum (fun m ↦ a ^ (2 * m) * q ^ (m * (2 * m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1) := by
  rw [psSum_pair_even_odd (fun n d hd ↦ by
    rw [show (-a) ^ n * q ^ (n * (n + 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1 =
      ((-a) ^ n * PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1) * q ^ (n * (n + 1) / 2) by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n)))]
  refine psSum_congr fun m ↦ ?_
  have hcc1 : (qPochhammer (-a * q) q (2 * m + 1)).constantCoeff = 1 :=
    cc_neg_qPochhammer hq a (2 * m + 1)
  have hcc0 : (qPochhammer (-a * q) q (2 * m)).constantCoeff = 1 :=
    cc_neg_qPochhammer hq a (2 * m)
  apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one hcc1
  have hinv0 := invOfUnit_mul_of_eq_one hcc0
  have hpsucc : qPochhammer (-a * q) q (2 * m + 1) =
      qPochhammer (-a * q) q (2 * m) * (1 + a * q ^ (2 * m + 1)) := by
    rw [qPochhammer_succ, show (-a * q) * q ^ (2 * m) = -(a * q ^ (2 * m + 1)) by
      rw [pow_succ']; ring, sub_neg_eq_add]
  have he1 : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) := by
    rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have he2 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = m * (2 * m + 1) + (2 * m + 1) := by
    rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * (m * (2 * m + 1) + (2 * m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hneg2 : (-a) ^ (2 * m) = a ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hneg21 : (-a) ^ (2 * m + 1) = -(a ^ (2 * m) * a) := by
    rw [pow_succ, hneg2]; ring
  rw [add_mul, he1, he2, hneg2, hneg21, pow_add]
  calc a ^ (2 * m) * q ^ (m * (2 * m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m)) 1 *
        qPochhammer (-a * q) q (2 * m + 1) +
      -(a ^ (2 * m) * a) * (q ^ (m * (2 * m + 1)) * q ^ (2 * m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1 *
        qPochhammer (-a * q) q (2 * m + 1)
      = a ^ (2 * m) * q ^ (m * (2 * m + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m)) 1 * qPochhammer (-a * q) q (2 * m)) *
          (1 + a * q ^ (2 * m + 1)) -
        a ^ (2 * m) * a * q ^ (m * (2 * m + 1)) * q ^ (2 * m + 1) *
          (PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1 *
            qPochhammer (-a * q) q (2 * m + 1)) := by
          conv_lhs => arg 1; rw [hpsucc]
          ring
    _ = a ^ (2 * m) * q ^ (m * (2 * m + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1 *
            qPochhammer (-a * q) q (2 * m + 1)) := by
          rw [hinv0, hinv1]; ring
    _ = _ := by ring

/-- Catalog ID: LN_p036_pt_rf1
Lost Notebook pp. 36, 38 (Andrews & Berndt, Part II, Ch. 6), parametric Rogers–Fine transformation
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \frac{(-a)^n q^{n(n+1)/2}}{(-a q; q)_n}
  = \sum_{n=0}^{\infty} \frac{(-a q)^n}{(-a q^2; q^2)_n}.$$ -/
theorem LN_p036_pt_rf1 (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-a) ^ n * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1) =
      psSum (fun n ↦ (-a * q) ^ n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) n) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hrf := rogers_fine_identity (0 : R⟦X⟧) (-a) hq2 (by simp [hq] : (-a * q).constantCoeff = 0)
  have hrf_lhs : rogersFineLHS (0 : R⟦X⟧) (-a) (q ^ 2) (-a * q) =
      psSum (fun n ↦ (-a * q) ^ n *
        PowerSeries.invOfUnit (qPochhammer (-a * q ^ 2) (q ^ 2) n) 1) := by
    unfold rogersFineLHS
    refine psSum_congr fun n ↦ ?_
    unfold rogersFineLHSTerm
    rw [zero_mul, qPochhammer_zero_left, one_mul, mul_comm]
  have hrf_rhs : rogersFineRHS (0 : R⟦X⟧) (-a) (q ^ 2) (-a * q) =
      psSum (fun m ↦ a ^ (2 * m) * q ^ (m * (2 * m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1) := by
    unfold rogersFineRHS
    refine psSum_congr fun m ↦ ?_
    unfold rogersFineRHSTerm
    have hhom : qPochhammerHom (-a) (0 * (-a * q) * q ^ 2) (q ^ 2) m = (-a) ^ m := by
      simp [qPochhammerHom]
    have hden : qPochhammer (-a * q ^ 2) (q ^ 2) m * qPochhammer (-a * q) (q ^ 2) (m + 1) =
        qPochhammer (-a * q) q (2 * m + 1) := by
      rw [qPochhammer_succ' (-a * q) q (2 * m), qPochhammer_mul_two,
        qPochhammer_succ' (-a * q) (q ^ 2) m]
      have h1 : -a * q * q = -a * q ^ 2 := by ring
      have h2 : -a * q * q ^ 2 = -a * q ^ 2 * q := by ring
      rw [h1, h2]
      ring
    rw [zero_mul, qPochhammer_zero_left, one_mul, hhom, zero_mul, zero_mul, sub_zero, mul_one,
      hden, ← pow_mul, show -a * q = (-a) * q by ring, mul_pow]
    have h1 : (-a) ^ m * (-a) ^ m = a ^ (2 * m) := by
      rw [← mul_pow, neg_mul_neg, ← sq, ← pow_mul]
    have h2 : q ^ m * q ^ (2 * (m * m)) = q ^ (m * (2 * m + 1)) := by
      rw [← pow_add]; congr 1; ring
    calc (-a) ^ m * ((-a) ^ m * q ^ m) * q ^ (2 * (m * m)) *
          PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1
        = ((-a) ^ m * (-a) ^ m) * (q ^ m * q ^ (2 * (m * m))) *
            PowerSeries.invOfUnit (qPochhammer (-a * q) q (2 * m + 1)) 1 := by ring
      _ = _ := by rw [h1, h2]
  rw [rf1_lhs_eq_odd_chain a hq, ← hrf_rhs, ← hrf, hrf_lhs]

/-- Catalog ID: LN_p037_pt_01
Lost Notebook p. 37 (Andrews & Berndt, Part II, Entry 6.3.11), flagship parametric pentagonal
partial theta identity over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \left(a^{3n} q^{n(3n+1)/2} - a^{3n+2} q^{(n+1)(3n+2)/2}\right)
  = \sum_{n=0}^{\infty} \frac{(-1)^n a^{2n} q^{n(n+1)/2}}{(-a q; q)_n}.$$ -/
theorem LN_p037_pt_01 (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ a ^ (3 * n) * q ^ (n * (3 * n + 1) / 2) -
        a ^ (3 * n + 2) * q ^ ((n + 1) * (3 * n + 2) / 2)) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * a ^ (2 * n) * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-a * q) q n) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ b ^ (3 * n) * q ^ (n * (3 * n + 1) / 2) -
      b ^ (3 * n + 2) * q ^ ((n + 1) * (3 * n + 2) / 2))
  let RHS : R⟦X⟧ → R⟦X⟧ := fun b ↦
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * b ^ (2 * n) * q ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-b * q) q n) 1)
  have hL_ord : ∀ b : R⟦X⟧, ∀ n d, d < n →
      (b ^ (3 * n) * q ^ (n * (3 * n + 1) / 2) -
        b ^ (3 * n + 2) * q ^ ((n + 1) * (3 * n + 2) / 2)).coeff d = 0 := by
    intro b n d hd
    rw [map_sub, coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_pent n)),
      coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (by
        have := le_pent n; have := pent_comp n; omega)), sub_zero]
  have hL_fe : ∀ b, L b = (1 - b ^ 2 * q) + (b ^ 3 * q) * q * L (b * q) := by
    intro b
    dsimp only [L]
    rw [psSum_succ (hL_ord b), ← psSum_mul_left (b ^ 3 * q * q) (hL_ord (b * q))]
    congr 1
    · simp
    · refine psSum_congr fun n ↦ ?_
      rw [mul_pow, mul_pow, show 3 * (n + 1) = 3 * n + 3 by omega,
        show 3 * n + 3 + 2 = 3 * n + 5 by omega,
        show 3 * n + 3 + 1 = 3 * n + 4 by omega]
      have h1 : (n + 1) * (3 * n + 4) / 2 = 2 + (3 * n + n * (3 * n + 1) / 2) := by
        have := pent_succ n; omega
      have h2 : (n + 1 + 1) * (3 * n + 5) / 2 = 2 + (3 * n + 2 + (n + 1) * (3 * n + 2) / 2) := by
        have hp1 := pent_comp (n + 1)
        have hp2 := pent_succ n
        have hp3 := pent_comp n
        rw [show 3 * (n + 1) + 2 = 3 * n + 5 by omega,
          show 3 * (n + 1) + 1 = 3 * n + 4 by omega] at hp1
        omega
      rw [h1, h2, pow_add q, pow_add q, pow_add q, pow_add q, pow_add b (3 * n) 3,
        pow_add b (3 * n) 5, pow_add b (3 * n) 2]
      ring
  have hRHS_fe : ∀ b, RHS b = (1 - b ^ 2 * q) + (b ^ 3 * q) * q * RHS (b * q) := by
    intro b
    have hordR : ∀ c : R⟦X⟧, ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * c ^ (2 * n) * q ^ (n * (n + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q n) 1).coeff d = 0 := by
      intro c n d hd
      rw [show (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * q ^ (n * (n + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q n) 1 =
        ((-1 : R⟦X⟧) ^ n * c ^ (2 * n) *
          PowerSeries.invOfUnit (qPochhammer (-c * q) q n) 1) * q ^ (n * (n + 1) / 2) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n))
    let V : ℕ → R⟦X⟧ := fun n ↦
      (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-b * q) q n) 1
    have hV_ord : ∀ n d, d < n → (V n).coeff d = 0 := by
      intro n d hd
      dsimp only [V]
      rw [show (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-b * q) q n) 1 =
        ((-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) *
          PowerSeries.invOfUnit (qPochhammer (-b * q) q n) 1) * q ^ ((n + 1) * (n + 2) / 2) by ring]
      have hle : n + 1 ≤ (n + 1) * (n + 2) / 2 := by
        have : 2 * (n + 1) ≤ (n + 1) * (n + 2) := by nlinarith
        omega
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hV0 : V 0 = b ^ 2 * q := by simp [V, invOfUnit_one_eq_one]
    have hsub : RHS b - 1 - b ^ 3 * q * q * RHS (b * q) = -(b ^ 2 * q) := by
      dsimp only [RHS]
      rw [psSum_succ (hordR b),
        show (-1 : R⟦X⟧) ^ 0 * b ^ (2 * 0) * q ^ (0 * (0 + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-b * q) q 0) 1 = 1 by simp [invOfUnit_one_eq_one],
        add_sub_cancel_left, ← psSum_mul_left (b ^ 3 * q * q) (hordR (b * q)), ← psSum_sub]
      have hcongr : psSum (fun n ↦
            (-1 : R⟦X⟧) ^ (n + 1) * b ^ (2 * (n + 1)) * q ^ ((n + 1) * (n + 1 + 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q (n + 1)) 1 -
            b ^ 3 * q * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q n) 1)) =
          psSum (fun n ↦ V (n + 1) - V n) := by
        refine psSum_congr fun n ↦ ?_
        dsimp only [V]
        have hcc1 : (qPochhammer (-b * q) q (n + 1)).constantCoeff = 1 :=
          cc_neg_qPochhammer hq b (n + 1)
        have hcc0 : (qPochhammer (-b * q) q n).constantCoeff = 1 :=
          cc_neg_qPochhammer hq b n
        have hcc0' : (qPochhammer (-(b * q) * q) q n).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp [hq]) n
        apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
        have hinv1 := invOfUnit_mul_of_eq_one hcc1
        have hinv0 := invOfUnit_mul_of_eq_one hcc0
        have hinv0' := invOfUnit_mul_of_eq_one hcc0'
        have hp_r : qPochhammer (-b * q) q (n + 1) =
            qPochhammer (-b * q) q n * (1 + b * q ^ (n + 1)) := by
          rw [qPochhammer_succ, show (-b * q) * q ^ n = -(b * q ^ (n + 1)) by
            rw [pow_succ']; ring, sub_neg_eq_add]
        have hp_l : qPochhammer (-b * q) q (n + 1) =
            qPochhammer (-(b * q) * q) q n * (1 + b * q) := by
          rw [qPochhammer_succ', neg_mul, sub_neg_eq_add, mul_comm]
        have hexp_mid : 2 + (2 * n + n * (n + 1) / 2) = (n + 1) * (n + 2) / 2 + (n + 1) := by
          have := tri_succ n; omega
        have hexp_next : (n + 1 + 1) * (n + 1 + 2) / 2 = (n + 1) * (n + 2) / 2 + (n + 2) :=
          tri_succ (n + 1)
        rw [sub_mul, sub_mul]
        have hA : (-1 : R⟦X⟧) ^ (n + 1) * b ^ (2 * (n + 1)) * q ^ ((n + 1) * (n + 1 + 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q (n + 1)) 1 *
              qPochhammer (-b * q) q (n + 1) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) * (-1) := by
          rw [mul_assoc, hinv1, mul_one, pow_succ]; ring
        have hB : b ^ 3 * q * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q n) 1) *
              qPochhammer (-b * q) q (n + 1) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) *
              (b * q ^ (n + 1) * (1 + b * q)) := by
          rw [hp_l]
          calc b ^ 3 * q * q * ((-1 : R⟦X⟧) ^ n * (b * q) ^ (2 * n) * q ^ (n * (n + 1) / 2) *
                PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q n) 1) *
                (qPochhammer (-(b * q) * q) q n * (1 + b * q))
              = (PowerSeries.invOfUnit (qPochhammer (-(b * q) * q) q n) 1 *
                  qPochhammer (-(b * q) * q) q n) *
                  ((-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * b *
                    (q ^ 2 * (q ^ (2 * n) * q ^ (n * (n + 1) / 2))) * (1 + b * q)) := by
                    rw [mul_pow, pow_add b (2 * n) 2]; ring
            _ = _ := by rw [hinv0', one_mul, ← pow_add, ← pow_add, hexp_mid, pow_add]; ring
        have hC : (-1 : R⟦X⟧) ^ (n + 1) * b ^ (2 * (n + 1) + 2) *
              q ^ ((n + 1 + 1) * (n + 1 + 2) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q (n + 1)) 1 *
              qPochhammer (-b * q) q (n + 1) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) *
              (-b ^ 2 * q ^ (n + 2)) := by
          rw [mul_assoc, hinv1, mul_one, hexp_next, pow_add, pow_succ,
            show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add b (2 * n + 2) 2]
          ring
        have hD : (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-b * q) q n) 1 *
              qPochhammer (-b * q) q (n + 1) =
            (-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) *
              (1 + b * q ^ (n + 1)) := by
          rw [hp_r, ← mul_assoc, mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv0, mul_one]
        rw [hA, hB, hC, hD]
        have hqn : q ^ (n + 1) * q = q ^ (n + 2) := (pow_succ q (n + 1)).symm
        linear_combination
          -((-1 : R⟦X⟧) ^ n * b ^ (2 * n + 2) * q ^ ((n + 1) * (n + 2) / 2) * b ^ 2) * hqn
      rw [hcongr, psSum_telescope_neg hV_ord, hV0]
    linear_combination hsub
  exact eq_of_qdiff_eq hq (fun b ↦ 1 - b ^ 2 * q) (fun b ↦ b ^ 3 * q) L RHS hL_fe hRHS_fe a

/-- Catalog ID: LN_p036_pt_rf2
Lost Notebook p. 36, false pentagonal specialization (`a = 1` of `LN_p036_pt_rf1` + `LN_p037_pt_01`)
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \frac{(-q)^n}{(-q^2; q^2)_n}
  = \sum_{n=0}^{\infty} \left(q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}\right).$$ -/
theorem LN_p036_pt_rf2 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ (-q) ^ n * PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) (q ^ 2) n) 1) =
      psSum (fun n ↦ q ^ (n * (3 * n + 1) / 2) - q ^ ((n + 1) * (3 * n + 2) / 2)) := by
  have h1 := LN_p036_pt_rf1 (1 : R⟦X⟧) hq
  have h2 := LN_p037_pt_01 (1 : R⟦X⟧) hq
  simp only [one_pow, one_mul, mul_one, neg_one_mul] at h1 h2
  rw [← h1, ← h2]

/-- Catalog ID: LN_p037_pt_02a
Lost Notebook p. 37, false pentagonal series odd-index Eulerian chain I over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \left(q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}\right)
  = \sum_{n=0}^{\infty} \frac{q^{n(2n+1)}}{(-q; q)_{2n+1}}.$$ -/
theorem LN_p037_pt_02a {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ q ^ (n * (3 * n + 1) / 2) - q ^ ((n + 1) * (3 * n + 2) / 2)) =
      psSum (fun n ↦ q ^ (n * (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 1)) 1) := by
  have h1 := LN_p037_pt_01 (1 : R⟦X⟧) hq
  have h2 := rf1_lhs_eq_odd_chain (1 : R⟦X⟧) hq
  simp only [one_pow, one_mul, mul_one, neg_one_mul] at h1 h2
  rw [h1, h2]

/-- Catalog ID: LN_p037_pt_02b
Lost Notebook p. 37, false pentagonal series even-index Eulerian chain II over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \left(q^{n(3n+1)/2} - q^{(n+1)(3n+2)/2}\right)
  = 1 - \sum_{n=0}^{\infty} \frac{q^{(n+1)(2n+1)}}{(-q; q)_{2n+2}}.$$ -/
theorem LN_p037_pt_02b {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ q ^ (n * (3 * n + 1) / 2) - q ^ ((n + 1) * (3 * n + 2) / 2)) =
      1 - psSum (fun n ↦ q ^ ((n + 1) * (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 2)) 1) := by
  have h1 := LN_p037_pt_01 (1 : R⟦X⟧) hq
  simp only [one_pow, one_mul, mul_one, neg_one_mul] at h1
  rw [h1, psSum_pair_odd_even (fun n d hd ↦ by
    rw [show (-1 : R⟦X⟧) ^ n * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-q) q n) 1 =
      ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (-q) q n) 1) *
        q ^ (n * (n + 1) / 2) by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_tri n)))]
  simp only [pow_zero, Nat.zero_mul, Nat.zero_div, qPochhammer_zero, invOfUnit_one_eq_one, mul_one]
  rw [sub_eq_add_neg, ← psSum_neg]
  congr 1
  refine psSum_congr fun m ↦ ?_
  have hcc2 : (qPochhammer (-q) q (2 * m + 2)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * m + 2)
  have hcc1 : (qPochhammer (-q) q (2 * m + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * m + 1)
  apply (isUnit_of_constantCoeff_eq_one hcc2).mul_right_cancel
  have hinv2 := invOfUnit_mul_of_eq_one hcc2
  have hinv1 := invOfUnit_mul_of_eq_one hcc1
  have hpsucc : qPochhammer (-q) q (2 * m + 2) =
      qPochhammer (-q) q (2 * m + 1) * (1 + q ^ (2 * m + 2)) := by
    rw [qPochhammer_succ, neg_mul, ← pow_succ', sub_neg_eq_add]
  have he1 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (m + 1) * (2 * m + 1) := by
    rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have he2 : (2 * m + 2) * (2 * m + 2 + 1) / 2 = (m + 1) * (2 * m + 1) + (2 * m + 2) := by
    rw [show (2 * m + 2) * (2 * m + 2 + 1) = 2 * ((m + 1) * (2 * m + 1) + (2 * m + 2)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hneg1 : (-1 : R⟦X⟧) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hneg2 : (-1 : R⟦X⟧) ^ (2 * m + 2) = 1 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
  rw [add_mul, neg_mul, he1, he2, hneg1, hneg2, pow_add, neg_one_mul, one_mul]
  calc -q ^ ((m + 1) * (2 * m + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * m + 1)) 1 *
        qPochhammer (-q) q (2 * m + 2) +
      q ^ ((m + 1) * (2 * m + 1)) * q ^ (2 * m + 2) *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * m + 2)) 1 *
        qPochhammer (-q) q (2 * m + 2)
      = -q ^ ((m + 1) * (2 * m + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (-q) q (2 * m + 1)) 1 *
            qPochhammer (-q) q (2 * m + 1)) * (1 + q ^ (2 * m + 2)) +
        q ^ ((m + 1) * (2 * m + 1)) * q ^ (2 * m + 2) *
          (PowerSeries.invOfUnit (qPochhammer (-q) q (2 * m + 2)) 1 *
            qPochhammer (-q) q (2 * m + 2)) := by
          conv_lhs => arg 1; rw [hpsucc]
          ring
    _ = -q ^ ((m + 1) * (2 * m + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (-q) q (2 * m + 2)) 1 *
            qPochhammer (-q) q (2 * m + 2)) := by
          rw [hinv1, hinv2]; ring
    _ = _ := by ring

end RogersFinePentagonal

end LostNotebook.Wave3.PartialThetaRF
