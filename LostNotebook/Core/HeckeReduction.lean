/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.AppellLerch

/-!
# Bailey Inversion, 6th/10th-Order Bailey Pairs, and Hecke-Type Double-Sum Reductions

This module builds the formal-series Bailey-pair and Hecke-double-sum reduction engine needed
for Ramanujan's 6th-order (Andrews–Hickerson 1991) and 10th-order (Choi 1999/2000) mock theta
functions over any commutative ring `R`, entirely within `R⟦X⟧`.

## Main results
* `LostNotebook.bailey_inversion_of_constantCoeff_zero`: formal Bailey-pair inversion theorem
  for any `(a, q)` with `a.constantCoeff = 0` and `q.constantCoeff = 0`.
* `LostNotebook.isBaileyPair_a_of_a_mul_q`,
  `LostNotebook.isBaileyPair_one_mul_one_sub_odd_of_sq`,
  `LostNotebook.isBaileyPair_one_mul_one_add_odd_of_sq`,
  `LostNotebook.isBaileyPair_sq_mul_one_sub_odd_of_pow4`: algebraic parameter-shift lemmas
  generating companion Bailey pairs in `a ∈ {1, q, q²}`.
* 6th-order Bailey pairs (Andrews–Hickerson 1991):
  `baileyPair_A2`, `baileyPair_rho6`, `baileyPair_sigma6_E`, `baileyPair_C2`, `baileyPair_phi6`.
* 10th-order Bailey pairs (Choi 1999/2000):
  `baileyPair_psi10`, `baileyPair_phi10`, `baileyPair_X10`, `baileyPair_chi10`.
* Hecke-type double-sum representations for all eight 6th-order and 10th-order mock theta
  functions (`phi6, psi6, rho6, sigma6, phi10, psi10, X10, chi10`).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Section 1: Bailey Inversion Theorem -/

section BaileyInversion

variable {R : Type*} [CommRing R]

/-- Helper: `qPochhammer (a * q) q (n + r)` split after the first factor when `a.constantCoeff = 0`. -/
private lemma qPochhammer_mul_eq_mul_shift {a q : R⟦X⟧} (k : ℕ) :
    (1 - a) * qPochhammer (a * q) q k = qPochhammer a q (k + 1) :=
  (qPochhammer_succ' a q k).symm

/-- Helper: `(A * q^k; q)_{m+1} = (1 - A * q^k) * (A * q^{k+1}; q)_m`. -/
private lemma qPochhammer_pow_succ_left (A q : R⟦X⟧) (k m : ℕ) :
    qPochhammer (A * q ^ k) q (m + 1) = (1 - A * q ^ k) * qPochhammer (A * q ^ (k + 1)) q m := by
  rw [qPochhammer_succ', mul_assoc, ← pow_succ]

/-- Helper: `(A * q^k; q)_{m+1} = (A * q^k; q)_m * (1 - A * q^{k+m})`. -/
private lemma qPochhammer_pow_succ_right (A q : R⟦X⟧) (k m : ℕ) :
    qPochhammer (A * q ^ k) q (m + 1) = qPochhammer (A * q ^ k) q m * (1 - A * q ^ (k + m)) := by
  rw [qPochhammer_succ, mul_assoc, ← pow_add]

/-- Helper: `(q; q)_{n+1} = (q; q)_n * (1 - q^{n+1})`. -/
private lemma qPochhammer_self_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

/-- Helper: `(a; q)_{n+j} / ((1 - a) * (aq; q)_{n+r})` simplified:
`(a; q)_{j+k} * (a * q^{2j+k}; q)_{m+1} = (1 - a) * (a*q; q)_{2j+m+k}` for `j, k, m : ℕ`. -/
private lemma qPochhammer_inversion_factor (a q : R⟦X⟧) (j k m : ℕ) :
    qPochhammer a q (2 * j + k) * qPochhammer (a * q ^ (2 * j + k)) q (m + 1) =
      (1 - a) * qPochhammer (a * q) q (2 * j + m + k) := by
  rw [← qPochhammer_add, show 2 * j + k + (m + 1) = (2 * j + m + k) + 1 by omega,
    qPochhammer_succ']

/-- Finite orthogonality kernel for **Bailey Inversion**:
for `A.constantCoeff = 0`, `q.constantCoeff = 0`, and `m ≥ 1`,
$$\sum_{k=0}^{m} \frac{(1 - A q^{2k}) (-1)^k q^{\binom{k}{2}}}{(q; q)_{m-k} (q; q)_k (A q^k; q)_{m+1}} = 0.$$
Proved via exact telescoping from `(1 - q^k)(1 - A q^{k+m}) + q^k (1 - q^{m-k})(1 - A q^k) = (1 - q^m)(1 - A q^{2k})`. -/
theorem bailey_inversion_kernel {A q : R⟦X⟧}
    (hA : A.constantCoeff = 0) (hq : q.constantCoeff = 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1),
        (1 - A * q ^ (2 * k)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit
            (qPochhammer q q (m - k) * qPochhammer q q k * qPochhammer (A * q ^ k) q (m + 1)) 1 = 0 := by
  have h1qm : (1 - q ^ m).constantCoeff = 1 := by
    simp [map_pow, hq, zero_pow (by omega : m ≠ 0)]
  apply (isUnit_of_constantCoeff_eq_one h1qm).mul_left_cancel
  rw [mul_zero, Finset.mul_sum]
  let H : ℕ → R⟦X⟧ := fun k ↦
    if 1 ≤ k ∧ k ≤ m then
      (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit
          (qPochhammer q q (m - k) * qPochhammer q q (k - 1) * qPochhammer (A * q ^ k) q m) 1
    else 0
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (1 - q ^ m) * ((1 - A * q ^ (2 * k)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit
          (qPochhammer q q (m - k) * qPochhammer q q k * qPochhammer (A * q ^ k) q (m + 1)) 1) =
        H k - H (k + 1) := by
    intro k hk
    have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hAqk : (A * q ^ k).constantCoeff = 0 := by simp [hA]
    have hD_cc : (qPochhammer q q (m - k) * qPochhammer q q k *
        qPochhammer (A * q ^ k) q (m + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hAqk]
    apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
    have hinvD := invOfUnit_mul_of_eq_one hD_cc
    have hLHS : (1 - q ^ m) * ((1 - A * q ^ (2 * k)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit
            (qPochhammer q q (m - k) * qPochhammer q q k * qPochhammer (A * q ^ k) q (m + 1)) 1) *
          (qPochhammer q q (m - k) * qPochhammer q q k * qPochhammer (A * q ^ k) q (m + 1)) =
        (1 - q ^ m) * (1 - A * q ^ (2 * k)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) := by
      calc _ = (1 - q ^ m) * (1 - A * q ^ (2 * k)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
              (PowerSeries.invOfUnit
                  (qPochhammer q q (m - k) * qPochhammer q q k * qPochhammer (A * q ^ k) q (m + 1)) 1 *
                (qPochhammer q q (m - k) * qPochhammer q q k * qPochhammer (A * q ^ k) q (m + 1))) := by
                ring
        _ = _ := by rw [hinvD, mul_one]
    rw [hLHS]
    conv_rhs => rw [sub_mul]
    have hHk : H k * (qPochhammer q q (m - k) * qPochhammer q q k * qPochhammer (A * q ^ k) q (m + 1)) =
        (1 - q ^ k) * (1 - A * q ^ (k + m)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) := by
      dsimp only [H]
      by_cases hk1 : 1 ≤ k
      · rw [ite_eq_left ⟨hk1, hkle⟩]
        have hcc1 : (qPochhammer q q (m - k) * qPochhammer q q (k - 1) *
            qPochhammer (A * q ^ k) q m).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hAqk]
        have hinv1 := invOfUnit_mul_of_eq_one hcc1
        have hqk : qPochhammer q q k = qPochhammer q q (k - 1) * (1 - q ^ k) := by
          have hk' : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk']
          rw [qPochhammer_self_succ, ← hk']
        have hA1 := qPochhammer_pow_succ_right A q k m
        calc _ = (1 - q ^ k) * (1 - A * q ^ (k + m)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
                (PowerSeries.invOfUnit
                    (qPochhammer q q (m - k) * qPochhammer q q (k - 1) * qPochhammer (A * q ^ k) q m) 1 *
                  (qPochhammer q q (m - k) * qPochhammer q q (k - 1) * qPochhammer (A * q ^ k) q m)) := by
                  rw [hqk, hA1]; ring
          _ = _ := by rw [hinv1, mul_one]
      · have hk0 : k = 0 := by omega
        rw [ite_eq_right (by omega), hk0]
        simp
    have hHk1 : H (k + 1) * (qPochhammer q q (m - k) * qPochhammer q q k *
          qPochhammer (A * q ^ k) q (m + 1)) =
        -(q ^ k * (1 - q ^ (m - k)) * (1 - A * q ^ k) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2)) := by
      dsimp only [H]
      by_cases hklt : k + 1 ≤ m
      · rw [ite_eq_left ⟨by omega, hklt⟩]
        simp only [Nat.add_sub_cancel]
        have hAqk1 : (A * q ^ (k + 1)).constantCoeff = 0 := by simp [hA]
        have hcc2 : (qPochhammer q q (m - (k + 1)) * qPochhammer q q k *
            qPochhammer (A * q ^ (k + 1)) q m).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hAqk1]
        have hinv2 := invOfUnit_mul_of_eq_one hcc2
        have hqmk : qPochhammer q q (m - k) = qPochhammer q q (m - (k + 1)) * (1 - q ^ (m - k)) := by
          have hsub : m - k = (m - (k + 1)) + 1 := by omega
          conv_lhs => rw [hsub]
          rw [qPochhammer_self_succ, ← hsub]
        have hA2 := qPochhammer_pow_succ_left A q k m
        have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          rcases k with _ | k
          · simp
          · have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide)]
        rw [htri, pow_add, pow_succ]
        calc _ = -(q ^ k * (1 - q ^ (m - k)) * (1 - A * q ^ k) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2)) *
                (PowerSeries.invOfUnit
                    (qPochhammer q q (m - (k + 1)) * qPochhammer q q k *
                      qPochhammer (A * q ^ (k + 1)) q m) 1 *
                  (qPochhammer q q (m - (k + 1)) * qPochhammer q q k *
                    qPochhammer (A * q ^ (k + 1)) q m)) := by
                  rw [hqmk, hA2]; ring
          _ = _ := by rw [hinv2, mul_one]
      · have hkm : k = m := by omega
        rw [ite_eq_right (by omega), hkm]
        simp
    rw [hHk, hHk1, sub_neg_eq_add]
    have hqpow1 : q ^ k * q ^ (m - k) = q ^ m := by rw [← pow_add, Nat.add_sub_cancel' hkle]
    have hqpow2 : q ^ k * q ^ k = q ^ (2 * k) := by rw [← pow_add, two_mul]
    have hqpow3 : q ^ k * q ^ m = q ^ (k + m) := by rw [← pow_add]
    have hqpow4 : q ^ (2 * k) * q ^ m = q ^ k * q ^ (k + m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpoly : (1 - q ^ m) * (1 - A * q ^ (2 * k)) =
        (1 - q ^ k) * (1 - A * q ^ (k + m)) + q ^ k * (1 - q ^ (m - k)) * (1 - A * q ^ k) := by
      symm
      calc (1 - q ^ k) * (1 - A * q ^ (k + m)) + q ^ k * (1 - q ^ (m - k)) * (1 - A * q ^ k)
          = 1 - q ^ k - A * q ^ (k + m) + A * (q ^ k * q ^ (k + m)) +
              q ^ k - (q ^ k * q ^ (m - k)) - A * (q ^ k * q ^ k) +
              A * ((q ^ k * q ^ (m - k)) * q ^ k) := by ring
        _ = 1 - q ^ k - A * q ^ (k + m) + A * (q ^ (2 * k) * q ^ m) +
              q ^ k - q ^ m - A * q ^ (2 * k) + A * (q ^ m * q ^ k) := by
              rw [hqpow1, hqpow2, hqpow4]
        _ = 1 - q ^ m - A * q ^ (2 * k) + A * (q ^ (2 * k) * q ^ m) -
              A * q ^ (k + m) + A * (q ^ k * q ^ m) := by ring
        _ = (1 - q ^ m) * (1 - A * q ^ (2 * k)) := by rw [hqpow3]; ring
    linear_combination hpoly * ((-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2))
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [ite_eq_right (by omega)]
  have hHm1 : H (m + 1) = 0 := by dsimp only [H]; rw [ite_eq_right (by omega)]
  rw [hH0, hHm1, sub_self]

/-- **Bailey Inversion Theorem** (for `a.constantCoeff = 0`, `q.constantCoeff = 0`):
for ANY sequence `β : ℕ → R⟦X⟧`, defining
$$\alpha_r = (1 - a q^{2r}) (1 - a)^{-1} \sum_{j=0}^{r} \frac{(a; q)_{r+j} (-1)^{r-j} q^{\binom{r-j}{2}}}{(q; q)_{r-j}} \beta_j$$
yields a valid Bailey pair `IsBaileyPair a q α β`. -/
theorem bailey_inversion_of_constantCoeff_zero {a q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) (β : ℕ → R⟦X⟧) :
    IsBaileyPair a q
      (fun r ↦ (1 - a * q ^ (2 * r)) * PowerSeries.invOfUnit (1 - a) 1 *
        ∑ j ∈ Finset.range (r + 1),
          qPochhammer a q (r + j) * (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 * β j)
      β := by
  intro n
  -- Expand the definition and swap the finite sums over r and j
  have hexp : ∑ r ∈ Finset.range (n + 1),
      ((1 - a * q ^ (2 * r)) * PowerSeries.invOfUnit (1 - a) 1 *
        ∑ j ∈ Finset.range (r + 1),
          qPochhammer a q (r + j) * (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 * β j) *
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if j ≤ r then
          β j * ((1 - a * q ^ (2 * r)) * PowerSeries.invOfUnit (1 - a) 1 *
            qPochhammer a q (r + j) * (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 *
            PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter (s := Finset.range (n + 1)) (p := fun j ↦ j ≤ r)]
    have hfilt : (Finset.range (n + 1)).filter (fun j ↦ j ≤ r) = Finset.range (r + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, Finset.sum_comm]
  symm
  rw [Finset.sum_eq_single n]
  · -- Diagonal term j = n: only r = n contributes
    rw [Finset.sum_eq_single n]
    · rw [ite_eq_left le_rfl]
      simp only [Nat.sub_self, pow_zero, zero_mul, Nat.zero_div, qPochhammer_zero,
        invOfUnit_one_eq_one, mul_one, one_mul]
      have h1a : (1 - a).constantCoeff = 1 := by simp [ha]
      have haq : (a * q).constantCoeff = 0 := by simp [ha]
      have hD : (qPochhammer (a * q) q (n + n)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one haq _
      have hu : IsUnit ((1 - a) * qPochhammer (a * q) q (n + n)) :=
        isUnit_of_constantCoeff_eq_one (by simp [h1a, hD])
      apply hu.mul_right_cancel
      have hinv1 := invOfUnit_mul_of_eq_one h1a
      have hinv2 := invOfUnit_mul_of_eq_one hD
      have hfac : qPochhammer a q (n + n) * (1 - a * q ^ (2 * n)) =
          (1 - a) * qPochhammer (a * q) q (n + n) := by
        rw [show 2 * n = n + n by omega, ← qPochhammer_succ, qPochhammer_succ']
      calc β n * ((1 - a * q ^ (2 * n)) * PowerSeries.invOfUnit (1 - a) 1 *
            qPochhammer a q (n + n) *
            PowerSeries.invOfUnit (qPochhammer (a * q) q (n + n)) 1) *
            ((1 - a) * qPochhammer (a * q) q (n + n))
          = β n * (qPochhammer a q (n + n) * (1 - a * q ^ (2 * n))) *
              (PowerSeries.invOfUnit (1 - a) 1 * (1 - a)) *
              (PowerSeries.invOfUnit (qPochhammer (a * q) q (n + n)) 1 *
                qPochhammer (a * q) q (n + n)) := by ring
        _ = β n * ((1 - a) * qPochhammer (a * q) q (n + n)) := by
              rw [hinv1, hinv2, hfac]; ring
    · intro r hr hne
      have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [ite_eq_right (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  · -- Off-diagonal terms j < n: reduce to bailey_inversion_kernel with m = n - j ≥ 1
    intro j hj hne
    have hjlt : j < n := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    set m := n - j with hm_def
    have hm1 : 1 ≤ m := by omega
    rw [← Finset.sum_filter (s := Finset.range (n + 1)) (p := fun r ↦ j ≤ r)]
    have hbij : ∑ r ∈ (Finset.range (n + 1)).filter (fun r ↦ j ≤ r),
        β j * ((1 - a * q ^ (2 * r)) * PowerSeries.invOfUnit (1 - a) 1 *
          qPochhammer a q (r + j) * (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1) =
        β j * ∑ k ∈ Finset.range (m + 1),
          (1 - (a * q ^ (2 * j)) * q ^ (2 * k)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (m - k) * qPochhammer q q k *
                qPochhammer ((a * q ^ (2 * j)) * q ^ k) q (m + 1)) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - j) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨j + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        set k := r - j
        have hr_eq : r = j + k := by omega
        have hnr : n - r = m - k := by omega
        have h2r : 2 * r = 2 * j + 2 * k := by omega
        have hrj : r + j = 2 * j + k := by omega
        have hnr' : n + r = 2 * j + m + k := by omega
        have h1a : (1 - a).constantCoeff = 1 := by simp [ha]
        have haq : (a * q).constantCoeff = 0 := by simp [ha]
        have hA : (a * q ^ (2 * j)).constantCoeff = 0 := by simp [ha]
        have hAk : (a * q ^ (2 * j) * q ^ k).constantCoeff = 0 := by simp [hA]
        have hD1 : (qPochhammer q q k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq k
        have hD2 : (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k)).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one haq]
        have hD3 : (qPochhammer q q (m - k) * qPochhammer q q k *
            qPochhammer (a * q ^ (2 * j) * q ^ k) q (m + 1)).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hAk]
        have hfac_eq : PowerSeries.invOfUnit (1 - a) 1 * qPochhammer a q (2 * j + k) *
            PowerSeries.invOfUnit (qPochhammer q q k) 1 *
            PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k)) 1 =
            PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer q q k *
              qPochhammer (a * q ^ (2 * j) * q ^ k) q (m + 1)) 1 := by
          have hu : IsUnit ((1 - a) * qPochhammer q q k *
              (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k)) *
              (qPochhammer q q (m - k) * qPochhammer q q k *
                qPochhammer (a * q ^ (2 * j) * q ^ k) q (m + 1))) :=
            isUnit_of_constantCoeff_eq_one (by simp [h1a, hD1, hD2, hD3])
          apply hu.mul_right_cancel
          have hinv1 := invOfUnit_mul_of_eq_one h1a
          have hinv2 := invOfUnit_mul_of_eq_one hD1
          have hinv3 := invOfUnit_mul_of_eq_one hD2
          have hinv4 := invOfUnit_mul_of_eq_one hD3
          have hpf := qPochhammer_inversion_factor a q j k m
          have hmul_pow : a * q ^ (2 * j) * q ^ k = a * q ^ (2 * j + k) := by
            rw [mul_assoc, ← pow_add]
          calc _ = (qPochhammer a q (2 * j + k) * qPochhammer (a * q ^ (2 * j + k)) q (m + 1)) *
                  (qPochhammer q q (m - k) * qPochhammer q q k) *
                  (PowerSeries.invOfUnit (1 - a) 1 * (1 - a)) *
                  (PowerSeries.invOfUnit (qPochhammer q q k) 1 * qPochhammer q q k) *
                  (PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k)) 1 *
                    (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k))) := by
                  rw [hmul_pow]; ring
            _ = (1 - a) * qPochhammer (a * q) q (2 * j + m + k) *
                  (qPochhammer q q (m - k) * qPochhammer q q k) := by
                  rw [hinv1, hinv2, hinv3, mul_one, mul_one, mul_one]
                  have hpf' := qPochhammer_inversion_factor a q j k m
                  rw [hpf']
            _ = _ := by
                  calc (1 - a) * qPochhammer (a * q) q (2 * j + m + k) *
                        (qPochhammer q q (m - k) * qPochhammer q q k)
                      = (1 - a) * qPochhammer q q k *
                          (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k)) *
                          (PowerSeries.invOfUnit
                              (qPochhammer q q (m - k) * qPochhammer q q k *
                                qPochhammer (a * q ^ (2 * j) * q ^ k) q (m + 1)) 1 *
                            (qPochhammer q q (m - k) * qPochhammer q q k *
                              qPochhammer (a * q ^ (2 * j) * q ^ k) q (m + 1))) := by
                          rw [hinv4]; ring
                    _ = _ := by ring
        rw [hnr, hrj, hnr', h2r, pow_add]
        have hpow_assoc : a * (q ^ (2 * j) * q ^ (2 * k)) = a * q ^ (2 * j) * q ^ (2 * k) := by ring
        rw [hpow_assoc]
        calc β j * ((1 - a * q ^ (2 * j) * q ^ (2 * k)) * PowerSeries.invOfUnit (1 - a) 1 *
              qPochhammer a q (2 * j + k) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer q q k) 1 *
              PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k)) 1)
            = β j * ((1 - a * q ^ (2 * j) * q ^ (2 * k)) * (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) *
                (PowerSeries.invOfUnit (1 - a) 1 * qPochhammer a q (2 * j + k) *
                  PowerSeries.invOfUnit (qPochhammer q q k) 1 *
                  PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer (a * q) q (2 * j + m + k)) 1)) := by
                ring
          _ = _ := by rw [hfac_eq]
    rw [hbij, bailey_inversion_kernel (A := a * q ^ (2 * j)) (by simp [ha]) hq hm1, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

theorem IsBaileyPair.congr_alpha {a q : R⟦X⟧} {α α' β : ℕ → R⟦X⟧}
    (h : IsBaileyPair a q α β) (hα : ∀ r, α r = α' r) : IsBaileyPair a q α' β := fun n ↦ by
  simpa [hα] using h n

theorem IsBaileyPair.congr_beta {a q : R⟦X⟧} {α β β' : ℕ → R⟦X⟧}
    (h : IsBaileyPair a q α β) (hβ : ∀ n, β n = β' n) : IsBaileyPair a q α β' := fun n ↦ by
  simpa [hβ] using h n

end BaileyInversion

/-! ### Section 2: Algebraic Parameter-Shift Lemmas for Bailey Pairs -/

section BaileyPairTransforms

variable {R : Type*} [CommRing R]

/-- **Change-of-`a` Lemma** (`a * q → a`, preserving `β`):
if `((1 - a q^{2r+1}) / (1 - a q) * P r, β)` is a Bailey pair relative to `(a * q, q)`,
then `(P r - a q^{2r-1} P (r - 1), β)` is a Bailey pair relative to `(a, q)`.
Proved via `(1 - a q^{2r+1}) = (1 - a q^{n+r+1}) - a q^{2r+1} (1 - q^{n-r})`. -/
theorem isBaileyPair_a_of_a_mul_q {a q : R⟦X⟧} {P β : ℕ → R⟦X⟧}
    (haq : (a * q).constantCoeff = 0) (hq : q.constantCoeff = 0)
    (hpair : IsBaileyPair (a * q) q
      (fun r ↦ (1 - a * q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - a * q) 1 * P r) β) :
    IsBaileyPair a q
      (fun r ↦ P r - if r = 0 then 0 else a * q ^ (2 * r - 1) * P (r - 1)) β := by
  intro n
  rw [hpair n]
  have h1aq : (1 - a * q).constantCoeff = 1 := by simp [haq]
  have haqq : (a * q * q).constantCoeff = 0 := by simp [haq]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (1 - a * q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - a * q) 1 * P r *
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)) 1 =
      P r * PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 -
      (if r < n then
        a * q ^ (2 * r + 1) * P r *
          PowerSeries.invOfUnit (qPochhammer q q (n - (r + 1)) * qPochhammer (a * q) q (n + (r + 1))) 1
      else 0) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD1 : (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one haqq]
    have hD2 : (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one haq]
    have hu : IsUnit ((1 - a * q) * (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)) *
        (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1))) :=
      isUnit_of_constantCoeff_eq_one (by simp [h1aq, hD1, hD2])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one h1aq
    have hinv2 := invOfUnit_mul_of_eq_one hD1
    have hinv3 := invOfUnit_mul_of_eq_one (u := qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r))
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one haq])
    have hshift : (1 - a * q) * qPochhammer (a * q * q) q (n + r) = qPochhammer (a * q) q (n + r + 1) :=
      (qPochhammer_succ' (a * q) q (n + r)).symm
    have hsucc : qPochhammer (a * q) q (n + r + 1) =
        qPochhammer (a * q) q (n + r) * (1 - a * q ^ (n + r + 1)) := by
      rw [qPochhammer_succ, mul_assoc, ← pow_succ']
    have hLHS : (1 - a * q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - a * q) 1 * P r *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)) 1 *
          ((1 - a * q) * (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)) *
            (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1))) =
        (1 - a * q ^ (2 * r + 1)) * P r *
          (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1)) := by
      calc _ = (1 - a * q ^ (2 * r + 1)) * P r *
              (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1)) *
              (PowerSeries.invOfUnit (1 - a * q) 1 * (1 - a * q)) *
              (PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)) 1 *
                (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r))) := by ring
        _ = _ := by rw [hinv1, hinv2, mul_one, mul_one]
    rw [hLHS]
    conv_rhs => rw [sub_mul]
    have hT1 : P r * PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 *
          ((1 - a * q) * (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)) *
            (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1))) =
        (1 - a * q ^ (n + r + 1)) * P r *
          (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1)) := by
      calc _ = (1 - a * q ^ (n + r + 1)) * P r *
              (qPochhammer q q (n - r) * ((1 - a * q) * qPochhammer (a * q * q) q (n + r))) *
              (PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 *
                (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r))) := by
                rw [hsucc]; ring
        _ = _ := by rw [hinv3, hshift, mul_one]
    have hT2 : (if r < n then
            a * q ^ (2 * r + 1) * P r *
              PowerSeries.invOfUnit
                (qPochhammer q q (n - (r + 1)) * qPochhammer (a * q) q (n + (r + 1))) 1
          else 0) *
          ((1 - a * q) * (qPochhammer q q (n - r) * qPochhammer (a * q * q) q (n + r)) *
            (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1))) =
        a * q ^ (2 * r + 1) * (1 - q ^ (n - r)) * P r *
          (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1)) := by
      by_cases hlt : r < n
      · rw [ite_eq_left hlt]
        have hD4 : (qPochhammer q q (n - (r + 1)) * qPochhammer (a * q) q (n + (r + 1))).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one haq]
        have hinv4 := invOfUnit_mul_of_eq_one hD4
        have hqsub : qPochhammer q q (n - r) = qPochhammer q q (n - (r + 1)) * (1 - q ^ (n - r)) := by
          have hs : n - r = (n - (r + 1)) + 1 := by omega
          conv_lhs => rw [hs]
          rw [qPochhammer_self_succ, ← hs]
        have hnr1 : n + (r + 1) = n + r + 1 := by omega
        calc _ = a * q ^ (2 * r + 1) * (1 - q ^ (n - r)) * P r *
                (qPochhammer q q (n - r) * ((1 - a * q) * qPochhammer (a * q * q) q (n + r))) *
                (PowerSeries.invOfUnit
                    (qPochhammer q q (n - (r + 1)) * qPochhammer (a * q) q (n + (r + 1))) 1 *
                  (qPochhammer q q (n - (r + 1)) * qPochhammer (a * q) q (n + (r + 1)))) := by
                  have hqq : qPochhammer q q (n - r) * qPochhammer q q (n - r) =
                      qPochhammer q q (n - r) * (qPochhammer q q (n - (r + 1)) * (1 - q ^ (n - r))) := by
                    conv_rhs => rw [← hqsub]
                  rw [hnr1]; linear_combination
                    a * q ^ (2 * r + 1) * P r * (1 - a * q) * qPochhammer (a * q * q) q (n + r) *
                      qPochhammer (a * q) q (n + r + 1) *
                      PowerSeries.invOfUnit
                        (qPochhammer q q (n - (r + 1)) * qPochhammer (a * q) q (n + r + 1)) 1 * hqq
          _ = _ := by rw [hinv4, hshift, mul_one]
      · have hrn : r = n := by omega
        rw [ite_eq_right hlt, hrn]
        simp
    rw [hT1, hT2]
    have hpow : q ^ (2 * r + 1) * q ^ (n - r) = q ^ (n + r + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpoly : 1 - a * q ^ (2 * r + 1) =
        (1 - a * q ^ (n + r + 1)) - a * q ^ (2 * r + 1) * (1 - q ^ (n - r)) := by
      symm
      calc (1 - a * q ^ (n + r + 1)) - a * q ^ (2 * r + 1) * (1 - q ^ (n - r))
          = 1 - a * q ^ (n + r + 1) - a * q ^ (2 * r + 1) + a * (q ^ (2 * r + 1) * q ^ (n - r)) := by ring
        _ = 1 - a * q ^ (2 * r + 1) := by rw [hpow]; ring
    linear_combination hpoly * (P r * (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r + 1)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hshift_sum : ∑ r ∈ Finset.range (n + 1),
      (if r < n then
        a * q ^ (2 * r + 1) * P r *
          PowerSeries.invOfUnit (qPochhammer q q (n - (r + 1)) * qPochhammer (a * q) q (n + (r + 1))) 1
      else 0) =
      ∑ r ∈ Finset.range (n + 1),
        (if r = 0 then 0 else a * q ^ (2 * r - 1) * P (r - 1)) *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
    rw [Finset.sum_range_succ, ite_eq_right (Nat.lt_irrefl n), add_zero]
    rw [Finset.sum_range_succ', ite_eq_left rfl, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlt : r < n := Finset.mem_range.mp hr
    rw [ite_eq_left hlt, ite_eq_right (Nat.succ_ne_zero r)]
    simp only [Nat.add_sub_cancel]
    have hexp : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [hexp]
  rw [hshift_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Multiplier-Shift Lemma 1** (`(q², q) → (1, q)` with multiplier `(1 - q^{2n+1})`):
proves Pair E (`sigma6`) from Pair A2 and the `X10` Bailey pair from `psi10` (at `q²`).
Proved via `(1 - q^{2r+2})(1 - q^{2n+1}) = (1 - q^{n+r+1})(1 - q^{n+r+2}) - q^{2r+2}(1 - q^{n-r})(1 - q^{n-r-1})`. -/
theorem isBaileyPair_one_mul_one_sub_odd_of_sq {q : R⟦X⟧} {P β : ℕ → R⟦X⟧}
    (hq : q.constantCoeff = 0)
    (hpair : IsBaileyPair (q ^ 2) q
      (fun r ↦ (1 - q ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 * P r) β) :
    IsBaileyPair 1 q
      (fun r ↦ P r - if r < 2 then 0 else q ^ (2 * r - 2) * P (r - 2))
      (fun n ↦ (1 - q ^ (2 * n + 1)) * β n) := by
  intro n
  dsimp only
  rw [hpair n, Finset.mul_sum]
  have h12 : ((1 - q) * (1 - q ^ 2)).constantCoeff = 1 := by simp [hq]
  have hq3 : (q ^ 2 * q).constantCoeff = 0 := by simp [hq]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (1 - q ^ (2 * n + 1)) *
        ((1 - q ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 * P r *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)) 1) =
      P r * PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (1 * q) q (n + r)) 1 -
      (if r + 2 ≤ n then
        q ^ (2 * r + 2) * P r *
          PowerSeries.invOfUnit (qPochhammer q q (n - (r + 2)) * qPochhammer (1 * q) q (n + (r + 2))) 1
      else 0) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [one_mul]
    have hD1 : (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hq3]
    have hD2 : (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq]
    have hu : IsUnit (((1 - q) * (1 - q ^ 2)) *
        (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)) *
        (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2))) :=
      isUnit_of_constantCoeff_eq_one (by simp [h12, hD1, hD2])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one h12
    have hinv2 := invOfUnit_mul_of_eq_one hD1
    have hinv3 := invOfUnit_mul_of_eq_one (u := qPochhammer q q (n - r) * qPochhammer q q (n + r))
      (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hshift : (1 - q) * (1 - q ^ 2) * qPochhammer (q ^ 2 * q) q (n + r) =
        qPochhammer q q (n + r + 2) := by
      have h1 := qPochhammer_succ' q q (n + r + 1)
      have h2 := qPochhammer_succ' (q * q) q (n + r)
      rw [h1, h2, ← sq]
      ring
    have hsucc2 : qPochhammer q q (n + r + 2) =
        qPochhammer q q (n + r) * (1 - q ^ (n + r + 1)) * (1 - q ^ (n + r + 2)) := by
      rw [qPochhammer_self_succ, qPochhammer_self_succ]
    have hLHS : (1 - q ^ (2 * n + 1)) *
          ((1 - q ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 * P r *
            PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)) 1) *
          (((1 - q) * (1 - q ^ 2)) *
            (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)) *
            (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2))) =
        (1 - q ^ (2 * r + 2)) * (1 - q ^ (2 * n + 1)) * P r *
          (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2)) := by
      calc _ = (1 - q ^ (2 * r + 2)) * (1 - q ^ (2 * n + 1)) * P r *
              (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2)) *
              (PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 * ((1 - q) * (1 - q ^ 2))) *
              (PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)) 1 *
                (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r))) := by ring
        _ = _ := by rw [hinv1, hinv2, mul_one, mul_one]
    rw [hLHS]
    conv_rhs => rw [sub_mul]
    have hT1 : P r * PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1 *
          (((1 - q) * (1 - q ^ 2)) *
            (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)) *
            (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2))) =
        (1 - q ^ (n + r + 1)) * (1 - q ^ (n + r + 2)) * P r *
          (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2)) := by
      calc _ = (1 - q ^ (n + r + 1)) * (1 - q ^ (n + r + 2)) * P r *
              (qPochhammer q q (n - r) * ((1 - q) * (1 - q ^ 2) * qPochhammer (q ^ 2 * q) q (n + r))) *
              (PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1 *
                (qPochhammer q q (n - r) * qPochhammer q q (n + r))) := by
                rw [hsucc2]; ring
        _ = _ := by rw [hinv3, hshift, mul_one]
    have hT2 : (if r + 2 ≤ n then
            q ^ (2 * r + 2) * P r *
              PowerSeries.invOfUnit (qPochhammer q q (n - (r + 2)) * qPochhammer q q (n + (r + 2))) 1
          else 0) *
          (((1 - q) * (1 - q ^ 2)) *
            (qPochhammer q q (n - r) * qPochhammer (q ^ 2 * q) q (n + r)) *
            (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2))) =
        q ^ (2 * r + 2) * (1 - q ^ (n - r)) * (1 - q ^ (n - r - 1)) * P r *
          (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2)) := by
      by_cases hle2 : r + 2 ≤ n
      · rw [ite_eq_left hle2]
        have hD4 : (qPochhammer q q (n - (r + 2)) * qPochhammer q q (n + (r + 2))).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq]
        have hinv4 := invOfUnit_mul_of_eq_one hD4
        have hqsub2 : qPochhammer q q (n - r) =
            qPochhammer q q (n - (r + 2)) * (1 - q ^ (n - r - 1)) * (1 - q ^ (n - r)) := by
          have hs1 : n - r = (n - r - 1) + 1 := by omega
          have hs2 : n - r - 1 = (n - (r + 2)) + 1 := by omega
          conv_lhs => rw [hs1, qPochhammer_self_succ, ← hs1]
          conv_lhs => rw [hs2, qPochhammer_self_succ, ← hs2]
        have hnr2 : n + (r + 2) = n + r + 2 := by omega
        calc _ = q ^ (2 * r + 2) * (1 - q ^ (n - r)) * (1 - q ^ (n - r - 1)) * P r *
                (qPochhammer q q (n - r) * ((1 - q) * (1 - q ^ 2) * qPochhammer (q ^ 2 * q) q (n + r))) *
                (PowerSeries.invOfUnit
                    (qPochhammer q q (n - (r + 2)) * qPochhammer q q (n + (r + 2))) 1 *
                  (qPochhammer q q (n - (r + 2)) * qPochhammer q q (n + (r + 2)))) := by
                  have hqq : qPochhammer q q (n - r) * qPochhammer q q (n - r) =
                      qPochhammer q q (n - r) *
                        (qPochhammer q q (n - (r + 2)) * (1 - q ^ (n - r - 1)) * (1 - q ^ (n - r))) := by
                    conv_rhs => rw [← hqsub2]
                  rw [hnr2]; linear_combination
                    q ^ (2 * r + 2) * P r * ((1 - q) * (1 - q ^ 2)) * qPochhammer (q ^ 2 * q) q (n + r) *
                      qPochhammer q q (n + r + 2) *
                      PowerSeries.invOfUnit
                        (qPochhammer q q (n - (r + 2)) * qPochhammer q q (n + r + 2)) 1 * hqq
          _ = _ := by rw [hinv4, hshift, mul_one]
      · rw [ite_eq_right hle2, zero_mul]
        have hcase : n - r = 0 ∨ n - r - 1 = 0 := by omega
        rcases hcase with h0 | h0 <;> simp [h0]
    rw [hT1, hT2]
    have hpoly : (1 - q ^ (2 * r + 2)) * (1 - q ^ (2 * n + 1)) =
        (1 - q ^ (n + r + 1)) * (1 - q ^ (n + r + 2)) -
          q ^ (2 * r + 2) * (1 - q ^ (n - r)) * (1 - q ^ (n - r - 1)) := by
      by_cases hle2 : r + 2 ≤ n
      · have hp1 : q ^ (2 * r + 2) * q ^ (n - r) = q ^ (n + r + 2) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : q ^ (2 * r + 2) * q ^ (n - r - 1) = q ^ (n + r + 1) := by
          rw [← pow_add]; congr 1; omega
        have hp3 : q ^ (n + r + 1) * q ^ (n + r + 2) = q ^ (2 * r + 2) * q ^ (2 * n + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hp4 : q ^ (2 * r + 2) * q ^ (n - r) * q ^ (n - r - 1) = q ^ (2 * n + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        symm
        calc (1 - q ^ (n + r + 1)) * (1 - q ^ (n + r + 2)) -
              q ^ (2 * r + 2) * (1 - q ^ (n - r)) * (1 - q ^ (n - r - 1))
            = 1 - q ^ (n + r + 1) - q ^ (n + r + 2) + q ^ (n + r + 1) * q ^ (n + r + 2) -
                q ^ (2 * r + 2) + q ^ (2 * r + 2) * q ^ (n - r) +
                q ^ (2 * r + 2) * q ^ (n - r - 1) -
                q ^ (2 * r + 2) * q ^ (n - r) * q ^ (n - r - 1) := by ring
          _ = 1 - q ^ (n + r + 1) - q ^ (n + r + 2) + q ^ (2 * r + 2) * q ^ (2 * n + 1) -
                q ^ (2 * r + 2) + q ^ (n + r + 2) + q ^ (n + r + 1) - q ^ (2 * n + 1) := by
                rw [hp4, hp1, hp2, hp3]
          _ = (1 - q ^ (2 * r + 2)) * (1 - q ^ (2 * n + 1)) := by ring
      · have hcase : r = n ∨ r + 1 = n := by omega
        rcases hcase with rfl | h1
        · simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, sub_zero]
          have : r + r + 1 = 2 * r + 1 := by omega
          have : r + r + 2 = 2 * r + 2 := by omega
          rw [‹r + r + 1 = 2 * r + 1›, ‹r + r + 2 = 2 * r + 2›]; ring
        · have hsub1 : n - r - 1 = 0 := by omega
          rw [hsub1, pow_zero, sub_self, mul_zero, sub_zero]
          have : n + r + 1 = 2 * r + 2 := by omega
          have : n + r + 2 = 2 * n + 1 := by omega
          rw [‹n + r + 1 = 2 * r + 2›, ‹n + r + 2 = 2 * n + 1›]
    linear_combination hpoly * (P r * (qPochhammer q q (n - r) * qPochhammer q q (n + r + 2)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hshift_sum : ∑ r ∈ Finset.range (n + 1),
      (if r + 2 ≤ n then
        q ^ (2 * r + 2) * P r *
          PowerSeries.invOfUnit (qPochhammer q q (n - (r + 2)) * qPochhammer (1 * q) q (n + (r + 2))) 1
      else 0) =
      ∑ r ∈ Finset.range (n + 1),
        (if r < 2 then 0 else q ^ (2 * r - 2) * P (r - 2)) *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (1 * q) q (n + r)) 1 := by
    have hrhs : ∑ r ∈ Finset.range (n + 1),
        (if r < 2 then 0 else q ^ (2 * r - 2) * P (r - 2)) *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (1 * q) q (n + r)) 1 =
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r ↦ ¬ r < 2),
          q ^ (2 * r - 2) * P (r - 2) *
            PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (1 * q) q (n + r)) 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r < 2
      · rw [ite_eq_left hr, zero_mul, ite_eq_right (not_not.mpr hr)]
      · rw [ite_eq_right hr, ite_eq_left hr]
    rw [← Finset.sum_filter (s := Finset.range (n + 1)) (p := fun r ↦ r + 2 ≤ n), hrhs]
    refine Finset.sum_bij (fun r _ ↦ r + 2) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
    · intro r1 _ r2 _ h; omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      refine ⟨s - 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have h1 : 2 * (r + 2) - 2 = 2 * r + 2 := by omega
      have h2 : r + 2 - 2 = r := by omega
      rw [h1, h2]
  rw [hshift_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Multiplier-Shift Lemma 2** (`(q², q²) → (1, q²)` with multiplier `(1 + q^{2n+1})`):
proves Pair B2 (`phi6`) from Pair C2 (`psi6`).
Proved via `(1 - q^{2r+1})(1 + q^{2n+1}) = (1 - q^{2n+2r+2}) - q^{2r+1}(1 - q^{2n-2r})`. -/
theorem isBaileyPair_one_mul_one_add_odd_of_sq {q : R⟦X⟧} {P β : ℕ → R⟦X⟧}
    (hq : q.constantCoeff = 0)
    (hpair : IsBaileyPair (q ^ 2) (q ^ 2)
      (fun r ↦ (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * P r) β) :
    IsBaileyPair 1 (q ^ 2)
      (fun r ↦ P r - if r = 0 then 0 else q ^ (2 * r - 1) * P (r - 1))
      (fun n ↦ (1 + q ^ (2 * n + 1)) * β n) := by
  intro n
  dsimp only
  rw [hpair n, Finset.mul_sum]
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have hq4 : (q ^ 2 * q ^ 2).constantCoeff = 0 := by simp [hq]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (1 + q ^ (2 * n + 1)) *
        ((1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * P r *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1) =
      P r * PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (1 * q ^ 2) (q ^ 2) (n + r)) 1 -
      (if r < n then
        q ^ (2 * r + 1) * P r *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) * qPochhammer (1 * q ^ 2) (q ^ 2) (n + (r + 1))) 1
      else 0) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [one_mul]
    have hD1 : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
        qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq4]
    have hD2 : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
        qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2]
    have hu : IsUnit ((1 - q ^ 2) *
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) *
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1))) :=
      isUnit_of_constantCoeff_eq_one (by simp [h1q2, hD1, hD2])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one h1q2
    have hinv2 := invOfUnit_mul_of_eq_one hD1
    have hinv3 := invOfUnit_mul_of_eq_one
      (u := qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r))
      (by simp [constantCoeff_qPochhammer_eq_one hq2])
    have hshift : (1 - q ^ 2) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r) =
        qPochhammer (q ^ 2) (q ^ 2) (n + r + 1) :=
      (qPochhammer_succ' (q ^ 2) (q ^ 2) (n + r)).symm
    have hsucc : qPochhammer (q ^ 2) (q ^ 2) (n + r + 1) =
        qPochhammer (q ^ 2) (q ^ 2) (n + r) * (1 - q ^ (2 * (n + r + 1))) := by
      rw [qPochhammer_self_succ, ← pow_mul]
    have hLHS : (1 + q ^ (2 * n + 1)) *
          ((1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * P r *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1) *
          ((1 - q ^ 2) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1))) =
        (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * n + 1)) * P r *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)) := by
      calc _ = (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * n + 1)) * P r *
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)) *
              (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
              (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1 *
                (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r))) := by
                ring
        _ = _ := by rw [hinv1, hinv2, mul_one, mul_one]
    rw [hLHS]
    conv_rhs => rw [sub_mul]
    have hT1 : P r * PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r)) 1 *
          ((1 - q ^ 2) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1))) =
        (1 - q ^ (2 * (n + r + 1))) * P r *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)) := by
      calc _ = (1 - q ^ (2 * (n + r + 1))) * P r *
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
                ((1 - q ^ 2) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r))) *
              (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r)) 1 *
                (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r))) := by
                rw [hsucc]; ring
        _ = _ := by rw [hinv3, hshift, mul_one]
    have hT2 : (if r < n then
            q ^ (2 * r + 1) * P r *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) * qPochhammer (q ^ 2) (q ^ 2) (n + (r + 1))) 1
          else 0) *
          ((1 - q ^ 2) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1))) =
        q ^ (2 * r + 1) * (1 - q ^ (2 * (n - r))) * P r *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)) := by
      by_cases hlt : r < n
      · rw [ite_eq_left hlt]
        have hD4 : (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
            qPochhammer (q ^ 2) (q ^ 2) (n + (r + 1))).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq2]
        have hinv4 := invOfUnit_mul_of_eq_one hD4
        have hqsub : qPochhammer (q ^ 2) (q ^ 2) (n - r) =
            qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) * (1 - q ^ (2 * (n - r))) := by
          have hs : n - r = (n - (r + 1)) + 1 := by omega
          conv_lhs => rw [hs]
          rw [qPochhammer_self_succ, ← hs, ← pow_mul]
        have hnr1 : n + (r + 1) = n + r + 1 := by omega
        calc _ = q ^ (2 * r + 1) * (1 - q ^ (2 * (n - r))) * P r *
                (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
                  ((1 - q ^ 2) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r))) *
                (PowerSeries.invOfUnit
                    (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
                      qPochhammer (q ^ 2) (q ^ 2) (n + (r + 1))) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
                    qPochhammer (q ^ 2) (q ^ 2) (n + (r + 1)))) := by
                  have hqq : qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n - r) =
                      qPochhammer (q ^ 2) (q ^ 2) (n - r) *
                        (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) * (1 - q ^ (2 * (n - r)))) := by
                    conv_rhs => rw [← hqsub]
                  rw [hnr1]; linear_combination
                    q ^ (2 * r + 1) * P r * (1 - q ^ 2) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r) *
                      qPochhammer (q ^ 2) (q ^ 2) (n + r + 1) *
                      PowerSeries.invOfUnit
                        (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
                          qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)) 1 * hqq
          _ = _ := by rw [hinv4, hshift, mul_one]
      · have hrn : r = n := by omega
        rw [ite_eq_right hlt, hrn]
        simp
    rw [hT1, hT2]
    have hp1 : q ^ (2 * r + 1) * q ^ (2 * (n - r)) = q ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : q ^ (2 * r + 1) * q ^ (2 * n + 1) = q ^ (2 * (n + r + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hpoly : (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * n + 1)) =
        (1 - q ^ (2 * (n + r + 1))) - q ^ (2 * r + 1) * (1 - q ^ (2 * (n - r))) := by
      symm
      calc (1 - q ^ (2 * (n + r + 1))) - q ^ (2 * r + 1) * (1 - q ^ (2 * (n - r)))
          = 1 - q ^ (2 * (n + r + 1)) - q ^ (2 * r + 1) + q ^ (2 * r + 1) * q ^ (2 * (n - r)) := by ring
        _ = 1 - q ^ (2 * r + 1) * q ^ (2 * n + 1) - q ^ (2 * r + 1) + q ^ (2 * n + 1) := by rw [hp1, hp2]
        _ = (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * n + 1)) := by ring
    linear_combination hpoly * (P r * (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
      qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hshift_sum : ∑ r ∈ Finset.range (n + 1),
      (if r < n then
        q ^ (2 * r + 1) * P r *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) * qPochhammer (1 * q ^ 2) (q ^ 2) (n + (r + 1))) 1
      else 0) =
      ∑ r ∈ Finset.range (n + 1),
        (if r = 0 then 0 else q ^ (2 * r - 1) * P (r - 1)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (1 * q ^ 2) (q ^ 2) (n + r)) 1 := by
    rw [Finset.sum_range_succ, ite_eq_right (Nat.lt_irrefl n), add_zero]
    rw [Finset.sum_range_succ', ite_eq_left rfl, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlt : r < n := Finset.mem_range.mp hr
    rw [ite_eq_left hlt, ite_eq_right (Nat.succ_ne_zero r)]
    simp only [Nat.add_sub_cancel]
    have hexp : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [hexp]
  rw [hshift_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Multiplier-Shift Lemma 3** (`(q⁴, q²) → (q², q²)` with multiplier `(1 - q^{2n+1})`):
proves the `chi10` Bailey pair directly from `psi10` (at `q²`).
Proved via `(1 - q^{4r+4})(1 - q^{2n+1}) = (1 - q^{2r+1})(1 - q^{2n+2r+4}) + q^{2r+1}(1 - q^{2r+3})(1 - q^{2n-2r})`. -/
theorem isBaileyPair_sq_mul_one_sub_odd_of_pow4 {q : R⟦X⟧} {P β : ℕ → R⟦X⟧}
    (hq : q.constantCoeff = 0)
    (hpair : IsBaileyPair (q ^ 4) (q ^ 2)
      (fun r ↦ (1 - q ^ (4 * r + 4)) * PowerSeries.invOfUnit ((1 - q ^ 2) * (1 - q ^ 4)) 1 * P r) β) :
    IsBaileyPair (q ^ 2) (q ^ 2)
      (fun r ↦ (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
        (P r + if r = 0 then 0 else q ^ (2 * r - 1) * P (r - 1)))
      (fun n ↦ (1 - q ^ (2 * n + 1)) * β n) := by
  intro n
  dsimp only
  rw [hpair n, Finset.mul_sum]
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hq4 : (q ^ 2 * q ^ 2).constantCoeff = 0 := by simp [hq]
  have hq6 : (q ^ 4 * q ^ 2).constantCoeff = 0 := by simp [hq]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have h124 : ((1 - q ^ 2) * (1 - q ^ 4)).constantCoeff = 1 := by simp [hq]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (1 - q ^ (2 * n + 1)) *
        ((1 - q ^ (4 * r + 4)) * PowerSeries.invOfUnit ((1 - q ^ 2) * (1 - q ^ 4)) 1 * P r *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)) 1) =
      (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * P r *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1 +
      (if r < n then
        (1 - q ^ (2 * r + 3)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * (q ^ (2 * r + 1) * P r) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
              qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + (r + 1))) 1
      else 0) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD1 : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
        qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq6]
    have hD2 : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
        qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq4]
    have hu : IsUnit (((1 - q ^ 2) * (1 - q ^ 4)) *
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)) *
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1))) :=
      isUnit_of_constantCoeff_eq_one (by simp [h124, hD1, hD2])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one h124
    have hinv1' := invOfUnit_mul_of_eq_one h1q2
    have hinv2 := invOfUnit_mul_of_eq_one hD1
    have hinv3 := invOfUnit_mul_of_eq_one
      (u := qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r))
      (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq4])
    have hshift : (1 - q ^ 4) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r) =
        qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1) := by
      have h4 : q ^ 2 * q ^ 2 = q ^ 4 := by ring
      rw [h4, qPochhammer_succ']
    have hsucc : qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1) =
        qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r) * (1 - q ^ (2 * n + 2 * r + 4)) := by
      rw [qPochhammer_succ, ← pow_mul]
      congr 2; rw [show q ^ 2 * q ^ 2 * q ^ (2 * (n + r)) = q ^ (2 * n + 2 * r + 4) by
        rw [← pow_add, ← pow_add]; congr 1; omega]
    have hLHS : (1 - q ^ (2 * n + 1)) *
          ((1 - q ^ (4 * r + 4)) * PowerSeries.invOfUnit ((1 - q ^ 2) * (1 - q ^ 4)) 1 * P r *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)) 1) *
          (((1 - q ^ 2) * (1 - q ^ 4)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1))) =
        (1 - q ^ (4 * r + 4)) * (1 - q ^ (2 * n + 1)) * P r *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1)) := by
      calc _ = (1 - q ^ (4 * r + 4)) * (1 - q ^ (2 * n + 1)) * P r *
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1)) *
              (PowerSeries.invOfUnit ((1 - q ^ 2) * (1 - q ^ 4)) 1 * ((1 - q ^ 2) * (1 - q ^ 4))) *
              (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)) 1 *
                (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r))) := by
                ring
        _ = _ := by rw [hinv1, hinv2, mul_one, mul_one]
    rw [hLHS]
    conv_rhs => rw [add_mul]
    have hT1 : (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * P r *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1 *
          (((1 - q ^ 2) * (1 - q ^ 4)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1))) =
        (1 - q ^ (2 * r + 1)) * (1 - q ^ (2 * n + 2 * r + 4)) * P r *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1)) := by
      calc _ = (1 - q ^ (2 * r + 1)) * (1 - q ^ (2 * n + 2 * r + 4)) * P r *
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
                ((1 - q ^ 4) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r))) *
              (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
              (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1 *
                (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r))) := by
                rw [hsucc]; ring
        _ = _ := by rw [hinv1', hinv3, hshift, mul_one, mul_one]
    have hT2 : (if r < n then
            (1 - q ^ (2 * r + 3)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * (q ^ (2 * r + 1) * P r) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
                  qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + (r + 1))) 1
          else 0) *
          (((1 - q ^ 2) * (1 - q ^ 4)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r)) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1))) =
        q ^ (2 * r + 1) * (1 - q ^ (2 * r + 3)) * (1 - q ^ (2 * (n - r))) * P r *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1)) := by
      by_cases hlt : r < n
      · rw [ite_eq_left hlt]
        have hD4 : (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
            qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + (r + 1))).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq4]
        have hinv4 := invOfUnit_mul_of_eq_one hD4
        have hqsub : qPochhammer (q ^ 2) (q ^ 2) (n - r) =
            qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) * (1 - q ^ (2 * (n - r))) := by
          have hs : n - r = (n - (r + 1)) + 1 := by omega
          conv_lhs => rw [hs]
          rw [qPochhammer_self_succ, ← hs, ← pow_mul]
        have hnr1 : n + (r + 1) = n + r + 1 := by omega
        calc _ = q ^ (2 * r + 1) * (1 - q ^ (2 * r + 3)) * (1 - q ^ (2 * (n - r))) * P r *
                (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
                  ((1 - q ^ 4) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r))) *
                (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
                (PowerSeries.invOfUnit
                    (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
                      qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + (r + 1))) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
                    qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + (r + 1)))) := by
                  have hqq : qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n - r) =
                      qPochhammer (q ^ 2) (q ^ 2) (n - r) *
                        (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) * (1 - q ^ (2 * (n - r)))) := by
                    conv_rhs => rw [← hqsub]
                  rw [hnr1]; linear_combination
                    (1 - q ^ (2 * r + 3)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * (q ^ (2 * r + 1) * P r) *
                      ((1 - q ^ 2) * (1 - q ^ 4)) * qPochhammer (q ^ 4 * q ^ 2) (q ^ 2) (n + r) *
                      qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1) *
                      PowerSeries.invOfUnit
                        (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
                          qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1)) 1 * hqq
          _ = _ := by rw [hinv1', hinv4, hshift, mul_one, mul_one]
      · have hrn : r = n := by omega
        rw [ite_eq_right hlt, hrn]
        simp
    rw [hT1, hT2]
    have hp1 : q ^ (2 * r + 1) * q ^ (2 * r + 3) = q ^ (4 * r + 4) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : q ^ (2 * r + 1) * q ^ (2 * (n - r)) = q ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    have hp3 : q ^ (2 * r + 1) * q ^ (2 * r + 3) * q ^ (2 * (n - r)) = q ^ (2 * n + 2 * r + 4) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hp4 : q ^ (2 * r + 1) * q ^ (2 * n + 2 * r + 4) = q ^ (4 * r + 4) * q ^ (2 * n + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpoly : (1 - q ^ (4 * r + 4)) * (1 - q ^ (2 * n + 1)) =
        (1 - q ^ (2 * r + 1)) * (1 - q ^ (2 * n + 2 * r + 4)) +
          q ^ (2 * r + 1) * (1 - q ^ (2 * r + 3)) * (1 - q ^ (2 * (n - r))) := by
      symm
      calc (1 - q ^ (2 * r + 1)) * (1 - q ^ (2 * n + 2 * r + 4)) +
            q ^ (2 * r + 1) * (1 - q ^ (2 * r + 3)) * (1 - q ^ (2 * (n - r)))
          = 1 - q ^ (2 * r + 1) - q ^ (2 * n + 2 * r + 4) +
              q ^ (2 * r + 1) * q ^ (2 * n + 2 * r + 4) +
              q ^ (2 * r + 1) - q ^ (2 * r + 1) * q ^ (2 * r + 3) -
              q ^ (2 * r + 1) * q ^ (2 * (n - r)) +
              q ^ (2 * r + 1) * q ^ (2 * r + 3) * q ^ (2 * (n - r)) := by ring
        _ = 1 - q ^ (2 * r + 1) - q ^ (2 * n + 2 * r + 4) +
              q ^ (4 * r + 4) * q ^ (2 * n + 1) +
              q ^ (2 * r + 1) - q ^ (4 * r + 4) - q ^ (2 * n + 1) +
              q ^ (2 * n + 2 * r + 4) := by rw [hp3, hp1, hp2, hp4]
        _ = (1 - q ^ (4 * r + 4)) * (1 - q ^ (2 * n + 1)) := by ring
    linear_combination hpoly * (P r * (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
      qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r + 1)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hshift_sum : ∑ r ∈ Finset.range (n + 1),
      (if r < n then
        (1 - q ^ (2 * r + 3)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * (q ^ (2 * r + 1) * P r) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - (r + 1)) *
              qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + (r + 1))) 1
      else 0) =
      ∑ r ∈ Finset.range (n + 1),
        (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
          (if r = 0 then 0 else q ^ (2 * r - 1) * P (r - 1)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1 := by
    rw [Finset.sum_range_succ, ite_eq_right (Nat.lt_irrefl n), add_zero]
    rw [Finset.sum_range_succ', ite_eq_left rfl, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlt : r < n := Finset.mem_range.mp hr
    rw [ite_eq_left hlt, ite_eq_right (Nat.succ_ne_zero r)]
    simp only [Nat.add_sub_cancel]
    have h1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
    have h2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [h1, h2]
  rw [hshift_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

end BaileyPairTransforms

/-! ### Section 3: 6th-Order (Andrews–Hickerson 1991) and 10th-Order (Choi 1999/2000) Bailey Pairs -/

section SixthAndTenthBaileyPairs

variable {R : Type*} [CommRing R]

/-! #### Canonical Hecke-polynomial building blocks (`B_r`, `A_r`, `S_r`, `C_r`, `P_r`) -/

/-- `B_r(q) = (-1)^r ∑_{k=0}^r q^{2 T_r - T_k}`, satisfying `B_{n+1} + q^{2n+2} B_n = (-1)^{n+1} q^{T_{n+1}}`. -/
noncomputable def heckeBPoly (q : R⟦X⟧) (r : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1), q ^ (2 * triNat r - triNat k)

/-- `A_r(q) = 1 + 2 ∑_{k=0}^{r-1} q^{T_r - T_k}` (6th-order `ρ₆` polynomial). -/
noncomputable def heckeAPoly (q : R⟦X⟧) (r : ℕ) : R⟦X⟧ :=
  1 + 2 * ∑ k ∈ Finset.range r, q ^ (triNat r - triNat k)

/-- `S_r(q) = ∑_{j=-r}^r (-1)^j q^{r² - j²}`, defined recursively by
`S_0 = 1`, `S_{r+1} = q^{2r+1} S_r + 2 (-1)^{r+1}` (6th-order `φ₆, ψ₆` polynomial). -/
noncomputable def heckeSPoly (q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 => q ^ (2 * r + 1) * heckeSPoly q r + 2 * (-1 : R⟦X⟧) ^ (r + 1)

/-- `C_r(q) = q^{r(r+1)} S_r(q)`, satisfying `C_{n+1} - q^{4n+3} C_n = 2 (-1)^{n+1} q^{(n+1)(n+2)}`. -/
noncomputable def heckeCPoly (q : R⟦X⟧) (r : ℕ) : R⟦X⟧ :=
  q ^ (r * (r + 1)) * heckeSPoly q r

/-- `P_r(q) = (-1)^r ∑_{k=0}^r q^{T_r + k(r-k)}` (Choi's 10th-order universal polynomial),
satisfying `P_{n+2} - q^{3n+4} P_n = 2 (-1)^{n+2} q^{T_{n+2}}`. -/
noncomputable def heckePPoly (q : R⟦X⟧) (r : ℕ) : R⟦X⟧ :=
  (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1), q ^ (triNat r + k * (r - k))

private lemma triNat_succ (n : ℕ) : triNat (n + 1) = triNat n + (n + 1) := by
  have h1 := two_mul_triNat (n + 1)
  have h0 := two_mul_triNat n
  have h2 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private lemma triNat_mono {a b : ℕ} (h : a ≤ b) : triNat a ≤ triNat b := by
  have h1 := two_mul_triNat a
  have h2 := two_mul_triNat b
  have h3 : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  omega

@[simp] theorem heckeBPoly_zero (q : R⟦X⟧) : heckeBPoly q 0 = 1 := by
  simp [heckeBPoly, triNat]

theorem heckeBPoly_succ (q : R⟦X⟧) (n : ℕ) :
    heckeBPoly q (n + 1) + q ^ (2 * (n + 1)) * heckeBPoly q n =
      (-1 : R⟦X⟧) ^ (n + 1) * q ^ triNat (n + 1) := by
  unfold heckeBPoly
  rw [Finset.sum_range_succ, mul_add]
  have hlast : 2 * triNat (n + 1) - triNat (n + 1) = triNat (n + 1) := by omega
  rw [hlast]
  have hshift : ∑ k ∈ Finset.range (n + 1), q ^ (2 * triNat (n + 1) - triNat k) =
      q ^ (2 * (n + 1)) * ∑ k ∈ Finset.range (n + 1), q ^ (2 * triNat n - triNat k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle : triNat k ≤ triNat n := triNat_mono hkle
    have hexp : 2 * triNat (n + 1) - triNat k = 2 * (n + 1) + (2 * triNat n - triNat k) := by
      have ht := triNat_succ n; omega
    rw [hexp, pow_add]
  rw [hshift, pow_succ]
  ring

theorem heckeBPoly_sub_shift (q : R⟦X⟧) (r : ℕ) :
    heckeBPoly q r - (if r = 0 then 0 else q ^ (2 * r) * heckeBPoly q (r - 1)) =
      (-1 : R⟦X⟧) ^ r * q ^ triNat r * heckeAPoly q r := by
  rcases r with _ | n
  · simp [heckeBPoly, heckeAPoly, triNat]
  · rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have hrec := heckeBPoly_succ q n
    have hB : heckeBPoly q (n + 1) =
        (-1 : R⟦X⟧) ^ (n + 1) * q ^ triNat (n + 1) *
          (1 + ∑ k ∈ Finset.range (n + 1), q ^ (triNat (n + 1) - triNat k)) := by
      unfold heckeBPoly
      rw [Finset.sum_range_succ, mul_assoc]
      congr 1
      have hlast : 2 * triNat (n + 1) - triNat (n + 1) = triNat (n + 1) := by omega
      rw [hlast, mul_add, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hle : triNat k ≤ triNat (n + 1) := triNat_mono hkle
      have hexp : 2 * triNat (n + 1) - triNat k = triNat (n + 1) + (triNat (n + 1) - triNat k) := by omega
      rw [hexp, pow_add]
    unfold heckeAPoly
    linear_combination 2 * hB - hrec

theorem heckeSPoly_eq_sum (q : R⟦X⟧) (r : ℕ) :
    heckeSPoly q r = q ^ (r * r) +
      2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * q ^ (r * r - (j + 1) * (j + 1)) := by
  induction r with
  | zero => simp [heckeSPoly]
  | succ r ih =>
    rw [heckeSPoly, ih, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add,
      ← pow_add, show 2 * r + 1 + r * r = (r + 1) * (r + 1) by ring]
    have hshift : q ^ (2 * r + 1) *
        (2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * q ^ (r * r - (j + 1) * (j + 1))) =
        2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * q ^ ((r + 1) * (r + 1) - (j + 1) * (j + 1)) := by
      rw [show q ^ (2 * r + 1) * (2 * ∑ j ∈ Finset.range r,
          (-1 : R⟦X⟧) ^ (j + 1) * q ^ (r * r - (j + 1) * (j + 1))) =
          2 * (q ^ (2 * r + 1) * ∑ j ∈ Finset.range r,
          (-1 : R⟦X⟧) ^ (j + 1) * q ^ (r * r - (j + 1) * (j + 1))) by ring]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
      have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
      have hexp : (r + 1) * (r + 1) - (j + 1) * (j + 1) = (2 * r + 1) + (r * r - (j + 1) * (j + 1)) := by
        have h1 : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by ring
        omega
      rw [hexp, pow_add]; ring
    rw [hshift]; ring

@[simp] theorem heckeCPoly_zero (q : R⟦X⟧) : heckeCPoly q 0 = 1 := by
  simp [heckeCPoly, heckeSPoly]

theorem heckeCPoly_succ (q : R⟦X⟧) (n : ℕ) :
    heckeCPoly q (n + 1) - q ^ (4 * n + 3) * heckeCPoly q n =
      2 * (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * (n + 2)) := by
  unfold heckeCPoly
  rw [heckeSPoly, mul_add]
  have h1 : q ^ ((n + 1) * (n + 1 + 1)) * (q ^ (2 * n + 1) * heckeSPoly q n) =
      q ^ (4 * n + 3) * (q ^ (n * (n + 1)) * heckeSPoly q n) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2; ring
  rw [h1]; ring

@[simp] theorem heckePPoly_zero (q : R⟦X⟧) : heckePPoly q 0 = 1 := by
  simp [heckePPoly, triNat]

@[simp] theorem heckePPoly_one (q : R⟦X⟧) : heckePPoly q 1 = -2 * q := by
  simp [heckePPoly, triNat, Finset.sum_range_succ]; ring

theorem heckePPoly_succ_succ (q : R⟦X⟧) (n : ℕ) :
    heckePPoly q (n + 2) - q ^ (3 * n + 4) * heckePPoly q n =
      2 * (-1 : R⟦X⟧) ^ (n + 2) * q ^ triNat (n + 2) := by
  unfold heckePPoly
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, mul_zero, zero_mul, add_zero]
  have hmid : ∑ k ∈ Finset.range (n + 1), q ^ (triNat (n + 2) + (k + 1) * (n + 2 - (k + 1))) =
      q ^ (3 * n + 4) * ∑ k ∈ Finset.range (n + 1), q ^ (triNat n + k * (n - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ht1 : triNat (n + 2) = triNat n + (2 * n + 3) := by
      rw [triNat_succ, triNat_succ]; omega
    have hsub : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have hmul : (k + 1) * ((n - k) + 1) = k * (n - k) + (n + 1) := by
      have : k + (n - k) = n := Nat.add_sub_cancel' hkle
      nlinarith
    have hexp : triNat (n + 2) + (k + 1) * (n + 2 - (k + 1)) =
        (3 * n + 4) + (triNat n + k * (n - k)) := by
      rw [ht1, hsub, hmul]; omega
    rw [hexp, pow_add]
  rw [hmid, pow_succ, pow_succ]
  ring

/-! #### Base Pair 1 (`baileyPair_A2`, `baileyPair_rho6`, `baileyPair_sigma6_E`) -/

private lemma qPochhammer_odd_succ (q : R⟦X⟧) (j : ℕ) :
    qPochhammer q (q ^ 2) (j + 1) = qPochhammer q (q ^ 2) j * (1 - q ^ (2 * j + 1)) := by
  rw [qPochhammer_succ, ← pow_mul, ← pow_succ']

/-- **6th-Order Base Pair A2** (`a = q²`, base `q`, `β_n = 1/(q; q²)_{n+1}`):
proved via Bailey Inversion + 1-term Gosper telescoping certificate. -/
theorem baileyPair_A2 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair (q ^ 2) q
      (fun r ↦ (1 - q ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 *
        heckeBPoly q r)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (n + 1)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hbase := bailey_inversion_of_constantCoeff_zero hq2 hq
    (fun n ↦ PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (n + 1)) 1)
  let T : ℕ → ℕ → R⟦X⟧ := fun n j ↦
    qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n - j) * q ^ ((n - j) * (n - j - 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer q q (n - j) * qPochhammer q (q ^ 2) (j + 1)) 1
  let S : ℕ → R⟦X⟧ := fun n ↦ ∑ j ∈ Finset.range (n + 1), T n j
  have hS_eq : ∀ n, S n = heckeBPoly q n := by
    intro n
    induction n with
    | zero =>
      simp only [S, T, Finset.range_one, Finset.sum_singleton, heckeBPoly_zero,
        Nat.sub_zero, zero_add, pow_zero, zero_mul, Nat.zero_div, mul_one, one_mul,
        qPochhammer_zero, qPochhammer_one]
      exact mul_invOfUnit_of_eq_one (by simp [hq])
    | succ n ih =>
      have hrec : S (n + 1) + q ^ (2 * (n + 1)) * S n = (-1 : R⟦X⟧) ^ (n + 1) * q ^ triNat (n + 1) := by
        let G : ℕ → R⟦X⟧ := fun j ↦
          if j ≤ n + 1 then
            (-1 : R⟦X⟧) ^ (n + 1 - j) * q ^ ((n + 2 - j) * (n + 1 - j) / 2) *
              qPochhammer q q (n + 1 + j) *
              PowerSeries.invOfUnit (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) j) 1
          else 0
        have hSn_pad : q ^ (2 * (n + 1)) * S n =
            ∑ j ∈ Finset.range (n + 2), if j ≤ n then q ^ (2 * (n + 1)) * T n j else 0 := by
          rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
          dsimp only [S]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        dsimp only [S]
        rw [hSn_pad, ← Finset.sum_add_distrib]
        have htele : ∀ j ∈ Finset.range (n + 2),
            T (n + 1) j + (if j ≤ n then q ^ (2 * (n + 1)) * T n j else 0) = G j - G (j + 1) := by
          intro j hj
          have hjle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hD_cc : (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hq]
          apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
          have hinvD := invOfUnit_mul_of_eq_one hD_cc
          rw [add_mul, sub_mul]
          have hT1 : T (n + 1) j * (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1)) =
              (1 - q ^ (n + j + 2)) * qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n + 1 - j) *
                q ^ ((n + 1 - j) * (n - j) / 2) := by
            dsimp only [T]
            have h1 : n + 1 + j + 1 = (n + j + 1) + 1 := by omega
            have h2 : n + 1 - j - 1 = n - j := by omega
            rw [h1, h2, qPochhammer_self_succ]
            calc _ = (1 - q ^ (n + j + 2)) * qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n + 1 - j) *
                    q ^ ((n + 1 - j) * (n - j) / 2) *
                    (PowerSeries.invOfUnit (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1)) 1 *
                      (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1))) := by ring
              _ = _ := by rw [hinvD, mul_one]
          have hT2 : (if j ≤ n then q ^ (2 * (n + 1)) * T n j else 0) *
                (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1)) =
              -(q ^ (n + j + 2) * (1 - q ^ (n + 1 - j)) * qPochhammer q q (n + j + 1) *
                (-1 : R⟦X⟧) ^ (n + 1 - j) * q ^ ((n + 1 - j) * (n - j) / 2)) := by
            by_cases hle : j ≤ n
            · rw [ite_eq_left hle]
              dsimp only [T]
              have hD' : (qPochhammer q q (n - j) * qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := by
                simp [constantCoeff_qPochhammer_eq_one hq]
              have hinv' := invOfUnit_mul_of_eq_one hD'
              have hsub : n + 1 - j = (n - j) + 1 := by omega
              have hq1 : qPochhammer q q (n + 1 - j) = qPochhammer q q (n - j) * (1 - q ^ (n + 1 - j)) := by
                conv_lhs => rw [hsub]
                rw [qPochhammer_self_succ, ← hsub]
              have hsgn : (-1 : R⟦X⟧) ^ (n + 1 - j) = -((-1 : R⟦X⟧) ^ (n - j)) := by
                rw [hsub, pow_succ]; ring
              have hexp : 2 * (n + 1) + (n - j) * (n - j - 1) / 2 =
                  (n + j + 2) + (n + 1 - j) * (n - j) / 2 := by
                have h2a : 2 * ((n - j) * (n - j - 1) / 2) = (n - j) * (n - j - 1) := by
                  rcases (n - j) with _ | k
                  · simp
                  · rw [Nat.add_sub_cancel]
                    have := (Nat.even_mul_succ_self k).two_dvd
                    rw [mul_comm] at this
                    exact Nat.mul_div_cancel' this
                have h2b : 2 * ((n + 1 - j) * (n - j) / 2) = (n + 1 - j) * (n - j) := by
                  rw [hsub]
                  have := (Nat.even_mul_succ_self (n - j)).two_dvd
                  rw [mul_comm] at this
                  exact Nat.mul_div_cancel' this
                have hdiff : (n + 1 - j) * (n - j) = (n - j) * (n - j - 1) + 2 * (n - j) := by
                  rcases hk : n - j with _ | k
                  · omega
                  · rw [hsub, hk]; simp; ring
                omega
              calc q ^ (2 * (n + 1)) * (qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n - j) *
                      q ^ ((n - j) * (n - j - 1) / 2) *
                      PowerSeries.invOfUnit (qPochhammer q q (n - j) * qPochhammer q (q ^ 2) (j + 1)) 1) *
                    (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1))
                  = (1 - q ^ (n + 1 - j)) * qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n - j) *
                      (q ^ (2 * (n + 1)) * q ^ ((n - j) * (n - j - 1) / 2)) *
                      (PowerSeries.invOfUnit (qPochhammer q q (n - j) * qPochhammer q (q ^ 2) (j + 1)) 1 *
                        (qPochhammer q q (n - j) * qPochhammer q (q ^ 2) (j + 1))) := by
                        rw [hq1]; ring
                _ = (1 - q ^ (n + 1 - j)) * qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n - j) *
                      (q ^ (n + j + 2) * q ^ ((n + 1 - j) * (n - j) / 2)) := by
                        rw [hinv', mul_one, ← pow_add, hexp, pow_add]
                _ = _ := by rw [hsgn]; ring
            · have hjeq : j = n + 1 := by omega
              rw [ite_eq_right hle, hjeq]; simp
          have hG1 : G j * (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1)) =
              q ^ (n + 1 - j) * (1 - q ^ (2 * j + 1)) * qPochhammer q q (n + j + 1) *
                (-1 : R⟦X⟧) ^ (n + 1 - j) * q ^ ((n + 1 - j) * (n - j) / 2) := by
            dsimp only [G]
            rw [ite_eq_left hjle]
            have hDG : (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) j).constantCoeff = 1 := by
              simp [constantCoeff_qPochhammer_eq_one hq]
            have hinvG := invOfUnit_mul_of_eq_one hDG
            have hodd := qPochhammer_odd_succ q j
            have htri : (n + 2 - j) * (n + 1 - j) / 2 = (n + 1 - j) + (n + 1 - j) * (n - j) / 2 := by
              set m := n + 1 - j
              have hm1 : n + 2 - j = m + 1 := by omega
              have hm2 : n - j = m - 1 := by omega
              rw [hm1, hm2]
              rcases m with _ | k
              · simp
              · rw [Nat.add_sub_cancel]
                have h1 : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
                rw [h1, Nat.mul_add_div (by decide : 0 < 2)]
            rw [htri, pow_add, show n + 1 + j = n + j + 1 by omega]
            calc _ = q ^ (n + 1 - j) * (1 - q ^ (2 * j + 1)) * qPochhammer q q (n + j + 1) *
                    (-1 : R⟦X⟧) ^ (n + 1 - j) * q ^ ((n + 1 - j) * (n - j) / 2) *
                    (PowerSeries.invOfUnit (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) j) 1 *
                      (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) j)) := by
                      rw [hodd]; ring
              _ = _ := by rw [hinvG, mul_one]
          have hG2 : G (j + 1) * (qPochhammer q q (n + 1 - j) * qPochhammer q (q ^ 2) (j + 1)) =
              -((1 - q ^ (n + j + 2)) * (1 - q ^ (n + 1 - j)) * qPochhammer q q (n + j + 1) *
                (-1 : R⟦X⟧) ^ (n + 1 - j) * q ^ ((n + 1 - j) * (n - j) / 2)) := by
            dsimp only [G]
            by_cases hle : j + 1 ≤ n + 1
            · rw [ite_eq_left hle]
              have hDG2 : (qPochhammer q q (n + 1 - (j + 1)) * qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := by
                simp [constantCoeff_qPochhammer_eq_one hq]
              have hinvG2 := invOfUnit_mul_of_eq_one hDG2
              have hsub : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
              have hq1 : qPochhammer q q (n + 1 - j) =
                  qPochhammer q q (n + 1 - (j + 1)) * (1 - q ^ (n + 1 - j)) := by
                conv_lhs => rw [hsub]
                rw [qPochhammer_self_succ, ← hsub]
              have hq2' : qPochhammer q q (n + 1 + (j + 1)) =
                  qPochhammer q q (n + j + 1) * (1 - q ^ (n + j + 2)) := by
                rw [show n + 1 + (j + 1) = (n + j + 1) + 1 by omega, qPochhammer_self_succ]
              have hsgn : (-1 : R⟦X⟧) ^ (n + 1 - j) = -((-1 : R⟦X⟧) ^ (n + 1 - (j + 1))) := by
                rw [hsub, pow_succ]; ring
              have h1 : n + 2 - (j + 1) = n + 1 - j := by omega
              have h2 : n + 1 - (j + 1) = n - j := by omega
              rw [h1, hq2']
              calc _ = (1 - q ^ (n + j + 2)) * (1 - q ^ (n + 1 - j)) * qPochhammer q q (n + j + 1) *
                      (-1 : R⟦X⟧) ^ (n + 1 - (j + 1)) * q ^ ((n + 1 - j) * (n - j) / 2) *
                      (PowerSeries.invOfUnit
                          (qPochhammer q q (n + 1 - (j + 1)) * qPochhammer q (q ^ 2) (j + 1)) 1 *
                        (qPochhammer q q (n + 1 - (j + 1)) * qPochhammer q (q ^ 2) (j + 1))) := by
                        rw [hq1, h2]; ring
                _ = (1 - q ^ (n + j + 2)) * (1 - q ^ (n + 1 - j)) * qPochhammer q q (n + j + 1) *
                      (-1 : R⟦X⟧) ^ (n + 1 - (j + 1)) * q ^ ((n + 1 - j) * (n - j) / 2) := by
                        rw [hinvG2, mul_one]
                _ = _ := by rw [hsgn]; ring
            · have hjeq : j = n + 1 := by omega
              rw [ite_eq_right hle, hjeq]; simp
          rw [hT1, hT2, hG1, hG2, sub_neg_eq_add]
          have hp1 : q ^ (n + 1 - j) * q ^ (2 * j + 1) = q ^ (n + j + 2) := by
            rw [← pow_add]; congr 1; omega
          have hp2 : q ^ (n + j + 2) * q ^ (n + 1 - j) = q ^ (2 * n + 3) := by
            rw [← pow_add]; congr 1; omega
          have hpoly : (1 - q ^ (n + j + 2)) + -(q ^ (n + j + 2) * (1 - q ^ (n + 1 - j))) =
              q ^ (n + 1 - j) * (1 - q ^ (2 * j + 1)) + (1 - q ^ (n + j + 2)) * (1 - q ^ (n + 1 - j)) := by
            calc (1 - q ^ (n + j + 2)) + -(q ^ (n + j + 2) * (1 - q ^ (n + 1 - j)))
                = 1 - 2 * q ^ (n + j + 2) + q ^ (n + j + 2) * q ^ (n + 1 - j) := by ring
              _ = q ^ (n + 1 - j) - q ^ (n + 1 - j) * q ^ (2 * j + 1) +
                    1 - q ^ (n + 1 - j) - q ^ (n + j + 2) + q ^ (n + j + 2) * q ^ (n + 1 - j) := by
                    rw [hp1]; ring
              _ = q ^ (n + 1 - j) * (1 - q ^ (2 * j + 1)) +
                    (1 - q ^ (n + j + 2)) * (1 - q ^ (n + 1 - j)) := by ring
          linear_combination hpoly * (qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n + 1 - j) *
            q ^ ((n + 1 - j) * (n - j) / 2))
        rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
        have hG0 : G 0 = (-1 : R⟦X⟧) ^ (n + 1) * q ^ triNat (n + 1) := by
          dsimp only [G]
          rw [ite_eq_left (Nat.zero_le _)]
          simp only [Nat.sub_zero, add_zero, qPochhammer_zero, mul_one]
          have htri : (n + 2) * (n + 1) / 2 = triNat (n + 1) := by
            unfold triNat; congr 1; ring
          rw [htri, mul_assoc, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq _), mul_one]
        have hGend : G (n + 2) = 0 := by dsimp only [G]; rw [ite_eq_right (by omega)]
        rw [hG0, hGend, sub_zero]
      have hBrec := heckeBPoly_succ q n
      rw [ih] at hrec
      linear_combination hrec - hBrec
  refine hbase.congr_alpha fun r ↦ ?_
  rw [← hS_eq r]
  dsimp only [S, T]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have h12 : ((1 - q) * (1 - q ^ 2)).constantCoeff = 1 := by simp [hq]
  have hD1 : (qPochhammer q q (r - j)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
  have hD2 : (qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
  have hD12 : (qPochhammer q q (r - j) * qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := by
    simp [hD1, hD2]
  have hu : IsUnit ((1 - q) * (1 - q ^ 2) * qPochhammer q q (r - j) * qPochhammer q (q ^ 2) (j + 1)) :=
    isUnit_of_constantCoeff_eq_one (by simp [h1q, h1q2, hD1, hD2])
  apply hu.mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one h1q2
  have hinv12 := invOfUnit_mul_of_eq_one h12
  have hinvD1 := invOfUnit_mul_of_eq_one hD1
  have hinvD2 := invOfUnit_mul_of_eq_one hD2
  have hinvD12 := invOfUnit_mul_of_eq_one hD12
  have hshift : (1 - q) * qPochhammer (q ^ 2) q (r + j) = qPochhammer q q (r + j + 1) := by
    rw [sq, ← qPochhammer_succ']
  have hexp : q ^ 2 * q ^ (2 * r) = q ^ (2 * r + 2) := by rw [← pow_add]; congr 1; omega
  rw [hexp]
  calc (1 - q ^ (2 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
        (qPochhammer (q ^ 2) q (r + j) * (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 *
          PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (j + 1)) 1) *
        ((1 - q) * (1 - q ^ 2) * qPochhammer q q (r - j) * qPochhammer q (q ^ 2) (j + 1))
      = (1 - q ^ (2 * r + 2)) * ((1 - q) * qPochhammer (q ^ 2) q (r + j)) *
          (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
          (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
          (PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 * qPochhammer q q (r - j)) *
          (PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (j + 1)) 1 * qPochhammer q (q ^ 2) (j + 1)) := by ring
    _ = (1 - q ^ (2 * r + 2)) * qPochhammer q q (r + j + 1) * (-1 : R⟦X⟧) ^ (r - j) *
          q ^ ((r - j) * (r - j - 1) / 2) := by rw [hshift, hinv1, hinvD1, hinvD2]; ring
    _ = (1 - q ^ (2 * r + 2)) * qPochhammer q q (r + j + 1) * (-1 : R⟦X⟧) ^ (r - j) *
          q ^ ((r - j) * (r - j - 1) / 2) *
          (PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 * ((1 - q) * (1 - q ^ 2))) *
          (PowerSeries.invOfUnit (qPochhammer q q (r - j) * qPochhammer q (q ^ 2) (j + 1)) 1 *
            (qPochhammer q q (r - j) * qPochhammer q (q ^ 2) (j + 1))) := by
          rw [hinv12, hinvD12]; ring
    _ = _ := by ring

/-- **6th-Order Bailey Pair A** (`a = q`, base `q`, `β_n = 1/(q; q²)_{n+1}`, Andrews–Hickerson 1991):
3-line corollary of `baileyPair_A2` via `isBaileyPair_a_of_a_mul_q`. -/
theorem baileyPair_rho6 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair q q
      (fun r ↦ (-1 : R⟦X⟧) ^ r * q ^ triNat r * PowerSeries.invOfUnit (1 - q) 1 * heckeAPoly q r)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (n + 1)) 1) := by
  have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have h12 : ((1 - q) * (1 - q ^ 2)).constantCoeff = 1 := by simp [hq]
  have hA2 := baileyPair_A2 hq
  have hA2' : IsBaileyPair (q * q) q
      (fun r ↦ (1 - q * q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q * q) 1 *
        (PowerSeries.invOfUnit (1 - q) 1 * heckeBPoly q r))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (n + 1)) 1) := by
    rw [← sq]
    refine hA2.congr_alpha fun r ↦ ?_
    have hexp : q * q ^ (2 * r + 1) = q ^ (2 * r + 2) := by rw [← pow_succ']
    rw [hexp]
    have hinv : PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 =
        PowerSeries.invOfUnit (1 - q ^ 2) 1 * PowerSeries.invOfUnit (1 - q) 1 := by
      apply (isUnit_of_constantCoeff_eq_one h12).mul_right_cancel
      rw [invOfUnit_mul_of_eq_one h12]
      symm
      calc PowerSeries.invOfUnit (1 - q ^ 2) 1 * PowerSeries.invOfUnit (1 - q) 1 * ((1 - q) * (1 - q ^ 2))
          = (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
              (PowerSeries.invOfUnit (1 - q) 1 * (1 - q)) := by ring
        _ = 1 := by rw [invOfUnit_mul_of_eq_one h1q2, invOfUnit_mul_of_eq_one h1q, mul_one]
    rw [hinv]; ring
  have hshifted := isBaileyPair_a_of_a_mul_q (by simp [hq]) hq hA2'
  refine hshifted.congr_alpha fun r ↦ ?_
  have hBsub := heckeBPoly_sub_shift q r
  rcases r with _ | n
  · simp [heckeBPoly, heckeAPoly, triNat]
  · rw [ite_eq_right (Nat.succ_ne_zero n)] at hBsub ⊢
    simp only [Nat.add_sub_cancel] at hBsub ⊢
    have hp : q * q ^ (2 * (n + 1) - 1) = q ^ (2 * (n + 1)) := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, ← pow_succ',
        show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    calc PowerSeries.invOfUnit (1 - q) 1 * heckeBPoly q (n + 1) -
          q * q ^ (2 * (n + 1) - 1) * (PowerSeries.invOfUnit (1 - q) 1 * heckeBPoly q n)
        = PowerSeries.invOfUnit (1 - q) 1 * (heckeBPoly q (n + 1) - q ^ (2 * (n + 1)) * heckeBPoly q n) := by
          rw [hp]; ring
      _ = _ := by rw [hBsub]; ring

/-- **6th-Order Bailey Pair E** (`a = 1`, base `q`, `β_n = 1/(q; q²)_n`, Andrews–Hickerson 1991):
3-line corollary of `baileyPair_A2` via `isBaileyPair_one_mul_one_sub_odd_of_sq`. -/
theorem baileyPair_sigma6_E {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair 1 q
      (fun r ↦ heckeBPoly q r - if r < 2 then 0 else q ^ (2 * r - 2) * heckeBPoly q (r - 2))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer q (q ^ 2) n) 1) := by
  have h := isBaileyPair_one_mul_one_sub_odd_of_sq hq (baileyPair_A2 hq)
  refine h.congr_beta fun n ↦ ?_
  have hD1 : (qPochhammer q (q ^ 2) n).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
  have hD2 : (qPochhammer q (q ^ 2) (n + 1)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
  apply (isUnit_of_constantCoeff_eq_one (by simp [hD1, hD2] :
    (qPochhammer q (q ^ 2) n * qPochhammer q (q ^ 2) (n + 1)).constantCoeff = 1)).mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one hD1
  have hinv2 := invOfUnit_mul_of_eq_one hD2
  calc (1 - q ^ (2 * n + 1)) * PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (n + 1)) 1 *
        (qPochhammer q (q ^ 2) n * qPochhammer q (q ^ 2) (n + 1))
      = (qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1))) *
          (PowerSeries.invOfUnit (qPochhammer q (q ^ 2) (n + 1)) 1 * qPochhammer q (q ^ 2) (n + 1)) := by ring
    _ = qPochhammer q (q ^ 2) (n + 1) := by rw [← qPochhammer_odd_succ, hinv2, mul_one]
    _ = qPochhammer q (q ^ 2) (n + 1) *
          (PowerSeries.invOfUnit (qPochhammer q (q ^ 2) n) 1 * qPochhammer q (q ^ 2) n) := by
          rw [hinv1, mul_one]
    _ = _ := by ring

/-! #### Base Pair 2 (`baileyPair_C2`, `baileyPair_phi6`) -/

private lemma qPochhammer_neg_succ (q : R⟦X⟧) (m : ℕ) :
    qPochhammer (-q) q (m + 1) = qPochhammer (-q) q m * (1 + q ^ (m + 1)) := by
  rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']

private lemma qPochhammer_neg_two_succ (q : R⟦X⟧) (k : ℕ) :
    qPochhammer (-q) q (2 * (k + 1) + 1) =
      qPochhammer (-q) q (2 * k + 1) * (1 + q ^ (2 * (k + 1))) * (1 + q ^ (2 * (k + 1) + 1)) := by
  rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, qPochhammer_neg_succ, qPochhammer_neg_succ]
  have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [h1]

/-- **6th-Order Base Pair C2** (`a = q²`, base `q²`, `β_n = 1/(-q; q)_{2n+1}`, Andrews–Hickerson 1991):
proved via Bailey Inversion + 1-term Gosper telescoping certificate. -/
theorem baileyPair_C2 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair (q ^ 2) (q ^ 2)
      (fun r ↦ (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 * heckeCPoly q r)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 1)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hnq : (-q).constantCoeff = 0 := by simp [hq]
  have hbase := bailey_inversion_of_constantCoeff_zero hq2 hq2
    (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 1)) 1)
  let T : ℕ → ℕ → R⟦X⟧ := fun n j ↦
    qPochhammer (q ^ 2) (q ^ 2) (n + j) * (-1 : R⟦X⟧) ^ (n - j) * q ^ ((n - j) * (n - j - 1)) *
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - j) * qPochhammer (-q) q (2 * j + 1)) 1
  let S : ℕ → R⟦X⟧ := fun n ↦ (1 + q ^ (2 * n + 1)) * ∑ j ∈ Finset.range (n + 1), T n j
  have hS_eq : ∀ n, S n = heckeCPoly q n := by
    intro n
    induction n with
    | zero =>
      simp only [S, T, Finset.range_one, Finset.sum_singleton, heckeCPoly_zero,
        Nat.sub_zero, mul_zero, Nat.zero_mul, zero_add, pow_zero, pow_one, mul_one, one_mul,
        qPochhammer_zero, qPochhammer_one, sub_neg_eq_add]
      exact mul_invOfUnit_of_eq_one (by simp [hq] : (1 + q).constantCoeff = 1)
    | succ n ih =>
      have hrec : S (n + 1) - q ^ (4 * n + 3) * S n =
          2 * (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * (n + 2)) := by
        let G : ℕ → R⟦X⟧ := fun j ↦
          if j = 0 then 2 * (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * (n + 2))
          else if j ≤ n + 1 then
            (-1 : R⟦X⟧) ^ (n + 1 - j) * q ^ ((n + 1 - j) * (n + 2 - j)) *
              (1 - q ^ (2 * (n + 1))) * qPochhammer (q ^ 2) (q ^ 2) (n + j) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - j) * qPochhammer (-q) q (2 * j - 1)) 1
          else 0
        have hSn_pad : q ^ (4 * n + 3) * S n =
            ∑ j ∈ Finset.range (n + 2),
              if j ≤ n then q ^ (4 * n + 3) * (1 + q ^ (2 * n + 1)) * T n j else 0 := by
          rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
          dsimp only [S]
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        dsimp only [S]
        rw [Finset.mul_sum, hSn_pad, ← Finset.sum_sub_distrib]
        have htele : ∀ j ∈ Finset.range (n + 2),
            (1 + q ^ (2 * (n + 1) + 1)) * T (n + 1) j -
              (if j ≤ n then q ^ (4 * n + 3) * (1 + q ^ (2 * n + 1)) * T n j else 0) =
              G j - G (j + 1) := by
          intro j hj
          have hjle : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hD_cc : (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - j) *
              qPochhammer (-q) q (2 * j + 1)).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hnq]
          apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
          have hinvD := invOfUnit_mul_of_eq_one hD_cc
          rw [sub_mul, sub_mul]
          rcases j with _ | k
          · -- j = 0 case
            simp only [Nat.sub_zero, mul_zero, zero_add] at hinvD
            have hT1_0 : (1 + q ^ (2 * (n + 1) + 1)) * T (n + 1) 0 *
                (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - 0) * qPochhammer (-q) q 1) =
                (1 + q ^ (2 * n + 3)) * qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
                  (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n) := by
              dsimp only [T]
              simp only [Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel, mul_zero, zero_add]
              calc _ = (1 + q ^ (2 * n + 3)) * qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
                      (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n) *
                      (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n + 1) * qPochhammer (-q) q 1) 1 *
                        (qPochhammer (q ^ 2) (q ^ 2) (n + 1) * qPochhammer (-q) q 1)) := by ring
                _ = _ := by rw [hinvD, mul_one]
            have hT2_0 : (if 0 ≤ n then q ^ (4 * n + 3) * (1 + q ^ (2 * n + 1)) * T n 0 else 0) *
                (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - 0) * qPochhammer (-q) q 1) =
                -(q ^ (2 * n + 3) * (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)) *
                  qPochhammer (q ^ 2) (q ^ 2) n * (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n)) := by
              rw [ite_eq_left (Nat.zero_le n)]
              dsimp only [T]
              simp only [Nat.add_zero, Nat.sub_zero, mul_zero, zero_add]
              have hD' : (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q 1).constantCoeff = 1 := by
                simp [constantCoeff_qPochhammer_eq_one hq2, hq]
              have hinv' := invOfUnit_mul_of_eq_one hD'
              have hq1 : qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
                  qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 2)) := by
                rw [qPochhammer_self_succ, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
              have hexp : 4 * n + 3 + n * (n - 1) = (2 * n + 3) + (n + 1) * n := by
                rcases n with _ | m
                · simp
                · rw [Nat.add_sub_cancel]; ring
              have hqp : q ^ (4 * n + 3) * q ^ (n * (n - 1)) = q ^ (2 * n + 3) * q ^ ((n + 1) * n) := by
                rw [← pow_add, hexp, pow_add]
              calc _ = (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)) * qPochhammer (q ^ 2) (q ^ 2) n *
                      (-1 : R⟦X⟧) ^ n * (q ^ (4 * n + 3) * q ^ (n * (n - 1))) *
                      (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q 1) 1 *
                        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q 1)) := by
                        rw [hq1]; ring
                _ = (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 2)) * qPochhammer (q ^ 2) (q ^ 2) n *
                      (-1 : R⟦X⟧) ^ n * (q ^ (2 * n + 3) * q ^ ((n + 1) * n)) := by
                        rw [hinv', mul_one, hqp]
                _ = _ := by rw [pow_succ]; ring
            have hG0_mul : G 0 * (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - 0) * qPochhammer (-q) q 1) =
                2 * q ^ (2 * n + 2) * (1 + q) * qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
                  (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n) := by
              dsimp only [G]
              rw [ite_eq_left rfl, Nat.sub_zero, qPochhammer_one, sub_neg_eq_add]
              have hexp : (n + 1) * (n + 2) = (2 * n + 2) + (n + 1) * n := by ring
              rw [hexp, pow_add]; ring
            have hG1_mul : G 1 * (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - 0) * qPochhammer (-q) q 1) =
                -((1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2)) * qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
                  (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n)) := by
              dsimp only [G]
              rw [ite_eq_right (by decide), ite_eq_left (by omega)]
              simp only [Nat.add_sub_cancel, Nat.sub_zero]
              have h1 : 2 * 1 - 1 = 1 := by decide
              have h2 : n + 2 - 1 = n + 1 := by omega
              rw [h1, h2]
              have hD' : (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q 1).constantCoeff = 1 := by
                simp [constantCoeff_qPochhammer_eq_one hq2, hq]
              have hinv' := invOfUnit_mul_of_eq_one hD'
              have hq1 : qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
                  qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 2)) := by
                rw [qPochhammer_self_succ, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
              have hqq : qPochhammer (q ^ 2) (q ^ 2) (n + 1) * qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
                  qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
                    (qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 2))) := by
                conv_rhs => rw [← hq1]
              calc _ = (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2)) * qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
                      (-1 : R⟦X⟧) ^ n * q ^ ((n + 1) * n) *
                      (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q 1) 1 *
                        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q 1)) := by
                        rw [show 2 * (n + 1) = 2 * n + 2 by omega, show n * (n + 1) = (n + 1) * n by ring]
                        linear_combination
                          (-1 : R⟦X⟧) ^ n * q ^ ((n + 1) * n) * (1 - q ^ (2 * n + 2)) *
                            qPochhammer (-q) q 1 *
                            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q 1) 1 * hqq
                _ = (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2)) * qPochhammer (q ^ 2) (q ^ 2) (n + 1) *
                      (-1 : R⟦X⟧) ^ n * q ^ ((n + 1) * n) := by rw [hinv', mul_one]
                _ = _ := by rw [pow_succ]; ring
            have hq1 : qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
                qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 2)) := by
              rw [qPochhammer_self_succ, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
            rw [show 2 * 0 + 1 = 1 by decide]
            rw [hT1_0, hT2_0, hG0_mul, hG1_mul, sub_neg_eq_add, sub_neg_eq_add, hq1]
            have hp1 : q ^ (2 * n + 3) * q ^ (2 * n + 1) = q ^ (2 * n + 2) * q ^ (2 * n + 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp2 : q ^ (2 * n + 2) * q = q ^ (2 * n + 3) := by rw [← pow_succ]
            have hpoly : (1 + q ^ (2 * n + 3)) + q ^ (2 * n + 3) * (1 + q ^ (2 * n + 1)) =
                2 * q ^ (2 * n + 2) * (1 + q) + (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2)) := by
              calc (1 + q ^ (2 * n + 3)) + q ^ (2 * n + 3) * (1 + q ^ (2 * n + 1))
                  = 1 + 2 * q ^ (2 * n + 3) + q ^ (2 * n + 3) * q ^ (2 * n + 1) := by ring
                _ = 1 + 2 * (q ^ (2 * n + 2) * q) + q ^ (2 * n + 2) * q ^ (2 * n + 2) := by
                      rw [hp1, hp2]
                _ = 2 * q ^ (2 * n + 2) * (1 + q) + (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2)) := by ring
            linear_combination hpoly * ((1 - q ^ (2 * n + 2)) * qPochhammer (q ^ 2) (q ^ 2) n *
              (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n))
          · -- j = k + 1 case (1 ≤ k + 1 ≤ n + 1, so k ≤ n)
            have hkle : k ≤ n := by omega
            have hT1 : (1 + q ^ (2 * (n + 1) + 1)) * T (n + 1) (k + 1) *
                (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) * qPochhammer (-q) q (2 * (k + 1) + 1)) =
                (1 + q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 2 * k + 4)) *
                  qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (-1 : R⟦X⟧) ^ (n - k) *
                  q ^ ((n - k) * (n - k - 1)) := by
              dsimp only [T]
              have h1 : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
              have h2 : n + 1 - (k + 1) = n - k := by omega
              have hq1 : qPochhammer (q ^ 2) (q ^ 2) (n + 1 + (k + 1)) =
                  qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (1 - q ^ (2 * n + 2 * k + 4)) := by
                rw [h1, qPochhammer_self_succ, ← pow_mul]; congr 3; omega
              rw [hq1]
              calc _ = (1 + q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 2 * k + 4)) *
                      qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (-1 : R⟦X⟧) ^ (n - k) *
                      q ^ ((n - k) * (n - k - 1)) *
                      (PowerSeries.invOfUnit
                          (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) *
                            qPochhammer (-q) q (2 * (k + 1) + 1)) 1 *
                        (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) *
                          qPochhammer (-q) q (2 * (k + 1) + 1))) := by rw [h2]; ring
                _ = _ := by rw [hinvD, mul_one]
            have hT2 : (if k + 1 ≤ n then q ^ (4 * n + 3) * (1 + q ^ (2 * n + 1)) * T n (k + 1) else 0) *
                (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) * qPochhammer (-q) q (2 * (k + 1) + 1)) =
                -(q ^ (2 * n + 2 * k + 5) * (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * (n - k))) *
                  qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (-1 : R⟦X⟧) ^ (n - k) *
                  q ^ ((n - k) * (n - k - 1))) := by
              by_cases hlt : k + 1 ≤ n
              · rw [ite_eq_left hlt]
                dsimp only [T]
                have hD' : (qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) *
                    qPochhammer (-q) q (2 * (k + 1) + 1)).constantCoeff = 1 := by
                  simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hnq]
                have hinv' := invOfUnit_mul_of_eq_one hD'
                have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
                have hq1 : qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) =
                    qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) * (1 - q ^ (2 * (n - k))) := by
                  conv_lhs => rw [hsub]
                  rw [qPochhammer_self_succ, ← pow_mul]; congr 3; omega
                have hsgn : (-1 : R⟦X⟧) ^ (n - k) = -((-1 : R⟦X⟧) ^ (n - (k + 1))) := by
                  have : n - k = (n - (k + 1)) + 1 := by omega
                  rw [this, pow_succ]; ring
                have hexp : 4 * n + 3 + (n - (k + 1)) * (n - (k + 1) - 1) =
                    (2 * n + 2 * k + 5) + (n - k) * (n - k - 1) := by
                  set d := n - (k + 1)
                  have hd1 : n - k = d + 1 := by omega
                  have hd2 : n = d + k + 1 := by omega
                  rw [hd1, Nat.add_sub_cancel]
                  rcases d with _ | d'
                  · simp; omega
                  · rw [Nat.add_sub_cancel]; zify; linarith [hd2]
                have hqp : q ^ (4 * n + 3) * q ^ ((n - (k + 1)) * (n - (k + 1) - 1)) =
                    q ^ (2 * n + 2 * k + 5) * q ^ ((n - k) * (n - k - 1)) := by
                  rw [← pow_add, hexp, pow_add]
                calc _ = (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * (n - k))) *
                        qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
                        (q ^ (4 * n + 3) * q ^ ((n - (k + 1)) * (n - (k + 1) - 1))) *
                        (PowerSeries.invOfUnit
                            (qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) *
                              qPochhammer (-q) q (2 * (k + 1) + 1)) 1 *
                          (qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) *
                            qPochhammer (-q) q (2 * (k + 1) + 1))) := by
                          rw [hq1, show n + (k + 1) = n + k + 1 by omega]; ring
                  _ = (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * (n - k))) *
                        qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
                        (q ^ (2 * n + 2 * k + 5) * q ^ ((n - k) * (n - k - 1))) := by
                          rw [hinv', mul_one, hqp]
                  _ = _ := by rw [hsgn]; ring
              · have hkn : k = n := by omega
                rw [ite_eq_right hlt, hkn]; simp
            have hG1 : G (k + 1) *
                (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) * qPochhammer (-q) q (2 * (k + 1) + 1)) =
                q ^ (2 * (n - k)) * (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * k + 2)) * (1 + q ^ (2 * k + 3)) *
                  qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (-1 : R⟦X⟧) ^ (n - k) *
                  q ^ ((n - k) * (n - k - 1)) := by
              dsimp only [G]
              rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_left hjle]
              have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
              have h2 : n + 1 - (k + 1) = n - k := by omega
              have h3 : n + 2 - (k + 1) = n - k + 1 := by omega
              have hDG : (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer (-q) q (2 * k + 1)).constantCoeff = 1 := by
                simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hnq]
              have hinvG := invOfUnit_mul_of_eq_one hDG
              have hneg2 := qPochhammer_neg_two_succ q k
              have hexp : (n - k) * (n - k + 1) = 2 * (n - k) + (n - k) * (n - k - 1) := by
                rcases (n - k) with _ | d
                · simp
                · rw [Nat.add_sub_cancel]; ring
              rw [h1, h2, h3, hexp, pow_add]
              calc _ = q ^ (2 * (n - k)) * (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * k + 2)) *
                      (1 + q ^ (2 * k + 3)) * qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) *
                      (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k - 1)) *
                      (PowerSeries.invOfUnit
                          (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer (-q) q (2 * k + 1)) 1 *
                        (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer (-q) q (2 * k + 1))) := by
                        rw [hneg2, show 2 * (n + 1) = 2 * n + 2 by omega,
                          show 2 * (k + 1) = 2 * k + 2 by omega,
                          show 2 * k + 2 + 1 = 2 * k + 3 by omega,
                          show n + (k + 1) = n + k + 1 by omega]; ring
                _ = _ := by rw [hinvG, mul_one]
            have hG2 : G (k + 2) *
                (qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) * qPochhammer (-q) q (2 * (k + 1) + 1)) =
                -((1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2 * k + 4)) * (1 - q ^ (2 * (n - k))) *
                  qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (-1 : R⟦X⟧) ^ (n - k) *
                  q ^ ((n - k) * (n - k - 1))) := by
              dsimp only [G]
              rw [ite_eq_right (Nat.succ_ne_zero (k + 1))]
              by_cases hlt : k + 2 ≤ n + 1
              · rw [ite_eq_left hlt]
                have h1 : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
                have h2 : n + 1 - (k + 2) = n - (k + 1) := by omega
                have h3 : n + 2 - (k + 2) = n - k := by omega
                have hDG2 : (qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) *
                    qPochhammer (-q) q (2 * (k + 1) + 1)).constantCoeff = 1 := by
                  simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hnq]
                have hinvG2 := invOfUnit_mul_of_eq_one hDG2
                have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
                have hq1 : qPochhammer (q ^ 2) (q ^ 2) (n + 1 - (k + 1)) =
                    qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) * (1 - q ^ (2 * (n - k))) := by
                  conv_lhs => rw [hsub]
                  rw [qPochhammer_self_succ, ← pow_mul]; congr 3; omega
                have hq2' : qPochhammer (q ^ 2) (q ^ 2) (n + (k + 2)) =
                    qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) * (1 - q ^ (2 * n + 2 * k + 4)) := by
                  rw [show n + (k + 2) = (n + k + 1) + 1 by omega, qPochhammer_self_succ, ← pow_mul]
                  congr 3; omega
                have hsgn : (-1 : R⟦X⟧) ^ (n - k) = -((-1 : R⟦X⟧) ^ (n - (k + 1))) := by
                  have : n - k = (n - (k + 1)) + 1 := by omega
                  rw [this, pow_succ]; ring
                have hmul : (n - (k + 1)) * (n - k) = (n - k) * (n - k - 1) := by
                  rw [show n - (k + 1) = n - k - 1 by omega, mul_comm]
                rw [h1, h2, h3, hq2', hmul]
                calc _ = (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2 * k + 4)) *
                        (1 - q ^ (2 * (n - k))) * qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) *
                        (-1 : R⟦X⟧) ^ (n - (k + 1)) * q ^ ((n - k) * (n - k - 1)) *
                        (PowerSeries.invOfUnit
                            (qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) *
                              qPochhammer (-q) q (2 * (k + 1) + 1)) 1 *
                          (qPochhammer (q ^ 2) (q ^ 2) (n - (k + 1)) *
                            qPochhammer (-q) q (2 * (k + 1) + 1))) := by
                          rw [hq1, show 2 * (n + 1) = 2 * n + 2 by omega]; ring
                  _ = (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2 * k + 4)) *
                        (1 - q ^ (2 * (n - k))) * qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) *
                        (-1 : R⟦X⟧) ^ (n - (k + 1)) * q ^ ((n - k) * (n - k - 1)) := by
                          rw [hinvG2, mul_one]
                  _ = _ := by rw [hsgn]; ring
              · have hkn : k = n := by omega
                rw [ite_eq_right hlt, hkn]; simp
            rw [hT1, hT2, hG1, hG2, sub_neg_eq_add, sub_neg_eq_add]
            -- Pure power-of-q polynomial identity (ring after pow_add normalizations!)
            have hp_a : q ^ (2 * (n - k)) * q ^ (2 * k + 2) = q ^ (2 * n + 2) := by
              rw [← pow_add]; congr 1; omega
            have hp_b : q ^ (2 * (n - k)) * q ^ (2 * k + 3) = q ^ (2 * n + 3) := by
              rw [← pow_add]; congr 1; omega
            have hp_c : q ^ (2 * (n - k)) * q ^ (2 * k + 2) * q ^ (2 * k + 3) = q ^ (2 * n + 2 * k + 5) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp_d : q ^ (2 * n + 2 * k + 4) * q ^ (2 * (n - k)) = q ^ (4 * n + 4) := by
              rw [← pow_add]; congr 1; omega
            have hp_e : q ^ (2 * n + 2) * q ^ (2 * n + 2) = q ^ (4 * n + 4) := by
              rw [← pow_add]; congr 1; omega
            have hp_f : q ^ (2 * n + 2 * k + 5) * q ^ (2 * (n - k)) = q ^ (4 * n + 5) := by
              rw [← pow_add]; congr 1; omega
            have hp_g : q ^ (2 * n + 2) * q ^ (2 * n + 3) = q ^ (4 * n + 5) := by
              rw [← pow_add]; congr 1; omega
            have hp_h : q ^ (2 * n + 2 * k + 5) * q ^ (2 * n + 1) = q ^ (4 * n + 2 * k + 6) := by
              rw [← pow_add]; congr 1; omega
            have hp_i : q ^ (2 * n + 2) * q ^ (2 * n + 2 * k + 4) = q ^ (4 * n + 2 * k + 6) := by
              rw [← pow_add]; congr 1; omega
            have hp_j : q ^ (2 * n + 3) * q ^ (2 * n + 2 * k + 4) = q ^ (4 * n + 2 * k + 7) := by
              rw [← pow_add]; congr 1; omega
            have hp_k : q ^ (2 * n + 2) * q ^ (2 * n + 2 * k + 5) = q ^ (4 * n + 2 * k + 7) := by
              rw [← pow_add]; congr 1; omega
            have hp_l : q ^ (2 * n + 2 * k + 5) * q ^ (2 * n + 1) * q ^ (2 * (n - k)) = q ^ (6 * n + 6) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp_m : q ^ (2 * n + 2) * q ^ (4 * n + 4) = q ^ (6 * n + 6) := by
              rw [← pow_add]; congr 1; omega
            have hbracket :
                q ^ (2 * (n - k)) * (1 + q ^ (2 * k + 2)) * (1 + q ^ (2 * k + 3)) +
                  (1 - q ^ (2 * n + 2 * k + 4)) * (1 - q ^ (2 * (n - k))) =
                1 + q ^ (2 * n + 2) + q ^ (2 * n + 3) - q ^ (2 * n + 2 * k + 4) +
                  q ^ (2 * n + 2 * k + 5) + q ^ (4 * n + 4) := by
              calc q ^ (2 * (n - k)) * (1 + q ^ (2 * k + 2)) * (1 + q ^ (2 * k + 3)) +
                    (1 - q ^ (2 * n + 2 * k + 4)) * (1 - q ^ (2 * (n - k)))
                  = q ^ (2 * (n - k)) + q ^ (2 * (n - k)) * q ^ (2 * k + 2) +
                      q ^ (2 * (n - k)) * q ^ (2 * k + 3) +
                      q ^ (2 * (n - k)) * q ^ (2 * k + 2) * q ^ (2 * k + 3) +
                      1 - q ^ (2 * (n - k)) - q ^ (2 * n + 2 * k + 4) +
                      q ^ (2 * n + 2 * k + 4) * q ^ (2 * (n - k)) := by ring
                _ = _ := by rw [hp_c, hp_a, hp_b, hp_d]; ring
            have hpoly :
                (1 + q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 2 * k + 4)) +
                  q ^ (2 * n + 2 * k + 5) * (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * (n - k))) =
                q ^ (2 * (n - k)) * (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * k + 2)) * (1 + q ^ (2 * k + 3)) +
                  (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 2 * k + 4)) * (1 - q ^ (2 * (n - k))) := by
              calc _ = 1 - q ^ (2 * n + 2 * k + 4) + q ^ (2 * n + 3) -
                      q ^ (2 * n + 3) * q ^ (2 * n + 2 * k + 4) + q ^ (2 * n + 2 * k + 5) -
                      q ^ (2 * n + 2 * k + 5) * q ^ (2 * (n - k)) +
                      q ^ (2 * n + 2 * k + 5) * q ^ (2 * n + 1) -
                      q ^ (2 * n + 2 * k + 5) * q ^ (2 * n + 1) * q ^ (2 * (n - k)) := by ring
                _ = 1 - q ^ (2 * n + 2 * k + 4) + q ^ (2 * n + 3) - q ^ (4 * n + 2 * k + 7) +
                      q ^ (2 * n + 2 * k + 5) - q ^ (4 * n + 5) + q ^ (4 * n + 2 * k + 6) -
                      q ^ (6 * n + 6) := by rw [hp_l, hp_j, hp_f, hp_h]
                _ = (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2) + q ^ (2 * n + 3) -
                      q ^ (2 * n + 2 * k + 4) + q ^ (2 * n + 2 * k + 5) + q ^ (4 * n + 4)) := by
                      symm
                      calc (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2) + q ^ (2 * n + 3) -
                              q ^ (2 * n + 2 * k + 4) + q ^ (2 * n + 2 * k + 5) + q ^ (4 * n + 4))
                          = 1 + q ^ (2 * n + 3) - q ^ (2 * n + 2 * k + 4) + q ^ (2 * n + 2 * k + 5) +
                              q ^ (4 * n + 4) - q ^ (2 * n + 2) * q ^ (2 * n + 2) -
                              q ^ (2 * n + 2) * q ^ (2 * n + 3) +
                              q ^ (2 * n + 2) * q ^ (2 * n + 2 * k + 4) -
                              q ^ (2 * n + 2) * q ^ (2 * n + 2 * k + 5) -
                              q ^ (2 * n + 2) * q ^ (4 * n + 4) := by ring
                        _ = _ := by rw [hp_e, hp_g, hp_i, hp_k, hp_m]; ring
                _ = (1 - q ^ (2 * n + 2)) *
                      (q ^ (2 * (n - k)) * (1 + q ^ (2 * k + 2)) * (1 + q ^ (2 * k + 3)) +
                        (1 - q ^ (2 * n + 2 * k + 4)) * (1 - q ^ (2 * (n - k)))) := by rw [← hbracket]
                _ = _ := by ring
            linear_combination hpoly * (qPochhammer (q ^ 2) (q ^ 2) (n + k + 1) *
              (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k - 1)))
        rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
        have hG0 : G 0 = 2 * (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * (n + 2)) := by
          dsimp only [G]; rw [ite_eq_left rfl]
        have hGend : G (n + 2) = 0 := by
          dsimp only [G]; rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega)]
        rw [hG0, hGend, sub_zero]
      have hCrec := heckeCPoly_succ q n
      rw [ih] at hrec
      linear_combination hrec - hCrec
  refine hbase.congr_alpha fun r ↦ ?_
  rw [← hS_eq r]
  dsimp only [S, T]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have hfac : 1 - q ^ 2 * (q ^ 2) ^ (2 * r) = (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * r + 1)) := by
    rw [← pow_mul, ← pow_add]
    have h4 : q ^ (2 + 2 * (2 * r)) = q ^ (2 * r + 1) * q ^ (2 * r + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h4]; ring
  rw [hfac, show (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
      ∑ j ∈ Finset.range (r + 1),
        qPochhammer (q ^ 2) (q ^ 2) (r + j) * (-1 : R⟦X⟧) ^ (r - j) *
          (q ^ 2) ^ ((r - j) * (r - j - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (r - j)) 1 *
          PowerSeries.invOfUnit (qPochhammer (-q) q (2 * j + 1)) 1 =
      (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
        ((1 + q ^ (2 * r + 1)) * ∑ j ∈ Finset.range (r + 1),
          qPochhammer (q ^ 2) (q ^ 2) (r + j) * (-1 : R⟦X⟧) ^ (r - j) *
            (q ^ 2) ^ ((r - j) * (r - j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (r - j)) 1 *
            PowerSeries.invOfUnit (qPochhammer (-q) q (2 * j + 1)) 1) by ring]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (q ^ 2) ^ ((r - j) * (r - j - 1) / 2) = q ^ ((r - j) * (r - j - 1)) := by
    rw [← pow_mul]
    congr 1
    rcases (r - j) with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      have := (Nat.even_mul_succ_self m).two_dvd
      rw [mul_comm] at this
      exact Nat.mul_div_cancel' this
  rw [hpow]
  have hD1 : (qPochhammer (q ^ 2) (q ^ 2) (r - j)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq2 _
  have hD2 : (qPochhammer (-q) q (2 * j + 1)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hnq _
  have hinv_mul : PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (r - j)) 1 *
      PowerSeries.invOfUnit (qPochhammer (-q) q (2 * j + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (r - j) * qPochhammer (-q) q (2 * j + 1)) 1 := by
    apply (isUnit_of_constantCoeff_eq_one (by simp [hD1, hD2] :
      (qPochhammer (q ^ 2) (q ^ 2) (r - j) * qPochhammer (-q) q (2 * j + 1)).constantCoeff = 1)).mul_right_cancel
    rw [invOfUnit_mul_of_eq_one (by simp [hD1, hD2])]
    calc _ = (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (r - j)) 1 *
              qPochhammer (q ^ 2) (q ^ 2) (r - j)) *
            (PowerSeries.invOfUnit (qPochhammer (-q) q (2 * j + 1)) 1 *
              qPochhammer (-q) q (2 * j + 1)) := by ring
      _ = 1 := by rw [invOfUnit_mul_of_eq_one hD1, invOfUnit_mul_of_eq_one hD2, mul_one]
  rw [mul_assoc, hinv_mul]

/-- **6th-Order Bailey Pair B2** (`a = 1`, base `q²`, `β_n = 1/(-q; q)_{2n}`, Andrews–Hickerson 1991):
3-line corollary of `baileyPair_C2` via `isBaileyPair_one_mul_one_add_odd_of_sq`. -/
theorem baileyPair_phi6 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair 1 (q ^ 2)
      (fun r ↦ heckeCPoly q r - if r = 0 then 0 else q ^ (2 * r - 1) * heckeCPoly q (r - 1))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1) := by
  have h := isBaileyPair_one_mul_one_add_odd_of_sq hq (baileyPair_C2 hq)
  refine h.congr_beta fun n ↦ ?_
  have hnq : (-q).constantCoeff = 0 := by simp [hq]
  have hD1 : (qPochhammer (-q) q (2 * n)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hnq _
  have hD2 : (qPochhammer (-q) q (2 * n + 1)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hnq _
  apply (isUnit_of_constantCoeff_eq_one (by simp [hD1, hD2] :
    (qPochhammer (-q) q (2 * n) * qPochhammer (-q) q (2 * n + 1)).constantCoeff = 1)).mul_right_cancel
  calc (1 + q ^ (2 * n + 1)) * PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 1)) 1 *
        (qPochhammer (-q) q (2 * n) * qPochhammer (-q) q (2 * n + 1))
      = (qPochhammer (-q) q (2 * n) * (1 + q ^ (2 * n + 1))) *
          (PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n + 1)) 1 * qPochhammer (-q) q (2 * n + 1)) := by ring
    _ = qPochhammer (-q) q (2 * n + 1) := by
          rw [← qPochhammer_neg_succ, invOfUnit_mul_of_eq_one hD2, mul_one]
    _ = qPochhammer (-q) q (2 * n + 1) *
          (PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1 * qPochhammer (-q) q (2 * n)) := by
          rw [invOfUnit_mul_of_eq_one hD1, mul_one]
    _ = _ := by ring

/-! #### Base Pair 3 (`baileyPair_psi10`, `baileyPair_phi10`, `baileyPair_X10`, `baileyPair_chi10`) -/

/-- **10th-Order Base Pair `psi10`** (`a = q²`, base `q`, `β_n = 1/((-q; q)_n (q; q²)_{n+1})`, Choi 1999):
proved via Bailey Inversion + 1-term Gosper telescoping certificate for `P_{n+2} - q^{3n+4} P_n`. -/
theorem baileyPair_psi10 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair (q ^ 2) q
      (fun r ↦ (1 - q ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 *
        heckePPoly q r)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q n * qPochhammer q (q ^ 2) (n + 1)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hnq : (-q).constantCoeff = 0 := by simp [hq]
  have hbase := bailey_inversion_of_constantCoeff_zero hq2 hq
    (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q n * qPochhammer q (q ^ 2) (n + 1)) 1)
  let T : ℕ → ℕ → R⟦X⟧ := fun n j ↦
    qPochhammer q q (n + j + 1) * (-1 : R⟦X⟧) ^ (n - j) * q ^ ((n - j) * (n - j - 1) / 2) *
      PowerSeries.invOfUnit
        (qPochhammer q q (n - j) * qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1)) 1
  let S : ℕ → R⟦X⟧ := fun n ↦ ∑ j ∈ Finset.range (n + 1), T n j
  have hS0 : S 0 = heckePPoly q 0 := by
    simp only [S, T, Finset.range_one, Finset.sum_singleton, heckePPoly_zero,
      Nat.sub_zero, zero_add, pow_zero, zero_mul, Nat.zero_div, mul_one, one_mul,
      qPochhammer_zero, qPochhammer_one]
    exact mul_invOfUnit_of_eq_one (by simp [hq])
  have hS1 : S 1 = heckePPoly q 1 := by
    simp only [S, T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      heckePPoly_one]
    have hq2' : qPochhammer q q 2 = (1 - q) * (1 - q ^ 2) := by
      rw [qPochhammer_self_succ, qPochhammer_one]
    have hq3' : qPochhammer q q 3 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) := by
      rw [qPochhammer_self_succ, hq2']
    have hodd2 : qPochhammer q (q ^ 2) 2 = (1 - q) * (1 - q ^ 3) := by
      rw [qPochhammer_odd_succ, qPochhammer_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_zero, Nat.zero_mul, Nat.zero_div,
      qPochhammer_zero, qPochhammer_one, sub_neg_eq_add, mul_one, one_mul, hq2', hq3', hodd2]
    have hu : IsUnit (((1 - q) * (1 - q)) * ((1 + q) * ((1 - q) * (1 - q ^ 3)))) :=
      isUnit_of_constantCoeff_eq_one (by simp [hq])
    apply hu.mul_right_cancel
    have hinv0 := invOfUnit_mul_of_eq_one (u := (1 - q) * (1 - q)) (by simp [hq])
    have hinv1 := invOfUnit_mul_of_eq_one (u := (1 + q) * ((1 - q) * (1 - q ^ 3))) (by simp [hq])
    rw [add_mul]
    have hA : (1 - q) * (1 - q ^ 2) * (-1 : R⟦X⟧) *
          PowerSeries.invOfUnit ((1 - q) * (1 - q)) 1 *
          ((1 - q) * (1 - q) * ((1 + q) * ((1 - q) * (1 - q ^ 3)))) =
        -(1 - q ^ 2) * (1 + q) * (1 - q) * (1 - q) * (1 - q ^ 3) := by
      calc _ = -(1 - q ^ 2) * (1 + q) * (1 - q) * (1 - q) * (1 - q ^ 3) *
              (PowerSeries.invOfUnit ((1 - q) * (1 - q)) 1 * ((1 - q) * (1 - q))) := by ring
        _ = _ := by rw [hinv0, mul_one]
    have hB : (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) *
          PowerSeries.invOfUnit ((1 + q) * ((1 - q) * (1 - q ^ 3))) 1 *
          ((1 - q) * (1 - q) * ((1 + q) * ((1 - q) * (1 - q ^ 3)))) =
        (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q) * (1 - q) := by
      calc _ = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q) * (1 - q) *
              (PowerSeries.invOfUnit ((1 + q) * ((1 - q) * (1 - q ^ 3))) 1 *
                ((1 + q) * ((1 - q) * (1 - q ^ 3)))) := by ring
        _ = _ := by rw [hinv1, mul_one]
    rw [hA, hB]; ring
  have hS_step : ∀ m, S (m + 2) - q ^ (3 * m + 4) * S m =
      2 * (-1 : R⟦X⟧) ^ (m + 2) * q ^ triNat (m + 2) := by
    intro m
    set n := m + 2 with hn_def
    let G : ℕ → R⟦X⟧ := fun j ↦
      if j = 0 then 2 * (-1 : R⟦X⟧) ^ n * q ^ triNat n
      else if j ≤ n then
        (-1 : R⟦X⟧) ^ (n - j) * q ^ ((n + 1 - j) * (n - j) / 2) * (1 - q ^ n) *
          qPochhammer q q (n + j - 1) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - j) * qPochhammer (-q) q (j - 1) * qPochhammer q (q ^ 2) j) 1
      else 0
    have hSm_pad : q ^ (3 * m + 4) * S m =
        ∑ j ∈ Finset.range (n + 1), if j ≤ m then q ^ (3 * m + 4) * T m j else 0 := by
      have hsplit : Finset.range (n + 1) =
          insert (m + 2) (insert (m + 1) (Finset.range (m + 1))) := by
        rw [hn_def, Finset.range_add_one, Finset.range_add_one]
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add]
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    dsimp only [S]
    rw [hSm_pad, ← Finset.sum_sub_distrib]
    have htele : ∀ j ∈ Finset.range (n + 1),
        T n j - (if j ≤ m then q ^ (3 * m + 4) * T m j else 0) = G j - G (j + 1) := by
      intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hD_cc : (qPochhammer q q (n - j) * qPochhammer (-q) q j *
          qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hnq]
      apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
      have hinvD := invOfUnit_mul_of_eq_one hD_cc
      rw [sub_mul, sub_mul]
      rcases j with _ | k
      · -- j = 0 case
        simp only [Nat.sub_zero, zero_add] at hinvD
        have hT1_0 : T n 0 * (qPochhammer q q (n - 0) * qPochhammer (-q) q 0 * qPochhammer q (q ^ 2) 1) =
            (1 - q ^ (n + 1)) * qPochhammer q q n * (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) := by
          dsimp only [T]
          simp only [Nat.add_zero, Nat.sub_zero, zero_add]
          rw [qPochhammer_self_succ]
          calc _ = (1 - q ^ (n + 1)) * qPochhammer q q n * (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q n * qPochhammer (-q) q 0 * qPochhammer q (q ^ 2) 1) 1 *
                    (qPochhammer q q n * qPochhammer (-q) q 0 * qPochhammer q (q ^ 2) 1)) := by ring
            _ = _ := by rw [hinvD, mul_one]
        have hT2_0 : (if 0 ≤ m then q ^ (3 * m + 4) * T m 0 else 0) *
            (qPochhammer q q (n - 0) * qPochhammer (-q) q 0 * qPochhammer q (q ^ 2) 1) =
            q ^ (n + 1) * (1 - q ^ (n - 1)) * qPochhammer q q n * (-1 : R⟦X⟧) ^ n *
              q ^ (n * (n - 1) / 2) := by
          rw [ite_eq_left (Nat.zero_le m)]
          dsimp only [T]
          simp only [Nat.add_zero, Nat.sub_zero, zero_add, qPochhammer_zero, mul_one]
          have hD' : (qPochhammer q q m * qPochhammer q (q ^ 2) 1).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hq, hq]
          have hinv' := invOfUnit_mul_of_eq_one hD'
          have hq1 : qPochhammer q q n = qPochhammer q q (m + 1) * (1 - q ^ n) := by
            rw [hn_def, qPochhammer_self_succ]
          have hq2' : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (n - 1)) := by
            rw [qPochhammer_self_succ, show n - 1 = m + 1 by omega]
          have hsgn : (-1 : R⟦X⟧) ^ n = (-1 : R⟦X⟧) ^ m := by
            rw [hn_def, pow_succ, pow_succ]; ring
          have hexp : 3 * m + 4 + m * (m - 1) / 2 = (n + 1) + n * (n - 1) / 2 := by
            have h2a : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
              rcases m with _ | t
              · simp
              · rw [Nat.add_sub_cancel]
                have := (Nat.even_mul_succ_self t).two_dvd
                rw [mul_comm] at this
                exact Nat.mul_div_cancel' this
            have h2b : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
              rw [hn_def, show m + 2 - 1 = m + 1 by omega]
              have := (Nat.even_mul_succ_self (m + 1)).two_dvd
              rw [mul_comm] at this
              exact Nat.mul_div_cancel' this
            have hdiff : n * (n - 1) = m * (m - 1) + 4 * m + 2 := by
              rw [hn_def, show m + 2 - 1 = m + 1 by omega]
              rcases m with _ | t
              · simp
              · rw [Nat.add_sub_cancel]; ring
            omega
          have hqp : q ^ (3 * m + 4) * q ^ (m * (m - 1) / 2) =
              q ^ (n + 1) * q ^ (n * (n - 1) / 2) := by
            rw [← pow_add, hexp, pow_add]
          calc _ = (1 - q ^ (n - 1)) * (qPochhammer q q (m + 1) * (1 - q ^ n)) * (-1 : R⟦X⟧) ^ m *
                  (q ^ (3 * m + 4) * q ^ (m * (m - 1) / 2)) *
                  (PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q (q ^ 2) 1) 1 *
                    (qPochhammer q q m * qPochhammer q (q ^ 2) 1)) := by
                    have hqsplit : qPochhammer q q n * qPochhammer q q (m + 1) =
                        (qPochhammer q q (m + 1) * (1 - q ^ n)) *
                          (qPochhammer q q m * (1 - q ^ (n - 1))) := by
                      conv_lhs => arg 1; rw [hq1]
                      conv_lhs => arg 2; rw [hq2']
                    linear_combination
                      q ^ (3 * m + 4) * (-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) *
                        PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q (q ^ 2) 1) 1 *
                        qPochhammer q (q ^ 2) 1 * hqsplit
            _ = (1 - q ^ (n - 1)) * qPochhammer q q n * (-1 : R⟦X⟧) ^ n *
                  (q ^ (n + 1) * q ^ (n * (n - 1) / 2)) := by
                    rw [hinv', mul_one, ← hq1, ← hsgn, hqp]
            _ = _ := by ring
        have hG0_mul : G 0 * (qPochhammer q q (n - 0) * qPochhammer (-q) q 0 * qPochhammer q (q ^ 2) 1) =
            2 * q ^ n * (1 - q) * qPochhammer q q n * (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) := by
          dsimp only [G]
          rw [ite_eq_left rfl, Nat.sub_zero, qPochhammer_zero, qPochhammer_one, mul_one]
          have hexp : triNat n = n + n * (n - 1) / 2 := by
            have h1 := two_mul_triNat n
            have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
              rw [hn_def, show m + 2 - 1 = m + 1 by omega]
              have := (Nat.even_mul_succ_self (m + 1)).two_dvd
              rw [mul_comm] at this
              exact Nat.mul_div_cancel' this
            have h3 : n * (n + 1) = 2 * n + n * (n - 1) := by
              rw [hn_def, show m + 2 - 1 = m + 1 by omega]; ring
            omega
          rw [hexp, pow_add]; ring
        have hG1_mul : G 1 * (qPochhammer q q (n - 0) * qPochhammer (-q) q 0 * qPochhammer q (q ^ 2) 1) =
            -((1 - q ^ n) * (1 - q ^ n) * qPochhammer q q n * (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2)) := by
          dsimp only [G]
          rw [ite_eq_right (by decide), ite_eq_left (by omega)]
          simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, qPochhammer_zero, mul_one]
          have hD' : (qPochhammer q q (n - 1) * qPochhammer q (q ^ 2) 1).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hq, hq]
          have hinv' := invOfUnit_mul_of_eq_one hD'
          have hq1 : qPochhammer q q n = qPochhammer q q (n - 1) * (1 - q ^ n) := by
            have hn1 : n = (n - 1) + 1 := by omega
            conv_lhs => rw [hn1]
            rw [qPochhammer_self_succ, ← hn1]
          have hsgn : (-1 : R⟦X⟧) ^ n = -((-1 : R⟦X⟧) ^ (n - 1)) := by
            have hn1 : n = (n - 1) + 1 := by omega
            conv_lhs => rw [hn1]
            rw [pow_succ]; ring
          have hqq : qPochhammer q q n * qPochhammer q q n =
              qPochhammer q q n * (qPochhammer q q (n - 1) * (1 - q ^ n)) := by
            conv_rhs => rw [← hq1]
          calc _ = (1 - q ^ n) * (1 - q ^ n) * qPochhammer q q n * (-1 : R⟦X⟧) ^ (n - 1) *
                  q ^ (n * (n - 1) / 2) *
                  (PowerSeries.invOfUnit (qPochhammer q q (n - 1) * qPochhammer q (q ^ 2) 1) 1 *
                    (qPochhammer q q (n - 1) * qPochhammer q (q ^ 2) 1)) := by
                    linear_combination
                      (-1 : R⟦X⟧) ^ (n - 1) * q ^ (n * (n - 1) / 2) * (1 - q ^ n) *
                        qPochhammer q (q ^ 2) 1 *
                        PowerSeries.invOfUnit (qPochhammer q q (n - 1) * qPochhammer q (q ^ 2) 1) 1 * hqq
            _ = (1 - q ^ n) * (1 - q ^ n) * qPochhammer q q n * (-1 : R⟦X⟧) ^ (n - 1) *
                  q ^ (n * (n - 1) / 2) := by rw [hinv', mul_one]
            _ = _ := by rw [hsgn]; ring
        rw [hT1_0, hT2_0, hG0_mul, hG1_mul, sub_neg_eq_add]
        have hp1 : q ^ (n + 1) * q ^ (n - 1) = q ^ n * q ^ n := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hp2 : q ^ n * q = q ^ (n + 1) := by rw [← pow_succ]
        have hpoly : (1 - q ^ (n + 1)) - q ^ (n + 1) * (1 - q ^ (n - 1)) =
            2 * q ^ n * (1 - q) + (1 - q ^ n) * (1 - q ^ n) := by
          calc (1 - q ^ (n + 1)) - q ^ (n + 1) * (1 - q ^ (n - 1))
              = 1 - 2 * q ^ (n + 1) + q ^ (n + 1) * q ^ (n - 1) := by ring
            _ = 1 - 2 * (q ^ n * q) + q ^ n * q ^ n := by rw [hp1, hp2]
            _ = 2 * q ^ n * (1 - q) + (1 - q ^ n) * (1 - q ^ n) := by ring
        linear_combination hpoly * (qPochhammer q q n * (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2))
      · -- j = k + 1 case (1 ≤ k + 1 ≤ n)
        have hT1 : T n (k + 1) *
            (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q (k + 1) * qPochhammer q (q ^ 2) (k + 2)) =
            (1 - q ^ (n + k + 1)) * (1 - q ^ (n + k + 2)) * qPochhammer q q (n + k) *
              (-1 : R⟦X⟧) ^ (n - (k + 1)) * q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2) := by
          dsimp only [T]
          have hq1 : qPochhammer q q (n + (k + 1) + 1) =
              qPochhammer q q (n + k) * (1 - q ^ (n + k + 1)) * (1 - q ^ (n + k + 2)) := by
            rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by omega, qPochhammer_self_succ,
              qPochhammer_self_succ]
          rw [hq1]
          calc _ = (1 - q ^ (n + k + 1)) * (1 - q ^ (n + k + 2)) * qPochhammer q q (n + k) *
                  (-1 : R⟦X⟧) ^ (n - (k + 1)) * q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q (k + 1) *
                        qPochhammer q (q ^ 2) (k + 2)) 1 *
                    (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q (k + 1) *
                      qPochhammer q (q ^ 2) (k + 2))) := by ring
            _ = _ := by rw [hinvD, mul_one]
        have hT2 : (if k + 1 ≤ m then q ^ (3 * m + 4) * T m (k + 1) else 0) *
            (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q (k + 1) * qPochhammer q (q ^ 2) (k + 2)) =
            q ^ (n + 2 * k + 3) * (1 - q ^ (n - (k + 1) - 1)) * (1 - q ^ (n - (k + 1))) *
              qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
              q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2) := by
          by_cases hle : k + 1 ≤ m
          · rw [ite_eq_left hle]
            dsimp only [T]
            have hD' : (qPochhammer q q (m - (k + 1)) * qPochhammer (-q) q (k + 1) *
                qPochhammer q (q ^ 2) (k + 2)).constantCoeff = 1 := by
              simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hnq]
            have hinv' := invOfUnit_mul_of_eq_one hD'
            have hqsub : qPochhammer q q (n - (k + 1)) =
                qPochhammer q q (m - (k + 1)) * (1 - q ^ (n - (k + 1) - 1)) *
                  (1 - q ^ (n - (k + 1))) := by
              have hs1 : n - (k + 1) = (n - (k + 1) - 1) + 1 := by omega
              have hs2 : n - (k + 1) - 1 = (m - (k + 1)) + 1 := by omega
              conv_lhs => rw [hs1, qPochhammer_self_succ, ← hs1]
              conv_lhs => rw [hs2, qPochhammer_self_succ, ← hs2]
            have hsgn : (-1 : R⟦X⟧) ^ (n - (k + 1)) = (-1 : R⟦X⟧) ^ (m - (k + 1)) := by
              have h2 : n - (k + 1) = (m - (k + 1)) + 2 := by omega
              rw [h2, pow_succ, pow_succ]; ring
            have hexp : 3 * m + 4 + (m - (k + 1)) * (m - (k + 1) - 1) / 2 =
                (n + 2 * k + 3) + (n - (k + 1)) * (n - (k + 1) - 1) / 2 := by
              set d := m - (k + 1)
              have hd1 : n - (k + 1) = d + 2 := by omega
              have hd2 : m = d + k + 1 := by omega
              have h2a : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
                rcases d with _ | t
                · simp
                · rw [Nat.add_sub_cancel]
                  have := (Nat.even_mul_succ_self t).two_dvd
                  rw [mul_comm] at this
                  exact Nat.mul_div_cancel' this
              have h2b : 2 * ((d + 2) * (d + 2 - 1) / 2) = (d + 2) * (d + 1) := by
                rw [show d + 2 - 1 = d + 1 by omega]
                have := (Nat.even_mul_succ_self (d + 1)).two_dvd
                rw [mul_comm] at this
                exact Nat.mul_div_cancel' this
              have hdiff : (d + 2) * (d + 1) = d * (d - 1) + 4 * d + 2 := by
                rcases d with _ | t
                · simp
                · rw [Nat.add_sub_cancel]; ring
              rw [hd1]
              omega
            have hmk : m + (k + 1) + 1 = n + k := by omega
            calc _ = (1 - q ^ (n - (k + 1) - 1)) * (1 - q ^ (n - (k + 1))) *
                    qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (m - (k + 1)) *
                    (q ^ (3 * m + 4) * q ^ ((m - (k + 1)) * (m - (k + 1) - 1) / 2)) *
                    (PowerSeries.invOfUnit
                        (qPochhammer q q (m - (k + 1)) * qPochhammer (-q) q (k + 1) *
                          qPochhammer q (q ^ 2) (k + 2)) 1 *
                      (qPochhammer q q (m - (k + 1)) * qPochhammer (-q) q (k + 1) *
                        qPochhammer q (q ^ 2) (k + 2))) := by
                      rw [hqsub, hmk]; ring
              _ = (1 - q ^ (n - (k + 1) - 1)) * (1 - q ^ (n - (k + 1))) *
                    qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
                    (q ^ (n + 2 * k + 3) * q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2)) := by
                      rw [hinv', mul_one, ← hsgn, ← pow_add, hexp, pow_add]
              _ = _ := by ring
          · rw [ite_eq_right hle, zero_mul]
            have hcase : n - (k + 1) = 0 ∨ n - (k + 1) - 1 = 0 := by omega
            rcases hcase with h0 | h0 <;> simp [h0]
        have hG1 : G (k + 1) *
            (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q (k + 1) * qPochhammer q (q ^ 2) (k + 2)) =
            q ^ (n - (k + 1)) * (1 - q ^ n) * (1 + q ^ (k + 1)) * (1 - q ^ (2 * k + 3)) *
              qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
              q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2) := by
          dsimp only [G]
          rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_left hjle]
          simp only [Nat.add_sub_cancel]
          have hDG : (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q k *
              qPochhammer q (q ^ 2) (k + 1)).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hnq]
          have hinvG := invOfUnit_mul_of_eq_one hDG
          have hneg1 := qPochhammer_neg_succ q k
          have hodd1 := qPochhammer_odd_succ q (k + 1)
          have htri : (n + 1 - (k + 1)) * (n - (k + 1)) / 2 =
              (n - (k + 1)) + (n - (k + 1)) * (n - (k + 1) - 1) / 2 := by
            set d := n - (k + 1)
            have hd1 : n + 1 - (k + 1) = d + 1 := by omega
            rw [hd1]
            rcases d with _ | t
            · simp
            · rw [Nat.add_sub_cancel]
              have h1 : (t + 1 + 1) * (t + 1) = 2 * (t + 1) + (t + 1) * t := by ring
              rw [h1, Nat.mul_add_div (by decide : 0 < 2)]
          rw [htri, pow_add, show n + (k + 1) - 1 = n + k by omega]
          calc _ = q ^ (n - (k + 1)) * (1 - q ^ n) * (1 + q ^ (k + 1)) * (1 - q ^ (2 * k + 3)) *
                  qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
                  q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q k *
                        qPochhammer q (q ^ 2) (k + 1)) 1 *
                    (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q k *
                      qPochhammer q (q ^ 2) (k + 1))) := by
                    rw [hneg1, hodd1, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]; ring
            _ = _ := by rw [hinvG, mul_one]
        have hG2 : G (k + 2) *
            (qPochhammer q q (n - (k + 1)) * qPochhammer (-q) q (k + 1) * qPochhammer q (q ^ 2) (k + 2)) =
            -((1 - q ^ n) * (1 - q ^ (n + k + 1)) * (1 - q ^ (n - (k + 1))) *
              qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
              q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2)) := by
          dsimp only [G]
          rw [ite_eq_right (Nat.succ_ne_zero (k + 1))]
          by_cases hlt : k + 2 ≤ n
          · rw [ite_eq_left hlt]
            rw [show k + 2 - 1 = k + 1 by omega]
            have hDG2 : (qPochhammer q q (n - (k + 2)) * qPochhammer (-q) q (k + 1) *
                qPochhammer q (q ^ 2) (k + 2)).constantCoeff = 1 := by
              simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hnq]
            have hinvG2 := invOfUnit_mul_of_eq_one hDG2
            have hsub : n - (k + 1) = (n - (k + 2)) + 1 := by omega
            have hq1 : qPochhammer q q (n - (k + 1)) =
                qPochhammer q q (n - (k + 2)) * (1 - q ^ (n - (k + 1))) := by
              conv_lhs => rw [hsub]
              rw [qPochhammer_self_succ, ← hsub]
            have hq2' : qPochhammer q q (n + (k + 2) - 1) =
                qPochhammer q q (n + k) * (1 - q ^ (n + k + 1)) := by
              rw [show n + (k + 2) - 1 = (n + k) + 1 by omega, qPochhammer_self_succ]
            have hsgn : (-1 : R⟦X⟧) ^ (n - (k + 1)) = -((-1 : R⟦X⟧) ^ (n - (k + 2))) := by
              rw [hsub, pow_succ]; ring
            have htri : (n + 1 - (k + 2)) * (n - (k + 2)) / 2 =
                (n - (k + 1)) * (n - (k + 1) - 1) / 2 := by
              congr 1; rw [show n + 1 - (k + 2) = n - (k + 1) by omega,
                show n - (k + 2) = n - (k + 1) - 1 by omega]
            rw [hq2', htri]
            calc _ = (1 - q ^ n) * (1 - q ^ (n + k + 1)) * (1 - q ^ (n - (k + 1))) *
                    qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 2)) *
                    q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2) *
                    (PowerSeries.invOfUnit
                        (qPochhammer q q (n - (k + 2)) * qPochhammer (-q) q (k + 1) *
                          qPochhammer q (q ^ 2) (k + 2)) 1 *
                      (qPochhammer q q (n - (k + 2)) * qPochhammer (-q) q (k + 1) *
                        qPochhammer q (q ^ 2) (k + 2))) := by rw [hq1]; ring
              _ = (1 - q ^ n) * (1 - q ^ (n + k + 1)) * (1 - q ^ (n - (k + 1))) *
                    qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 2)) *
                    q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2) := by rw [hinvG2, mul_one]
              _ = _ := by rw [hsgn]; ring
          · have hsub0 : n - (k + 1) = 0 := by omega
            rw [ite_eq_right hlt, hsub0]; simp
        rw [hT1, hT2, hG1, hG2, sub_neg_eq_add]
        have hp_a : q ^ (n - (k + 1)) * q ^ (k + 1) = q ^ n := by
          rw [← pow_add]; congr 1; omega
        have hp_b : q ^ (n - (k + 1)) * q ^ (2 * k + 3) = q ^ (n + k + 2) := by
          rw [← pow_add]; congr 1; omega
        have hp_c : q ^ (n - (k + 1)) * q ^ (k + 1) * q ^ (2 * k + 3) = q ^ (n + 2 * k + 3) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hp_d : q ^ (n + k + 1) * q ^ (n - (k + 1)) = q ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        have hp_e : q ^ n * q ^ n = q ^ (2 * n) := by
          rw [← pow_add]; congr 1; omega
        have hp_f : q ^ (n + k + 1) * q ^ (n + k + 2) = q ^ n * q ^ (n + 2 * k + 3) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hbracket :
            q ^ (n - (k + 1)) * (1 + q ^ (k + 1)) * (1 - q ^ (2 * k + 3)) +
              (1 - q ^ (n + k + 1)) * (1 - q ^ (n - (k + 1))) =
            1 + q ^ n - q ^ (n + k + 1) - q ^ (n + k + 2) - q ^ (n + 2 * k + 3) + q ^ (2 * n) := by
          calc q ^ (n - (k + 1)) * (1 + q ^ (k + 1)) * (1 - q ^ (2 * k + 3)) +
                (1 - q ^ (n + k + 1)) * (1 - q ^ (n - (k + 1)))
              = q ^ (n - (k + 1)) + q ^ (n - (k + 1)) * q ^ (k + 1) -
                  q ^ (n - (k + 1)) * q ^ (2 * k + 3) -
                  q ^ (n - (k + 1)) * q ^ (k + 1) * q ^ (2 * k + 3) +
                  1 - q ^ (n - (k + 1)) - q ^ (n + k + 1) +
                  q ^ (n + k + 1) * q ^ (n - (k + 1)) := by ring
            _ = _ := by rw [hp_c, hp_a, hp_b, hp_d]; ring
        have hpoly :
            (1 - q ^ (n + k + 1)) * (1 - q ^ (n + k + 2)) -
              q ^ (n + 2 * k + 3) * (1 - q ^ (n - (k + 1) - 1)) * (1 - q ^ (n - (k + 1))) =
            q ^ (n - (k + 1)) * (1 - q ^ n) * (1 + q ^ (k + 1)) * (1 - q ^ (2 * k + 3)) +
              (1 - q ^ n) * (1 - q ^ (n + k + 1)) * (1 - q ^ (n - (k + 1))) := by
          by_cases hle : k + 1 ≤ m
          · have hp_g : q ^ (n + 2 * k + 3) * q ^ (n - (k + 1) - 1) = q ^ n * q ^ (n + k + 1) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp_h : q ^ (n + 2 * k + 3) * q ^ (n - (k + 1)) = q ^ n * q ^ (n + k + 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp_i : q ^ (n + 2 * k + 3) * q ^ (n - (k + 1) - 1) * q ^ (n - (k + 1)) =
                q ^ n * q ^ (2 * n) := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            calc _ = 1 - q ^ (n + k + 1) - q ^ (n + k + 2) + q ^ (n + k + 1) * q ^ (n + k + 2) -
                    q ^ (n + 2 * k + 3) + q ^ (n + 2 * k + 3) * q ^ (n - (k + 1) - 1) +
                    q ^ (n + 2 * k + 3) * q ^ (n - (k + 1)) -
                    q ^ (n + 2 * k + 3) * q ^ (n - (k + 1) - 1) * q ^ (n - (k + 1)) := by ring
              _ = 1 - q ^ (n + k + 1) - q ^ (n + k + 2) + q ^ n * q ^ (n + 2 * k + 3) -
                    q ^ (n + 2 * k + 3) + q ^ n * q ^ (n + k + 1) + q ^ n * q ^ (n + k + 2) -
                    q ^ n * q ^ (2 * n) := by rw [hp_i, hp_f, hp_g, hp_h]
              _ = (1 - q ^ n) * (1 + q ^ n - q ^ (n + k + 1) - q ^ (n + k + 2) -
                    q ^ (n + 2 * k + 3) + q ^ (2 * n)) := by
                    symm
                    calc (1 - q ^ n) * (1 + q ^ n - q ^ (n + k + 1) - q ^ (n + k + 2) -
                            q ^ (n + 2 * k + 3) + q ^ (2 * n))
                        = 1 - q ^ (n + k + 1) - q ^ (n + k + 2) - q ^ (n + 2 * k + 3) +
                            q ^ (2 * n) - q ^ n * q ^ n + q ^ n * q ^ (n + k + 1) +
                            q ^ n * q ^ (n + k + 2) + q ^ n * q ^ (n + 2 * k + 3) -
                            q ^ n * q ^ (2 * n) := by ring
                      _ = _ := by rw [hp_e]; ring
              _ = (1 - q ^ n) *
                    (q ^ (n - (k + 1)) * (1 + q ^ (k + 1)) * (1 - q ^ (2 * k + 3)) +
                      (1 - q ^ (n + k + 1)) * (1 - q ^ (n - (k + 1)))) := by rw [← hbracket]
              _ = _ := by ring
          · have hcase : k + 1 = n ∨ k + 1 = m + 1 := by omega
            rcases hcase with hkn | hkm
            · have hsub0 : n - (k + 1) = 0 := by omega
              have h1 : n + k + 1 = 2 * n := by omega
              have h2 : n + k + 2 = 2 * n + 1 := by omega
              have h3 : 2 * k + 3 = 2 * n + 1 := by omega
              rw [hsub0, h1, h2, h3, hkn]
              simp only [pow_zero, sub_self, mul_zero, sub_zero, one_mul, add_zero]
              have hp : q ^ n * q ^ n = q ^ (2 * n) := by rw [← pow_add]; congr 1; omega
              calc (1 - q ^ (2 * n)) * (1 - q ^ (2 * n + 1))
                  = (1 - q ^ n * q ^ n) * (1 - q ^ (2 * n + 1)) := by rw [hp]
                _ = (1 - q ^ n) * (1 + q ^ n) * (1 - q ^ (2 * n + 1)) := by ring
            · have hsub1 : n - (k + 1) = 1 := by omega
              have hsub0 : n - (k + 1) - 1 = 0 := by omega
              have h1 : n + k + 1 = 2 * n - 1 := by omega
              have h2 : n + k + 2 = 2 * n := by omega
              have h3 : 2 * k + 3 = 2 * n - 1 := by omega
              have hk1 : k + 1 = n - 1 := by omega
              rw [hsub0, hsub1, h1, h2, h3, hk1]
              simp only [pow_zero, sub_self, mul_zero, zero_mul, sub_zero, pow_one]
              have hp1 : q * q ^ (n - 1) = q ^ n := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              have hp2 : q ^ n * q ^ n = q ^ (2 * n) := by rw [← pow_add]; congr 1; omega
              have hp3 : q * q ^ (2 * n - 1) = q ^ (2 * n) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              calc (1 - q ^ (2 * n - 1)) * (1 - q ^ (2 * n))
                  = (1 - q ^ (2 * n - 1)) * (1 - q ^ n * q ^ n) := by rw [hp2]
                _ = (1 - q ^ n) * (1 - q ^ (2 * n - 1) + q ^ n - q ^ n * q ^ (2 * n - 1)) := by ring
                _ = (1 - q ^ n) * (q + q * q ^ (n - 1) - q * q ^ (2 * n - 1) -
                      q * q ^ (n - 1) * q ^ (2 * n - 1) + 1 - q - q ^ (2 * n - 1) +
                      q * q ^ (2 * n - 1)) := by rw [hp1, hp3]; ring
                _ = _ := by ring
        linear_combination hpoly * (qPochhammer q q (n + k) * (-1 : R⟦X⟧) ^ (n - (k + 1)) *
          q ^ ((n - (k + 1)) * (n - (k + 1) - 1) / 2))
    rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
    have hG0 : G 0 = 2 * (-1 : R⟦X⟧) ^ n * q ^ triNat n := by dsimp only [G]; rw [ite_eq_left rfl]
    have hGend : G (n + 1) = 0 := by
      dsimp only [G]; rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega)]
    rw [hG0, hGend, sub_zero]
  have hS_eq : ∀ n, S n = heckePPoly q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · exact hS0
      · exact hS1
      · have h1 := hS_step m
        have h2 := heckePPoly_succ_succ q m
        rw [ih m (by omega)] at h1
        linear_combination h1 - h2
  refine hbase.congr_alpha fun r ↦ ?_
  rw [← hS_eq r]
  dsimp only [S, T]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have h12 : ((1 - q) * (1 - q ^ 2)).constantCoeff = 1 := by simp [hq]
  have hD1 : (qPochhammer q q (r - j)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
  have hD2 : (qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hnq, constantCoeff_qPochhammer_eq_one hq]
  have hD12 : (qPochhammer q q (r - j) * qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hnq]
  have hu : IsUnit ((1 - q) * (1 - q ^ 2) * qPochhammer q q (r - j) *
      (qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1))) :=
    isUnit_of_constantCoeff_eq_one (by simp [h1q, h1q2, hD1, hD2])
  apply hu.mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one h1q2
  have hinv12 := invOfUnit_mul_of_eq_one h12
  have hinvD1 := invOfUnit_mul_of_eq_one hD1
  have hinvD2 := invOfUnit_mul_of_eq_one hD2
  have hinvD12 := invOfUnit_mul_of_eq_one hD12
  have hshift : (1 - q) * qPochhammer (q ^ 2) q (r + j) = qPochhammer q q (r + j + 1) := by
    rw [sq, ← qPochhammer_succ']
  have hexp : q ^ 2 * q ^ (2 * r) = q ^ (2 * r + 2) := by rw [← pow_add]; congr 1; omega
  rw [hexp]
  calc (1 - q ^ (2 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
        (qPochhammer (q ^ 2) q (r + j) * (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 *
          PowerSeries.invOfUnit (qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1)) 1) *
        ((1 - q) * (1 - q ^ 2) * qPochhammer q q (r - j) *
          (qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1)))
      = (1 - q ^ (2 * r + 2)) * ((1 - q) * qPochhammer (q ^ 2) q (r + j)) *
          (-1 : R⟦X⟧) ^ (r - j) * q ^ ((r - j) * (r - j - 1) / 2) *
          (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
          (PowerSeries.invOfUnit (qPochhammer q q (r - j)) 1 * qPochhammer q q (r - j)) *
          (PowerSeries.invOfUnit (qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1)) 1 *
            (qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1))) := by ring
    _ = (1 - q ^ (2 * r + 2)) * qPochhammer q q (r + j + 1) * (-1 : R⟦X⟧) ^ (r - j) *
          q ^ ((r - j) * (r - j - 1) / 2) := by rw [hshift, hinv1, hinvD1, hinvD2]; ring
    _ = (1 - q ^ (2 * r + 2)) * qPochhammer q q (r + j + 1) * (-1 : R⟦X⟧) ^ (r - j) *
          q ^ ((r - j) * (r - j - 1) / 2) *
          (PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 * ((1 - q) * (1 - q ^ 2))) *
          (PowerSeries.invOfUnit
              (qPochhammer q q (r - j) * qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1)) 1 *
            (qPochhammer q q (r - j) * qPochhammer (-q) q j * qPochhammer q (q ^ 2) (j + 1))) := by
          rw [hinv12, hinvD12]; ring
    _ = _ := by ring

/-- **10th-Order Bailey Pair `phi10`** (`a = q`, base `q`, `β_n = 1/((-q; q)_n (q; q²)_{n+1})`, Choi 1999):
3-line corollary of `baileyPair_psi10` via `isBaileyPair_a_of_a_mul_q`. -/
theorem baileyPair_phi10 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair q q
      (fun r ↦ PowerSeries.invOfUnit (1 - q) 1 *
        (heckePPoly q r - if r = 0 then 0 else q ^ (2 * r) * heckePPoly q (r - 1)))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q n * qPochhammer q (q ^ 2) (n + 1)) 1) := by
  have h1q : (1 - q).constantCoeff = 1 := by simp [hq]
  have h1q2 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
  have h12 : ((1 - q) * (1 - q ^ 2)).constantCoeff = 1 := by simp [hq]
  have hpsi := baileyPair_psi10 hq
  have hpsi' : IsBaileyPair (q * q) q
      (fun r ↦ (1 - q * q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q * q) 1 *
        (PowerSeries.invOfUnit (1 - q) 1 * heckePPoly q r))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q n * qPochhammer q (q ^ 2) (n + 1)) 1) := by
    rw [← sq]
    refine hpsi.congr_alpha fun r ↦ ?_
    have hexp : q * q ^ (2 * r + 1) = q ^ (2 * r + 2) := by rw [← pow_succ']
    rw [hexp]
    have hinv : PowerSeries.invOfUnit ((1 - q) * (1 - q ^ 2)) 1 =
        PowerSeries.invOfUnit (1 - q ^ 2) 1 * PowerSeries.invOfUnit (1 - q) 1 := by
      apply (isUnit_of_constantCoeff_eq_one h12).mul_right_cancel
      rw [invOfUnit_mul_of_eq_one h12]
      symm
      calc PowerSeries.invOfUnit (1 - q ^ 2) 1 * PowerSeries.invOfUnit (1 - q) 1 * ((1 - q) * (1 - q ^ 2))
          = (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
              (PowerSeries.invOfUnit (1 - q) 1 * (1 - q)) := by ring
        _ = 1 := by rw [invOfUnit_mul_of_eq_one h1q2, invOfUnit_mul_of_eq_one h1q, mul_one]
    rw [hinv]; ring
  have hshifted := isBaileyPair_a_of_a_mul_q (by simp [hq]) hq hpsi'
  refine hshifted.congr_alpha fun r ↦ ?_
  rcases r with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n)]
    simp only [Nat.add_sub_cancel]
    have hp : q * q ^ (2 * (n + 1) - 1) = q ^ (2 * (n + 1)) := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, ← pow_succ',
        show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    rw [hp]; ring

/-- Helper: `(-q²; q²)_n * (q²; q⁴)_n = (q; q²)_n * (-q; q)_{2n}`. -/
private lemma qPochhammer_X10_denom (q : R⟦X⟧) (n : ℕ) :
    qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) n =
      qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1) =
        qPochhammer (-(q ^ 2)) (q ^ 2) n * (1 + q ^ (2 * n + 2)) := by
      rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]; congr 3; omega
    have h2 : qPochhammer (q ^ 2) (q ^ 4) (n + 1) =
        qPochhammer (q ^ 2) (q ^ 4) n * (1 - q ^ (4 * n + 2)) := by
      rw [qPochhammer_succ, ← pow_mul, ← pow_add]; congr 3; omega
    have h3 : qPochhammer q (q ^ 2) (n + 1) =
        qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := qPochhammer_odd_succ q n
    have h4 : qPochhammer (-q) q (2 * (n + 1)) =
        qPochhammer (-q) q (2 * n) * (1 + q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 2)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_neg_succ, qPochhammer_neg_succ]
    have hdiff : 1 - q ^ (4 * n + 2) = (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) := by
      have hp : q ^ (4 * n + 2) = q ^ (2 * n + 1) * q ^ (2 * n + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; ring
    rw [h1, h2, h3, h4, hdiff]
    linear_combination (1 + q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) * ih

/-- **10th-Order Bailey Pair `X10`** (`a = 1`, base `q²`, `β_n = 1/((q; q²)_n (-q; q)_{2n})`, Choi 1999):
3-line corollary of `baileyPair_psi10` at `q²` via `isBaileyPair_one_mul_one_sub_odd_of_sq`. -/
theorem baileyPair_X10 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair 1 (q ^ 2)
      (fun r ↦ heckePPoly (q ^ 2) r - if r < 2 then 0 else q ^ (4 * r - 4) * heckePPoly (q ^ 2) (r - 2))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hnq : (-q).constantCoeff = 0 := by simp [hq]
  have hnq2 : (-(q ^ 2)).constantCoeff = 0 := by simp [hq]
  have h := isBaileyPair_one_mul_one_sub_odd_of_sq hq2 (baileyPair_psi10 hq2)
  refine (h.congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
  · by_cases hr : r < 2
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr, ← pow_mul, show 2 * (2 * r - 2) = 4 * r - 4 by omega]
  · have hq4 : (q ^ 2) ^ 2 = q ^ 4 := by rw [← pow_mul]
    rw [hq4, ← pow_mul]
    have hD1 : (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hnq]
    have hD2 : (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hnq2, constantCoeff_qPochhammer_eq_one hq2]
    apply (isUnit_of_constantCoeff_eq_one (by simp [hD1, hD2] :
      ((qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n)) *
        (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1))).constantCoeff = 1)).mul_right_cancel
    have hodd : qPochhammer (q ^ 2) (q ^ 4) (n + 1) =
        qPochhammer (q ^ 2) (q ^ 4) n * (1 - q ^ (2 * (2 * n + 1))) := by
      rw [qPochhammer_succ, ← pow_mul, ← pow_add]; congr 3; omega
    calc (1 - q ^ (2 * (2 * n + 1))) *
          PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)) 1 *
          ((qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n)) *
            (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)))
        = (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n)) * (1 - q ^ (2 * (2 * n + 1))) *
            (PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)) 1 *
              (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1))) := by ring
      _ = (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) n) *
            (1 - q ^ (2 * (2 * n + 1))) := by
            rw [invOfUnit_mul_of_eq_one hD2, mul_one, ← qPochhammer_X10_denom]
      _ = qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1) := by rw [hodd]; ring
      _ = (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)) *
            (PowerSeries.invOfUnit (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1 *
              (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n))) := by
            rw [invOfUnit_mul_of_eq_one hD1, mul_one]
      _ = _ := by ring

/-- **10th-Order Bailey Pair `chi10`** (`a = q²`, base `q²`, `β_n = 1/((q; q²)_n (-q; q)_{2n+1})`, Choi 1999):
3-line corollary of `baileyPair_psi10` at `q²` via `isBaileyPair_sq_mul_one_sub_odd_of_pow4`. -/
theorem baileyPair_chi10 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair (q ^ 2) (q ^ 2)
      (fun r ↦ (1 - q ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
        (heckePPoly (q ^ 2) r + if r = 0 then 0 else q ^ (2 * r - 1) * heckePPoly (q ^ 2) (r - 1)))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n + 1)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hnq : (-q).constantCoeff = 0 := by simp [hq]
  have hnq2 : (-(q ^ 2)).constantCoeff = 0 := by simp [hq]
  have hpsi2 := baileyPair_psi10 hq2
  have hq4 : (q ^ 2) ^ 2 = q ^ 4 := by rw [← pow_mul]
  rw [hq4] at hpsi2
  have hpsi2' : IsBaileyPair (q ^ 4) (q ^ 2)
      (fun r ↦ (1 - q ^ (4 * r + 4)) * PowerSeries.invOfUnit ((1 - q ^ 2) * (1 - q ^ 4)) 1 *
        heckePPoly (q ^ 2) r)
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)) 1) := by
    refine hpsi2.congr_alpha fun r ↦ ?_
    rw [show (q ^ 2) ^ (2 * r + 2) = q ^ (4 * r + 4) by rw [← pow_mul]; congr 1; omega]
  have h := isBaileyPair_sq_mul_one_sub_odd_of_pow4 hq hpsi2'
  refine h.congr_beta fun n ↦ ?_
  have hD1 : (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n + 1)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hnq]
  have hD2 : (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hnq2, constantCoeff_qPochhammer_eq_one hq2]
  apply (isUnit_of_constantCoeff_eq_one (by simp [hD1, hD2] :
    ((qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n + 1)) *
      (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1))).constantCoeff = 1)).mul_right_cancel
  have hodd : qPochhammer (q ^ 2) (q ^ 4) (n + 1) =
      qPochhammer (q ^ 2) (q ^ 4) n * (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) := by
    rw [qPochhammer_succ, ← pow_mul, ← pow_add]
    have hp : q ^ (2 + 4 * n) = q ^ (2 * n + 1) * q ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; ring
  have hneg : qPochhammer (-q) q (2 * n + 1) = qPochhammer (-q) q (2 * n) * (1 + q ^ (2 * n + 1)) :=
    qPochhammer_neg_succ q (2 * n)
  calc (1 - q ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)) 1 *
        ((qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n + 1)) *
          (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)))
      = (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n)) * (1 + q ^ (2 * n + 1)) *
          (1 - q ^ (2 * n + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)) 1 *
            (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1))) := by
          rw [hneg]; ring
    _ = (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) n) *
          (1 - q ^ (2 * n + 1)) * (1 + q ^ (2 * n + 1)) := by
          rw [invOfUnit_mul_of_eq_one hD2, mul_one, ← qPochhammer_X10_denom]; ring
    _ = qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1) := by rw [hodd]; ring
    _ = (qPochhammer (-(q ^ 2)) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 4) (n + 1)) *
          (PowerSeries.invOfUnit (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n + 1)) 1 *
            (qPochhammer q (q ^ 2) n * qPochhammer (-q) q (2 * n + 1))) := by
          rw [invOfUnit_mul_of_eq_one hD1, mul_one]
    _ = _ := by ring

end SixthAndTenthBaileyPairs

/-! ### Section 4: Canonical Hecke-Type Double-Sum Representations for 6th- and 10th-Order Mock Theta Functions -/

section MockThetaHeckeDoubleSums

variable (R : Type*) [CommRing R]

/-- Product bridge: `(-q; q)_∞ * φ(-q) = f(-q)`. -/
theorem qPochhammerInf_neg_mul_negSubst_ramanujanPhi :
    qPochhammerInf (-X : R⟦X⟧) X * negSubst R (ramanujanPhi R) = eulerProd R := by
  calc qPochhammerInf (-X : R⟦X⟧) X * negSubst R (ramanujanPhi R)
      = qPochhammerInf (-X : R⟦X⟧) X * (eulerProd R * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) := by
        rw [negSubst_ramanujanPhi_eq_prod]
    _ = eulerProd R * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) := by ring
    _ = eulerProd R := by rw [euler_odd_distinct, mul_one]

/-- Helper: `(-c)^k * q^{k(k-1)/2} = (-1)^k * X^{k²}` when `c = X` and `q = X²`. -/
private lemma neg_X_pow_mul_X_sq_tri (k : ℕ) :
    (-X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) = (-1 : R⟦X⟧) ^ k * X ^ (k * k) := by
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      have := (Nat.even_mul_succ_self m).two_dvd
      rw [mul_comm] at this
      exact Nat.mul_div_cancel' this
  have hkk : k + k * (k - 1) = k * k := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; ring
  rw [show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, ← pow_mul, h2, mul_assoc, ← pow_add, hkk]

/-- Helper: `(-X^3)^k * (X^2)^{k(k-1)/2} = (-1)^k * X^{k^2 + 2k}`. -/
private lemma neg_X_cube_pow_mul_X_sq_tri (k : ℕ) :
    (-(X : R⟦X⟧) ^ 3) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) =
      (-1 : R⟦X⟧) ^ k * X ^ (k * k + 2 * k) := by
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      have := (Nat.even_mul_succ_self m).two_dvd
      rw [mul_comm] at this
      exact Nat.mul_div_cancel' this
  have hexp : 3 * k + k * (k - 1) = k * k + 2 * k := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; ring
  rw [show (-(X : R⟦X⟧) ^ 3) = (-1 : R⟦X⟧) * X ^ 3 by ring, mul_pow, ← pow_mul, ← pow_mul, h2,
    mul_assoc, ← pow_add, hexp]

/-- Helper: `X^k * X^{k(k-1)/2} = X^{triNat k}`. -/
private lemma X_pow_mul_X_tri (k : ℕ) :
    (X : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) = X ^ triNat k := by
  rw [← pow_add]
  congr 1
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      have := (Nat.even_mul_succ_self m).two_dvd
      rw [mul_comm] at this
      exact Nat.mul_div_cancel' this
  have ht := two_mul_triNat k
  have hk : k * (k + 1) = 2 * k + k * (k - 1) := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; ring
  omega

/-- Helper: `(X^2)^k * X^{k(k-1)/2} * X = X^{triNat (k + 1)}`. -/
private lemma X_sq_pow_mul_X_tri_mul_X (k : ℕ) :
    ((X : R⟦X⟧) ^ 2) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) * X = X ^ triNat (k + 1) := by
  rw [← pow_mul, ← pow_add, ← pow_succ]
  congr 1
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      have := (Nat.even_mul_succ_self m).two_dvd
      rw [mul_comm] at this
      exact Nat.mul_div_cancel' this
  have ht := two_mul_triNat (k + 1)
  have hk : (k + 1) * (k + 1 + 1) = 2 * (2 * k + 1) + k * (k - 1) := by
    rcases k with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; ring
  omega

/-- Helper: `(q; q²)_r * invOfUnit (q³; q²)_r = (1 - q) * invOfUnit (1 - q^{2r+1})`. -/
private lemma qPochhammer_odd_ratio {q : R⟦X⟧} (hq : q.constantCoeff = 0) (r : ℕ) :
    qPochhammer q (q ^ 2) r * PowerSeries.invOfUnit (qPochhammer (q ^ 3) (q ^ 2) r) 1 =
      (1 - q) * PowerSeries.invOfUnit (1 - q ^ (2 * r + 1)) 1 := by
  have hq3 : (q ^ 3).constantCoeff = 0 := by simp [hq]
  have hD1 : (qPochhammer (q ^ 3) (q ^ 2) r).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq3 r
  have hD2 : (1 - q ^ (2 * r + 1)).constantCoeff = 1 := by simp [hq]
  apply (isUnit_of_constantCoeff_eq_one (by simp [hD1, hD2] :
    (qPochhammer (q ^ 3) (q ^ 2) r * (1 - q ^ (2 * r + 1))).constantCoeff = 1)).mul_right_cancel
  have hshift : (1 - q) * qPochhammer (q ^ 3) (q ^ 2) r = qPochhammer q (q ^ 2) (r + 1) := by
    rw [show q ^ 3 = q * q ^ 2 by ring, ← qPochhammer_succ']
  calc qPochhammer q (q ^ 2) r * PowerSeries.invOfUnit (qPochhammer (q ^ 3) (q ^ 2) r) 1 *
        (qPochhammer (q ^ 3) (q ^ 2) r * (1 - q ^ (2 * r + 1)))
      = (qPochhammer q (q ^ 2) r * (1 - q ^ (2 * r + 1))) *
          (PowerSeries.invOfUnit (qPochhammer (q ^ 3) (q ^ 2) r) 1 * qPochhammer (q ^ 3) (q ^ 2) r) := by ring
    _ = qPochhammer q (q ^ 2) (r + 1) := by rw [← qPochhammer_odd_succ, invOfUnit_mul_of_eq_one hD1, mul_one]
    _ = (1 - q) * qPochhammer (q ^ 3) (q ^ 2) r := hshift.symm
    _ = (1 - q) * qPochhammer (q ^ 3) (q ^ 2) r *
          (PowerSeries.invOfUnit (1 - q ^ (2 * r + 1)) 1 * (1 - q ^ (2 * r + 1))) := by
          rw [invOfUnit_mul_of_eq_one hD2, mul_one]
    _ = _ := by ring

/-- Helper: `(-q; q)_r * invOfUnit (-q²; q)_r = (1 + q) * invOfUnit (1 + q^{r+1})`. -/
private lemma qPochhammer_neg_ratio {q : R⟦X⟧} (hq : q.constantCoeff = 0) (r : ℕ) :
    qPochhammer (-q) q r * PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) q r) 1 =
      (1 + q) * PowerSeries.invOfUnit (1 + q ^ (r + 1)) 1 := by
  have hnq2 : (-(q ^ 2)).constantCoeff = 0 := by simp [hq]
  have hD1 : (qPochhammer (-(q ^ 2)) q r).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hnq2 r
  have hD2 : (1 + q ^ (r + 1)).constantCoeff = 1 := by simp [hq]
  apply (isUnit_of_constantCoeff_eq_one (by simp [hD1, hD2] :
    (qPochhammer (-(q ^ 2)) q r * (1 + q ^ (r + 1))).constantCoeff = 1)).mul_right_cancel
  have hshift : (1 + q) * qPochhammer (-(q ^ 2)) q r = qPochhammer (-q) q (r + 1) := by
    rw [show -(q ^ 2) = (-q) * q by ring, show (1 : R⟦X⟧) + q = 1 - (-q) by ring, ← qPochhammer_succ']
  calc qPochhammer (-q) q r * PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) q r) 1 *
        (qPochhammer (-(q ^ 2)) q r * (1 + q ^ (r + 1)))
      = (qPochhammer (-q) q r * (1 + q ^ (r + 1))) *
          (PowerSeries.invOfUnit (qPochhammer (-(q ^ 2)) q r) 1 * qPochhammer (-(q ^ 2)) q r) := by ring
    _ = qPochhammer (-q) q (r + 1) := by rw [← qPochhammer_neg_succ, invOfUnit_mul_of_eq_one hD1, mul_one]
    _ = (1 + q) * qPochhammer (-(q ^ 2)) q r := hshift.symm
    _ = (1 + q) * qPochhammer (-(q ^ 2)) q r *
          (PowerSeries.invOfUnit (1 + q ^ (r + 1)) 1 * (1 + q ^ (r + 1))) := by
          rw [invOfUnit_mul_of_eq_one hD2, mul_one]
    _ = _ := by ring

/-- **6th-Order Hecke Double Sum 1 (`φ₆`)** (Andrews–Hickerson 1991):
$$\psi(q)\,\phi_6(q) = \sum_{r=0}^{\infty} (-1)^r q^{r^2} \left(C_r(q) - q^{2r-1} C_{r-1}(q)\right).$$ -/
theorem ramanujanPsi_mul_phi6_eq_hecke :
    ramanujanPsi R * phi6 R =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (heckeCPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r - 1) * heckeCPoly X (r - 1)) := by
  have hlim := bailey_pair_limit_one_param (a := (1 : R⟦X⟧)) (ρ := (X : R⟦X⟧)) (c := (X : R⟦X⟧))
    (q := (X : R⟦X⟧) ^ 2) PowerSeries.constantCoeff_X (by simp) (by ring)
    (baileyPair_phi6 (R := R) PowerSeries.constantCoeff_X)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl,
    ← ramanujanPsi_mul_qPochhammerInf] at hlim
  have hLHS : psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-X : R⟦X⟧) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k)) 1) = phi6 R := by
    unfold phi6
    refine psSum_congr fun k ↦ ?_
    calc qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k)) 1
        = ((-X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k)) 1 := by ring
      _ = _ := by rw [neg_X_pow_mul_X_sq_tri]
  have hRHS : psSum (fun r ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-X : R⟦X⟧) ^ r *
        ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
        (heckeCPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r - 1) * heckeCPoly X (r - 1))) =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (heckeCPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r - 1) * heckeCPoly X (r - 1)) := by
    refine psSum_congr fun r ↦ ?_
    have hD : (qPochhammer (X : R⟦X⟧) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X r
    calc _ = ((-X : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2)) *
            (qPochhammer (X : R⟦X⟧) (X ^ 2) r * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1) *
            (heckeCPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r - 1) * heckeCPoly X (r - 1)) := by ring
      _ = _ := by rw [neg_X_pow_mul_X_sq_tri, mul_invOfUnit_of_eq_one hD, mul_one]
  rw [hLHS, hRHS, mul_assoc] at hlim
  exact (isUnit_of_constantCoeff_eq_one
    (constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X)).mul_left_cancel hlim

/-- **6th-Order Hecke Double Sum 2 (`ψ₆`)** (Andrews–Hickerson 1991):
$$\psi(q)\,\psi_6(q) = \sum_{r=0}^{\infty} (-1)^r q^{2r^2 + 3r + 1} S_r(q).$$ -/
theorem ramanujanPsi_mul_psi6_eq_hecke :
    ramanujanPsi R * psi6 R =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r := by
  have hlim := bailey_pair_limit_one_param (a := (X : R⟦X⟧) ^ 2) (ρ := (X : R⟦X⟧)) (c := (X : R⟦X⟧) ^ 3)
    (q := (X : R⟦X⟧) ^ 2) (by simp) (by simp) (by ring)
    (baileyPair_C2 (R := R) PowerSeries.constantCoeff_X)
  have hshiftL : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X ^ 2) (X ^ 2) =
      eulerProdPow R 2 := (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) (q := X ^ 2) (by simp)).symm
  have hshiftR : (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    rw [show (X : R⟦X⟧) ^ 3 = X * X ^ 2 by ring, ← qPochhammerInf_shift (by simp)]
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have h1X2 : (1 - (X : R⟦X⟧) ^ 2).constantCoeff = 1 := by simp
  have hmul := congrArg (fun f ↦ (1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) * f) hlim
  have hord_k : ∀ k d, d < k →
      (qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1).coeff d = 0 := by
    intro k d hd
    have hre : qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 =
        (qPochhammer (X : R⟦X⟧) (X ^ 2) k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1) * (-(X : R⟦X⟧) ^ 3) ^ k := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hord_r : ∀ r d, d < r →
      (qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 * heckeCPoly X r)).coeff d = 0 := by
    intro r d hd
    have hre : qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 * heckeCPoly X r) =
        (qPochhammer (X : R⟦X⟧) (X ^ 2) r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 * heckeCPoly X r)) *
          (-(X : R⟦X⟧) ^ 3) ^ r := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hLHS : (1 - (X : R⟦X⟧) ^ 2) * X *
      (qPochhammerInf ((X : R⟦X⟧) ^ 2 * X ^ 2) (X ^ 2) *
        psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k *
          ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R * psi6 R) := by
    calc _ = ((1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X ^ 2) (X ^ 2)) *
            (X * psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k *
              ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1)) := by ring
      _ = eulerProdPow R 2 * psi6 R := by
            rw [hshiftL, ← psSum_mul_left X hord_k]
            congr 1; unfold psi6; refine psSum_congr fun k ↦ ?_
            calc X * (qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k *
                  ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
                  PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1)
                = X * ((-(X : R⟦X⟧) ^ 3) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2)) *
                    qPochhammer (X : R⟦X⟧) (X ^ 2) k *
                    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 := by ring
              _ = (-1 : R⟦X⟧) ^ k * (X ^ (k * k + 2 * k) * X) * qPochhammer (X : R⟦X⟧) (X ^ 2) k *
                    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 := by
                    rw [neg_X_cube_pow_mul_X_sq_tri]; ring
              _ = _ := by rw [← pow_succ, show k * k + 2 * k + 1 = (k + 1) * (k + 1) by ring]
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R * psi6 R) := by
            rw [← ramanujanPsi_mul_qPochhammerInf, mul_assoc]
  have hRHS : (1 - (X : R⟦X⟧) ^ 2) * X *
      (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) *
        psSum (fun r ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 * heckeCPoly X r))) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r := by
    rw [mul_left_comm ((1 - (X : R⟦X⟧) ^ 2) * X), ← psSum_mul_left ((1 - (X : R⟦X⟧) ^ 2) * X) hord_r]
    have hinner : psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * X *
        (qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 * heckeCPoly X r))) =
        (1 - (X : R⟦X⟧)) * psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
          heckeSPoly (X : R⟦X⟧) r := by
      have hord_out : ∀ r d, d < r →
          ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r).coeff d = 0 := by
        intro r d hd
        rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r =
            ((-1 : R⟦X⟧) ^ r * heckeSPoly (X : R⟦X⟧) r) * X ^ (2 * r * r + 3 * r + 1) by ring]
        exact coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)
      rw [← psSum_mul_left (1 - (X : R⟦X⟧)) hord_out]
      refine psSum_congr fun r ↦ ?_
      have hratio := qPochhammer_odd_ratio R hX r
      have h1odd : (1 - (X : R⟦X⟧) ^ (2 * r + 1)).constantCoeff = 1 := by simp
      calc _ = (qPochhammer (X : R⟦X⟧) (X ^ 2) r * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1) *
              (1 - (X : R⟦X⟧) ^ (2 * r + 1)) *
              ((1 - (X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (1 - X ^ 2) 1) *
              ((-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2)) * X * heckeCPoly X r := by ring
        _ = (1 - (X : R⟦X⟧)) *
              (PowerSeries.invOfUnit (1 - X ^ (2 * r + 1)) 1 * (1 - (X : R⟦X⟧) ^ (2 * r + 1))) *
              ((-1 : R⟦X⟧) ^ r * X ^ (r * r + 2 * r)) * X * (X ^ (r * (r + 1)) * heckeSPoly X r) := by
              rw [hratio, mul_invOfUnit_of_eq_one h1X2, neg_X_cube_pow_mul_X_sq_tri, heckeCPoly]; ring
        _ = (1 - (X : R⟦X⟧)) * ((-1 : R⟦X⟧) ^ r * (X ^ (r * r + 2 * r) * X * X ^ (r * (r + 1))) *
              heckeSPoly X r) := by rw [invOfUnit_mul_of_eq_one h1odd]; ring
        _ = _ := by
              rw [← pow_succ, ← pow_add, show r * r + 2 * r + 1 + r * (r + 1) = 2 * r * r + 3 * r + 1 by ring]
    rw [hinner, ← mul_assoc, mul_comm (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2)), hshiftR]
  rw [hLHS, hRHS] at hmul
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one hX)).mul_left_cancel hmul

/-- **6th-Order Hecke Double Sum 3 (`ρ₆`)** (Andrews–Hickerson 1991):
$$\phi(-q)\,\rho_6(q) = \sum_{r=0}^{\infty} (-1)^r q^{r(r+1)} A_r(q).$$ -/
theorem negSubst_ramanujanPhi_mul_rho6_eq_hecke :
    negSubst R (ramanujanPhi R) * rho6 R =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r + 1)) * heckeAPoly (X : R⟦X⟧) r := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hlim := bailey_pair_limit_one_param (a := (X : R⟦X⟧)) (ρ := (-X : R⟦X⟧)) (c := (-X : R⟦X⟧))
    (q := (X : R⟦X⟧)) (by simp) hX (by ring) (baileyPair_rho6 (R := R) hX)
  have hshiftL : (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) * X) X = eulerProd R :=
    (qPochhammerInf_shift (a := (X : R⟦X⟧)) (q := X) hX).symm
  have hmul := congrArg (fun f ↦ (1 - (X : R⟦X⟧)) * f) hlim
  have hord_r : ∀ r d, d < r →
      (qPochhammer (-X : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
        ((-1 : R⟦X⟧) ^ r * X ^ triNat r * PowerSeries.invOfUnit (1 - X) 1 * heckeAPoly X r)).coeff d = 0 := by
    intro r d hd
    have hre : qPochhammer (-X : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
        ((-1 : R⟦X⟧) ^ r * X ^ triNat r * PowerSeries.invOfUnit (1 - X) 1 * heckeAPoly X r) =
        (qPochhammer (-X : R⟦X⟧) X r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
          ((-1 : R⟦X⟧) ^ r * X ^ triNat r * PowerSeries.invOfUnit (1 - X) 1 * heckeAPoly X r)) *
          (X : R⟦X⟧) ^ r := by rw [neg_neg]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hX hd
  have hLHS : (1 - (X : R⟦X⟧)) * (qPochhammerInf ((X : R⟦X⟧) * X) X *
      psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) X k * (-(-X : R⟦X⟧)) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)) =
      qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (ramanujanPhi R) * rho6 R) := by
    rw [← mul_assoc, hshiftL, ← qPochhammerInf_neg_mul_negSubst_ramanujanPhi, mul_assoc]
    congr 2; unfold rho6; refine psSum_congr fun k ↦ ?_
    rw [neg_neg]
    calc qPochhammer (-X : R⟦X⟧) X k * (X : R⟦X⟧) ^ k * X ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1
        = ((X : R⟦X⟧) ^ k * X ^ (k * (k - 1) / 2)) * qPochhammer (-X : R⟦X⟧) X k *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 := by ring
      _ = _ := by rw [X_pow_mul_X_tri]
  have hRHS : (1 - (X : R⟦X⟧)) * (qPochhammerInf (-X : R⟦X⟧) X *
      psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
        ((-1 : R⟦X⟧) ^ r * X ^ triNat r * PowerSeries.invOfUnit (1 - X) 1 * heckeAPoly X r))) =
      qPochhammerInf (-X : R⟦X⟧) X *
        psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r + 1)) * heckeAPoly (X : R⟦X⟧) r := by
    rw [mul_left_comm (1 - (X : R⟦X⟧)), ← psSum_mul_left (1 - (X : R⟦X⟧)) hord_r]
    congr 1; refine psSum_congr fun r ↦ ?_
    have hD : (qPochhammer (-X : R⟦X⟧) X r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) r
    rw [neg_neg]
    calc _ = (qPochhammer (-X : R⟦X⟧) X r * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1) *
            ((1 - (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - X) 1) *
            (-1 : R⟦X⟧) ^ r * (((X : R⟦X⟧) ^ r * X ^ (r * (r - 1) / 2)) * X ^ triNat r) *
            heckeAPoly X r := by ring
      _ = (-1 : R⟦X⟧) ^ r * (X ^ triNat r * X ^ triNat r) * heckeAPoly X r := by
            rw [mul_invOfUnit_of_eq_one hD, mul_invOfUnit_of_eq_one h1X, X_pow_mul_X_tri]; ring
      _ = _ := by
            rw [← pow_add, show triNat r + triNat r = r * (r + 1) by have := two_mul_triNat r; omega]
  rw [hLHS, hRHS] at hmul
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))).mul_left_cancel hmul

/-- **6th-Order Hecke Double Sum 4 (`σ₆`)** (Andrews–Hickerson 1991):
$$\phi(-q)\,\sigma_6(q) = \sum_{r=0}^{\infty} q^{(r+1)(r+2)/2} (1 - q^{r+1}) B_r(q).$$ -/
theorem negSubst_ramanujanPhi_mul_sigma6_eq_hecke :
    negSubst R (ramanujanPhi R) * sigma6 R =
      psSum fun r ↦ (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckeBPoly (X : R⟦X⟧) r := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have h12 : ((1 - (X : R⟦X⟧)) * (1 - X ^ 2)).constantCoeff = 1 := by simp
  have hlim := bailey_pair_limit_one_param (a := (X : R⟦X⟧) ^ 2) (ρ := (-X : R⟦X⟧)) (c := -((X : R⟦X⟧) ^ 2))
    (q := (X : R⟦X⟧)) (by simp) hX (by ring) (baileyPair_A2 (R := R) hX)
  have hshiftL : (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X = eulerProd R := by
    have h1 := qPochhammerInf_shift (a := (X : R⟦X⟧)) (q := X) hX
    have h2 := qPochhammerInf_shift (a := (X : R⟦X⟧) * X) (q := X) hX
    rw [← sq] at h2
    calc (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X
        = (1 - (X : R⟦X⟧)) * ((1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X) := by ring
      _ = (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) * X) X := by rw [← h2, sq]
      _ = eulerProd R := h1.symm
  have hshiftR : (1 + (X : R⟦X⟧)) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) X = qPochhammerInf (-X : R⟦X⟧) X := by
    rw [show -((X : R⟦X⟧) ^ 2) = (-X) * X by ring, show (1 : R⟦X⟧) + X = 1 - (-X) by ring,
      ← qPochhammerInf_shift hX]
  have hmul := congrArg (fun f ↦ (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X * f) hlim
  have hord_k : ∀ k d, d < k →
      (qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1).coeff d = 0 := by
    intro k d hd
    have hre : qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 =
        (qPochhammer (-X : R⟦X⟧) X k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1) * ((X : R⟦X⟧) ^ 2) ^ k := by
      rw [neg_neg]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hord_r : ∀ r d, d < r →
      (qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
          heckeBPoly X r)).coeff d = 0 := by
    intro r d hd
    have hre : qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 * heckeBPoly X r) =
        (qPochhammer (-X : R⟦X⟧) X r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
            heckeBPoly X r)) * ((X : R⟦X⟧) ^ 2) ^ r := by rw [neg_neg]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hLHS : (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X *
      (qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X *
        psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k *
          (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)) =
      qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (ramanujanPhi R) * sigma6 R) := by
    calc _ = ((1 - (X : R⟦X⟧)) * (1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X) *
            (X * psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k *
              (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)) := by ring
      _ = eulerProd R * sigma6 R := by
            rw [hshiftL, ← psSum_mul_left X hord_k]
            congr 1; unfold sigma6; refine psSum_congr fun k ↦ ?_
            rw [neg_neg]
            calc X * (qPochhammer (-X : R⟦X⟧) X k * ((X : R⟦X⟧) ^ 2) ^ k * X ^ (k * (k - 1) / 2) *
                  PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)
                = (((X : R⟦X⟧) ^ 2) ^ k * X ^ (k * (k - 1) / 2) * X) *
                    qPochhammer (-X : R⟦X⟧) X k *
                    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 := by ring
              _ = _ := by rw [X_sq_pow_mul_X_tri_mul_X]
      _ = qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (ramanujanPhi R) * sigma6 R) := by
            rw [← qPochhammerInf_neg_mul_negSubst_ramanujanPhi, mul_assoc]
  have hRHS : (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X *
      (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) X *
        psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r *
          (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
            heckeBPoly X r))) =
      qPochhammerInf (-X : R⟦X⟧) X *
        psSum fun r ↦ (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckeBPoly (X : R⟦X⟧) r := by
    rw [mul_left_comm ((1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X),
      ← psSum_mul_left ((1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X) hord_r]
    have hord_out : ∀ r d, d < r →
        ((X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckeBPoly (X : R⟦X⟧) r).coeff d = 0 := by
      intro r d hd
      rw [show (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckeBPoly (X : R⟦X⟧) r =
          ((1 - (X : R⟦X⟧) ^ (r + 1)) * heckeBPoly (X : R⟦X⟧) r) * X ^ triNat (r + 1) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hX (by have := two_mul_triNat (r + 1); nlinarith)
    have hinner : psSum (fun r ↦ (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X *
        (qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
            heckeBPoly X r))) =
        (1 + (X : R⟦X⟧)) * psSum fun r ↦
          (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckeBPoly (X : R⟦X⟧) r := by
      rw [← psSum_mul_left (1 + (X : R⟦X⟧)) hord_out]
      refine psSum_congr fun r ↦ ?_
      have hratio := qPochhammer_neg_ratio R hX r
      have h1add : (1 + (X : R⟦X⟧) ^ (r + 1)).constantCoeff = 1 := by simp
      have hdiff : 1 - (X : R⟦X⟧) ^ (2 * r + 2) = (1 - X ^ (r + 1)) * (1 + X ^ (r + 1)) := by
        have hp : (X : R⟦X⟧) ^ (2 * r + 2) = X ^ (r + 1) * X ^ (r + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]; ring
      rw [neg_neg]
      calc _ = (qPochhammer (-X : R⟦X⟧) X r * PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1) *
              (1 - (X : R⟦X⟧) ^ (2 * r + 2)) *
              (((1 - (X : R⟦X⟧)) * (1 - X ^ 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1) *
              (((X : R⟦X⟧) ^ 2) ^ r * X ^ (r * (r - 1) / 2) * X) * heckeBPoly X r := by ring
        _ = (1 + (X : R⟦X⟧)) * (1 - X ^ (r + 1)) *
              (PowerSeries.invOfUnit (1 + X ^ (r + 1)) 1 * (1 + (X : R⟦X⟧) ^ (r + 1))) *
              X ^ triNat (r + 1) * heckeBPoly X r := by
              rw [hratio, hdiff, mul_invOfUnit_of_eq_one h12, X_sq_pow_mul_X_tri_mul_X]; ring
        _ = (1 + (X : R⟦X⟧)) * (X ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckeBPoly X r) := by
              rw [invOfUnit_mul_of_eq_one h1add]; ring
    rw [hinner, ← mul_assoc, mul_comm (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) X), hshiftR]
  rw [hLHS, hRHS] at hmul
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))).mul_left_cancel hmul

/-- **10th-Order Hecke Double Sum 1 (`φ₁₀`)** (Choi 1999):
$$\phi(-q)\,\phi_{10}(q) = \sum_{r=0}^{\infty} q^{r(r+1)/2} \left(P_r(q) - q^{2r} P_{r-1}(q)\right).$$ -/
theorem negSubst_ramanujanPhi_mul_phi10_eq_hecke :
    negSubst R (ramanujanPhi R) * phi10 R =
      psSum fun r ↦ (X : R⟦X⟧) ^ triNat r *
        (heckePPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hlim := bailey_pair_limit_one_param (a := (X : R⟦X⟧)) (ρ := (-X : R⟦X⟧)) (c := (-X : R⟦X⟧))
    (q := (X : R⟦X⟧)) (by simp) hX (by ring) (baileyPair_phi10 (R := R) hX)
  have hshiftL : (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) * X) X = eulerProd R :=
    (qPochhammerInf_shift (a := (X : R⟦X⟧)) (q := X) hX).symm
  have hmul := congrArg (fun f ↦ (1 - (X : R⟦X⟧)) * f) hlim
  have hord_r : ∀ r d, d < r →
      (qPochhammer (-X : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
        (PowerSeries.invOfUnit (1 - X) 1 *
          (heckePPoly X r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1)))).coeff d = 0 := by
    intro r d hd
    have hre : qPochhammer (-X : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
        (PowerSeries.invOfUnit (1 - X) 1 *
          (heckePPoly X r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1))) =
        (qPochhammer (-X : R⟦X⟧) X r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
          (PowerSeries.invOfUnit (1 - X) 1 *
            (heckePPoly X r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1)))) *
          (X : R⟦X⟧) ^ r := by rw [neg_neg]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hX hd
  have hLHS : (1 - (X : R⟦X⟧)) * (qPochhammerInf ((X : R⟦X⟧) * X) X *
      psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) X k * (-(-X : R⟦X⟧)) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)) =
      qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (ramanujanPhi R) * phi10 R) := by
    rw [← mul_assoc, hshiftL, ← qPochhammerInf_neg_mul_negSubst_ramanujanPhi, mul_assoc]
    congr 2; unfold phi10; refine psSum_congr fun k ↦ ?_
    rw [neg_neg]
    have hD1 : (qPochhammer (-X : R⟦X⟧) X k).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) k
    have hD2 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX (k + 1)
    have hD12 : (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)).constantCoeff = 1 := by
      simp [hD1, hD2]
    have hcancel : qPochhammer (-X : R⟦X⟧) X k *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 =
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hD12).mul_right_cancel
      calc _ = qPochhammer (-X : R⟦X⟧) X k *
              (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 *
                (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1))) := by ring
        _ = qPochhammer (-X : R⟦X⟧) X k := by rw [invOfUnit_mul_of_eq_one hD12, mul_one]
        _ = qPochhammer (-X : R⟦X⟧) X k *
              (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 *
                qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) := by rw [invOfUnit_mul_of_eq_one hD2, mul_one]
        _ = _ := by ring
    calc qPochhammer (-X : R⟦X⟧) X k * (X : R⟦X⟧) ^ k * X ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1
        = ((X : R⟦X⟧) ^ k * X ^ (k * (k - 1) / 2)) *
            (qPochhammer (-X : R⟦X⟧) X k *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1) := by ring
      _ = _ := by rw [X_pow_mul_X_tri, hcancel]
  have hRHS : (1 - (X : R⟦X⟧)) * (qPochhammerInf (-X : R⟦X⟧) X *
      psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1 *
        (PowerSeries.invOfUnit (1 - X) 1 *
          (heckePPoly X r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1))))) =
      qPochhammerInf (-X : R⟦X⟧) X *
        psSum fun r ↦ (X : R⟦X⟧) ^ triNat r *
          (heckePPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1)) := by
    rw [mul_left_comm (1 - (X : R⟦X⟧)), ← psSum_mul_left (1 - (X : R⟦X⟧)) hord_r]
    congr 1; refine psSum_congr fun r ↦ ?_
    have hD : (qPochhammer (-X : R⟦X⟧) X r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) r
    rw [neg_neg]
    calc _ = (qPochhammer (-X : R⟦X⟧) X r * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X r) 1) *
            ((1 - (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - X) 1) *
            ((X : R⟦X⟧) ^ r * X ^ (r * (r - 1) / 2)) *
            (heckePPoly X r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1)) := by ring
      _ = _ := by rw [mul_invOfUnit_of_eq_one hD, mul_invOfUnit_of_eq_one h1X, X_pow_mul_X_tri]; ring
  rw [hLHS, hRHS] at hmul
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))).mul_left_cancel hmul

/-- **10th-Order Hecke Double Sum 2 (`ψ₁₀`)** (Choi 1999):
$$\phi(-q)\,\psi_{10}(q) = \sum_{r=0}^{\infty} q^{(r+1)(r+2)/2} (1 - q^{r+1}) P_r(q).$$ -/
theorem negSubst_ramanujanPhi_mul_psi10_eq_hecke :
    negSubst R (ramanujanPhi R) * psi10 R =
      psSum fun r ↦ (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckePPoly (X : R⟦X⟧) r := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have h12 : ((1 - (X : R⟦X⟧)) * (1 - X ^ 2)).constantCoeff = 1 := by simp
  have hlim := bailey_pair_limit_one_param (a := (X : R⟦X⟧) ^ 2) (ρ := (-X : R⟦X⟧)) (c := -((X : R⟦X⟧) ^ 2))
    (q := (X : R⟦X⟧)) (by simp) hX (by ring) (baileyPair_psi10 (R := R) hX)
  have hshiftL : (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X = eulerProd R := by
    have h1 := qPochhammerInf_shift (a := (X : R⟦X⟧)) (q := X) hX
    have h2 := qPochhammerInf_shift (a := (X : R⟦X⟧) * X) (q := X) hX
    rw [← sq] at h2
    calc (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X
        = (1 - (X : R⟦X⟧)) * ((1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X) := by ring
      _ = (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) * X) X := by rw [← h2, sq]
      _ = eulerProd R := h1.symm
  have hshiftR : (1 + (X : R⟦X⟧)) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) X = qPochhammerInf (-X : R⟦X⟧) X := by
    rw [show -((X : R⟦X⟧) ^ 2) = (-X) * X by ring, show (1 : R⟦X⟧) + X = 1 - (-X) by ring,
      ← qPochhammerInf_shift hX]
  have hmul := congrArg (fun f ↦ (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X * f) hlim
  have hord_k : ∀ k d, d < k →
      (qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1).coeff d = 0 := by
    intro k d hd
    have hre : qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 =
        (qPochhammer (-X : R⟦X⟧) X k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1) *
          ((X : R⟦X⟧) ^ 2) ^ k := by rw [neg_neg]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hord_r : ∀ r d, d < r →
      (qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
          heckePPoly X r)).coeff d = 0 := by
    intro r d hd
    have hre : qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 * heckePPoly X r) =
        (qPochhammer (-X : R⟦X⟧) X r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
            heckePPoly X r)) * ((X : R⟦X⟧) ^ 2) ^ r := by rw [neg_neg]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hLHS : (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X *
      (qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X *
        psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k *
          (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)) =
      qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (ramanujanPhi R) * psi10 R) := by
    calc _ = ((1 - (X : R⟦X⟧)) * (1 - X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X) X) *
            (X * psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) X k * (-(-((X : R⟦X⟧) ^ 2))) ^ k *
              (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)) := by ring
      _ = eulerProd R * psi10 R := by
            rw [hshiftL, ← psSum_mul_left X hord_k]
            congr 1; unfold psi10; refine psSum_congr fun k ↦ ?_
            rw [neg_neg]
            have hD1 : (qPochhammer (-X : R⟦X⟧) X k).constantCoeff = 1 :=
              constantCoeff_qPochhammer_eq_one (by simp) k
            have hD2 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)).constantCoeff = 1 :=
              constantCoeff_qPochhammer_eq_one hX (k + 1)
            have hD12 : (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)).constantCoeff = 1 := by
              simp [hD1, hD2]
            have hcancel : qPochhammer (-X : R⟦X⟧) X k *
                PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 =
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 := by
              apply (isUnit_of_constantCoeff_eq_one hD12).mul_right_cancel
              calc _ = qPochhammer (-X : R⟦X⟧) X k *
                      (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 *
                        (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1))) := by ring
                _ = qPochhammer (-X : R⟦X⟧) X k := by rw [invOfUnit_mul_of_eq_one hD12, mul_one]
                _ = qPochhammer (-X : R⟦X⟧) X k *
                      (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1 *
                        qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) := by rw [invOfUnit_mul_of_eq_one hD2, mul_one]
                _ = _ := by ring
            calc X * (qPochhammer (-X : R⟦X⟧) X k * ((X : R⟦X⟧) ^ 2) ^ k * X ^ (k * (k - 1) / 2) *
                  PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1)
                = (((X : R⟦X⟧) ^ 2) ^ k * X ^ (k * (k - 1) / 2) * X) *
                    (qPochhammer (-X : R⟦X⟧) X k *
                      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k * qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1)) 1) := by ring
              _ = _ := by rw [X_sq_pow_mul_X_tri_mul_X, hcancel]
      _ = qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (ramanujanPhi R) * psi10 R) := by
            rw [← qPochhammerInf_neg_mul_negSubst_ramanujanPhi, mul_assoc]
  have hRHS : (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X *
      (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) X *
        psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r *
          (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
            heckePPoly X r))) =
      qPochhammerInf (-X : R⟦X⟧) X *
        psSum fun r ↦ (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckePPoly (X : R⟦X⟧) r := by
    rw [mul_left_comm ((1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X),
      ← psSum_mul_left ((1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X) hord_r]
    have hord_out : ∀ r d, d < r →
        ((X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckePPoly (X : R⟦X⟧) r).coeff d = 0 := by
      intro r d hd
      rw [show (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckePPoly (X : R⟦X⟧) r =
          ((1 - (X : R⟦X⟧) ^ (r + 1)) * heckePPoly (X : R⟦X⟧) r) * X ^ triNat (r + 1) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hX (by have := two_mul_triNat (r + 1); nlinarith)
    have hinner : psSum (fun r ↦ (1 - (X : R⟦X⟧)) * (1 - X ^ 2) * X *
        (qPochhammer (-X : R⟦X⟧) X r * (-(-((X : R⟦X⟧) ^ 2))) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1 *
            heckePPoly X r))) =
        (1 + (X : R⟦X⟧)) * psSum fun r ↦
          (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckePPoly (X : R⟦X⟧) r := by
      rw [← psSum_mul_left (1 + (X : R⟦X⟧)) hord_out]
      refine psSum_congr fun r ↦ ?_
      have hratio := qPochhammer_neg_ratio R hX r
      have h1add : (1 + (X : R⟦X⟧) ^ (r + 1)).constantCoeff = 1 := by simp
      have hdiff : 1 - (X : R⟦X⟧) ^ (2 * r + 2) = (1 - X ^ (r + 1)) * (1 + X ^ (r + 1)) := by
        have hp : (X : R⟦X⟧) ^ (2 * r + 2) = X ^ (r + 1) * X ^ (r + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]; ring
      rw [neg_neg]
      calc _ = (qPochhammer (-X : R⟦X⟧) X r * PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X r) 1) *
              (1 - (X : R⟦X⟧) ^ (2 * r + 2)) *
              (((1 - (X : R⟦X⟧)) * (1 - X ^ 2)) * PowerSeries.invOfUnit ((1 - X) * (1 - X ^ 2)) 1) *
              (((X : R⟦X⟧) ^ 2) ^ r * X ^ (r * (r - 1) / 2) * X) * heckePPoly X r := by ring
        _ = (1 + (X : R⟦X⟧)) * (1 - X ^ (r + 1)) *
              (PowerSeries.invOfUnit (1 + X ^ (r + 1)) 1 * (1 + (X : R⟦X⟧) ^ (r + 1))) *
              X ^ triNat (r + 1) * heckePPoly X r := by
              rw [hratio, hdiff, mul_invOfUnit_of_eq_one h12, X_sq_pow_mul_X_tri_mul_X]; ring
        _ = (1 + (X : R⟦X⟧)) * (X ^ triNat (r + 1) * (1 - X ^ (r + 1)) * heckePPoly X r) := by
              rw [invOfUnit_mul_of_eq_one h1add]; ring
    rw [hinner, ← mul_assoc, mul_comm (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) X), hshiftR]
  rw [hLHS, hRHS] at hmul
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))).mul_left_cancel hmul

/-- **10th-Order Hecke Double Sum 3 (`X₁₀`)** (Choi 1999):
$$\psi(q)\,X_{10}(q) = \sum_{r=0}^{\infty} (-1)^r q^{r^2} \left(P_r(q^2) - q^{4r-4} P_{r-2}(q^2)\right).$$ -/
theorem ramanujanPsi_mul_X10_eq_hecke :
    ramanujanPsi R * X10 R =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (heckePPoly ((X : R⟦X⟧) ^ 2) r -
          if r < 2 then 0 else X ^ (4 * r - 4) * heckePPoly (X ^ 2) (r - 2)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hlim := bailey_pair_limit_one_param (a := (1 : R⟦X⟧)) (ρ := (X : R⟦X⟧)) (c := (X : R⟦X⟧))
    (q := (X : R⟦X⟧) ^ 2) hX (by simp) (by ring) (baileyPair_X10 (R := R) hX)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl,
    ← ramanujanPsi_mul_qPochhammerInf] at hlim
  have hLHS : psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-X : R⟦X⟧) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k)) 1) =
      X10 R := by
    unfold X10; refine psSum_congr fun k ↦ ?_
    have hD1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hX k
    have hD2 : (qPochhammer (-X : R⟦X⟧) X (2 * k)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) (2 * k)
    have hD12 : (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k)).constantCoeff = 1 := by
      simp [hD1, hD2]
    have hcancel : qPochhammer (X : R⟦X⟧) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k)) 1 =
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hD12).mul_right_cancel
      calc _ = qPochhammer (X : R⟦X⟧) (X ^ 2) k *
              (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k)) 1 *
                (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k))) := by ring
        _ = qPochhammer (X : R⟦X⟧) (X ^ 2) k := by rw [invOfUnit_mul_of_eq_one hD12, mul_one]
        _ = qPochhammer (X : R⟦X⟧) (X ^ 2) k *
              (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k)) 1 *
                qPochhammer (-X : R⟦X⟧) X (2 * k)) := by rw [invOfUnit_mul_of_eq_one hD2, mul_one]
        _ = _ := by ring
    calc qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k)) 1
        = ((-X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2)) *
            (qPochhammer (X : R⟦X⟧) (X ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k)) 1) := by ring
      _ = _ := by rw [neg_X_pow_mul_X_sq_tri, hcancel]
  have hRHS : psSum (fun r ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-X : R⟦X⟧) ^ r *
        ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
        (heckePPoly ((X : R⟦X⟧) ^ 2) r -
          if r < 2 then 0 else X ^ (4 * r - 4) * heckePPoly (X ^ 2) (r - 2))) =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (heckePPoly ((X : R⟦X⟧) ^ 2) r -
          if r < 2 then 0 else X ^ (4 * r - 4) * heckePPoly (X ^ 2) (r - 2)) := by
    refine psSum_congr fun r ↦ ?_
    have hD : (qPochhammer (X : R⟦X⟧) (X ^ 2) r).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hX r
    calc _ = ((-X : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2)) *
            (qPochhammer (X : R⟦X⟧) (X ^ 2) r * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1) *
            (heckePPoly ((X : R⟦X⟧) ^ 2) r -
              if r < 2 then 0 else X ^ (4 * r - 4) * heckePPoly (X ^ 2) (r - 2)) := by ring
      _ = _ := by rw [neg_X_pow_mul_X_sq_tri, mul_invOfUnit_of_eq_one hD, mul_one]
  rw [hLHS, hRHS, mul_assoc] at hlim
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one hX)).mul_left_cancel hlim

/-- **10th-Order Hecke Double Sum 4 (`χ₁₀`)** (Choi 1999):
$$\psi(q)\,\chi_{10}(q) = \sum_{r=0}^{\infty} (-1)^r q^{(r+1)^2} \left(P_r(q^2) + q^{2r-1} P_{r-1}(q^2)\right).$$ -/
theorem ramanujanPsi_mul_chi10_eq_hecke :
    ramanujanPsi R * chi10 R =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
        (heckePPoly ((X : R⟦X⟧) ^ 2) r +
          if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have h1X2 : (1 - (X : R⟦X⟧) ^ 2).constantCoeff = 1 := by simp
  have hlim := bailey_pair_limit_one_param (a := (X : R⟦X⟧) ^ 2) (ρ := (X : R⟦X⟧)) (c := (X : R⟦X⟧) ^ 3)
    (q := (X : R⟦X⟧) ^ 2) (by simp) (by simp) (by ring) (baileyPair_chi10 (R := R) hX)
  have hshiftL : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X ^ 2) (X ^ 2) =
      eulerProdPow R 2 := (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) (q := X ^ 2) (by simp)).symm
  have hshiftR : (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    rw [show (X : R⟦X⟧) ^ 3 = X * X ^ 2 by ring, ← qPochhammerInf_shift (by simp)]
  have hmul := congrArg (fun f ↦ (1 - (X : R⟦X⟧) ^ 2) * (X : R⟦X⟧) * f) hlim
  have hord_k : ∀ k d, d < k →
      (qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1).coeff d = 0 := by
    intro k d hd
    have hre : qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 =
        (qPochhammer (X : R⟦X⟧) (X ^ 2) k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1) *
          (-(X : R⟦X⟧) ^ 3) ^ k := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hord_r : ∀ r d, d < r →
      (qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 *
          (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)))).coeff d = 0 := by
    intro r d hd
    have hre : qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
        ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 *
          (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))) =
        (qPochhammer (X : R⟦X⟧) (X ^ 2) r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 *
            (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)))) *
          (-(X : R⟦X⟧) ^ 3) ^ r := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt (by simp) hd
  have hLHS : (1 - (X : R⟦X⟧) ^ 2) * X *
      (qPochhammerInf ((X : R⟦X⟧) ^ 2 * X ^ 2) (X ^ 2) *
        psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k *
          ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R * chi10 R) := by
    calc _ = ((1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * X ^ 2) (X ^ 2)) *
            (X * psSum (fun k ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k *
              ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1)) := by ring
      _ = eulerProdPow R 2 * chi10 R := by
            rw [hshiftL, ← psSum_mul_left X hord_k]
            congr 1; unfold chi10; refine psSum_congr fun k ↦ ?_
            have hD1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hX k
            have hD2 : (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)).constantCoeff = 1 :=
              constantCoeff_qPochhammer_eq_one (by simp) (2 * k + 1)
            have hD12 : (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)).constantCoeff = 1 := by
              simp [hD1, hD2]
            have hcancel : qPochhammer (X : R⟦X⟧) (X ^ 2) k *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 =
                PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 := by
              apply (isUnit_of_constantCoeff_eq_one hD12).mul_right_cancel
              calc _ = qPochhammer (X : R⟦X⟧) (X ^ 2) k *
                      (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 *
                        (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1))) := by ring
                _ = qPochhammer (X : R⟦X⟧) (X ^ 2) k := by rw [invOfUnit_mul_of_eq_one hD12, mul_one]
                _ = qPochhammer (X : R⟦X⟧) (X ^ 2) k *
                      (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 *
                        qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) := by rw [invOfUnit_mul_of_eq_one hD2, mul_one]
                _ = _ := by ring
            calc X * (qPochhammer (X : R⟦X⟧) (X ^ 2) k * (-(X : R⟦X⟧) ^ 3) ^ k *
                  ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
                  PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1)
                = X * ((-(X : R⟦X⟧) ^ 3) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2)) *
                    (qPochhammer (X : R⟦X⟧) (X ^ 2) k *
                      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1) := by ring
              _ = (-1 : R⟦X⟧) ^ k * (X ^ (k * k + 2 * k) * X) *
                    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * k + 1)) 1 := by
                    rw [neg_X_cube_pow_mul_X_sq_tri, hcancel]; ring
              _ = _ := by rw [← pow_succ, show k * k + 2 * k + 1 = (k + 1) * (k + 1) by ring]
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R * chi10 R) := by
            rw [← ramanujanPsi_mul_qPochhammerInf, mul_assoc]
  have hRHS : (1 - (X : R⟦X⟧) ^ 2) * X *
      (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) *
        psSum (fun r ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 *
            (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))))) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          (heckePPoly ((X : R⟦X⟧) ^ 2) r +
            if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)) := by
    rw [mul_left_comm ((1 - (X : R⟦X⟧) ^ 2) * X), ← psSum_mul_left ((1 - (X : R⟦X⟧) ^ 2) * X) hord_r]
    have hord_out : ∀ r d, d < r →
        ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          (heckePPoly ((X : R⟦X⟧) ^ 2) r +
            if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))).coeff d = 0 := by
      intro r d hd
      rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          (heckePPoly ((X : R⟦X⟧) ^ 2) r +
            if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)) =
          ((-1 : R⟦X⟧) ^ r * (heckePPoly ((X : R⟦X⟧) ^ 2) r +
            if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))) *
          X ^ ((r + 1) * (r + 1)) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)
    have hinner : psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * X *
        (qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X ^ 2) 1 *
            (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))))) =
        (1 - (X : R⟦X⟧)) * psSum fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          (heckePPoly ((X : R⟦X⟧) ^ 2) r +
            if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)) := by
      rw [← psSum_mul_left (1 - (X : R⟦X⟧)) hord_out]
      refine psSum_congr fun r ↦ ?_
      have hratio := qPochhammer_odd_ratio R hX r
      have h1odd : (1 - (X : R⟦X⟧) ^ (2 * r + 1)).constantCoeff = 1 := by simp
      calc _ = (qPochhammer (X : R⟦X⟧) (X ^ 2) r * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) r) 1) *
              (1 - (X : R⟦X⟧) ^ (2 * r + 1)) *
              ((1 - (X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (1 - X ^ 2) 1) *
              ((-(X : R⟦X⟧) ^ 3) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2)) * X *
              (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)) := by ring
        _ = (1 - (X : R⟦X⟧)) *
              (PowerSeries.invOfUnit (1 - X ^ (2 * r + 1)) 1 * (1 - (X : R⟦X⟧) ^ (2 * r + 1))) *
              ((-1 : R⟦X⟧) ^ r * (X ^ (r * r + 2 * r) * X)) *
              (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1)) := by
              rw [hratio, mul_invOfUnit_of_eq_one h1X2, neg_X_cube_pow_mul_X_sq_tri]; ring
        _ = (1 - (X : R⟦X⟧)) * ((-1 : R⟦X⟧) ^ r * (X ^ (r * r + 2 * r) * X) *
              (heckePPoly (X ^ 2) r + if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))) := by
              rw [invOfUnit_mul_of_eq_one h1odd]; ring
        _ = _ := by rw [← pow_succ, show r * r + 2 * r + 1 = (r + 1) * (r + 1) by ring]
    rw [hinner, ← mul_assoc, mul_comm (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2)), hshiftR]
  rw [hLHS, hRHS] at hmul
  exact (isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one hX)).mul_left_cancel hmul

end MockThetaHeckeDoubleSums

/-! ### Section 5: Andrews–Hickerson Hecke-to-Appell–Lerch Reduction Theorem (1-Variable Master Identity) -/

section HeckeToAppellLerch

variable {R : Type*} [CommRing R]

/-- Floor division by 2 on `ℤ`: `halfFloor (2 * a) = a` and `halfFloor (2 * a + 1) = a`. -/
def halfFloor (u : ℤ) : ℤ := u / 2

private lemma halfFloor_two_mul (a : ℤ) : halfFloor (2 * a) = a := by
  unfold halfFloor; omega

private lemma halfFloor_two_mul_add_one (a : ℤ) : halfFloor (2 * a + 1) = a := by
  unfold halfFloor; omega

/-- LHS exponent `E_L(d, u, s) = (3d² - d + u² + u)/2 - (3d + 1)s` in the `[y^d]` slice
of `j(q y; q³) * f_{1,2,1}(q, y, q)`. -/
def hecke121ExpL (d u s : ℤ) : ℤ :=
  (3 * d * d - d + u * u + u) / 2 - (3 * d + 1) * s

/-- RHS exponent `E_R(d, u, s) = (d² - d + u² + u)/2 + u d - (3d + 1)s` in the `[y^d]` slice
of `j(y; q) * M(q³/y², q³, q y)`. -/
def hecke121ExpR (d u s : ℤ) : ℤ :=
  (d * d - d + u * u + u) / 2 + u * d - (3 * d + 1) * s

private lemma two_mul_hecke121ExpL (d u s : ℤ) :
    2 * hecke121ExpL d u s = 3 * d * d - d + u * u + u - 2 * (3 * d + 1) * s := by
  unfold hecke121ExpL
  have hev : 2 ∣ (3 * d * d - d + u * u + u) := by
    have h1 : 2 ∣ (d * d - d) := by
      rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k - k, by ring⟩
      · exact ⟨2 * k * k + k, by ring⟩
    have h2 : 2 ∣ (u * u + u) := by
      rcases Int.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k + k, by ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by ring⟩
    have h3 : 3 * d * d - d + u * u + u = 2 * (d * d) + (d * d - d) + (u * u + u) := by ring
    rw [h3]
    exact dvd_add (dvd_add (dvd_mul_right 2 _) h1) h2
  have hdiv := Int.mul_ediv_cancel' hev
  linarith

private lemma two_mul_hecke121ExpR (d u s : ℤ) :
    2 * hecke121ExpR d u s = d * d - d + u * u + u + 2 * u * d - 2 * (3 * d + 1) * s := by
  unfold hecke121ExpR
  have hev : 2 ∣ (d * d - d + u * u + u) := by
    have h1 : 2 ∣ (d * d - d) := by
      rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k - k, by ring⟩
      · exact ⟨2 * k * k + k, by ring⟩
    have h2 : 2 ∣ (u * u + u) := by
      rcases Int.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k + k, by ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by ring⟩
    rw [show d * d - d + u * u + u = (d * d - d) + (u * u + u) by ring]
    exact dvd_add h1 h2
  have hdiv := Int.mul_ediv_cancel' hev
  linarith

/-- Lower bound on `hecke121ExpL` at the cone boundary `s = halfFloor u` (when `d ≥ 0`)
or `s = halfFloor u + 1` (when `d < 0`), proving both non-negativity and quadratic growth in `u`. -/
private lemma hecke121ExpL_boundary_bound (d u : ℤ) :
    let sB := if 0 ≤ d then halfFloor u else halfFloor u + 1
    0 ≤ hecke121ExpL d u sB ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpL d u sB := by
  dsimp only
  have h2 := two_mul_hecke121ExpL d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)
  rcases Int.even_or_odd u with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have h2a : a + a = 2 * a := by ring
    rw [h2a] at h2 ⊢
    rw [halfFloor_two_mul] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpL d (2 * a) a = (4 * a - 3 * d) ^ 2 + 3 * d * d - 4 * d := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a) a := by
        by_cases hd2 : 2 ≤ d
        · nlinarith [sq_nonneg (4 * a - 3 * d)]
        · have : d = 0 ∨ d = 1 := by omega
          rcases this with rfl | rfl
          · nlinarith [sq_nonneg (4 * a)]
          · have hodd : (4 * a - 3) ^ 2 ≥ 1 := by
              by_cases hx : 1 ≤ a <;> nlinarith
            linarith
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - 3 * d - 2), sq_nonneg (4 * a - 3 * d + 2)]
    · have h4 : 8 * hecke121ExpL d (2 * a) (a + 1) = (4 * a - 3 * d) ^ 2 + 3 * d * d - 28 * d - 8 := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a) (a + 1) := by nlinarith [sq_nonneg (4 * a - 3 * d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - 3 * d - 2), sq_nonneg (4 * a - 3 * d + 2)]
  · rw [halfFloor_two_mul_add_one] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpL d (2 * a + 1) a = (4 * a + 2 - 3 * d) ^ 2 + 3 * d * d + 8 * d + 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a + 1) a := by nlinarith [sq_nonneg (4 * a + 2 - 3 * d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - 3 * d - 2), sq_nonneg (4 * a + 2 - 3 * d + 2)]
    · have h4 : 8 * hecke121ExpL d (2 * a + 1) (a + 1) = (4 * a + 2 - 3 * d) ^ 2 + 3 * d * d - 16 * d - 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a + 1) (a + 1) := by nlinarith [sq_nonneg (4 * a + 2 - 3 * d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - 3 * d - 2), sq_nonneg (4 * a + 2 - 3 * d + 2)]

/-- Lower bound on `hecke121ExpR` at the cone boundary `s = halfFloor u` (when `d ≥ 0`)
or `s = halfFloor u + 1` (when `d < 0`). -/
private lemma hecke121ExpR_boundary_bound (d u : ℤ) :
    let sB := if 0 ≤ d then halfFloor u else halfFloor u + 1
    0 ≤ hecke121ExpR d u sB ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpR d u sB := by
  dsimp only
  have h2 := two_mul_hecke121ExpR d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)
  rcases Int.even_or_odd u with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have h2a : a + a = 2 * a := by ring
    rw [h2a] at h2 ⊢
    rw [halfFloor_two_mul] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpR d (2 * a) a = (4 * a - d) ^ 2 + 3 * d * d - 4 * d := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a) a := by
        by_cases hd2 : 2 ≤ d
        · nlinarith [sq_nonneg (4 * a - d)]
        · have : d = 0 ∨ d = 1 := by omega
          rcases this with rfl | rfl
          · nlinarith [sq_nonneg (4 * a)]
          · have hodd : (4 * a - 1) ^ 2 ≥ 1 := by
              by_cases hx : 1 ≤ a <;> nlinarith
            linarith
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - d - 2), sq_nonneg (4 * a - d + 2)]
    · have h4 : 8 * hecke121ExpR d (2 * a) (a + 1) = (4 * a - d) ^ 2 + 3 * d * d - 28 * d - 8 := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a) (a + 1) := by nlinarith [sq_nonneg (4 * a - d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - d - 2), sq_nonneg (4 * a - d + 2)]
  · rw [halfFloor_two_mul_add_one] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpR d (2 * a + 1) a = (4 * a + 2 - d) ^ 2 + 3 * d * d + 8 * d + 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a + 1) a := by nlinarith [sq_nonneg (4 * a + 2 - d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - d - 2), sq_nonneg (4 * a + 2 - d + 2)]
    · have h4 : 8 * hecke121ExpR d (2 * a + 1) (a + 1) = (4 * a + 2 - d) ^ 2 + 3 * d * d - 16 * d - 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a + 1) (a + 1) := by nlinarith [sq_nonneg (4 * a + 2 - d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - d - 2), sq_nonneg (4 * a + 2 - d + 2)]

/-- Finite geometric cone sum `∑_{s ∈ cone(u)} X^{E s}` for `u : ℤ`:
positive for `u ≥ 0` (`s = 0..⌊u/2⌋`), negative for `u ≤ -3` (`s = ⌊(u+2)/2⌋..-1`), and `0` for `u ∈ {-1, -2}`. -/
noncomputable def heckeConeSum (R : Type*) [CommRing R] (E : ℤ → ℤ) (u : ℤ) : R⟦X⟧ :=
  if 0 ≤ u then
    ∑ s ∈ Finset.range (u.toNat / 2 + 1), (X : R⟦X⟧) ^ (E (s : ℤ)).toNat
  else if u ≤ -3 then
    -(∑ k ∈ Finset.range ((-u - 1).toNat / 2), (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat)
  else 0

/-- Telescoping of `heckeConeSum` when `E (s - 1) = E s + p` (case `d ≥ 0`). -/
private lemma one_sub_pow_mul_heckeConeSum_pos {E : ℤ → ℤ} {p : ℕ}
    (hstep : ∀ s : ℤ, E (s - 1) = E s + (p : ℤ))
    {u : ℤ} (hmin1 : 0 ≤ E (-1)) (hminB : 0 ≤ E (halfFloor u)) :
    (1 - (X : R⟦X⟧) ^ p) * heckeConeSum R E u =
      (X : R⟦X⟧) ^ (E (halfFloor u)).toNat - (X : R⟦X⟧) ^ (E (-1)).toNat := by
  have hmono_le : ∀ a s : ℤ, s ≤ a → 0 ≤ E a → 0 ≤ E s := by
    intro a s hs ha
    obtain ⟨k, hk⟩ := Int.exists_add_of_le hs
    induction k generalizing s with
    | zero => simp at hk; subst hk; exact ha
    | succ k ih =>
      have hs1 : a = s + 1 + (k : ℤ) := by omega
      have hih := ih (s + 1) (by omega) hs1
      have hst := hstep (s + 1)
      simp only [add_sub_cancel_right] at hst
      linarith
  have hstepX : ∀ s : ℤ, 0 ≤ E s →
      (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E s).toNat =
        (X : R⟦X⟧) ^ (E s).toNat - (X : R⟦X⟧) ^ (E (s - 1)).toNat := by
    intro s hs
    have h1 : (E (s - 1)).toNat = (E s).toNat + p := by
      have := hstep s; omega
    rw [sub_mul, one_mul, h1, pow_add, mul_comm ((X : R⟦X⟧) ^ p)]
  unfold heckeConeSum
  by_cases hu0 : 0 ≤ u
  · rw [ite_eq_left hu0, Finset.mul_sum]
    set m := u.toNat / 2
    have hfl : halfFloor u = (m : ℤ) := by unfold halfFloor; omega
    have hsum : ∑ s ∈ Finset.range (m + 1), (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (s : ℤ)).toNat =
        ∑ s ∈ Finset.range (m + 1),
          ((X : R⟦X⟧) ^ (E (s : ℤ)).toNat - (X : R⟦X⟧) ^ (E ((s : ℤ) - 1)).toNat) := by
      refine Finset.sum_congr rfl fun s hs ↦ hstepX (s : ℤ) (hmono_le (halfFloor u) (s : ℤ) ?_ hminB)
      rw [hfl]; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); omega
    rw [hsum]
    have htele := Finset.sum_range_sub (fun i : ℕ ↦ (X : R⟦X⟧) ^ (E ((i : ℤ) - 1)).toNat) (m + 1)
    have hmatch : ∑ s ∈ Finset.range (m + 1),
        ((X : R⟦X⟧) ^ (E (s : ℤ)).toNat - (X : R⟦X⟧) ^ (E ((s : ℤ) - 1)).toNat) =
        ∑ i ∈ Finset.range (m + 1),
          ((X : R⟦X⟧) ^ (E (((i + 1 : ℕ) : ℤ) - 1)).toNat - (X : R⟦X⟧) ^ (E ((i : ℤ) - 1)).toNat) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rw [add_sub_cancel_right]
    rw [hmatch, htele, hfl]
    push_cast; rw [add_sub_cancel_right]
  · rw [ite_eq_right hu0]
    by_cases hu3 : u ≤ -3
    · rw [ite_eq_left hu3, mul_neg, Finset.mul_sum]
      set M := (-u - 1).toNat / 2
      have hfl : halfFloor u = -((M + 1 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hsum : ∑ k ∈ Finset.range M,
            (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat =
          ∑ k ∈ Finset.range M,
            ((X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat -
              (X : R⟦X⟧) ^ (E (-((k + 2 : ℕ) : ℤ))).toNat) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs := hstepX (-((k + 1 : ℕ) : ℤ)) (hmono_le (-1) (-((k + 1 : ℕ) : ℤ)) (by omega) hmin1)
        rw [show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by push_cast; ring] at hs
        exact hs
      rw [hsum, Finset.sum_range_sub' (fun k : ℕ ↦ (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat) M,
        hfl]
      push_cast; ring
    · rw [ite_eq_right hu3, mul_zero]
      have hfl : halfFloor u = -1 := by unfold halfFloor; omega
      rw [hfl, sub_self]

/-- Telescoping of `heckeConeSum` when `E (s + 1) = E s + p` (case `d < 0`). -/
private lemma one_sub_pow_mul_heckeConeSum_neg {E : ℤ → ℤ} {p : ℕ}
    (hstep : ∀ s : ℤ, E (s + 1) = E s + (p : ℤ))
    {u : ℤ} (hmin0 : 0 ≤ E 0) (hminB : 0 ≤ E (halfFloor u + 1)) :
    (1 - (X : R⟦X⟧) ^ p) * heckeConeSum R E u =
      (X : R⟦X⟧) ^ (E 0).toNat - (X : R⟦X⟧) ^ (E (halfFloor u + 1)).toNat := by
  have hmono_ge : ∀ s : ℤ, 0 ≤ s → 0 ≤ E s := by
    intro s hs
    lift s to ℕ using hs
    induction s with
    | zero => exact hmin0
    | succ s ih =>
      have := hstep (s : ℤ); push_cast; linarith
  have hmono_le : ∀ s : ℤ, halfFloor u + 1 ≤ s → 0 ≤ E s := by
    intro s hs
    obtain ⟨k, hk⟩ := Int.exists_add_of_le hs
    induction k generalizing s with
    | zero => simp at hk; subst hk; exact hminB
    | succ k ih =>
      have hs' : s - 1 = halfFloor u + 1 + (k : ℤ) := by omega
      have hih := ih (s - 1) (by omega) hs'
      have hst := hstep (s - 1)
      rw [sub_add_cancel] at hst
      linarith
  have hstepX : ∀ s : ℤ, 0 ≤ E s →
      (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E s).toNat =
        (X : R⟦X⟧) ^ (E s).toNat - (X : R⟦X⟧) ^ (E (s + 1)).toNat := by
    intro s hs
    have h1 : (E (s + 1)).toNat = (E s).toNat + p := by
      have := hstep s; omega
    rw [sub_mul, one_mul, h1, pow_add, mul_comm ((X : R⟦X⟧) ^ p)]
  unfold heckeConeSum
  by_cases hu0 : 0 ≤ u
  · rw [ite_eq_left hu0, Finset.mul_sum]
    set m := u.toNat / 2
    have hfl : halfFloor u = (m : ℤ) := by unfold halfFloor; omega
    have hsum : ∑ s ∈ Finset.range (m + 1), (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (s : ℤ)).toNat =
        ∑ s ∈ Finset.range (m + 1),
          ((X : R⟦X⟧) ^ (E (s : ℤ)).toNat - (X : R⟦X⟧) ^ (E (((s + 1 : ℕ) : ℤ))).toNat) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := hstepX (s : ℤ) (hmono_ge (s : ℤ) (Int.natCast_nonneg s))
      push_cast; exact hs
    rw [hsum, Finset.sum_range_sub' (fun s : ℕ ↦ (X : R⟦X⟧) ^ (E (s : ℤ)).toNat) (m + 1), hfl]
    push_cast; rfl
  · rw [ite_eq_right hu0]
    by_cases hu3 : u ≤ -3
    · rw [ite_eq_left hu3, mul_neg, Finset.mul_sum]
      set M := (-u - 1).toNat / 2
      have hfl : halfFloor u + 1 = -(M : ℤ) := by unfold halfFloor; omega
      have hsum : ∑ k ∈ Finset.range M,
            (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat =
          ∑ k ∈ Finset.range M,
            ((X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat -
              (X : R⟦X⟧) ^ (E (-(k : ℤ))).toNat) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < M := Finset.mem_range.mp hk
        have hs := hstepX (-((k + 1 : ℕ) : ℤ)) (hmono_le _ (by rw [hfl]; omega))
        rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hs
        exact hs
      rw [hsum, Finset.sum_range_sub (fun k : ℕ ↦ (X : R⟦X⟧) ^ (E (-(k : ℤ))).toNat) M, hfl]
      simp
    · rw [ite_eq_right hu3, mul_zero]
      have hfl : halfFloor u + 1 = 0 := by unfold halfFloor; omega
      rw [hfl, sub_self]

private lemma hecke121ExpL_const_bound (d u : ℤ) :
    let sC : ℤ := if 0 ≤ d then -1 else 0
    0 ≤ hecke121ExpL d u sC ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpL d u sC := by
  dsimp only
  have h2 := two_mul_hecke121ExpL d u (if 0 ≤ d then -1 else 0)
  have hu_abs : (u.natAbs : ℤ) = if 0 ≤ u then u else -u := by split_ifs <;> omega
  have hu2 : 0 ≤ u * u + u := by
    by_cases h : 0 ≤ u <;> nlinarith
  have hu_lin : (u.natAbs : ℤ) - 1 ≤ u * u + u := by
    rw [hu_abs]; split_ifs <;> nlinarith
  split_ifs at h2 ⊢ with hd
  · have hd_abs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    refine ⟨by nlinarith, by rw [hd_abs]; nlinarith⟩
  · have hd_abs : (d.natAbs : ℤ) = -d := by omega
    refine ⟨by nlinarith, by rw [hd_abs]; nlinarith⟩

private lemma hecke121ExpR_const_bound (d u : ℤ) :
    let sC : ℤ := if 0 ≤ d then -1 else 0
    0 ≤ hecke121ExpR d u sC ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpR d u sC := by
  dsimp only
  have h2 := two_mul_hecke121ExpR d u (if 0 ≤ d then -1 else 0)
  have htri : 0 ≤ (u + d) * (u + d) + (u + d) := by
    by_cases h : 0 ≤ u + d <;> nlinarith
  have hlin : ((u + d).natAbs : ℤ) - 1 ≤ (u + d) * (u + d) + (u + d) := by
    have habs : ((u + d).natAbs : ℤ) = if 0 ≤ u + d then u + d else -(u + d) := by
      split_ifs <;> omega
    rw [habs]; split_ifs <;> nlinarith
  have htri_ineq : (u.natAbs : ℤ) - (d.natAbs : ℤ) ≤ ((u + d).natAbs : ℤ) := by omega
  split_ifs at h2 ⊢ with hd
  · have hd_abs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    have hrew : 2 * hecke121ExpR d u (-1) = (u + d) * (u + d) + (u + d) + 4 * d + 2 := by linarith
    refine ⟨by omega, by rw [hd_abs]; omega⟩
  · have hd_abs : (d.natAbs : ℤ) = -d := by omega
    have hrew : 2 * hecke121ExpR d u 0 = (u + d) * (u + d) + (u + d) - 2 * d := by linarith
    refine ⟨by omega, by rw [hd_abs]; omega⟩

private lemma coeff_heckeConeSum_eq_zero_of_bound {E : ℤ → ℤ} {u : ℤ} {N : ℕ}
    (hpos : 0 ≤ u → ∀ s : ℕ, s ≤ u.toNat / 2 → (N : ℤ) < E (s : ℤ))
    (hneg : u ≤ -3 → ∀ k : ℕ, k < (-u - 1).toNat / 2 → (N : ℤ) < E (-((k + 1 : ℕ) : ℤ))) :
    (heckeConeSum R E u).coeff N = 0 := by
  unfold heckeConeSum
  split_ifs with hu0 hu3
  · rw [map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hlt := hpos hu0 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
  · rw [map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt := hneg hu3 k (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
  · exact map_zero _

private lemma coeff_heckeConeSum_expL_eq_zero (d u : ℤ) (N : ℕ)
    (hu : 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs) :
    (heckeConeSum R (hecke121ExpL d u) u).coeff N = 0 := by
  have hb := hecke121ExpL_boundary_bound d u
  have hc := hecke121ExpL_const_bound d u
  dsimp only at hb hc
  refine coeff_heckeConeSum_eq_zero_of_bound ?_ ?_
  · intro hu0 s hs
    have h2s := two_mul_hecke121ExpL d u (s : ℤ)
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hb
      have h2b := two_mul_hecke121ExpL d u (halfFloor u)
      have hfl : halfFloor u = ((u.toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hle : (s : ℤ) ≤ halfFloor u := by rw [hfl]; exact_mod_cast hs
      have hmono : hecke121ExpL d u (halfFloor u) ≤ hecke121ExpL d u (s : ℤ) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hc
      have h2c := two_mul_hecke121ExpL d u 0
      have hmono : hecke121ExpL d u 0 ≤ hecke121ExpL d u (s : ℤ) := by nlinarith
      omega
  · intro hu3 k hk
    have h2k := two_mul_hecke121ExpL d u (-((k + 1 : ℕ) : ℤ))
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hc
      have h2c := two_mul_hecke121ExpL d u (-1)
      have hk1 : -((k + 1 : ℕ) : ℤ) ≤ -1 := by omega
      have hmono : hecke121ExpL d u (-1) ≤ hecke121ExpL d u (-((k + 1 : ℕ) : ℤ)) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hb
      have h2b := two_mul_hecke121ExpL d u (halfFloor u + 1)
      have hfl : halfFloor u + 1 = -(((-u - 1).toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hge : halfFloor u + 1 ≤ -((k + 1 : ℕ) : ℤ) := by rw [hfl]; omega
      have hmono : hecke121ExpL d u (halfFloor u + 1) ≤ hecke121ExpL d u (-((k + 1 : ℕ) : ℤ)) := by
        nlinarith
      omega

private lemma coeff_heckeConeSum_expR_eq_zero (d u : ℤ) (N : ℕ)
    (hu : 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs) :
    (heckeConeSum R (hecke121ExpR d u) u).coeff N = 0 := by
  have hb := hecke121ExpR_boundary_bound d u
  have hc := hecke121ExpR_const_bound d u
  dsimp only at hb hc
  refine coeff_heckeConeSum_eq_zero_of_bound ?_ ?_
  · intro hu0 s hs
    have h2s := two_mul_hecke121ExpR d u (s : ℤ)
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hb
      have h2b := two_mul_hecke121ExpR d u (halfFloor u)
      have hfl : halfFloor u = ((u.toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hle : (s : ℤ) ≤ halfFloor u := by rw [hfl]; exact_mod_cast hs
      have hmono : hecke121ExpR d u (halfFloor u) ≤ hecke121ExpR d u (s : ℤ) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hc
      have h2c := two_mul_hecke121ExpR d u 0
      have hmono : hecke121ExpR d u 0 ≤ hecke121ExpR d u (s : ℤ) := by nlinarith
      omega
  · intro hu3 k hk
    have h2k := two_mul_hecke121ExpR d u (-((k + 1 : ℕ) : ℤ))
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hc
      have h2c := two_mul_hecke121ExpR d u (-1)
      have hk1 : -((k + 1 : ℕ) : ℤ) ≤ -1 := by omega
      have hmono : hecke121ExpR d u (-1) ≤ hecke121ExpR d u (-((k + 1 : ℕ) : ℤ)) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hb
      have h2b := two_mul_hecke121ExpR d u (halfFloor u + 1)
      have hfl : halfFloor u + 1 = -(((-u - 1).toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hge : halfFloor u + 1 ≤ -((k + 1 : ℕ) : ℤ) := by rw [hfl]; omega
      have hmono : hecke121ExpR d u (halfFloor u + 1) ≤ hecke121ExpR d u (-((k + 1 : ℕ) : ℤ)) := by
        nlinarith
      omega

/-- Exact `[y^d]` slice power series `∑_{u ∈ ℤ} (-1)^u heckeConeSum R (E u) u`, constructed via
`PowerSeries.mk` at the guaranteed stabilization cutoff `B(N, d) = 2 * N + 3 * |d| + 6`. -/
noncomputable def heckeSlicePS (R : Type*) [CommRing R] (E : ℤ → ℤ → ℤ) (d : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun N ↦
    ∑ u ∈ Finset.Icc (-(2 * N + 3 * d.natAbs + 6 : ℤ)) (2 * N + 3 * d.natAbs + 6 : ℤ),
      ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u).coeff N

private lemma coeff_negOnePow_mul_eq_zero {u : ℤ} {f : R⟦X⟧} {N : ℕ} (hf : f.coeff N = 0) :
    ((u.negOnePow : R⟦X⟧) * f).coeff N = 0 := by
  have hcast : (u.negOnePow : R⟦X⟧) = PowerSeries.C ((u.negOnePow : ℤ) : R) := by
    rw [map_intCast]
  rw [hcast, PowerSeries.coeff_C_mul, hf, mul_zero]

private lemma coeff_heckeSlicePS_eq_Icc {E : ℤ → ℤ → ℤ} {d : ℤ}
    (hvan : ∀ u : ℤ, ∀ M : ℕ, 2 * M + 3 * d.natAbs + 5 ≤ u.natAbs →
      (heckeConeSum R (E u) u).coeff M = 0)
    (N : ℕ) (a b : ℤ)
    (ha : a ≤ -(2 * N + 3 * d.natAbs + 6 : ℤ))
    (hb : (2 * N + 3 * d.natAbs + 6 : ℤ) ≤ b) :
    (heckeSlicePS R E d).coeff N =
      ∑ u ∈ Finset.Icc a b, ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u).coeff N := by
  unfold heckeSlicePS
  rw [PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.Icc_subset_Icc ha hb) ?_
  intro u _ hnot
  rw [Finset.mem_Icc] at hnot
  exact coeff_negOnePow_mul_eq_zero (hvan u N (by omega))

private lemma coeff_mul_heckeSlicePS_eq_Icc {E : ℤ → ℤ → ℤ} {d : ℤ}
    (hvan : ∀ u : ℤ, ∀ M : ℕ, 2 * M + 3 * d.natAbs + 5 ≤ u.natAbs →
      (heckeConeSum R (E u) u).coeff M = 0)
    (g : R⟦X⟧) (N : ℕ) (a b : ℤ)
    (ha : a ≤ -(2 * N + 3 * d.natAbs + 6 : ℤ))
    (hb : (2 * N + 3 * d.natAbs + 6 : ℤ) ≤ b) :
    (g * heckeSlicePS R E d).coeff N =
      (∑ u ∈ Finset.Icc a b, g * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u)).coeff N := by
  rw [PowerSeries.coeff_mul, map_sum]
  trans (∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
    ∑ u ∈ Finset.Icc a b,
      g.coeff x.1 * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u).coeff x.2)
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
    rw [coeff_heckeSlicePS_eq_Icc hvan x.2 a b (by omega) (by omega), Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [PowerSeries.coeff_mul]

/-- Odd-involution cancellation over ANY `CommRing R` (no division by `2` required):
if `E (c - u) = E u` with `c` odd, then `∑_{u ∈ [c - M .. M]} (-1)^u X^{E u} = 0`. -/
private lemma sum_Icc_negOnePow_X_pow_eq_zero_of_odd_involution
    (E : ℤ → ℤ) (c : ℤ) (M : ℤ) (hc_odd : c % 2 = 1) (hM : c - M ≤ (c - 1) / 2)
    (hEsym : ∀ u, E (c - u) = E u) :
    ∑ u ∈ Finset.Icc (c - M) M, ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (E u).toNat) = 0 := by
  set h : ℤ := (c - 1) / 2
  have hc2 : c = 2 * h + 1 := by omega
  have hle : h ≤ M := by omega
  have hdisj : Disjoint (Finset.Icc (c - M) h) (Finset.Icc (h + 1) M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc (c - M) M = Finset.Icc (c - M) h ∪ Finset.Icc (h + 1) M := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hpair : ∑ u ∈ Finset.Icc (h + 1) M, ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (E u).toNat) =
      -(∑ u ∈ Finset.Icc (c - M) h, ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (E u).toNat)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun u _ ↦ c - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ _ u₂ _ h; omega
    · intro v hv; refine ⟨c - v, ?_, by ring⟩; rw [Finset.mem_Icc] at hv ⊢; omega
    · intro u _
      have hneg : ((c - u).negOnePow : R⟦X⟧) = -((u.negOnePow : R⟦X⟧)) := by
        have h1 : (c - u).negOnePow = -(u.negOnePow) := by
          have : c - u = (-u) + (2 * h + 1) := by omega
          rw [this, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_odd (2 * h + 1) ⟨h, rfl⟩]
          simp
        rw [h1, Units.val_neg, Int.cast_neg]
      rw [hEsym u, hneg, neg_mul, neg_neg]
  rw [hpair, add_neg_cancel]

/-- **Core `[y^d]` Slice Identity for Andrews–Hickerson Theorem 1.3**:
for EVERY `d : ℤ` and ANY commutative ring `R`,
$$\sum_{u \in \mathbb{Z}} (-1)^u \sum_{s \in \text{cone}(u)} X^{E_L(d, u, s)}
  = \sum_{u \in \mathbb{Z}} (-1)^u \sum_{s \in \text{cone}(u)} X^{E_R(d, u, s)}.$$
Proved purely algebraically via multiplication by the unit `1 - X^{|3d+1|}`, finite geometric
telescoping, odd-involution cancellation `u ↦ -1 - u` / `u ↦ -1 - 2d - u`, and even/odd reversal
`a ↦ d - a` / `a ↦ d - 1 - a`. -/
theorem hecke121_slice_eq (R : Type*) [CommRing R] (d : ℤ) :
    heckeSlicePS R (hecke121ExpL d) d = heckeSlicePS R (hecke121ExpR d) d := by
  set p : ℕ := (3 * d + 1).natAbs
  have hp_pos : 0 < p := by omega
  have h1Xp : (1 - (X : R⟦X⟧) ^ p).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.ne_of_gt hp_pos)]
  apply (isUnit_of_constantCoeff_eq_one h1Xp).mul_left_cancel
  ext N
  set M : ℕ := 2 * N + 5 * d.natAbs + 14
  -- Bound: every u with |u| ≥ 2 * N + 3 * |d| + 5 has coeff N = 0 for boundary & const exponents
  have hEL_b_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpL d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N = 0 := by
    intro u hu
    have hb := hecke121ExpL_boundary_bound d u; dsimp only at hb
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  have hER_b_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpR d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N = 0 := by
    intro u hu
    have hb := hecke121ExpR_boundary_bound d u; dsimp only at hb
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  have hEL_c_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    intro u hu
    have hc := hecke121ExpL_const_bound d u; dsimp only at hc
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  have hER_c_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    intro u hu
    have hc := hecke121ExpR_const_bound d u; dsimp only at hc
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  -- Step 1: express both sides as finite sums over Icc (-2*M) (2*M + 1)
  rw [coeff_mul_heckeSlicePS_eq_Icc (coeff_heckeConeSum_expL_eq_zero d) _ N
        (-(2 * M : ℤ)) (2 * M + 1 : ℤ) (by omega) (by omega),
      coeff_mul_heckeSlicePS_eq_Icc (coeff_heckeConeSum_expR_eq_zero d) _ N
        (-(2 * M : ℤ)) (2 * M + 1 : ℤ) (by omega) (by omega)]
  -- Helper: boundary-only sum equality (works identically for d ≥ 0 and d < 0!)
  have hbound_eq :
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N =
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N := by
    -- Split any sum over Icc (-2*M) (2*M + 1) into even (2a) and odd (2a + 1) for a ∈ Icc (-M) M
    have hsplit : ∀ (F : ℤ → R),
        ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ), F u =
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), F (2 * a) +
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), F (2 * a + 1) := by
      intro F
      rw [← Finset.sum_add_distrib]
      have hbi : ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ), F u =
          ∑ p ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ ({0, 1} : Finset ℤ), F (2 * p.1 + p.2) := by
        refine Finset.sum_bij (fun u _ ↦ (halfFloor u, u - 2 * halfFloor u)) ?_ ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_Icc] at hu
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          unfold halfFloor; omega
        · intro u₁ _ u₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2; omega
        · intro p hp
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp
          refine ⟨2 * p.1 + p.2, ?_, ?_⟩
          · rw [Finset.mem_Icc]; rcases hp.2 with h0 | h1 <;> omega
          · rcases hp.2 with h0 | h1
            · ext <;> simp [h0, halfFloor_two_mul]
            · ext <;> simp [h1, halfFloor_two_mul_add_one]
        · intro u _; ring_nf
      rw [hbi, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp
    simp only [map_sum]
    rw [hsplit, hsplit]
    congr 1
    · -- Even terms: a ↦ d - a matches E_L(d, 2a, sB) = E_R(d, 2(d-a), sB')
      have hshift_even :
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (((2 * a).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a) (if 0 ≤ d then halfFloor (2 * a) else halfFloor (2 * a) + 1)).toNat).coeff N =
          ∑ a ∈ Finset.Icc (d - M) (d + M),
            (((2 * a).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a) (if 0 ≤ d then halfFloor (2 * a) else halfFloor (2 * a) + 1)).toNat).coeff N := by
        have hsub1 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
        have hsub2 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (d - M) (d + M) := Finset.Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hsub1 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a) (by omega)),
            ← Finset.sum_subset hsub2 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a) (by omega))]
      rw [hshift_even]
      refine Finset.sum_bij (fun a _ ↦ d - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ _ a₂ _ h; omega
      · intro b hb; refine ⟨d - b, ?_, by ring⟩; rw [Finset.mem_Icc] at hb ⊢; omega
      · intro a _
        rw [halfFloor_two_mul, halfFloor_two_mul]
        have hpow1 : (2 * a).negOnePow = 1 := Int.negOnePow_even (2 * a) ⟨a, by ring⟩
        have hpow2 : (2 * (d - a)).negOnePow = 1 := Int.negOnePow_even (2 * (d - a)) ⟨d - a, by ring⟩
        rw [hpow1, hpow2]
        have hexp : hecke121ExpL d (2 * a) (if 0 ≤ d then a else a + 1) =
            hecke121ExpR d (2 * (d - a)) (if 0 ≤ d then d - a else d - a + 1) := by
          split_ifs
          · have h1 := two_mul_hecke121ExpL d (2 * a) a
            have h2 := two_mul_hecke121ExpR d (2 * (d - a)) (d - a)
            linarith
          · have h1 := two_mul_hecke121ExpL d (2 * a) (a + 1)
            have h2 := two_mul_hecke121ExpR d (2 * (d - a)) (d - a + 1)
            linarith
        rw [hexp]
    · -- Odd terms: a ↦ d - 1 - a matches E_L(d, 2a + 1, sB) = E_R(d, 2(d - 1 - a) + 1, sB')
      have hshift_odd :
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (((2 * a + 1).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a + 1)
                (if 0 ≤ d then halfFloor (2 * a + 1) else halfFloor (2 * a + 1) + 1)).toNat).coeff N =
          ∑ a ∈ Finset.Icc (d - 1 - M) (d - 1 + M),
            (((2 * a + 1).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a + 1)
                (if 0 ≤ d then halfFloor (2 * a + 1) else halfFloor (2 * a + 1) + 1)).toNat).coeff N := by
        have hsub1 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
        have hsub2 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (d - 1 - M) (d - 1 + M) := Finset.Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hsub1 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a + 1) (by omega)),
            ← Finset.sum_subset hsub2 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a + 1) (by omega))]
      rw [hshift_odd]
      refine Finset.sum_bij (fun a _ ↦ d - 1 - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ _ a₂ _ h; omega
      · intro b hb; refine ⟨d - 1 - b, ?_, by ring⟩; rw [Finset.mem_Icc] at hb ⊢; omega
      · intro a _
        rw [halfFloor_two_mul_add_one, halfFloor_two_mul_add_one]
        have hpow1 : (2 * a + 1).negOnePow = -1 := Int.negOnePow_odd (2 * a + 1) ⟨a, rfl⟩
        have hpow2 : (2 * (d - 1 - a) + 1).negOnePow = -1 :=
          Int.negOnePow_odd (2 * (d - 1 - a) + 1) ⟨d - 1 - a, rfl⟩
        rw [hpow1, hpow2]
        have hexp : hecke121ExpL d (2 * a + 1) (if 0 ≤ d then a else a + 1) =
            hecke121ExpR d (2 * (d - 1 - a) + 1) (if 0 ≤ d then d - 1 - a else d - 1 - a + 1) := by
          split_ifs
          · have h1 := two_mul_hecke121ExpL d (2 * a + 1) a
            have h2 := two_mul_hecke121ExpR d (2 * (d - 1 - a) + 1) (d - 1 - a)
            linarith
          · have h1 := two_mul_hecke121ExpL d (2 * a + 1) (a + 1)
            have h2 := two_mul_hecke121ExpR d (2 * (d - 1 - a) + 1) (d - 1 - a + 1)
            linarith
        rw [hexp]
  -- Helper: constant-s sums vanish on BOTH sides!
  have hconstL_zero :
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    rw [map_sum]
    have hshift :
        ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N =
        ∑ u ∈ Finset.Icc (-1 - (2 * M + 2 : ℤ)) (2 * M + 2 : ℤ),
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
      intro u _ hnot; rw [Finset.mem_Icc] at hnot; exact hEL_c_zero u (by omega)
    rw [hshift, ← map_sum,
      sum_Icc_negOnePow_X_pow_eq_zero_of_odd_involution
        (fun u ↦ hecke121ExpL d u (if 0 ≤ d then -1 else 0)) (-1) (2 * M + 2 : ℤ)
        (by decide) (by omega) (fun u ↦ by
          have h1 := two_mul_hecke121ExpL d (-1 - u) (if 0 ≤ d then -1 else 0)
          have h2 := two_mul_hecke121ExpL d u (if 0 ≤ d then -1 else 0)
          linarith),
      map_zero]
  have hconstR_zero :
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    rw [map_sum]
    set c : ℤ := -1 - 2 * d
    set K : ℤ := 2 * M + 2 * (d.natAbs : ℤ) + 2
    have hshift :
        ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N =
        ∑ u ∈ Finset.Icc (c - K) K,
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
      intro u _ hnot; rw [Finset.mem_Icc] at hnot; exact hER_c_zero u (by omega)
    rw [hshift, ← map_sum,
      sum_Icc_negOnePow_X_pow_eq_zero_of_odd_involution
        (fun u ↦ hecke121ExpR d u (if 0 ≤ d then -1 else 0)) c K
        (by omega) (by omega) (fun u ↦ by
          have h1 := two_mul_hecke121ExpR d (c - u) (if 0 ≤ d then -1 else 0)
          have h2 := two_mul_hecke121ExpR d u (if 0 ≤ d then -1 else 0)
          linarith),
      map_zero]
  -- Step 2: Telescope each cone sum and combine!
  by_cases hd : 0 ≤ d
  · have hp_eq : (p : ℤ) = 3 * d + 1 := by omega
    have hL_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpL d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u (halfFloor u)).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u (-1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_pos
        (fun s ↦ by have h1 := two_mul_hecke121ExpL d u (s - 1); have h2 := two_mul_hecke121ExpL d u s; linarith)
        (by have hc := hecke121ExpL_const_bound d u; dsimp only at hc; rw [ite_eq_left hd] at hc; exact hc.1)
        (by have hb := hecke121ExpL_boundary_bound d u; dsimp only at hb; rw [ite_eq_left hd] at hb; exact hb.1),
        mul_sub]
    have hR_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpR d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u (halfFloor u)).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u (-1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_pos
        (fun s ↦ by have h1 := two_mul_hecke121ExpR d u (s - 1); have h2 := two_mul_hecke121ExpR d u s; linarith)
        (by have hc := hecke121ExpR_const_bound d u; dsimp only at hc; rw [ite_eq_left hd] at hc; exact hc.1)
        (by have hb := hecke121ExpR_boundary_bound d u; dsimp only at hb; rw [ite_eq_left hd] at hb; exact hb.1),
        mul_sub]
    simp_rw [hL_tele, hR_tele, Finset.sum_sub_distrib, map_sub]
    simp only [ite_eq_left hd] at hbound_eq hconstL_zero hconstR_zero
    rw [hbound_eq, hconstL_zero, hconstR_zero]
  · have hp_eq : (p : ℤ) = -(3 * d + 1) := by omega
    have hL_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpL d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u 0).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u (halfFloor u + 1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_neg
        (fun s ↦ by have h1 := two_mul_hecke121ExpL d u (s + 1); have h2 := two_mul_hecke121ExpL d u s; linarith)
        (by have hc := hecke121ExpL_const_bound d u; dsimp only at hc; rw [ite_eq_right hd] at hc; exact hc.1)
        (by have hb := hecke121ExpL_boundary_bound d u; dsimp only at hb; rw [ite_eq_right hd] at hb; exact hb.1),
        mul_sub]
    have hR_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpR d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u 0).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u (halfFloor u + 1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_neg
        (fun s ↦ by have h1 := two_mul_hecke121ExpR d u (s + 1); have h2 := two_mul_hecke121ExpR d u s; linarith)
        (by have hc := hecke121ExpR_const_bound d u; dsimp only at hc; rw [ite_eq_right hd] at hc; exact hc.1)
        (by have hb := hecke121ExpR_boundary_bound d u; dsimp only at hb; rw [ite_eq_right hd] at hb; exact hb.1),
        mul_sub]
    simp_rw [hL_tele, hR_tele, Finset.sum_sub_distrib, map_sub]
    simp only [ite_eq_right hd] at hbound_eq hconstL_zero hconstR_zero
    rw [hbound_eq, hconstL_zero, hconstR_zero]

end HeckeToAppellLerch

end LostNotebook
