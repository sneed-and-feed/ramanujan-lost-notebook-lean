/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.HeckeBaileyPairs

/-!
# Bailey Base-Change (`q → q²`) & False Pentagonal Theta Series (Wave 3A, Slice 1 — Part 2)

This module proves the `q → q²` Bailey base-change engine, derives Slater's Bailey pair `B(1)`
relative to `(q², q²)`, and applies the 2-parameter Bailey Lemma (`bailey_lemma_two_param`)
to prove Ramanujan's iconic false pentagonal theta series `LN_p029_pt_02` over any commutative
ring `R`.

## Main results
* `LN_p029_pt_02`:
  `∑_{n ≥ 0} q^n (q; q²)_n / (-q; q)_{2n} = ∑_{n ≥ 0} (-1)^n (q^{n(3n+1)/2} + q^{(n+1)(3n+2)/2})`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook.Wave3.PartialThetaRF

open LostNotebook

section FalsePentagonalBailey

variable {R : Type*} [CommRing R]

private lemma tri_succ' (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  have h2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  omega

private lemma pent_comp' (n : ℕ) :
    (n + 1) * (3 * n + 2) / 2 = n * (3 * n + 1) / 2 + (2 * n + 1) := by
  have h1 : (n + 1) * (3 * n + 2) = n * (3 * n + 1) + 2 * (2 * n + 1) := by ring
  have h2 : 2 ∣ n * (3 * n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  omega

private lemma le_pent' (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have : 2 * (k + 1) ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
    omega

private lemma two_dvd_pent_minus' (n : ℕ) : 2 ∣ n * (3 * n - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
      have : 3 * (t + t + 1) - 1 = 2 * (3 * t + 1) := by omega
      rw [this]; ring
    · refine ⟨(t + 1) * (3 * (2 * t + 1 + 1) - 1), ?_⟩
      have : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [this]; ring

private lemma two_dvd_mul_pred' (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd

/-- Base-change kernel at `A = 0`:
`∑_{m=0}^N (-1)^m q^{m²} / ((q²; q²)_m (q; q)_{N-m}) = 1 / (q²; q²)_N`. -/
private lemma base_change_kernel_zero {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (-1 : R⟦X⟧) ^ m * q ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer q q (N - m)) 1 =
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N) 1 := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let e : ℕ → R⟦X⟧ := fun m ↦
    (-1 : R⟦X⟧) ^ m * q ^ (m * m) * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m) 1
  let f : ℕ → R⟦X⟧ := fun j ↦ PowerSeries.invOfUnit (qPochhammer q q j) 1
  let c : ℕ → R⟦X⟧ := fun n ↦ ∑ m ∈ Finset.range (n + 1), e m * f (n - m)
  let d : ℕ → R⟦X⟧ := fun n ↦ ∑ m ∈ Finset.range (n + 1), e m * (q ^ (n - m) * f (n - m))
  have hf_rec : ∀ j : ℕ, f (j + 1) - f j = q ^ (j + 1) * f (j + 1) := by
    intro j
    have hcc1 := constantCoeff_qPochhammer_eq_one (q := q) hq (j + 1)
    have hcc0 := constantCoeff_qPochhammer_eq_one (q := q) hq j
    apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
    have hp : qPochhammer q q (j + 1) = qPochhammer q q j * (1 - q ^ (j + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    dsimp only [f]
    rw [sub_mul, invOfUnit_mul_of_eq_one hcc1, mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one,
      hp, ← mul_assoc, invOfUnit_mul_of_eq_one hcc0, one_mul]
    ring
  have he_rec : ∀ m : ℕ, (1 - q ^ (2 * (m + 1))) * e (m + 1) = -q ^ (2 * m + 1) * e m := by
    intro m
    have hcc1 := constantCoeff_qPochhammer_eq_one (q := q ^ 2) hq2 (m + 1)
    have hcc0 := constantCoeff_qPochhammer_eq_one (q := q ^ 2) hq2 m
    apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
    have hp : qPochhammer (q ^ 2) (q ^ 2) (m + 1) =
        qPochhammer (q ^ 2) (q ^ 2) m * (1 - q ^ (2 * (m + 1))) := by
      rw [qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 2 * m = 2 * (m + 1) by omega]
    dsimp only [e]
    calc (1 - q ^ (2 * (m + 1))) *
          ((-1 : R⟦X⟧) ^ (m + 1) * q ^ ((m + 1) * (m + 1)) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (m + 1)) 1) *
          qPochhammer (q ^ 2) (q ^ 2) (m + 1)
        = (1 - q ^ (2 * (m + 1))) * (-1 : R⟦X⟧) ^ (m + 1) * q ^ ((m + 1) * (m + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (m + 1)) 1 *
              qPochhammer (q ^ 2) (q ^ 2) (m + 1)) := by ring
      _ = (1 - q ^ (2 * (m + 1))) * (-q ^ (2 * m + 1) * ((-1 : R⟦X⟧) ^ m * q ^ (m * m))) := by
            rw [invOfUnit_mul_of_eq_one hcc1, mul_one, pow_succ,
              show (m + 1) * (m + 1) = 2 * m + 1 + m * m by ring, pow_add]; ring
      _ = (-q ^ (2 * m + 1) * ((-1 : R⟦X⟧) ^ m * q ^ (m * m))) *
            (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m) 1 *
              qPochhammer (q ^ 2) (q ^ 2) m) * (1 - q ^ (2 * (m + 1))) := by
            rw [invOfUnit_mul_of_eq_one hcc0, mul_one]; ring
      _ = _ := by rw [hp]; ring
  have hc_sub : ∀ n : ℕ, c (n + 1) - c n = d (n + 1) := by
    intro n
    dsimp only [c, d]
    rw [Finset.sum_range_succ (fun m ↦ e m * f (n + 1 - m)),
      Finset.sum_range_succ (fun m ↦ e m * (q ^ (n + 1 - m) * f (n + 1 - m))),
      add_sub_right_comm, ← Finset.sum_sub_distrib, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show n + 1 - m = (n - m) + 1 by omega, ← mul_sub, hf_rec (n - m)]
  have hd_eq : ∀ n : ℕ, d (n + 1) = q ^ (2 * (n + 1)) * c (n + 1) := by
    intro n
    have h1 : d (n + 1) - ∑ m ∈ Finset.range (n + 2),
        q ^ (2 * m) * e m * (q ^ (n + 1 - m) * f (n + 1 - m)) =
        -(∑ k ∈ Finset.range (n + 1), q ^ (2 * k) * e k * (q ^ (n + 1 - k) * f (n - k))) := by
      dsimp only [d]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', pow_zero, one_mul, sub_self, add_zero,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hrec := he_rec k
      have hsub_e : e (k + 1) - q ^ (2 * (k + 1)) * e (k + 1) = -q ^ (2 * k + 1) * e k := by
        linear_combination hrec
      have hqexp : q ^ (2 * k + 1) * q ^ (n + 1 - (k + 1)) = q ^ (2 * k) * q ^ (n + 1 - k) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hsub_idx : n + 1 - (k + 1) = n - k := by omega
      rw [← sub_mul, hsub_e, hsub_idx]
      calc -q ^ (2 * k + 1) * e k * (q ^ (n - k) * f (n - k))
          = -(e k * f (n - k) * (q ^ (2 * k + 1) * q ^ (n - k))) := by ring
        _ = -(e k * f (n - k) * (q ^ (2 * k) * q ^ (n + 1 - k))) := by
              rw [← hsub_idx, hqexp]
        _ = -(q ^ (2 * k) * e k * (q ^ (n + 1 - k) * f (n - k))) := by ring
    have h2 : (∑ m ∈ Finset.range (n + 2),
          q ^ (2 * m) * e m * (q ^ (n + 1 - m) * f (n + 1 - m))) -
        (∑ k ∈ Finset.range (n + 1), q ^ (2 * k) * e k * (q ^ (n + 1 - k) * f (n - k))) =
        q ^ (2 * (n + 1)) * c (n + 1) := by
      dsimp only [c]
      rw [Finset.mul_sum, Finset.sum_range_succ (fun m ↦ q ^ (2 * m) * e m * (q ^ (n + 1 - m) * f (n + 1 - m))),
        Finset.sum_range_succ (fun m ↦ q ^ (2 * (n + 1)) * (e m * f (n + 1 - m))),
        add_sub_right_comm, ← Finset.sum_sub_distrib, Nat.sub_self, pow_zero, one_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show n + 1 - k = (n - k) + 1 by omega]
        calc q ^ (2 * k) * e k * (q ^ (n - k + 1) * f (n - k + 1)) -
              q ^ (2 * k) * e k * (q ^ (n - k + 1) * f (n - k))
            = q ^ (2 * k) * e k * q ^ (n - k + 1) * (f (n - k + 1) - f (n - k)) := by ring
          _ = q ^ (2 * k) * e k * q ^ (n - k + 1) * (q ^ (n - k + 1) * f (n - k + 1)) := by
                rw [hf_rec (n - k)]
          _ = (q ^ (2 * k) * q ^ (n - k + 1) * q ^ (n - k + 1)) * (e k * f (n - k + 1)) := by ring
          _ = q ^ (2 * (n + 1)) * (e k * f (n - k + 1)) := by
                rw [← pow_add, ← pow_add, show 2 * k + (n - k + 1) + (n - k + 1) = 2 * (n + 1) by omega]
      · ring
    linear_combination h1 + h2
  have hc_eq : ∀ n : ℕ, c n = PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 := by
    intro n
    induction n with
    | zero => simp [c, e, f, invOfUnit_one_eq_one]
    | succ n ih =>
      have h1q : (1 - q ^ (2 * (n + 1))).constantCoeff = 1 := by
        simp [map_pow, zero_pow (by omega : 2 * (n + 1) ≠ 0), hq]
      have hrec : (1 - q ^ (2 * (n + 1))) * c (n + 1) = c n := by
        linear_combination hc_sub n + hd_eq n
      apply (isUnit_of_constantCoeff_eq_one h1q).mul_left_cancel
      rw [hrec, ih]
      have hcc1 := constantCoeff_qPochhammer_eq_one (q := q ^ 2) hq2 (n + 1)
      have hcc0 := constantCoeff_qPochhammer_eq_one (q := q ^ 2) hq2 n
      apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
      have hp : qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
          qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * (n + 1))) := by
        rw [qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 2 * n = 2 * (n + 1) by omega]
      rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one, hp, ← mul_assoc,
        invOfUnit_mul_of_eq_one hcc0, one_mul]
  rw [← hc_eq N]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [e, f]
  rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 m)
    (constantCoeff_qPochhammer_eq_one hq (N - m))]
  ring

/-- General base-change kernel (`q → q²`):
for `A.constantCoeff = 0`, `q.constantCoeff = 0`, and any `N : ℕ`,
`∑_{j=0}^N (-1)^{N-j} q^{(N-j)²} / ((q²; q²)_{N-j} (q; q)_j (A; q)_j)
  = (-A q^N; q)_N / ((q²; q²)_N (A; q)_N)`. -/
private lemma base_change_kernel {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∀ A : R⟦X⟧, A.constantCoeff = 0 →
      ∑ j ∈ Finset.range (N + 1),
          (-1 : R⟦X⟧) ^ (N - j) * q ^ ((N - j) * (N - j)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N - j) * qPochhammer q q j * qPochhammer A q j) 1 =
        qPochhammer (-A * q ^ N) q N *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer A q N) 1 := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let K : ℕ → R⟦X⟧ → R⟦X⟧ := fun n A ↦
    ∑ j ∈ Finset.range (n + 1),
      (-1 : R⟦X⟧) ^ (n - j) * q ^ ((n - j) * (n - j)) *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - j) * qPochhammer q q j * qPochhammer A q j) 1
  let RHS : ℕ → R⟦X⟧ → R⟦X⟧ := fun n A ↦
    qPochhammer (-A * q ^ n) q n *
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer A q n) 1
  change ∀ A, A.constantCoeff = 0 → K N A = RHS N A
  induction N with
  | zero =>
    intro A _
    simp [K, RHS, invOfUnit_one_eq_one]
  | succ N ih =>
    have hK_rec : ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        (1 - A) * (1 - A * q) * (K (N + 1) A - K (N + 1) (A * q)) = A * K N (A * q ^ 2) := by
      intro A hA
      have hAq : (A * q).constantCoeff = 0 := by simp [hA]
      have hAq2 : (A * q ^ 2).constantCoeff = 0 := by simp [hA]
      dsimp only [K]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.sub_zero, qPochhammer_zero, mul_one, sub_self, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : N + 1 - (k + 1) = N - k := by omega
      rw [hsub]
      have hcc_q : (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one hA]
      have hcc_Aq : (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer (A * q) q (k + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one hAq]
      have hcc_D : (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one hA]
      have hcc_R : (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
          qPochhammer (A * q ^ 2) q k).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one hAq2]
      apply (isUnit_of_constantCoeff_eq_one hcc_D).mul_right_cancel
      have hD1 : qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) * qPochhammer A q (k + 1)) *
            (1 - A * q ^ (k + 1)) := by
        rw [qPochhammer_succ A q (k + 1)]; ring
      have hD2 : qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
            qPochhammer (A * q) q (k + 1)) * (1 - A) := by
        rw [qPochhammer_succ' A q (k + 1)]; ring
      have hD3 : qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
          qPochhammer A q (k + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
            qPochhammer (A * q ^ 2) q k) * ((1 - q ^ (k + 1)) * (1 - A) * (1 - A * q)) := by
        rw [qPochhammer_succ q q k, ← pow_succ', qPochhammer_succ' A q (k + 1),
          qPochhammer_succ' (A * q) q k, show A * q * q = A * q ^ 2 by ring]
        ring
      rw [mul_sub, sub_mul]
      have hL1 : (1 - A) * (1 - A * q) *
            ((-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
                  qPochhammer A q (k + 1)) 1) *
            (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
              qPochhammer A q (k + 2)) =
          (1 - A) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
            (1 - A * q ^ (k + 1)) := by
        rw [hD1]
        calc _ = (1 - A) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
                (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
                    qPochhammer A q (k + 1)) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
                    qPochhammer A q (k + 1))) * (1 - A * q ^ (k + 1)) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_q, mul_one]
      have hL2 : (1 - A) * (1 - A * q) *
            ((-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
                  qPochhammer (A * q) q (k + 1)) 1) *
            (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
              qPochhammer A q (k + 2)) =
          (1 - A) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) * (1 - A) := by
        rw [hD2]
        calc _ = (1 - A) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
                (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
                    qPochhammer (A * q) q (k + 1)) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
                    qPochhammer (A * q) q (k + 1))) * (1 - A) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_Aq, mul_one]
      have hR : A * ((-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
                  qPochhammer (A * q ^ 2) q k) 1) *
            (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q (k + 1) *
              qPochhammer A q (k + 2)) =
          A * (-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
            ((1 - q ^ (k + 1)) * (1 - A) * (1 - A * q)) := by
        rw [hD3]
        calc _ = A * (-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
                (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
                    qPochhammer (A * q ^ 2) q k) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
                    qPochhammer (A * q ^ 2) q k)) *
                ((1 - q ^ (k + 1)) * (1 - A) * (1 - A * q)) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_R, mul_one]
      rw [hL1, hL2, hR]
      ring
    have hR_rec : ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        (1 - A) * (1 - A * q) * (RHS (N + 1) A - RHS (N + 1) (A * q)) = A * RHS N (A * q ^ 2) := by
      intro A hA
      have hAq : (A * q).constantCoeff = 0 := by simp [hA]
      have hAq2 : (A * q ^ 2).constantCoeff = 0 := by simp [hA]
      dsimp only [RHS]
      have hcc_1 : (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hA]
      have hcc_2 : (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hAq]
      have hcc_3 : (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q ^ 2) q N).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hAq2]
      have hcc_D : (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hA]
      apply (isUnit_of_constantCoeff_eq_one hcc_D).mul_right_cancel
      have hD1 : qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 1)) * (1 - A * q ^ (N + 1)) := by
        rw [qPochhammer_succ A q (N + 1)]; ring
      have hD2 : qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)) * (1 - A) := by
        rw [qPochhammer_succ' A q (N + 1)]; ring
      have hD3 : qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2) =
          (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q ^ 2) q N) *
            ((1 - q ^ (2 * (N + 1))) * (1 - A) * (1 - A * q)) := by
        rw [qPochhammer_succ (q ^ 2) (q ^ 2) N, ← pow_mul, ← pow_add,
          show 2 + 2 * N = 2 * (N + 1) by omega,
          qPochhammer_succ' A q (N + 1), qPochhammer_succ' (A * q) q N,
          show A * q * q = A * q ^ 2 by ring]
        ring
      have hnum1 : qPochhammer (-A * q ^ (N + 1)) q (N + 1) =
          (1 + A * q ^ (N + 1)) * qPochhammer (-(A * q ^ 2) * q ^ N) q N := by
        rw [qPochhammer_succ', neg_mul, sub_neg_eq_add]
        congr 2; rw [pow_succ', pow_succ']; ring
      have hnum2 : qPochhammer (-(A * q) * q ^ (N + 1)) q (N + 1) =
          qPochhammer (-(A * q ^ 2) * q ^ N) q N * (1 + A * q ^ (2 * (N + 1))) := by
        rw [qPochhammer_succ, show -(A * q) * q ^ (N + 1) = -(A * q ^ 2) * q ^ N by
          rw [pow_succ', pow_succ']; ring]
        congr 1
        rw [show -(A * q ^ 2) * q ^ N * q ^ N = -(A * q ^ (2 * (N + 1))) by
          rw [show 2 * (N + 1) = 2 + N + N by omega, pow_add, pow_add]; ring, sub_neg_eq_add]
      rw [mul_sub, sub_mul]
      have hL1 : (1 - A) * (1 - A * q) *
            (qPochhammer (-A * q ^ (N + 1)) q (N + 1) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 1)) 1) *
            (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2)) =
          (1 - A) * (1 - A * q) * qPochhammer (-(A * q ^ 2) * q ^ N) q N *
            ((1 + A * q ^ (N + 1)) * (1 - A * q ^ (N + 1))) := by
        rw [hD1, hnum1]
        calc _ = (1 - A) * (1 - A * q) * qPochhammer (-(A * q ^ 2) * q ^ N) q N *
                (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 1)) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 1))) *
                ((1 + A * q ^ (N + 1)) * (1 - A * q ^ (N + 1))) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_1, mul_one]
      have hL2 : (1 - A) * (1 - A * q) *
            (qPochhammer (-(A * q) * q ^ (N + 1)) q (N + 1) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)) 1) *
            (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2)) =
          (1 - A) * (1 - A * q) * qPochhammer (-(A * q ^ 2) * q ^ N) q N *
            ((1 - A) * (1 + A * q ^ (2 * (N + 1)))) := by
        rw [hD2, hnum2]
        calc _ = (1 - A) * (1 - A * q) * qPochhammer (-(A * q ^ 2) * q ^ N) q N *
                (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1))) *
                ((1 - A) * (1 + A * q ^ (2 * (N + 1)))) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_2, mul_one]
      have hR : A * (qPochhammer (-(A * q ^ 2) * q ^ N) q N *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q ^ 2) q N) 1) *
            (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer A q (N + 2)) =
          (1 - A) * (1 - A * q) * qPochhammer (-(A * q ^ 2) * q ^ N) q N *
            (A * (1 - q ^ (2 * (N + 1)))) := by
        rw [hD3]
        calc _ = (1 - A) * (1 - A * q) * qPochhammer (-(A * q ^ 2) * q ^ N) q N *
                (PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q ^ 2) q N) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q ^ 2) q N)) *
                (A * (1 - q ^ (2 * (N + 1)))) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_3, mul_one]
      rw [hL1, hL2, hR]
      have hqsq : (q ^ (N + 1)) ^ 2 = q ^ (2 * (N + 1)) := by rw [← pow_mul, mul_comm]
      linear_combination
        -((1 - A) * (1 - A * q) * qPochhammer (-(A * q ^ 2) * q ^ N) q N * A ^ 2) * hqsq
    have hshift : ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        K (N + 1) A - RHS (N + 1) A = K (N + 1) (A * q) - RHS (N + 1) (A * q) := by
      intro A hA
      have h1 : (1 - A) * (1 - A * q) *
          ((K (N + 1) A - RHS (N + 1) A) - (K (N + 1) (A * q) - RHS (N + 1) (A * q))) = 0 := by
        have hK := hK_rec A hA
        have hR := hR_rec A hA
        have hIH := ih (A * q ^ 2) (by simp [hA])
        linear_combination hK - hR + A * hIH
      have hu : IsUnit ((1 - A) * (1 - A * q)) :=
        isUnit_of_constantCoeff_eq_one (by simp [hA])
      exact sub_eq_zero.mp (hu.mul_left_cancel (by rw [h1, mul_zero]))
    have hiter : ∀ m : ℕ, ∀ A : R⟦X⟧, A.constantCoeff = 0 →
        K (N + 1) A - RHS (N + 1) A = K (N + 1) (A * q ^ m) - RHS (N + 1) (A * q ^ m) := by
      intro m
      induction m with
      | zero => intro A _; simp
      | succ m ihm =>
        intro A hA
        rw [hshift A hA, ihm (A * q) (by simp [hA]), mul_assoc, ← pow_succ']
    have hzero : K (N + 1) 0 = RHS (N + 1) 0 := by
      dsimp only [K, RHS]
      simp only [neg_zero, zero_mul, qPochhammer_zero_left, mul_one, one_mul]
      rw [← Finset.sum_range_reflect]
      simp only [Nat.add_sub_cancel]
      have hcongr : ∑ x ∈ Finset.range (N + 1 + 1),
            (-1 : R⟦X⟧) ^ (N + 1 - (N + 1 - x)) *
              q ^ ((N + 1 - (N + 1 - x)) * (N + 1 - (N + 1 - x))) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - (N + 1 - x)) *
                  qPochhammer q q (N + 1 - x)) 1 =
          ∑ x ∈ Finset.range (N + 1 + 1),
            (-1 : R⟦X⟧) ^ x * q ^ (x * x) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) x * qPochhammer q q (N + 1 - x)) 1 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hle : x ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        rw [Nat.sub_sub_self hle]
      rw [hcongr]
      exact base_change_kernel_zero hq (N + 1)
    intro A hA
    ext d
    have hcoeff_eq : ∀ (n : ℕ) (B : R⟦X⟧), (∀ j ≤ d, B.coeff j = 0) →
        ∀ j ≤ d, (qPochhammer B q n).coeff j = (1 : R⟦X⟧).coeff j := by
      intro n B hB
      induction n with
      | zero => intro j _; simp
      | succ n ihn =>
        intro j hj
        rw [qPochhammer_succ]
        have h1 : ∀ t ≤ j, (1 - B * q ^ n).coeff t = (1 : R⟦X⟧).coeff t := by
          intro t ht
          rw [map_sub, sub_eq_self, mul_comm]
          exact coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hB s (by omega)
        simpa using coeff_mul_eq_of_forall_coeff_eq (fun t ht ↦ ihn t (by omega)) h1
    have hinv_eq : ∀ {u v : R⟦X⟧}, u.constantCoeff = 1 → v.constantCoeff = 1 →
        (∀ j ≤ d, u.coeff j = v.coeff j) →
        ∀ j ≤ d, (PowerSeries.invOfUnit u 1).coeff j = (PowerSeries.invOfUnit v 1).coeff j := by
      intro u v hu hv huv
      have hdiff : ∀ j ≤ d, (PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1).coeff j = 0 := by
        intro j hj
        have hrel : PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1 =
            PowerSeries.invOfUnit u 1 * (PowerSeries.invOfUnit v 1 * (v - u)) := by
          have h1 := invOfUnit_mul_of_eq_one hu
          have h2 := invOfUnit_mul_of_eq_one hv
          calc PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1
              = PowerSeries.invOfUnit u 1 * (PowerSeries.invOfUnit v 1 * v) -
                  PowerSeries.invOfUnit v 1 * (PowerSeries.invOfUnit u 1 * u) := by
                  rw [h1, h2, mul_one, mul_one]
            _ = _ := by ring
        rw [hrel]
        refine coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ ?_
        refine coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ ?_
        rw [map_sub, huv s (by omega), sub_self]
      intro j hj
      exact sub_eq_zero.mp (by rw [← map_sub, hdiff j hj])
    have hB0 : ∀ j ≤ d, (A * q ^ (d + 1)).coeff j = 0 :=
      fun j hj ↦ coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hBneg : ∀ j ≤ d, (-(A * q ^ (d + 1)) * q ^ (N + 1)).coeff j = 0 := by
      intro j hj
      rw [show -(A * q ^ (d + 1)) * q ^ (N + 1) = (-A * q ^ (N + 1)) * q ^ (d + 1) by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hK_eq : (K (N + 1) (A * q ^ (d + 1))).coeff d = (K (N + 1) 0).coeff d := by
      dsimp only [K]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun t ht ↦ ?_
      refine hinv_eq (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
            constantCoeff_qPochhammer_eq_one (by simp [hA] : (A * q ^ (d + 1)).constantCoeff = 0)])
        (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq])
        (fun s hs ↦ ?_) t ht
      rw [qPochhammer_zero_left]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
        (fun r hr ↦ hcoeff_eq j (A * q ^ (d + 1)) hB0 r (by omega))
    have hR_eq : (RHS (N + 1) (A * q ^ (d + 1))).coeff d = (RHS (N + 1) 0).coeff d := by
      dsimp only [RHS]
      rw [neg_zero, zero_mul, qPochhammer_zero_left]
      refine coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ hcoeff_eq (N + 1) (-(A * q ^ (d + 1)) * q ^ (N + 1)) hBneg t ht) fun t ht ↦ ?_
      refine hinv_eq (by simp [constantCoeff_qPochhammer_eq_one hq2,
            constantCoeff_qPochhammer_eq_one (by simp [hA] : (A * q ^ (d + 1)).constantCoeff = 0)])
        (by simp [constantCoeff_qPochhammer_eq_one hq2]) (fun s hs ↦ ?_) t ht
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl)
        (fun r hr ↦ hcoeff_eq (N + 1) (A * q ^ (d + 1)) hB0 r (by omega))
    have hd_zero : (K (N + 1) A - RHS (N + 1) A).coeff d = 0 := by
      rw [hiter (d + 1) A hA, map_sub, hK_eq, hR_eq, hzero, sub_self]
    exact sub_eq_zero.mp (by rw [← map_sub, hd_zero])

/-- **Base-Change Lemma (`q → q²`) for Bailey Pairs Relative to `a = 1`**:
if `(α, β)` is a Bailey pair relative to `(1, q)`, then `(α, β')` with
`β'_n = (1 / (-q; q)_{2n}) * ∑_{k=0}^n (-1)^{n-k} q^{(n-k)²} / (q²; q²)_{n-k} * β_k`
is a Bailey pair relative to `(1, q²)`. -/
private lemma bailey_base_change_one {q : R⟦X⟧} (hq : q.constantCoeff = 0)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair 1 q α β) :
    IsBaileyPair 1 (q ^ 2) α
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 * β k) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  intro n
  dsimp only
  simp only [one_mul]
  have hsub : ∑ k ∈ Finset.range (n + 1),
      (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
                qPochhammer q q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), one_mul]
      have hinv : PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer q q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 _)
          (by simp [constantCoeff_qPochhammer_eq_one hq])]
        congr 1; ring
      rw [← hinv]; ring
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilter : ∑ k ∈ Finset.range (n + 1),
      (if r ≤ k then
        α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer q q (k + r)) 1)
      else 0) =
      ∑ k ∈ Finset.Ico r (n + 1),
        α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer q q (k + r)) 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hqr : (q ^ (2 * r + 1)).constantCoeff = 0 := by
    simp [map_pow, zero_pow (by omega : 2 * r + 1 ≠ 0), hq]
  have hreindex : ∑ j ∈ Finset.range (n - r + 1),
      α r * ((-1 : R⟦X⟧) ^ (n - (r + j)) * q ^ ((n - (r + j)) * (n - (r + j))) *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - (r + j)) * qPochhammer q q (r + j - r) *
            qPochhammer q q (r + j + r)) 1) =
      (α r * PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1) *
        ∑ j ∈ Finset.range (n - r + 1),
          (-1 : R⟦X⟧) ^ (n - r - j) * q ^ ((n - r - j) * (n - r - j)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
                qPochhammer (q ^ (2 * r + 1)) q j) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : n - (r + j) = n - r - j := by omega
    have h2 : r + j - r = j := by omega
    have h3 : r + j + r = 2 * r + j := by omega
    have hpoch : qPochhammer q q (2 * r + j) =
        qPochhammer q q (2 * r) * qPochhammer (q ^ (2 * r + 1)) q j := by
      rw [qPochhammer_add, ← pow_succ']
    have hinv : PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
            qPochhammer (q ^ (2 * r + 1)) q j) 1 =
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
            qPochhammer q q (2 * r + j)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one hqr])]
      congr 1; rw [hpoch]; ring
    rw [h1, h2, h3]
    calc α r * ((-1 : R⟦X⟧) ^ (n - r - j) * q ^ ((n - r - j) * (n - r - j)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
              qPochhammer q q (2 * r + j)) 1)
        = α r * ((-1 : R⟦X⟧) ^ (n - r - j) * q ^ ((n - r - j) * (n - r - j))) *
            (PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (n - r - j) * qPochhammer q q j *
                  qPochhammer (q ^ (2 * r + 1)) q j) 1) := by rw [hinv]; ring
      _ = _ := by ring
  rw [hreindex, base_change_kernel hq (n - r) (q ^ (2 * r + 1)) hqr]
  have hcc_neg : (qPochhammer (-q) q (2 * n)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * n)
  have hcc_2r : (qPochhammer q q (2 * r)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one hq (2 * r)
  have hcc_mid : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
      qPochhammer (q ^ (2 * r + 1)) q (n - r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hqr]
  have hcc_out : (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
      qPochhammer (q ^ 2) (q ^ 2) (n + r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq2]
  have hident : qPochhammer (-q) q (2 * n) * qPochhammer q q (2 * r) *
      (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r)) =
      qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) *
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r)) := by
    have hq_nr : qPochhammer q q (2 * r) * qPochhammer (q ^ (2 * r + 1)) q (n - r) =
        qPochhammer q q (n + r) := by
      rw [show n + r = 2 * r + (n - r) by omega, qPochhammer_add, ← pow_succ']
    have hneg_2n : qPochhammer (-q) q (2 * n) =
        qPochhammer (-q) q (n + r) * qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) := by
      rw [show 2 * n = (n + r) + (n - r) by omega, qPochhammer_add]
      congr 2
      rw [neg_mul, neg_mul, ← pow_succ', ← pow_add, show 2 * r + 1 + (n - r) = n + r + 1 by omega]
    have hpair_sq : qPochhammer q q (n + r) * qPochhammer (-q) q (n + r) =
        qPochhammer (q ^ 2) (q ^ 2) (n + r) := qPochhammer_neg_mul q q (n + r)
    calc qPochhammer (-q) q (2 * n) * qPochhammer q q (2 * r) *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r))
        = qPochhammer (-q) q (2 * n) *
            (qPochhammer q q (2 * r) * qPochhammer (q ^ (2 * r + 1)) q (n - r)) *
            qPochhammer (q ^ 2) (q ^ 2) (n - r) := by ring
      _ = qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) *
            (qPochhammer q q (n + r) * qPochhammer (-q) q (n + r)) *
            qPochhammer (q ^ 2) (q ^ 2) (n - r) := by rw [hq_nr, hneg_2n]; ring
      _ = _ := by rw [hpair_sq]; ring
  have hcc_prod : (qPochhammer (-q) q (2 * n) * qPochhammer q q (2 * r) *
      (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r))).constantCoeff = 1 := by
    simp [hcc_neg, hcc_2r, hcc_mid]
  apply (isUnit_of_constantCoeff_eq_one hcc_prod).mul_right_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc_out).mul_right_cancel
  calc PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1 *
        (α r * PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
          (qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
                qPochhammer (q ^ (2 * r + 1)) q (n - r)) 1)) *
        (qPochhammer (-q) q (2 * n) * qPochhammer q q (2 * r) *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r))) *
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r))
      = α r * qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r)) *
          (PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1 * qPochhammer (-q) q (2 * n)) *
          (PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 * qPochhammer q q (2 * r)) *
          (PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r)) 1 *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r))) := by ring
    _ = α r * (qPochhammer (-(q ^ (2 * r + 1)) * q ^ (n - r)) q (n - r) *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r))) := by
          rw [invOfUnit_mul_of_eq_one hcc_neg, invOfUnit_mul_of_eq_one hcc_2r,
            invOfUnit_mul_of_eq_one hcc_mid]; ring
    _ = α r *
          (PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r)) 1 *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r))) *
          (qPochhammer (-q) q (2 * n) * qPochhammer q q (2 * r) *
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ (2 * r + 1)) q (n - r))) := by
          rw [invOfUnit_mul_of_eq_one hcc_out, mul_one, hident]
    _ = _ := by ring

/-- **Unit Bailey Pair relative to `(1, q)`**:
`α₀(0) = 1`, `α₀(r) = (-1)^r q^{r(r-1)/2} (1 + q^r)` for `r ≥ 1`, and `β₀(n) = δ_{n, 0}`. -/
private lemma baileyPair_unit_one {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair 1 q
      (fun r ↦ if r = 0 then 1 else (-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 + q ^ r))
      (fun n ↦ if n = 0 then 1 else 0) := by
  intro n
  cases n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]
    have h1qn : (1 - q ^ (n + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero n), hq]
    apply (isUnit_of_constantCoeff_eq_one h1qn).mul_left_cancel
    rw [mul_zero, Finset.mul_sum, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.sub_zero, add_zero, one_mul, Nat.succ_ne_zero]
    let W : ℕ → R⟦X⟧ := fun r ↦
      if r ≤ n then
        (-1 : R⟦X⟧) ^ r * q ^ (r * (r + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + 1 + r)) 1
      else 0
    have hW0 : (1 - q ^ (n + 1)) *
        PowerSeries.invOfUnit (qPochhammer q q (n + 1) * qPochhammer q q (n + 1)) 1 = W 0 := by
      dsimp only [W]
      rw [ite_eq_left (Nat.zero_le n), pow_zero, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one,
        one_mul, Nat.sub_zero, add_zero]
      have hcc1 : (qPochhammer q q (n + 1) * qPochhammer q q (n + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      have hcc0 : (qPochhammer q q n * qPochhammer q q (n + 1)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
      have hp : qPochhammer q q (n + 1) * qPochhammer q q (n + 1) =
          (qPochhammer q q n * qPochhammer q q (n + 1)) * (1 - q ^ (n + 1)) := by
        rw [qPochhammer_succ q q n, ← pow_succ']; ring
      rw [mul_assoc, invOfUnit_mul_of_eq_one hcc1, mul_one, hp, ← mul_assoc,
        invOfUnit_mul_of_eq_one hcc0, one_mul]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        (1 - q ^ (n + 1)) *
          ((-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 1 - 1) / 2) * (1 + q ^ (k + 1)) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n + 1 - (k + 1)) * qPochhammer q q (n + 1 + (k + 1))) 1) =
          W (k + 1) - W k := by
      intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [W]
      rw [ite_eq_left hkle]
      have hcc_D : (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      have hcc_k : (qPochhammer q q (n - k) * qPochhammer q q (n + 1 + k)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      apply (isUnit_of_constantCoeff_eq_one hcc_D).mul_right_cancel
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hadd1 : n + 1 + (k + 1) = n + 2 + k := by omega
      have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k + 1) / 2 := by
        simp [mul_comm]
      rw [hsub1, hadd1, htri]
      have hLHS : (1 - q ^ (n + 1)) *
            ((-1 : R⟦X⟧) ^ (k + 1) * q ^ (k * (k + 1) / 2) * (1 + q ^ (k + 1)) *
              PowerSeries.invOfUnit (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k)) 1) *
            (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k)) =
          (1 - q ^ (n + 1)) * ((-1 : R⟦X⟧) ^ (k + 1) * q ^ (k * (k + 1) / 2) * (1 + q ^ (k + 1))) := by
        calc _ = (1 - q ^ (n + 1)) *
                ((-1 : R⟦X⟧) ^ (k + 1) * q ^ (k * (k + 1) / 2) * (1 + q ^ (k + 1))) *
                (PowerSeries.invOfUnit (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k)) 1 *
                  (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k))) := by ring
          _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_D, mul_one]
      rw [hLHS]
      conv_rhs => rw [sub_mul]
      have hp_k : qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k) =
          (qPochhammer q q (n - k) * qPochhammer q q (n + 1 + k)) * (1 - q ^ (n + 2 + k)) := by
        rw [show n + 2 + k = (n + 1 + k) + 1 by omega, qPochhammer_succ, ← pow_succ']; ring
      have hWk : (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (n - k) * qPochhammer q q (n + 1 + k)) 1 *
            (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k)) =
          (-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2) * (1 - q ^ (n + 2 + k)) := by
        rw [hp_k, ← mul_assoc, mul_assoc _ (PowerSeries.invOfUnit _ 1),
          invOfUnit_mul_of_eq_one hcc_k, mul_one]
      rw [hWk]
      by_cases hlt : k + 1 ≤ n
      · rw [ite_eq_left hlt]
        have hcc_k1 : (qPochhammer q q (n - (k + 1)) * qPochhammer q q (n + 2 + k)).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq]
        have hp_k1 : qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k) =
            (qPochhammer q q (n - (k + 1)) * qPochhammer q q (n + 2 + k)) * (1 - q ^ (n - k)) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, qPochhammer_succ, ← pow_succ']; ring
        have hWk1 : (-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer q q (n - (k + 1)) * qPochhammer q q (n + 2 + k)) 1 *
              (qPochhammer q q (n - k) * qPochhammer q q (n + 2 + k)) =
            (-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2) * (1 - q ^ (n - k)) := by
          rw [hp_k1]
          calc _ = (-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * (k + 1 + 1) / 2) *
                  (PowerSeries.invOfUnit (qPochhammer q q (n - (k + 1)) * qPochhammer q q (n + 2 + k)) 1 *
                    (qPochhammer q q (n - (k + 1)) * qPochhammer q q (n + 2 + k))) * (1 - q ^ (n - k)) := by ring
            _ = _ := by rw [invOfUnit_mul_of_eq_one hcc_k1, mul_one]
        rw [hWk1, tri_succ', pow_add, pow_succ]
        have he1 : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        have he2 : q ^ (n + 1) * q ^ (k + 1) = q ^ (n + 2 + k) := by
          rw [← pow_add, show n + 1 + (k + 1) = n + 2 + k by omega]
        linear_combination
          ((-1 : R⟦X⟧) ^ k * q ^ (k * (k + 1) / 2)) * (-he1 - he2)
      · have hkn : k = n := by omega
        subst k
        rw [ite_eq_right (by omega), zero_mul, zero_sub, pow_succ]
        have he2 : q ^ (n + 1) * q ^ (n + 1) = q ^ (n + 2 + n) := by
          rw [← pow_add, show n + 1 + (n + 1) = n + 2 + n by omega]
        linear_combination -((-1 : R⟦X⟧) ^ n * q ^ (n * (n + 1) / 2)) * he2
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub, hW0]
    have hWn : W (n + 1) = 0 := by dsimp only [W]; rw [ite_eq_right (by omega)]
    rw [hWn]
    ring

/-- **Slater Pair `B(1)` relative to `(q², q²)`**:
`α_r = (-1)^r q^{r(3r-1)/2} (1 - q^{4r+2}) / (1 - q²)`, `β_n = 1 / ((q²; q²)_n (-q; q)_{2n})`. -/
private lemma baileyPair_B1_aq2 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    IsBaileyPair (q ^ 2) (q ^ 2)
      (fun r ↦ (1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
        ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2)))
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hA1_raw := bailey_lemma_weak (a := (1 : R⟦X⟧)) hq (baileyPair_unit_one hq)
  let αA1 : ℕ → R⟦X⟧ := fun r ↦
    if r = 0 then 1
    else (-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ r)
  have hA1 : IsBaileyPair 1 q αA1 (fun n ↦ PowerSeries.invOfUnit (qPochhammer q q n) 1) := by
    refine (hA1_raw.congr_alpha fun r ↦ ?_).congr_beta fun n ↦ ?_
    · dsimp only [αA1]
      split_ifs with hr
      · subst hr; simp
      · have hexp : r * r + r * (r - 1) / 2 = r * (3 * r - 1) / 2 := by
          have h1 := two_dvd_mul_pred' r
          have h2 := two_dvd_pent_minus' r
          have h3 : 2 * (r * r) + r * (r - 1) = r * (3 * r - 1) := by
            cases r with
            | zero => simp
            | succ k =>
              have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
              simp only [Nat.add_sub_cancel, hsub]
              ring
          omega
        calc (1 : R⟦X⟧) ^ r * q ^ (r * r) * ((-1 : R⟦X⟧) ^ r * q ^ (r * (r - 1) / 2) * (1 + q ^ r))
            = (-1 : R⟦X⟧) ^ r * (q ^ (r * r) * q ^ (r * (r - 1) / 2)) * (1 + q ^ r) := by
                rw [one_pow, one_mul]; ring
          _ = _ := by rw [← pow_add, hexp]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hB1_raw := bailey_base_change_one hq hA1
  have hB1_a1 : IsBaileyPair 1 (q ^ 2) αA1
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1) := by
    refine hB1_raw.congr_beta fun n ↦ ?_
    have hsum_eq : ∑ k ∈ Finset.range (n + 1),
        (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q k) 1 =
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n) 1 := by
      rw [← Finset.sum_range_reflect]
      simp only [Nat.add_sub_cancel]
      have hcongr : ∑ m ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ (n - (n - m)) * q ^ ((n - (n - m)) * (n - (n - m))) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - (n - m))) 1 *
              PowerSeries.invOfUnit (qPochhammer q q (n - m)) 1 =
          ∑ m ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer q q (n - m)) 1 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Nat.sub_sub_self hle, mul_assoc,
          invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 m)
            (constantCoeff_qPochhammer_eq_one hq (n - m))]
      rw [hcongr]
      exact base_change_kernel_zero hq n
    rw [hsum_eq, invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * n))
      (constantCoeff_qPochhammer_eq_one hq2 n), mul_comm]
  let α1 : ℕ → R⟦X⟧ := fun r ↦
    (1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
      ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2))
  let β1 : ℕ → R⟦X⟧ := fun n ↦
    ∑ r ∈ Finset.range (n + 1),
      α1 r * PowerSeries.invOfUnit
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1
  have hpair1 : IsBaileyPair (1 * q ^ 2) (q ^ 2)
      (fun r ↦ (1 - 1 * (q ^ 2) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - 1 * q ^ 2) 1 *
        ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2))) β1 := by
    intro n
    dsimp only [β1, α1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_mul, one_mul, ← pow_mul, show 2 * (2 * r + 1) = 4 * r + 2 by omega]
  have hdown := isBaileyPair_a_of_a_mul_q (a := (1 : R⟦X⟧)) (q := q ^ 2) (by simp [hq]) hq2 hpair1
  have hdown_α : ∀ r, ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2) -
      if r = 0 then 0 else 1 * (q ^ 2) ^ (2 * r - 1) *
        ((-1 : R⟦X⟧) ^ (r - 1) * q ^ ((r - 1) * (3 * (r - 1) - 1) / 2))) = αA1 r := by
    intro r
    cases r with
    | zero => simp [αA1]
    | succ k =>
      dsimp only [αA1]
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul, Nat.add_sub_cancel]
      have hexp : 2 * (2 * (k + 1) - 1) + k * (3 * k - 1) / 2 =
          (k + 1) * (3 * (k + 1) - 1) / 2 + (k + 1) := by
        have h1 := two_dvd_pent_minus' k
        have h2 := two_dvd_pent_minus' (k + 1)
        have h3 : 2 * (2 * (2 * (k + 1) - 1)) + k * (3 * k - 1) =
            (k + 1) * (3 * (k + 1) - 1) + 2 * (k + 1) := by
          cases k with
          | zero => simp
          | succ t =>
            have ha : 2 * (t + 1 + 1) - 1 = 2 * t + 3 := by omega
            have hb : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
            have hc : 3 * (t + 1 + 1) - 1 = 3 * t + 5 := by omega
            rw [ha, hb, hc]; ring
        omega
      rw [← pow_mul, pow_succ (-1 : R⟦X⟧) k]
      calc (-1 : R⟦X⟧) ^ k * -1 * q ^ ((k + 1) * (3 * (k + 1) - 1) / 2) -
            q ^ (2 * (2 * (k + 1) - 1)) * ((-1 : R⟦X⟧) ^ k * q ^ (k * (3 * k - 1) / 2))
          = (-1 : R⟦X⟧) ^ k * -1 *
              (q ^ ((k + 1) * (3 * (k + 1) - 1) / 2) +
                (q ^ (2 * (2 * (k + 1) - 1)) * q ^ (k * (3 * k - 1) / 2))) := by ring
        _ = _ := by rw [← pow_add, hexp, pow_add]; ring
  have hβ_eq : ∀ n, β1 n =
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (-q) q (2 * n)) 1 := by
    intro n
    have hd := hdown n
    have hb := hB1_a1 n
    dsimp only at hd hb
    rw [hd, hb]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [hdown_α r]
  intro n
  dsimp only
  rw [← hβ_eq n]

/-- Catalog ID: LN_p029_pt_02
Lost Notebook p. 29 (Andrews & Berndt, Part II, Ch. 6), iconic false pentagonal theta series
over any commutative ring `R`:
$$\sum_{n=0}^{\infty} \frac{q^n (q; q^2)_n}{(-q; q)_{2n}}
  = \sum_{n=0}^{\infty} (-1)^n \left(q^{n(3n+1)/2} + q^{(n+1)(3n+2)/2}\right).$$ -/
theorem LN_p029_pt_02 {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ q ^ n * qPochhammer q (q ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * n)) 1) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n *
        (q ^ (n * (3 * n + 1) / 2) + q ^ ((n + 1) * (3 * n + 2) / 2))) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hq3 : (q ^ 3).constantCoeff = 0 := by simp [hq]
  have hq4 : (q ^ 4).constantCoeff = 0 := by simp [hq]
  have hB1 := baileyPair_B1_aq2 hq
  have h2p := bailey_lemma_two_param (a := q ^ 2) (ρ₁ := q) (ρ₂ := q ^ 2) (w := q) (q := q ^ 2)
    hq hq2 hq hq2 (by ring) hB1
  have hinv_eq : ∀ {d : ℕ} {u v : R⟦X⟧}, u.constantCoeff = 1 → v.constantCoeff = 1 →
      (∀ j ≤ d, u.coeff j = v.coeff j) →
      ∀ j ≤ d, (PowerSeries.invOfUnit u 1).coeff j = (PowerSeries.invOfUnit v 1).coeff j := by
    intro d u v hu hv huv
    have hdiff : ∀ j ≤ d, (PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1).coeff j = 0 := by
      intro j hj
      have hrel : PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1 =
          PowerSeries.invOfUnit u 1 * (PowerSeries.invOfUnit v 1 * (v - u)) := by
        have h1 := invOfUnit_mul_of_eq_one hu
        have h2 := invOfUnit_mul_of_eq_one hv
        calc PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1
            = PowerSeries.invOfUnit u 1 * (PowerSeries.invOfUnit v 1 * v) -
                PowerSeries.invOfUnit v 1 * (PowerSeries.invOfUnit u 1 * u) := by
                rw [h1, h2, mul_one, mul_one]
          _ = _ := by ring
      rw [hrel]
      refine coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ ?_
      refine coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ ?_
      rw [map_sub, huv s (by omega), sub_self]
    intro j hj
    exact sub_eq_zero.mp (by rw [← map_sub, hdiff j hj])
  have hLHS_ord : ∀ k d, d < k →
      (q ^ k * qPochhammer q (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1).coeff d = 0 := by
    intro k d hd
    rw [show q ^ k * qPochhammer q (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1 =
      (qPochhammer q (q ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1) * q ^ k by ring]
    exact coeff_mul_pow_eq_zero_of_lt hq hd
  have hRHS_ord : ∀ r d, d < r →
      ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))).coeff d = 0 := by
    intro r d hd
    rw [mul_add, map_add, coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (le_pent' r)),
      coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (by
        have := le_pent' r; have := pent_comp' r; omega)), add_zero]
  have hscaled :
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
        (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
          psSum (fun k ↦ q ^ k * qPochhammer q (q ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1)) =
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
        ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
          psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
            (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2)))) := by
    ext d
    set N := 2 * d + 2
    have hN := h2p N
    dsimp only at hN
    have hL_match :
        (PowerSeries.invOfUnit (qPochhammer (q ^ 2 * q) (q ^ 2) N * qPochhammer (q * q) (q ^ 2) N) 1 *
          ∑ k ∈ Finset.range (N + 1),
            qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
              qPochhammer q (q ^ 2) (N - k) * q ^ k *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1).coeff d =
        (PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
          (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
            psSum (fun k ↦ q ^ k * qPochhammer q (q ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1))).coeff d := by
      have hcc_inf : (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammerInf_eq_one hq3, constantCoeff_qPochhammerInf_eq_one hq2]
      have hcc_fin : (qPochhammer (q ^ 2 * q) (q ^ 2) N * qPochhammer (q * q) (q ^ 2) N).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (q ^ 2 * q).constantCoeff = 0),
          constantCoeff_qPochhammer_eq_one (by simp [hq] : (q * q).constantCoeff = 0)]
      refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ hinv_eq hcc_fin hcc_inf (fun t ht ↦ ?_) j hj)
        fun j hj ↦ ?_
      · rw [show q ^ 2 * q = q ^ 3 by ring, show q * q = q ^ 2 by ring]
        exact coeff_mul_eq_of_forall_coeff_eq
          (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
          (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
      · rw [← psSum_mul_left _ hLHS_ord, coeff_psSum_eq_sum (fun k t ht ↦ by
          refine coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hLHS_ord k s (by omega)) (N := N + 1) (by omega),
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkd : d < k
        · have hR0 : (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
              (q ^ k * qPochhammer q (q ^ 2) k *
                PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1)).coeff j = 0 :=
            coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hLHS_ord k s (by omega)
          have hL0 : (qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
              qPochhammer q (q ^ 2) (N - k) * q ^ k *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1).coeff j = 0 := by
            rw [show qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
                qPochhammer q (q ^ 2) (N - k) * q ^ k *
                PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
                PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1 =
              (qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
                qPochhammer q (q ^ 2) (N - k) *
                PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
                PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1) * q ^ k by ring]
            exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
          rw [hL0, hR0]
        · have hkle : k ≤ d := by omega
          have hcancel : qPochhammer q (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k *
              qPochhammer q (q ^ 2) (N - k) * q ^ k *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (-q) q (2 * k)) 1 =
              (qPochhammer q (q ^ 2) (N - k) *
                PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1) *
              (q ^ k * qPochhammer q (q ^ 2) k *
                PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1) := by
            rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 k)
              (constantCoeff_qPochhammer_eq_one (by simp [hq]) (2 * k))]
            calc _ = (qPochhammer (q ^ 2) (q ^ 2) k *
                    PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) k) 1) *
                    ((qPochhammer q (q ^ 2) (N - k) *
                      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k)) 1) *
                    (q ^ k * qPochhammer q (q ^ 2) k *
                      PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1)) := by ring
              _ = _ := by rw [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq2 k), one_mul]
          rw [hcancel]
          refine coeff_mul_eq_of_forall_coeff_eq (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
          exact coeff_mul_eq_of_forall_coeff_eq
            (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
            (fun s hs ↦ hinv_eq (d := s) (constantCoeff_qPochhammer_eq_one hq2 _)
              (constantCoeff_qPochhammerInf_eq_one hq2)
              (fun r hr ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega)) s le_rfl)
    have hR_match :
        (∑ r ∈ Finset.range (N + 1),
          (qPochhammer q (q ^ 2) r * qPochhammer (q ^ 2) (q ^ 2) r * q ^ r *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r) 1 *
            ((1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
              ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2)))) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N - r) *
                qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N + r)) 1).coeff d =
        (PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
          ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
            psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
              (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))))).coeff d := by
      have hterm_simp : ∀ r : ℕ,
          qPochhammer q (q ^ 2) r * qPochhammer (q ^ 2) (q ^ 2) r * q ^ r *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r) 1 *
            ((1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
              ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2))) =
          (1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
            ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))) := by
        intro r
        have hcc_d : (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (q ^ 2 * q).constantCoeff = 0),
            constantCoeff_qPochhammer_eq_one (by simp [hq] : (q * q).constantCoeff = 0)]
        apply (isUnit_of_constantCoeff_eq_one hcc_d).mul_right_cancel
        have h1 : qPochhammer q (q ^ 2) r * (1 - q ^ (2 * r + 1)) =
            (1 - q) * qPochhammer (q ^ 2 * q) (q ^ 2) r := by
          rw [show q ^ 2 * q = q * q ^ 2 by ring, ← qPochhammer_succ' q (q ^ 2) r,
            qPochhammer_succ q (q ^ 2) r, ← pow_mul, ← pow_succ']
        have h2 : 1 - q ^ (4 * r + 2) = (1 - q ^ (2 * r + 1)) * (1 + q ^ (2 * r + 1)) := by
          rw [show 4 * r + 2 = (2 * r + 1) + (2 * r + 1) by omega, pow_add]; ring
        have hexp : r + r * (3 * r - 1) / 2 = r * (3 * r + 1) / 2 := by
          have h2a := two_dvd_pent_minus' r
          have h2b : 2 ∣ r * (3 * r + 1) := by
            rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨k * (3 * (k + k) + 1), by ring⟩
            · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
          have h3 : 2 * r + r * (3 * r - 1) = r * (3 * r + 1) := by
            cases r with
            | zero => simp
            | succ k =>
              have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
              rw [hsub]; ring
          omega
        have hpow : q ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ (2 * r + 1)) =
            q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2) := by
          rw [← pow_add, hexp, mul_add, mul_one, ← pow_add, ← pent_comp' r]
        calc qPochhammer q (q ^ 2) r * qPochhammer (q ^ 2) (q ^ 2) r * q ^ r *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r) 1 *
              ((1 - q ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
                ((-1 : R⟦X⟧) ^ r * q ^ (r * (3 * r - 1) / 2))) *
              (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r)
            = (PowerSeries.invOfUnit
                (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r) 1 *
                (qPochhammer (q ^ 2 * q) (q ^ 2) r * qPochhammer (q * q) (q ^ 2) r)) *
              ((qPochhammer q (q ^ 2) r * (1 - q ^ (2 * r + 1))) *
                qPochhammer (q ^ 2) (q ^ 2) r * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
                ((-1 : R⟦X⟧) ^ r * (q ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ (2 * r + 1))))) := by
                rw [h2]; ring
          _ = _ := by
                rw [invOfUnit_mul_of_eq_one hcc_d, one_mul, h1, hpow, show q * q = q ^ 2 by ring]
                ring
      rw [← mul_assoc, ← psSum_mul_left _ hRHS_ord,
        coeff_psSum_eq_sum (fun r t ht ↦ coeff_mul_eq_zero_of_right_forall_le fun s hs ↦
          hRHS_ord r s (by omega)) (N := N + 1) (by omega),
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hterm_simp r]
      by_cases hrd : d < r
      · have hL0 : ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
            ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N - r) *
                qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N + r)) 1).coeff d = 0 := by
          rw [mul_right_comm]
          exact coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hRHS_ord r s (by omega)
        have hR0 : (PowerSeries.invOfUnit
              (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
            ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1) *
            ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2)))).coeff d = 0 :=
          coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hRHS_ord r s (by omega)
        rw [hL0, hR0]
      · have hrle : r ≤ d := by omega
        rw [show (1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
            ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N - r) *
                qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) (N + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (N - r) *
              qPochhammer (q ^ 4) (q ^ 2) (N + r)) 1 *
            ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
              ((-1 : R⟦X⟧) ^ r * (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2)))) by
            rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring]; ring]
        conv_rhs => rw [mul_assoc]
        refine coeff_mul_eq_of_forall_coeff_eq (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        refine hinv_eq (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq4])
          (by simp [constantCoeff_qPochhammerInf_eq_one hq2, constantCoeff_qPochhammerInf_eq_one hq4])
          (fun t ht ↦ ?_) j hj
        exact coeff_mul_eq_of_forall_coeff_eq
          (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
          (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
    rw [← hL_match, hN, hR_match]
  have hpref :
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
        (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1) =
      PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
        ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1) := by
    have h1 : qPochhammerInf q (q ^ 2) = (1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) := by
      rw [qPochhammerInf_shift hq2, show q * q ^ 2 = q ^ 3 by ring]
    have h2 : qPochhammerInf (q ^ 2) (q ^ 2) = (1 - q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2) := by
      rw [qPochhammerInf_shift hq2, show q ^ 2 * q ^ 2 = q ^ 4 by ring]
    have hcc1 : (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammerInf_eq_one hq3, constantCoeff_qPochhammerInf_eq_one hq2]
    have hcc2 : (qPochhammerInf (q ^ 2) (q ^ 2)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one hq2
    have hcc3 : (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammerInf_eq_one hq2, constantCoeff_qPochhammerInf_eq_one hq4]
    have hcc4 : (1 - q ^ 2).constantCoeff = 1 := by simp [hq]
    apply (isUnit_of_constantCoeff_eq_one hcc1).mul_right_cancel
    apply (isUnit_of_constantCoeff_eq_one hcc2).mul_right_cancel
    apply (isUnit_of_constantCoeff_eq_one hcc3).mul_right_cancel
    apply (isUnit_of_constantCoeff_eq_one hcc4).mul_right_cancel
    calc PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
          (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1) *
          (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) *
          qPochhammerInf (q ^ 2) (q ^ 2) *
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) * (1 - q ^ 2)
        = (PowerSeries.invOfUnit
            (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
            (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2))) *
          (PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
            qPochhammerInf (q ^ 2) (q ^ 2)) *
          (qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
            ((1 - q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2))) := by ring
      _ = (1 - q) * qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2) := by
            rw [invOfUnit_mul_of_eq_one hcc1, invOfUnit_mul_of_eq_one hcc2, one_mul, one_mul,
              ← h2, h1]
      _ = (PowerSeries.invOfUnit
            (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
            (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2))) *
          (PowerSeries.invOfUnit (1 - q ^ 2) 1 * (1 - q ^ 2)) *
          ((1 - q) * (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) *
            qPochhammerInf (q ^ 2) (q ^ 2)) := by
            rw [invOfUnit_mul_of_eq_one hcc3, invOfUnit_mul_of_eq_one hcc4]; ring
      _ = PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
          ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1) *
          (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) *
          qPochhammerInf (q ^ 2) (q ^ 2) *
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) * (1 - q ^ 2) := by ring
  have hunit_pref : IsUnit (PowerSeries.invOfUnit
      (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
      ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1)) := by
    apply isUnit_of_constantCoeff_eq_one
    simp [hq]
  have hscaled' :
      (PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
        (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1)) *
        psSum (fun k ↦ q ^ k * qPochhammer q (q ^ 2) k *
          PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1) =
      (PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
        ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1)) *
        psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
          (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2))) := by
    calc _ = PowerSeries.invOfUnit (qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
            (qPochhammerInf q (q ^ 2) * PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2)) 1 *
              psSum (fun k ↦ q ^ k * qPochhammer q (q ^ 2) k *
                PowerSeries.invOfUnit (qPochhammer (-q) q (2 * k)) 1)) := by ring
      _ = PowerSeries.invOfUnit (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2)) 1 *
            ((1 - q) * PowerSeries.invOfUnit (1 - q ^ 2) 1 *
              psSum (fun r ↦ (-1 : R⟦X⟧) ^ r *
                (q ^ (r * (3 * r + 1) / 2) + q ^ ((r + 1) * (3 * r + 2) / 2)))) := hscaled
      _ = _ := by ring
  rw [hpref] at hscaled'
  exact hunit_pref.mul_left_cancel hscaled'

end FalsePentagonalBailey

end LostNotebook.Wave3.PartialThetaRF
