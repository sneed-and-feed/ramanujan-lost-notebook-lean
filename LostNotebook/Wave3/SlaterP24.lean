/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.HeckeBaileyPairs

/-!
# Book p. 24: Rogers–Ramanujan–Slater & Rogers–Selberg Mod-5 / Mod-7 Identities

Formal proofs of all six cataloged Rogers–Ramanujan–Slater identities from Book p. 24 of
Ramanujan's Lost Notebook (`catalog/pages/lost_notebook_qseries_lambert.json`), over any
commutative ring `R`, entirely within formal power series `R⟦X⟧`:

* `LN_p024_qs_01` (`p24_qs_01`): `∑_{n ≥ 0} (-1)^n q^{3n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q³) / f(-q²)`.
* `LN_p024_qs_02a` (`p24_qs_02a`): `∑_{n ≥ 0} (-1)^n q^{3n²-2n} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q, -q⁴) / f(-q²)`.
* `LN_p024_qs_02b` (`p24_qs_02b`): `∑_{n ≥ 0} (-1)^n q^{3n²+2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁴) / f(-q²)`.
* `LN_p024_qs_03` (`p24_qs_03`): `∑_{n ≥ 0} q^{2n²+2n} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q⁵) / f(-q²)`.
* `LN_p024_qs_04` (`p24_qs_04`): `∑_{n ≥ 0} q^{2n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q³, -q⁴) / f(-q²)`.
* `LN_p024_qs_05` (`p24_qs_05`): `∑_{n ≥ 0} q^{2n²+2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁶) / f(-q²)`.

All six identities are derived uniformly from **Bressoud's change-of-base lemma** `(a, q) → (a², q²)`
applied to the unit Bailey pairs at `(1, q)` and `(q, q)` and their first weak-Bailey iterates,
together with `isBaileyPair_a_of_a_mul_q` and a direct telescoping identity between `02a` and `02b`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.Wave3.SlaterP24

open LostNotebook
open LostNotebook.Core.BilateralTheta

/-! ### Section 1: Bressoud's Change-of-Base Kernel and Lemma (`(a, q) → (a², q²)`) -/

section BressoudChangeBase

variable {R : Type*} [CommRing R]

private lemma eq_mul_invOfUnit_of_mul_eq {u a b : R⟦X⟧} (hu : u.constantCoeff = 1)
    (h : u * a = b) : a = b * PowerSeries.invOfUnit u 1 := by
  apply (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel
  calc u * a = b := h
    _ = b * (u * PowerSeries.invOfUnit u 1) := by rw [mul_invOfUnit_of_eq_one hu, mul_one]
    _ = u * (b * PowerSeries.invOfUnit u 1) := by ring

private lemma qPochhammer_mul_neg (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q n * qPochhammer (-a) q n = qPochhammer (a ^ 2) (q ^ 2) n := by
  unfold qPochhammer
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h2 : a ^ 2 * (q ^ 2) ^ k = (a * q ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  rw [neg_mul, sub_neg_eq_add, h2]
  ring

private lemma qPochhammer_even_odd_split (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (2 * n) = qPochhammer a (q ^ 2) n * qPochhammer (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, qPochhammer_succ, qPochhammer_succ, ih,
      qPochhammer_succ, qPochhammer_succ, ← pow_mul]
    have h1 : a * q * q ^ (2 * n) = a * q ^ (2 * n + 1) := by rw [pow_succ']; ring
    rw [h1]
    ring

private lemma qPochhammer_neg_X_denom (n : ℕ) :
    qPochhammer (-X : R⟦X⟧) X (2 * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n =
      qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n := by
  have h1 := qPochhammer_even_odd_split (-X : R⟦X⟧) X n
  have h2 := qPochhammer_mul_neg ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) n
  rw [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring] at h1
  rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = (X : R⟦X⟧) ^ 4 by ring] at h2
  rw [h1, ← h2]
  ring

private lemma qPochhammer_neg_X_denom_succ (n : ℕ) :
    (1 + (X : R⟦X⟧)) * qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n) *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n =
      qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n := by
  have h0 : (1 + (X : R⟦X⟧)) * qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n) =
      qPochhammer (-X : R⟦X⟧) X (2 * n + 1) := by
    have h := qPochhammer_succ' (-X : R⟦X⟧) X (2 * n)
    rw [sub_neg_eq_add, show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring] at h
    exact h.symm
  have h1 : qPochhammer (-X : R⟦X⟧) X (2 * n + 1) =
      qPochhammer (-X : R⟦X⟧) X (2 * n) * (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']
  have h2 : qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) =
      qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
  rw [h0, h1, h2]
  calc qPochhammer (-X : R⟦X⟧) X (2 * n) * (1 + (X : R⟦X⟧) ^ (2 * n + 1)) *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n
      = (qPochhammer (-X : R⟦X⟧) X (2 * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) *
          (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by ring
    _ = _ := by rw [qPochhammer_neg_X_denom]; ring

/-- Finite kernel identity for **Bressoud's Change-of-Base Lemma** (`(a, q) → (a², q²)`):
for any `A` and `q` with `q.constantCoeff = 0`,
`∑_{m=0}^N (-1)^{N-m} q^{(N-m)²} / ((q²; q²)_{N-m} (q; q)_m (A q; q)_m)
  = (-A q^{N+1}; q)_N / ((q²; q²)_N (A q; q)_N)`. -/
theorem bressoud_change_base_kernel (A : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m * qPochhammer (A * q) q m) 1 =
      qPochhammer (-A * q ^ (N + 1)) q N *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q) q N) 1 := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  induction N generalizing A with
  | zero => simp [invOfUnit_one_eq_one]
  | succ N ih =>
    have hfac_cc : ((1 - q ^ (2 * (N + 1))) * (1 - A * q)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * (N + 1) ≠ 0), hq]
    apply (isUnit_of_constantCoeff_eq_one hfac_cc).mul_left_cancel
    rw [Finset.mul_sum]
    have hsplit : ∀ m ∈ Finset.range (N + 2),
        ((1 - q ^ (2 * (N + 1))) * (1 - A * q)) *
          ((-1 : R⟦X⟧) ^ (N + 1 - m) * q ^ ((N + 1 - m) * (N + 1 - m)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
                qPochhammer (A * q) q m) 1) =
        (if m ≤ N then
            (-q ^ (2 * N + 1 - m)) * (1 - A * q ^ (m + 1)) *
              ((-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m)) *
                PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m *
                    qPochhammer (A * q * q) q m) 1)
          else 0) +
        (if 1 ≤ m then
            (1 + q ^ (2 * N + 2 - m)) *
              ((-1 : R⟦X⟧) ^ (N + 1 - m) * q ^ ((N + 1 - m) * (N + 1 - m)) *
                PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q (m - 1) *
                    qPochhammer (A * q * q) q (m - 1)) 1)
          else 0) := by
      intro m hm
      have hmle : m ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hD_cc : (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
          qPochhammer (A * q) q m).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_mul_eq_one hq]
      apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
      have hinvD := invOfUnit_mul_of_eq_one hD_cc
      have hLHS_mul : ((1 - q ^ (2 * (N + 1))) * (1 - A * q)) *
            ((-1 : R⟦X⟧) ^ (N + 1 - m) * q ^ ((N + 1 - m) * (N + 1 - m)) *
              PowerSeries.invOfUnit
                (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
                  qPochhammer (A * q) q m) 1) *
            (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
              qPochhammer (A * q) q m) =
          (1 - q ^ (2 * (N + 1))) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N + 1 - m) *
            q ^ ((N + 1 - m) * (N + 1 - m)) := by
        calc _ = (1 - q ^ (2 * (N + 1))) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N + 1 - m) *
                q ^ ((N + 1 - m) * (N + 1 - m)) *
                (PowerSeries.invOfUnit
                    (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
                      qPochhammer (A * q) q m) 1 *
                  (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
                    qPochhammer (A * q) q m)) := by ring
          _ = _ := by rw [hinvD, mul_one]
      rw [hLHS_mul, add_mul]
      have hA : (if m ≤ N then
            (-q ^ (2 * N + 1 - m)) * (1 - A * q ^ (m + 1)) *
              ((-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m)) *
                PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m *
                    qPochhammer (A * q * q) q m) 1)
          else 0) *
            (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
              qPochhammer (A * q) q m) =
          q ^ m * (1 - q ^ (2 * (N + 1 - m))) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N + 1 - m) *
            q ^ ((N + 1 - m) * (N + 1 - m)) := by
        by_cases hle : m ≤ N
        · rw [ite_eq_left hle]
          have hsub : N + 1 - m = (N - m) + 1 := by omega
          have hD' : (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m *
              qPochhammer (A * q * q) q m).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
              constantCoeff_qPochhammer_mul_eq_one hq]
          have hinv' := invOfUnit_mul_of_eq_one hD'
          have hpq2 : qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) =
              qPochhammer (q ^ 2) (q ^ 2) (N - m) * (1 - q ^ (2 * (N + 1 - m))) := by
            conv_lhs => rw [hsub]
            rw [qPochhammer_succ, ← pow_succ', ← pow_mul, ← hsub]
          have hAq : (1 - A * q ^ (m + 1)) * qPochhammer (A * q) q m =
              (1 - A * q) * qPochhammer (A * q * q) q m := by
            have h1 : qPochhammer (A * q) q (m + 1) =
                qPochhammer (A * q) q m * (1 - A * q ^ (m + 1)) := by
              rw [qPochhammer_succ, mul_assoc, ← pow_succ']
            rw [mul_comm, ← h1, qPochhammer_succ']
          have hsgn : -((-1 : R⟦X⟧) ^ (N - m)) = (-1 : R⟦X⟧) ^ (N + 1 - m) := by
            rw [hsub, pow_succ]; ring
          have hexp : (2 * N + 1 - m) + (N - m) * (N - m) =
              m + (N + 1 - m) * (N + 1 - m) := by
            have h1 : (N + 1 - m) * (N + 1 - m) = (N - m) * (N - m) + 2 * (N - m) + 1 := by
              rw [hsub]; ring
            omega
          have hqpow : q ^ (2 * N + 1 - m) * q ^ ((N - m) * (N - m)) =
              q ^ m * q ^ ((N + 1 - m) * (N + 1 - m)) := by
            rw [← pow_add, ← pow_add, hexp]
          calc (-q ^ (2 * N + 1 - m)) * (1 - A * q ^ (m + 1)) *
                ((-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m)) *
                  PowerSeries.invOfUnit
                    (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m *
                      qPochhammer (A * q * q) q m) 1) *
                (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
                  qPochhammer (A * q) q m)
              = (1 - q ^ (2 * (N + 1 - m))) * (-((-1 : R⟦X⟧) ^ (N - m))) *
                  (q ^ (2 * N + 1 - m) * q ^ ((N - m) * (N - m))) *
                  ((1 - A * q ^ (m + 1)) * qPochhammer (A * q) q m) *
                  (PowerSeries.invOfUnit
                      (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m *
                        qPochhammer (A * q * q) q m) 1 *
                    (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m)) := by
                  rw [hpq2]; ring
            _ = q ^ m * (1 - q ^ (2 * (N + 1 - m))) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N + 1 - m) *
                  q ^ ((N + 1 - m) * (N + 1 - m)) *
                  (PowerSeries.invOfUnit
                      (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m *
                        qPochhammer (A * q * q) q m) 1 *
                    (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m *
                      qPochhammer (A * q * q) q m)) := by
                  rw [hsgn, hqpow, hAq]; ring
            _ = _ := by rw [hinv', mul_one]
        · have hmeq : m = N + 1 := by omega
          rw [ite_eq_right hle, hmeq, Nat.sub_self, mul_zero, pow_zero, sub_self]; simp
      have hB : (if 1 ≤ m then
            (1 + q ^ (2 * N + 2 - m)) *
              ((-1 : R⟦X⟧) ^ (N + 1 - m) * q ^ ((N + 1 - m) * (N + 1 - m)) *
                PowerSeries.invOfUnit
                  (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q (m - 1) *
                    qPochhammer (A * q * q) q (m - 1)) 1)
          else 0) *
            (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - m) * qPochhammer q q m *
              qPochhammer (A * q) q m) =
          (1 + q ^ (2 * N + 2 - m)) * (1 - q ^ m) * (1 - A * q) * (-1 : R⟦X⟧) ^ (N + 1 - m) *
            q ^ ((N + 1 - m) * (N + 1 - m)) := by
        by_cases h1 : 1 ≤ m
        · rw [ite_eq_left h1]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hD' : (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - (k + 1)) * qPochhammer q q k *
              qPochhammer (A * q * q) q k).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
              constantCoeff_qPochhammer_mul_eq_one hq]
          have hinv' := invOfUnit_mul_of_eq_one hD'
          have hpq : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hAq : qPochhammer (A * q) q (k + 1) = (1 - A * q) * qPochhammer (A * q * q) q k :=
            qPochhammer_succ' (A * q) q k
          calc _ = (1 + q ^ (2 * N + 2 - (k + 1))) * (1 - q ^ (k + 1)) * (1 - A * q) *
                  (-1 : R⟦X⟧) ^ (N + 1 - (k + 1)) * q ^ ((N + 1 - (k + 1)) * (N + 1 - (k + 1))) *
                  (PowerSeries.invOfUnit
                      (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - (k + 1)) * qPochhammer q q k *
                        qPochhammer (A * q * q) q k) 1 *
                    (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - (k + 1)) * qPochhammer q q k *
                      qPochhammer (A * q * q) q k)) := by
                  rw [hpq, hAq]; ring
            _ = _ := by rw [hinv', mul_one]
        · have hm0 : m = 0 := by omega
          rw [ite_eq_right h1, hm0, pow_zero, sub_self]; simp
      rw [hA, hB]
      have hp1 : q ^ m * q ^ (2 * (N + 1 - m)) = q ^ (2 * N + 2 - m) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : q ^ (2 * N + 2 - m) * q ^ m = q ^ (2 * (N + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hpoly : 1 - q ^ (2 * (N + 1)) =
          q ^ m * (1 - q ^ (2 * (N + 1 - m))) + (1 + q ^ (2 * N + 2 - m)) * (1 - q ^ m) := by
        symm
        calc q ^ m * (1 - q ^ (2 * (N + 1 - m))) + (1 + q ^ (2 * N + 2 - m)) * (1 - q ^ m)
            = q ^ m - q ^ m * q ^ (2 * (N + 1 - m)) + 1 - q ^ m + q ^ (2 * N + 2 - m) -
                q ^ (2 * N + 2 - m) * q ^ m := by ring
          _ = 1 - q ^ (2 * (N + 1)) := by rw [hp1, hp2]; ring
      linear_combination hpoly *
        ((1 - A * q) * (-1 : R⟦X⟧) ^ (N + 1 - m) * q ^ ((N + 1 - m) * (N + 1 - m)))
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    conv_lhs => arg 1; rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
    conv_lhs => arg 2; rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
    rw [← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (N + 1),
        ((if k ≤ N then (-q ^ (2 * N + 1 - k)) * (1 - A * q ^ (k + 1)) *
            ((-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
                qPochhammer (A * q * q) q k) 1) else 0) +
         (if 1 ≤ k + 1 then (1 + q ^ (2 * N + 2 - (k + 1))) *
            ((-1 : R⟦X⟧) ^ (N + 1 - (k + 1)) * q ^ ((N + 1 - (k + 1)) * (N + 1 - (k + 1))) *
              PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N + 1 - (k + 1)) *
                qPochhammer q q (k + 1 - 1) * qPochhammer (A * q * q) q (k + 1 - 1)) 1) else 0)) =
        (1 + A * q ^ (2 * N + 2)) *
          ∑ k ∈ Finset.range (N + 1), (-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
              qPochhammer (A * q * q) q k) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ite_eq_left hkle, ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hqp : q ^ (2 * N + 1 - k) * q ^ (k + 1) = q ^ (2 * N + 2) := by
        rw [← pow_add]; congr 1; omega
      have hcoeff : (-q ^ (2 * N + 1 - k)) * (1 - A * q ^ (k + 1)) + (1 + q ^ (2 * N + 1 - k)) =
          1 + A * q ^ (2 * N + 2) := by linear_combination A * hqp
      linear_combination hcoeff * ((-1 : R⟦X⟧) ^ (N - k) * q ^ ((N - k) * (N - k)) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - k) * qPochhammer q q k *
          qPochhammer (A * q * q) q k) 1)
    rw [hcomb, ih (A * q)]
    have hD1_cc : (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_mul_eq_one hq]
    have hD0_cc : (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q * q) q N).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_mul_eq_one hq]
    apply (isUnit_of_constantCoeff_eq_one hD1_cc).mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one hD1_cc
    have hinv0 := invOfUnit_mul_of_eq_one hD0_cc
    have hpq2 : qPochhammer (q ^ 2) (q ^ 2) (N + 1) =
        qPochhammer (q ^ 2) (q ^ 2) N * (1 - q ^ (2 * (N + 1))) := by
      rw [qPochhammer_succ, ← pow_succ', ← pow_mul]
    have hAq : qPochhammer (A * q) q (N + 1) = (1 - A * q) * qPochhammer (A * q * q) q N :=
      qPochhammer_succ' (A * q) q N
    have hnum : qPochhammer (-(A * q) * q ^ (N + 1)) q N * (1 + A * q ^ (2 * N + 2)) =
        qPochhammer (-A * q ^ (N + 1 + 1)) q (N + 1) := by
      have harg : -(A * q) * q ^ (N + 1) = -A * q ^ (N + 1 + 1) := by rw [pow_succ]; ring
      rw [harg, qPochhammer_succ]
      congr 1
      have h2 : -A * q ^ (N + 1 + 1) * q ^ N = -(A * q ^ (2 * N + 2)) := by
        have hexp : N + 1 + 1 + N = 2 * N + 2 := by omega
        rw [neg_mul, neg_mul, mul_assoc, ← pow_add, hexp]
      rw [h2, sub_neg_eq_add]
    calc (1 + A * q ^ (2 * N + 2)) *
          (qPochhammer (-(A * q) * q ^ (N + 1)) q N *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q * q) q N) 1) *
          (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1))
        = (1 - q ^ (2 * (N + 1))) * (1 - A * q) *
            (qPochhammer (-(A * q) * q ^ (N + 1)) q N * (1 + A * q ^ (2 * N + 2))) *
            (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q * q) q N) 1 *
              (qPochhammer (q ^ 2) (q ^ 2) N * qPochhammer (A * q * q) q N)) := by
            rw [hpq2, hAq]; ring
      _ = (1 - q ^ (2 * (N + 1))) * (1 - A * q) * qPochhammer (-A * q ^ (N + 1 + 1)) q (N + 1) := by
            rw [hinv0, mul_one, hnum]
      _ = (1 - q ^ (2 * (N + 1))) * (1 - A * q) * qPochhammer (-A * q ^ (N + 1 + 1)) q (N + 1) *
            (PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1)) 1 *
              (qPochhammer (q ^ 2) (q ^ 2) (N + 1) * qPochhammer (A * q) q (N + 1))) := by
            rw [hinv1, mul_one]
      _ = _ := by ring

/-- Special case `A = 0` of `bressoud_change_base_kernel`:
`∑_{m=0}^N (-1)^{N-m} q^{(N-m)²} / ((q²; q²)_{N-m} (q; q)_m) = 1 / (q²; q²)_N`. -/
theorem bressoud_change_base_kernel_zero {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        (-1 : R⟦X⟧) ^ (N - m) * q ^ ((N - m) * (N - m)) *
          PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (N - m) * qPochhammer q q m) 1 =
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) N) 1 := by
  simpa using bressoud_change_base_kernel (0 : R⟦X⟧) hq N

/-- **Bressoud's Change-of-Base Lemma** (`(a, q) → (a², q²)`):
if `(α, β)` is a Bailey pair relative to `(a, q)` with `q.constantCoeff = 0`, then `(α, B)` is
a Bailey pair relative to `(a², q²)` with
`B_n = (1 / (-a q; q)_{2n}) * ∑_{k=0}^n (-1)^{n-k} q^{(n-k)²} / (q²; q²)_{n-k} * β_k`. -/
theorem bressoud_change_base {a q : R⟦X⟧} (hq : q.constantCoeff = 0) {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair a q α β) :
    IsBaileyPair (a ^ 2) (q ^ 2) α
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-(a * q)) q (2 * n)) 1 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 * β k) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have hnaq : (-(a * q)).constantCoeff = 0 := by simp [hq]
  have ha2q2 : (a ^ 2 * q ^ 2).constantCoeff = 0 := by simp [hq]
  intro n
  dsimp only
  have hsub : ∑ k ∈ Finset.range (n + 1),
      (-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
                qPochhammer (a * q) q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer (a * q) q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq2 _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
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
              qPochhammer (a * q) q (k + r)) 1)
      else 0) =
      ∑ k ∈ Finset.Ico r (n + 1),
        α r * ((-1 : R⟦X⟧) ^ (n - k) * q ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer q q (k - r) *
              qPochhammer (a * q) q (k + r)) 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hreindex : ∑ m ∈ Finset.range (n - r + 1),
      α r * ((-1 : R⟦X⟧) ^ (n - (r + m)) * q ^ ((n - (r + m)) * (n - (r + m))) *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - (r + m)) * qPochhammer q q (r + m - r) *
            qPochhammer (a * q) q (r + m + r)) 1) =
      (α r * PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          (-1 : R⟦X⟧) ^ (n - r - m) * q ^ ((n - r - m) * (n - r - m)) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r - m) * qPochhammer q q m *
                qPochhammer (a * q ^ (2 * r) * q) q m) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : n - (r + m) = n - r - m := by omega
    have h2 : r + m - r = m := by omega
    have h3 : r + m + r = 2 * r + m := by omega
    have hpoch_aq : qPochhammer (a * q) q (2 * r + m) =
        qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r) * q) q m := by
      rw [qPochhammer_add]; congr 2; ring
    have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r - m) * qPochhammer q q m *
            qPochhammer (a * q ^ (2 * r) * q) q m) 1 =
        PowerSeries.invOfUnit
          (qPochhammer (q ^ 2) (q ^ 2) (n - r - m) * qPochhammer q q m *
            qPochhammer (a * q) q (2 * r + m)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_mul_eq_one hq])]
      congr 1; rw [hpoch_aq]; ring
    rw [h1, h2, h3, ← hinv]; ring
  rw [hreindex, bressoud_change_base_kernel (a * q ^ (2 * r)) hq (n - r)]
  -- Combine `(-a q; q)_{2n}⁻¹ * (-a q^{n+r+1}; q)_{n-r} = (-a q; q)_{n+r}⁻¹`
  have hpoch_neg : qPochhammer (-(a * q)) q (2 * n) =
      qPochhammer (-(a * q)) q (n + r) * qPochhammer (-(a * q ^ (2 * r)) * q ^ (n - r + 1)) q (n - r) := by
    have hadd : 2 * n = (n + r) + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
    congr 2
    have hexp : 2 * r + (n - r + 1) = n + r + 1 := by omega
    calc -(a * q) * q ^ (n + r) = -a * q ^ (n + r + 1) := by rw [pow_succ']; ring
      _ = -(a * q ^ (2 * r)) * q ^ (n - r + 1) := by rw [← hexp, pow_add]; ring
  have hpoch_aq : qPochhammer (a * q) q (n + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r) := by
    have hadd : n + r = 2 * r + (n - r) := by omega
    rw [hadd, qPochhammer_add]; congr 2; ring
  have hpoch_sq : qPochhammer (a * q) q (n + r) * qPochhammer (-(a * q)) q (n + r) =
      qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) := by
    simpa [mul_pow] using qPochhammer_mul_neg (a * q) q (n + r)
  have hcc_tail : (qPochhammer (-(a * q ^ (2 * r)) * q ^ (n - r + 1)) q (n - r)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [hq]) (n - r)
  have hinv_neg : PowerSeries.invOfUnit (qPochhammer (-(a * q)) q (2 * n)) 1 *
      qPochhammer (-(a * q ^ (2 * r)) * q ^ (n - r + 1)) q (n - r) =
      PowerSeries.invOfUnit (qPochhammer (-(a * q)) q (n + r)) 1 := by
    rw [hpoch_neg, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hnaq _) hcc_tail,
      mul_assoc, invOfUnit_mul_of_eq_one hcc_tail, mul_one]
  have hinv_all : PowerSeries.invOfUnit (qPochhammer (-(a * q)) q (n + r)) 1 *
      PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
        qPochhammer (a * q ^ (2 * r) * q) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) (n - r) *
        qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r)) 1 := by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hnaq _)
        (constantCoeff_qPochhammer_mul_eq_one hq _),
      invOfUnit_mul_invOfUnit
        (by simp [constantCoeff_qPochhammer_eq_one hnaq, constantCoeff_qPochhammer_mul_eq_one hq])
        (by simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_mul_eq_one hq])]
    congr 1
    calc qPochhammer (-(a * q)) q (n + r) * qPochhammer (a * q) q (2 * r) *
          (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r))
        = qPochhammer (q ^ 2) (q ^ 2) (n - r) *
            ((qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r)) *
              qPochhammer (-(a * q)) q (n + r)) := by ring
      _ = qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (a ^ 2 * q ^ 2) (q ^ 2) (n + r) := by
            rw [← hpoch_aq, hpoch_sq]
  calc PowerSeries.invOfUnit (qPochhammer (-(a * q)) q (2 * n)) 1 *
        (α r * PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          (qPochhammer (-(a * q ^ (2 * r)) * q ^ (n - r + 1)) q (n - r) *
            PowerSeries.invOfUnit
              (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r)) 1))
      = α r * ((PowerSeries.invOfUnit (qPochhammer (-(a * q)) q (2 * n)) 1 *
            qPochhammer (-(a * q ^ (2 * r)) * q ^ (n - r + 1)) q (n - r)) *
          PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          PowerSeries.invOfUnit
            (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r)) 1) := by
          ring
    _ = _ := by rw [hinv_neg, hinv_all]

/-- Scaling a Bailey pair `(α, β)` by any constant `c : R⟦X⟧`. -/
private theorem isBaileyPair_mul_const {a q : R⟦X⟧} {α β : ℕ → R⟦X⟧} (c : R⟦X⟧)
    (h : IsBaileyPair a q α β) :
    IsBaileyPair a q (fun r ↦ c * α r) (fun n ↦ c * β n) := by
  intro n
  dsimp only
  rw [h n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Unit Bailey pair relative to `(q, q)` via `bailey_inversion_of_constantCoeff_zero`:
`α_r = (1 - q^{2r+1})/(1 - q) * (-1)^r * q^{r(r-1)/2}`, `β_0 = 1`, `β_{n+1} = 0`. -/
private theorem unitBaileyPair_q (R : Type*) [CommRing R] :
    IsBaileyPair (X : R⟦X⟧) (X : R⟦X⟧)
      (fun r ↦ (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
        (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2))
      (unitBaileyBeta R) := by
  have hinv := bailey_inversion_of_constantCoeff_zero (a := (X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X (unitBaileyBeta R)
  refine hinv.congr_alpha fun r ↦ ?_
  rw [Finset.sum_eq_single 0]
  · simp only [add_zero, Nat.sub_zero, unitBaileyBeta, mul_one]
    have hcc : (qPochhammer (X : R⟦X⟧) X r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X r
    have hmul := mul_invOfUnit_of_eq_one hcc
    calc (1 - (X : R⟦X⟧) * X ^ (2 * r)) * PowerSeries.invOfUnit (1 - X) 1 *
          (qPochhammer X X r * (-1 : R⟦X⟧) ^ r * X ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer X X r) 1)
        = (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - X) 1 *
            (-1 : R⟦X⟧) ^ r * X ^ (r * (r - 1) / 2) *
            (qPochhammer X X r * PowerSeries.invOfUnit (qPochhammer X X r) 1) := by
            rw [← pow_succ']; ring
      _ = _ := by rw [hmul, mul_one]
  · intro j _ hj0
    cases j with | zero => exact absurd rfl hj0 | succ m => simp [unitBaileyBeta]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot

end BressoudChangeBase

/-! ### Section 2: Bilateral JTP Pairing Helpers (`jtpPowSeries` → `psSum`) -/

section JTPHelpers

variable (R : Type*) [CommRing R]

private lemma two_mul_triPred (r : ℕ) : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
  cases r with
  | zero => rfl
  | succ t =>
    simp only [Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)

private lemma two_mul_pentPred (r : ℕ) : 2 * (r * (3 * r - 1) / 2) = r * (3 * r - 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [hs]; exact ⟨s * (3 * (s + s) - 1), by ring⟩
  · have hodd : 3 * (2 * s + 1) - 1 = 2 * (3 * s + 1) := by omega
    rw [hs, hodd]; exact ⟨(2 * s + 1) * (3 * s + 1), by ring⟩

private lemma jtpPowExp_nat {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) (r : ℕ) :
    2 * jtpPowExp k s (r : ℤ) = k * (r * (r + 1)) - 2 * s * r := by
  have hc := jtpPowExp_cast hs0 hsk (r : ℤ)
  have h2 := two_mul_triInt (r : ℤ)
  have hZ : (2 : ℤ) * (jtpPowExp k s (r : ℤ) : ℤ) =
      (k : ℤ) * ((r : ℤ) * ((r : ℤ) + 1)) - 2 * (s : ℤ) * (r : ℤ) := by
    linear_combination 2 * hc + (k : ℤ) * h2
  have hle : 2 * s * r ≤ k * (r * (r + 1)) := by nlinarith
  zify [hle]; exact hZ

private lemma jtpPowExp_neg_nat {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) (r : ℕ) :
    2 * jtpPowExp k s (-(r : ℤ)) = k * (r * (r - 1)) + 2 * s * r := by
  have hc := jtpPowExp_cast hs0 hsk (-(r : ℤ))
  have h2 := two_mul_triInt (-(r : ℤ))
  have hZ : (2 : ℤ) * (jtpPowExp k s (-(r : ℤ)) : ℤ) =
      (k : ℤ) * (-(r : ℤ) * (-(r : ℤ) + 1)) + 2 * (s : ℤ) * (r : ℤ) := by
    linear_combination 2 * hc + (k : ℤ) * h2
  cases r with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_mul] at hZ ⊢
    omega
  | succ t =>
    simp only [Nat.add_sub_cancel]
    zify
    push_cast at hZ
    linear_combination hZ

/-- Symmetric pairing of `jtpPowSeries R k s` (`m = 0` and `±r` for `r ≥ 1`):
`f(-q^s, -q^{k-s}) = 1 + ∑_{r ≥ 1} (-1)^r (q^{jtpPowExp k s (-r)} + q^{jtpPowExp k s r})`. -/
private theorem fTheta_neg_eq_psSum_symm {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) :
    fTheta (-((X : R⟦X⟧) ^ s)) (-((X : R⟦X⟧) ^ (k - s))) =
      psSum fun r ↦
        if r = 0 then (1 : R⟦X⟧)
        else (-1 : R⟦X⟧) ^ r *
          ((X : R⟦X⟧) ^ jtpPowExp k s (-(r : ℤ)) + (X : R⟦X⟧) ^ jtpPowExp k s (r : ℤ)) := by
  rw [jacobi_triple_product_neg_pow R hs0 hsk, jtpPowSeries_eq_psBilateralSum R hs0 hsk,
    psBilateralSum]
  have hord_pos : ∀ (n d : ℕ), d < n →
      (((n : ℤ).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ jtpPowExp k s (n : ℤ)).coeff d = 0 := by
    intro n d hd
    have hgt : d < jtpPowExp k s (n : ℤ) := by
      have h2 := jtpPowExp_nat hs0 hsk n
      have h1 : 2 * s * n + 2 * n ≤ k * (n * (n + 1)) := by
        have hks : 2 * (s + 1) ≤ k * (n + 1) := by nlinarith
        nlinarith
      omega
    rw [mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hgt)]
  have h0 : jtpPowExp k s 0 = 0 := by
    have h2 := jtpPowExp_nat hs0 hsk 0
    simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.sub_zero] at h2
    omega
  rw [psSum_succ hord_pos, Nat.cast_zero, h0, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    pow_zero, mul_one]
  conv_rhs =>
    rw [psSum_succ (fun n d hd ↦ by
      by_cases hn0 : n = 0
      · omega
      · rw [ite_eq_right hn0, mul_add, map_add]
        have h1 : d < jtpPowExp k s (-(n : ℤ)) := by
          have h2 := jtpPowExp_neg_nat hs0 hsk n
          have : 2 * n ≤ 2 * s * n := by nlinarith
          omega
        have h2' : d < jtpPowExp k s (n : ℤ) := by
          have h2 := jtpPowExp_nat hs0 hsk n
          have hks : 2 * (s + 1) ≤ k * (n + 1) := by nlinarith
          have : 2 * s * n + 2 * n ≤ k * (n * (n + 1)) := by nlinarith
          omega
        rw [mul_comm ((-1 : R⟦X⟧) ^ n), PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h1),
          mul_comm ((-1 : R⟦X⟧) ^ n), PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h2'),
          add_zero])]
  rw [ite_eq_left rfl, add_assoc, ← psSum_add]
  congr 1
  refine psSum_congr fun n ↦ ?_
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  have hsgn1 : ((((n + 1 : ℕ) : ℤ).negOnePow : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ (n + 1) := by
    rw [Int.coe_negOnePow_natCast]; simp
  have hsgn2 : (((-(n + 1 : ℤ)).negOnePow : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ (n + 1) := by
    rw [Int.negOnePow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
      Int.coe_negOnePow_natCast]
    simp
  rw [hsgn1, hsgn2, show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl]
  ring

/-- Paired form of `jtpPowSeries R k s` (`m = r` and `m = -(r+1)` for `r ≥ 0`):
`f(-q^s, -q^{k-s}) = ∑_{r ≥ 0} (-1)^r (q^{jtpPowExp k s r} - q^{jtpPowExp k s (-(r+1))})`. -/
private theorem fTheta_neg_eq_psSum_pairs {k s : ℕ} (hs0 : 0 < s) (hsk : s < k) :
    fTheta (-((X : R⟦X⟧) ^ s)) (-((X : R⟦X⟧) ^ (k - s))) =
      psSum fun r ↦
        (-1 : R⟦X⟧) ^ r *
          ((X : R⟦X⟧) ^ jtpPowExp k s (r : ℤ) - (X : R⟦X⟧) ^ jtpPowExp k s (-(r + 1 : ℤ))) := by
  rw [jacobi_triple_product_neg_pow R hs0 hsk, jtpPowSeries_eq_psBilateralSum R hs0 hsk,
    psBilateralSum, ← psSum_add]
  refine psSum_congr fun r ↦ ?_
  have hsgn1 : ((((r : ℕ) : ℤ).negOnePow : ℤ) : R⟦X⟧) = (-1 : R⟦X⟧) ^ r := by
    rw [Int.coe_negOnePow_natCast]; simp
  have hsgn2 : (((-(r + 1 : ℤ)).negOnePow : ℤ) : R⟦X⟧) = -((-1 : R⟦X⟧) ^ r) := by
    rw [Int.negOnePow_neg, show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
      Int.coe_negOnePow_natCast]
    simp [pow_succ]
  rw [hsgn1, hsgn2]
  ring

/-- Helper converting `bailey_pair_limit` at `(a, q) = (X², X²)` into a cleared-denominator
`eulerProdPow R 2` identity:
`f(-q²) * ∑_{k ≥ 0} q^{2k² + 2k} β_k = ∑_{r ≥ 0} (1 - q²) q^{2r² + 2r} α_r`. -/
private theorem eulerProdPow2_mul_bailey_sq {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) α β) :
    eulerProdPow R 2 * psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * k + 2 * k) * β k) =
      psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * α r)) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := congrArg ((1 - (X : R⟦X⟧) ^ 2) * ·) (bailey_pair_limit hQ hpair)
  have hprod2 : (1 - (X : R⟦X⟧) ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2 * (X ^ 2)) (X ^ 2) =
      eulerProdPow R 2 := (qPochhammerInf_shift (a := (X : R⟦X⟧) ^ 2) hQ).symm
  have hexp_k : ∀ k : ℕ, ((X : R⟦X⟧) ^ 2) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * k) =
      (X : R⟦X⟧) ^ (2 * k * k + 2 * k) := fun k ↦ by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hL : psSum (fun k ↦ ((X : R⟦X⟧) ^ 2) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * k) * β k) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * k + 2 * k) * β k) :=
    psSum_congr fun k ↦ by rw [hexp_k]
  have hord : ∀ r d, d < r → ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * α r).coeff d = 0 := fun r d hd ↦ by
    rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hR : (1 - (X : R⟦X⟧) ^ 2) *
      psSum (fun r ↦ ((X : R⟦X⟧) ^ 2) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * r) * α r) =
      psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * α r)) := by
    rw [psSum_congr (fun r ↦ by rw [hexp_k]), ← psSum_mul_left _ hord]
  rw [← mul_assoc, hprod2, hL, hR] at hlim
  exact hlim

end JTPHelpers

/-! ### Section 3: Mod-5 Triple (`LN_p024_qs_01`, `LN_p024_qs_02a`, `LN_p024_qs_02b`) -/

section Mod5P24

variable (R : Type*) [CommRing R]

/-- LHS series of Book p. 24, Entry 1 (`LN_p024_qs_01`):
`∑_{n ≥ 0} (-1)^n q^{3n²} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series1 : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 2a (`LN_p024_qs_02a`):
`∑_{n ≥ 0} (-1)^n q^{3n² - 2n} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series2a : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n - 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 2b (`LN_p024_qs_02b`):
`∑_{n ≥ 0} (-1)^n q^{3n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n)`. -/
noncomputable def p24Series2b : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n + 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Cleared-denominator form of `LN_p024_qs_01`:
`f(-q²) * ∑_{n ≥ 0} (-1)^n q^{3n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q³)`. -/
theorem eulerProdPow2_mul_p24Series1 :
    eulerProdPow R 2 * p24Series1 R = fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hb := bressoud_change_base PowerSeries.constantCoeff_X (unitBaileyPair R)
  rw [one_pow, one_mul] at hb
  have hβ : ∀ n, PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R⟦X⟧) ^ (n - k) * (X : R⟦X⟧) ^ ((n - k) * (n - k)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - k)) 1 *
            unitBaileyBeta R k =
      (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
    intro n
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, unitBaileyBeta, mul_one]
      have hinv := invOfUnit_mul_invOfUnit
        (constantCoeff_qPochhammer_eq_one (a := (-X : R⟦X⟧)) (q := X) (by simp) (2 * n))
        (constantCoeff_qPochhammer_eq_one (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2) hQ n)
      rw [qPochhammer_neg_X_denom] at hinv
      calc PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1 *
            ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)
          = (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
              (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1 *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) := by ring
        _ = _ := by rw [hinv]
    · intro k _ hk0
      cases k with | zero => exact absurd rfl hk0 | succ m => simp [unitBaileyBeta]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hlim := bailey_pair_limit hQ (hb.congr_beta hβ)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl] at hlim
  have hL : psSum (fun k ↦ (1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * k) *
        ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1)) =
      p24Series1 R := by
    unfold p24Series1
    refine psSum_congr fun k ↦ ?_
    rw [one_pow, one_mul, ← pow_mul]
    calc (X : R⟦X⟧) ^ (2 * (k * k)) *
          ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
            PowerSeries.invOfUnit
              (qPochhammer (-X : R⟦X⟧) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1)
        = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * (k * k)) * (X : R⟦X⟧) ^ (k * k)) *
            PowerSeries.invOfUnit
              (qPochhammer (-X : R⟦X⟧) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1 := by ring
      _ = _ := by rw [← pow_add, show 2 * (k * k) + k * k = 3 * k * k by ring]
  have hR : psSum (fun r ↦ (1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * r) * unitBaileyAlpha R r) =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) := by
    have hft := fTheta_neg_eq_psSum_symm R (k := 5) (s := 2) (by decide) (by decide)
    rw [show 5 - 2 = 3 by decide] at hft
    rw [hft]
    refine psSum_congr fun r ↦ ?_
    cases r with
    | zero => simp [unitBaileyAlpha]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), one_pow, one_mul, ← pow_mul, unitBaileyAlpha]
      have he1 : 2 * ((m + 1) * (m + 1)) + (m + 1) * m / 2 = jtpPowExp 5 2 (-((m + 1 : ℕ) : ℤ)) := by
        have h1 := jtpPowExp_neg_nat (k := 5) (s := 2) (by decide) (by decide) (m + 1)
        have h2 := two_mul_triPred (m + 1)
        simp only [Nat.add_sub_cancel] at h1 h2
        nlinarith
      have he2 : jtpPowExp 5 2 (-((m + 1 : ℕ) : ℤ)) + (m + 1) = jtpPowExp 5 2 ((m + 1 : ℕ) : ℤ) := by
        have h1 := jtpPowExp_nat (k := 5) (s := 2) (by decide) (by decide) (m + 1)
        have h2 := jtpPowExp_neg_nat (k := 5) (s := 2) (by decide) (by decide) (m + 1)
        simp only [Nat.add_sub_cancel] at h2
        have hle : 2 * 2 * (m + 1) ≤ 5 * ((m + 1) * (m + 1 + 1)) := by nlinarith
        zify [hle] at h1; zify at h2 ⊢; linarith
      calc (X : R⟦X⟧) ^ (2 * ((m + 1) * (m + 1))) *
            ((-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 + (X : R⟦X⟧) ^ (m + 1)))
          = (-1 : R⟦X⟧) ^ (m + 1) *
              (((X : R⟦X⟧) ^ (2 * ((m + 1) * (m + 1))) * (X : R⟦X⟧) ^ ((m + 1) * m / 2)) +
               ((X : R⟦X⟧) ^ (2 * ((m + 1) * (m + 1))) * (X : R⟦X⟧) ^ ((m + 1) * m / 2)) *
                 (X : R⟦X⟧) ^ (m + 1)) := by ring
        _ = _ := by rw [← pow_add, he1, ← pow_add, he2]
  rw [← hL, ← hR]
  exact hlim

/-- Catalog ID: LN_p024_qs_01 -/
theorem p24_qs_01 :
    p24Series1 R =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series1 R)

/-- Cleared-denominator form of `LN_p024_qs_02b`:
`f(-q²) * ∑_{n ≥ 0} (-1)^n q^{3n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁴)`. -/
theorem eulerProdPow2_mul_p24Series2b :
    eulerProdPow R 2 * p24Series2b R = fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have h1pX : (1 + (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have h1X2 : (1 - (X : R⟦X⟧) ^ 2).constantCoeff = 1 := by simp
  have hb := isBaileyPair_mul_const (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1)
    (bressoud_change_base PowerSeries.constantCoeff_X (unitBaileyPair_q R))
  have hβ : ∀ n, PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
        (PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) * X)) X (2 * n)) 1 *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ (n - k) * (X : R⟦X⟧) ^ ((n - k) * (n - k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - k)) 1 *
              unitBaileyBeta R k) =
      (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
    intro n
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, unitBaileyBeta, mul_one, show (X : R⟦X⟧) * X = X ^ 2 by ring]
      have hcc1 : (qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) (2 * n)
      have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hQ n
      have hinv : PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n)) 1 *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
        rw [invOfUnit_mul_invOfUnit h1pX hcc1, invOfUnit_mul_invOfUnit (by simp [h1pX, hcc1]) hcc2,
          qPochhammer_neg_X_denom_succ]
      calc PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
            (PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n)) 1 *
              ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1))
          = (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
              (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
                PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n)) 1 *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) := by ring
        _ = _ := by rw [hinv]
    · intro k _ hk0
      cases k with | zero => exact absurd rfl hk0 | succ m => simp [unitBaileyBeta]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hlim := eulerProdPow2_mul_bailey_sq R (hb.congr_beta hβ)
  have hL : psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * k + 2 * k) *
        ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) (X ^ 2) (k + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1)) =
      p24Series2b R := by
    unfold p24Series2b
    refine psSum_congr fun k ↦ ?_
    calc (X : R⟦X⟧) ^ (2 * k * k + 2 * k) * ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) (X ^ 2) (k + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1)
        = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * k * k + 2 * k) * (X : R⟦X⟧) ^ (k * k)) *
            PowerSeries.invOfUnit
              (qPochhammer (-X : R⟦X⟧) (X ^ 2) (k + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1 := by ring
      _ = _ := by rw [← pow_add, show 2 * k * k + 2 * k + k * k = 3 * k * k + 2 * k by ring]
  have hR : psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) *
        (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
          ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
            (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2))))) =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) := by
    have hft := fTheta_neg_eq_psSum_pairs R (k := 5) (s := 1) (by decide) (by decide)
    rw [pow_one, show 5 - 1 = 4 by decide] at hft
    rw [hft]
    refine psSum_congr fun r ↦ ?_
    have hinv_comb : (1 - (X : R⟦X⟧) ^ 2) *
        (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1) = 1 := by
      rw [invOfUnit_mul_invOfUnit h1pX h1X, show (1 + (X : R⟦X⟧)) * (1 - X) = 1 - X ^ 2 by ring,
        mul_invOfUnit_of_eq_one h1X2]
    have he1 : 2 * r * r + 2 * r + r * (r - 1) / 2 = jtpPowExp 5 1 (r : ℤ) := by
      have h1 := jtpPowExp_nat (k := 5) (s := 1) (by decide) (by decide) r
      have h2 := two_mul_triPred r
      cases r with
      | zero => simp at h1 ⊢; omega
      | succ t =>
        have hle : 2 * 1 * (t + 1) ≤ 5 * ((t + 1) * (t + 1 + 1)) := by nlinarith
        simp only [Nat.add_sub_cancel] at h2 ⊢
        zify [hle] at h1; zify at h2 ⊢; nlinarith
    have he2 : jtpPowExp 5 1 (r : ℤ) + (2 * r + 1) = jtpPowExp 5 1 (-(r + 1 : ℤ)) := by
      have h1 := jtpPowExp_nat (k := 5) (s := 1) (by decide) (by decide) r
      have h2 := jtpPowExp_neg_nat (k := 5) (s := 1) (by decide) (by decide) (r + 1)
      rw [show -((r + 1 : ℕ) : ℤ) = -(r + 1 : ℤ) by push_cast; rfl] at h2
      have hle : 2 * 1 * r ≤ 5 * (r * (r + 1)) := by nlinarith
      simp only [Nat.add_sub_cancel] at h2
      zify [hle] at h1; zify at h2 ⊢; linarith
    calc (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) *
          (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
            ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
              (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2))))
        = ((1 - (X : R⟦X⟧) ^ 2) *
            (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1)) *
            ((-1 : R⟦X⟧) ^ r *
              (((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * (X : R⟦X⟧) ^ (r * (r - 1) / 2)) -
               ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * (X : R⟦X⟧) ^ (r * (r - 1) / 2)) *
                 (X : R⟦X⟧) ^ (2 * r + 1))) := by ring
      _ = _ := by rw [hinv_comb, one_mul, ← pow_add, he1, ← pow_add, he2]
  rw [hL, hR] at hlim
  exact hlim

/-- Catalog ID: LN_p024_qs_02b -/
theorem p24_qs_02b :
    p24Series2b R =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series2b R)

/-- Direct telescoping identity between `LN_p024_qs_02a` and `LN_p024_qs_02b`:
`T_n - U_n = H_n - H_{n-1}` where `H_n = (-1)^n q^{3n² + 4n + 1} / ((-q; q²)_{n+1} (q⁴; q⁴)_n)`. -/
theorem p24Series2a_eq_p24Series2b : p24Series2a R = p24Series2b R := by
  let T : ℕ → R⟦X⟧ := fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n - 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1
  let U : ℕ → R⟦X⟧ := fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n + 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1
  let H : ℕ → R⟦X⟧ := fun n ↦
    if n = 0 then 0
    else (-1 : R⟦X⟧) ^ (n - 1) * (X : R⟦X⟧) ^ (3 * (n - 1) * (n - 1) + 4 * (n - 1) + 1) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (n - 1)) 1
  have htele : ∀ n : ℕ, T n - U n = H (n + 1) - H n := by
    intro n
    have hD_cc : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) *
        qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0)]
    apply (isUnit_of_constantCoeff_eq_one hD_cc).mul_right_cancel
    have hinvD := invOfUnit_mul_of_eq_one hD_cc
    have hodd : qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) =
        qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (1 + (X : R⟦X⟧) ^ (2 * n + 1)) := by
      rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
    have hU : U n * (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) *
          qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) =
        (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n + 2 * n) := by
      dsimp only [U]; rw [mul_assoc, hinvD, mul_one]
    have hH1 : H (n + 1) * (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) *
          qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) =
        (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n + 4 * n + 1) := by
      dsimp only [H]
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, mul_assoc, hinvD, mul_one]
    have hT : T n * (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) *
          qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) =
        (1 + (X : R⟦X⟧) ^ (2 * n + 1)) * (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n - 2 * n) := by
      dsimp only [T]
      have hcc0 : (qPochhammer (-X : R⟦X⟧) (X ^ 2) n *
          qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
          constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0)]
      have hinv0 := invOfUnit_mul_of_eq_one hcc0
      calc _ = (1 + (X : R⟦X⟧) ^ (2 * n + 1)) * (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (3 * n * n - 2 * n) *
              (PowerSeries.invOfUnit
                  (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
                (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n)) := by
              rw [hodd]; ring
        _ = _ := by rw [hinv0, mul_one]
    rw [sub_mul, sub_mul, hT, hU, hH1]
    cases n with
    | zero =>
      dsimp only [H]
      rw [ite_eq_left rfl, zero_mul]
      simp
    | succ m =>
      have hH0 : H (m + 1) * (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1 + 1) *
            qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m + 1)) =
          -(1 + (X : R⟦X⟧) ^ (2 * (m + 1) + 1)) * (1 - (X : R⟦X⟧) ^ (4 * (m + 1))) *
            (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (3 * (m + 1) * (m + 1) - 2 * (m + 1)) := by
        dsimp only [H]
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
        have hcc0 : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) *
            qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one (by simp : (-X : R⟦X⟧).constantCoeff = 0),
            constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0)]
        have hinv0 := invOfUnit_mul_of_eq_one hcc0
        have h4 : qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m + 1) =
            qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m * (1 - (X : R⟦X⟧) ^ (4 * (m + 1))) := by
          rw [qPochhammer_succ, ← pow_succ', ← pow_mul]
        have hexp : 3 * m * m + 4 * m + 1 = 3 * (m + 1) * (m + 1) - 2 * (m + 1) := by
          have : 2 * (m + 1) ≤ 3 * (m + 1) * (m + 1) := by nlinarith
          zify [this]; ring
        have hsgn : (-1 : R⟦X⟧) ^ m = -((-1 : R⟦X⟧) ^ (m + 1)) := by rw [pow_succ]; ring
        calc _ = (1 + (X : R⟦X⟧) ^ (2 * (m + 1) + 1)) * (1 - (X : R⟦X⟧) ^ (4 * (m + 1))) *
                (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 4 * m + 1) *
                (PowerSeries.invOfUnit
                    (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1 *
                  (qPochhammer (-X : R⟦X⟧) (X ^ 2) (m + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m)) := by
                rw [hodd, h4]; ring
          _ = _ := by rw [hinv0, mul_one, hexp, hsgn]; ring
      rw [hH0]
      have hsub_le : 2 * (m + 1) ≤ 3 * (m + 1) * (m + 1) := by nlinarith
      have hp1 : (X : R⟦X⟧) ^ (3 * (m + 1) * (m + 1) - 2 * (m + 1)) *
          (X : R⟦X⟧) ^ (4 * (m + 1)) = (X : R⟦X⟧) ^ (3 * (m + 1) * (m + 1) + 2 * (m + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (X : R⟦X⟧) ^ (3 * (m + 1) * (m + 1) + 2 * (m + 1)) *
          (X : R⟦X⟧) ^ (2 * (m + 1) + 1) =
          (X : R⟦X⟧) ^ (3 * (m + 1) * (m + 1) + 4 * (m + 1) + 1) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (-1 : R⟦X⟧) ^ (m + 1) * (1 + (X : R⟦X⟧) ^ (2 * (m + 1) + 1)) * hp1 +
        (-1 : R⟦X⟧) ^ (m + 1) * hp2
  ext d
  rw [← sub_eq_zero, ← map_sub]
  change (psSum T - psSum U).coeff d = 0
  rw [← psSum_sub, coeff_psSum, Finset.sum_congr rfl (fun n _ ↦ htele n), Finset.sum_range_sub]
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [ite_eq_left rfl]
  rw [hH0, sub_zero]
  dsimp only [H]
  rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel]
  have hre : (-1 : R⟦X⟧) ^ d * (X : R⟦X⟧) ^ (3 * d * d + 4 * d + 1) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) (d + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) d) 1 =
      ((-1 : R⟦X⟧) ^ d *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) (d + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) d) 1) *
        (X : R⟦X⟧) ^ (3 * d * d + 4 * d + 1) := by ring
  rw [hre]
  exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)

/-- Catalog ID: LN_p024_qs_02a -/
theorem p24_qs_02a :
    p24Series2a R =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 := by
  rw [p24Series2a_eq_p24Series2b, p24_qs_02b]

end Mod5P24

/-! ### Section 4: Mod-7 Rogers–Selberg Triple (`LN_p024_qs_03`, `LN_p024_qs_04`, `LN_p024_qs_05`) -/

section Mod7P24

variable (R : Type*) [CommRing R]

/-- LHS series of Book p. 24, Entry 3 (`LN_p024_qs_03`):
`∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series3 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n + 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 4 (`LN_p024_qs_04`):
`∑_{n ≥ 0} q^{2n²} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
noncomputable def p24Series4 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- LHS series of Book p. 24, Entry 5 (`LN_p024_qs_05`):
`∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n)`. -/
noncomputable def p24Series5 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n + 2 * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Rogers–Selberg Bailey pair relative to `(1, q²)` for `LN_p024_qs_04`:
`α_r = q^{r²} * unitBaileyAlpha R r`, `β_n = 1 / ((-q; q²)_n (q⁴; q⁴)_n)`.
Derived from `unitBaileyPair` by one step of `bailey_lemma_weak` followed by `bressoud_change_base`. -/
private theorem rogersSelbergPair4 :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (X : R⟦X⟧) ^ (r * r) * unitBaileyAlpha R r)
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hw := bailey_lemma_weak PowerSeries.constantCoeff_X (unitBaileyPair R)
  have hαw : ∀ r, (1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) * unitBaileyAlpha R r =
      (X : R⟦X⟧) ^ (r * r) * unitBaileyAlpha R r := fun r ↦ by rw [one_pow, one_mul]
  have hβw : ∀ n, ∑ k ∈ Finset.range (n + 1),
        (1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 * unitBaileyBeta R k =
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 := by
    intro n
    rw [Finset.sum_eq_single 0]
    · simp [unitBaileyBeta]
    · intro k _ hk0
      cases k with | zero => exact absurd rfl hk0 | succ m => simp [unitBaileyBeta]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hb := bressoud_change_base PowerSeries.constantCoeff_X ((hw.congr_alpha hαw).congr_beta hβw)
  rw [one_pow, one_mul] at hb
  refine hb.congr_beta fun n ↦ ?_
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (-1 : R⟦X⟧) ^ (n - k) * (X : R⟦X⟧) ^ ((n - k) * (n - k)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - k)) 1 *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 =
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 := by
    rw [← bressoud_change_base_kernel_zero PowerSeries.constantCoeff_X n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hQ _)
      (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _)]
  rw [hsum, invOfUnit_mul_invOfUnit
      (constantCoeff_qPochhammer_eq_one (a := (-X : R⟦X⟧)) (q := X) (by simp) (2 * n))
      (constantCoeff_qPochhammer_eq_one hQ n),
    qPochhammer_neg_X_denom]

/-- Cleared-denominator form of `LN_p024_qs_04`:
`f(-q²) * ∑_{n ≥ 0} q^{2n²} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q³, -q⁴)`. -/
theorem eulerProdPow2_mul_p24Series4 :
    eulerProdPow R 2 * p24Series4 R = fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 4)) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := bailey_pair_limit hQ (rogersSelbergPair4 R)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl] at hlim
  have hL : psSum (fun k ↦ (1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * k) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) =
      p24Series4 R := by
    unfold p24Series4
    refine psSum_congr fun k ↦ ?_
    rw [one_pow, one_mul, ← pow_mul, show 2 * (k * k) = 2 * k * k by ring]
  have hR : psSum (fun r ↦ (1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * r) *
        ((X : R⟦X⟧) ^ (r * r) * unitBaileyAlpha R r)) =
      fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 4)) := by
    have hft := fTheta_neg_eq_psSum_symm R (k := 7) (s := 3) (by decide) (by decide)
    rw [show 7 - 3 = 4 by decide] at hft
    rw [hft]
    refine psSum_congr fun r ↦ ?_
    cases r with
    | zero => simp [unitBaileyAlpha]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), one_pow, one_mul, ← pow_mul, unitBaileyAlpha]
      have he1 : 2 * ((m + 1) * (m + 1)) + (m + 1) * (m + 1) + (m + 1) * m / 2 =
          jtpPowExp 7 3 (-((m + 1 : ℕ) : ℤ)) := by
        have h1 := jtpPowExp_neg_nat (k := 7) (s := 3) (by decide) (by decide) (m + 1)
        have h2 := two_mul_triPred (m + 1)
        simp only [Nat.add_sub_cancel] at h1 h2
        nlinarith
      have he2 : jtpPowExp 7 3 (-((m + 1 : ℕ) : ℤ)) + (m + 1) =
          jtpPowExp 7 3 ((m + 1 : ℕ) : ℤ) := by
        have h1 := jtpPowExp_nat (k := 7) (s := 3) (by decide) (by decide) (m + 1)
        have h2 := jtpPowExp_neg_nat (k := 7) (s := 3) (by decide) (by decide) (m + 1)
        simp only [Nat.add_sub_cancel] at h2
        have hle : 2 * 3 * (m + 1) ≤ 7 * ((m + 1) * (m + 1 + 1)) := by nlinarith
        zify [hle] at h1; zify at h2 ⊢; linarith
      calc (X : R⟦X⟧) ^ (2 * ((m + 1) * (m + 1))) *
            ((X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
              ((-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * m / 2) * (1 + (X : R⟦X⟧) ^ (m + 1))))
          = (-1 : R⟦X⟧) ^ (m + 1) *
              (((X : R⟦X⟧) ^ (2 * ((m + 1) * (m + 1))) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
                  (X : R⟦X⟧) ^ ((m + 1) * m / 2)) +
               ((X : R⟦X⟧) ^ (2 * ((m + 1) * (m + 1))) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
                  (X : R⟦X⟧) ^ ((m + 1) * m / 2)) * (X : R⟦X⟧) ^ (m + 1)) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, he1, ← pow_add, he2]
  rw [← hL, ← hR]
  exact hlim

/-- Catalog ID: LN_p024_qs_04 -/
theorem p24_qs_04 :
    p24Series4 R =
      fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 4)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series4 R)

/-- Cleared-denominator form of `LN_p024_qs_03`:
`f(-q²) * ∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_n (q⁴; q⁴)_n) = f(-q², -q⁵)`.
Derived from `rogersSelbergPair4` via `isBaileyPair_a_of_a_mul_q`. -/
theorem eulerProdPow2_mul_p24Series3 :
    eulerProdPow R 2 * p24Series3 R = fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 5)) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1X2 : (1 - (X : R⟦X⟧) ^ 2).constantCoeff = 1 := by simp
  let P : ℕ → R⟦X⟧ := fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (3 * r - 1) / 2)
  let α3 : ℕ → R⟦X⟧ := fun r ↦
    (1 - (X : R⟦X⟧) ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ 2) 1 * P r
  let β3tilde : ℕ → R⟦X⟧ := fun n ↦
    ∑ r ∈ Finset.range (n + 1),
      α3 r * PowerSeries.invOfUnit
        (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
          qPochhammer ((X : R⟦X⟧) ^ 2 * (X ^ 2)) (X ^ 2) (n + r)) 1
  have hpair3_raw : IsBaileyPair ((1 : R⟦X⟧) * (X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (1 - (1 : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (2 * r + 1)) *
        PowerSeries.invOfUnit (1 - (1 : R⟦X⟧) * (X : R⟦X⟧) ^ 2) 1 * P r)
      β3tilde := by
    intro n
    dsimp only [β3tilde, α3]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [one_mul, ← pow_mul, show 2 * (2 * r + 1) = 4 * r + 2 by ring]
  have hdrop := isBaileyPair_a_of_a_mul_q (a := (1 : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2)
    (by simp) hQ hpair3_raw
  have hα_match : ∀ r, (P r - if r = 0 then 0 else (1 : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (2 * r - 1) * P (r - 1)) =
      (X : R⟦X⟧) ^ (r * r) * unitBaileyAlpha R r := by
    intro r
    cases r with
    | zero => simp [P, unitBaileyAlpha]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, one_mul, ← pow_mul]
      dsimp only [P]
      rw [unitBaileyAlpha]
      have he1 : (m + 1) * (3 * (m + 1) - 1) / 2 = (m + 1) * (m + 1) + (m + 1) * m / 2 := by
        have h1 := two_mul_pentPred (m + 1)
        have h2 := two_mul_triPred (m + 1)
        simp only [Nat.add_sub_cancel] at h2
        have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
        rw [hsub] at h1 ⊢; nlinarith
      have he2 : 2 * (2 * (m + 1) - 1) + m * (3 * m - 1) / 2 =
          (m + 1) * (m + 1) + (m + 1) * m / 2 + (m + 1) := by
        have h1 := two_mul_pentPred m
        have h2 := two_mul_triPred (m + 1)
        simp only [Nat.add_sub_cancel] at h2
        cases m with
        | zero => simp
        | succ t =>
          have hsub1 : 2 * (t + 1 + 1) - 1 = 2 * t + 3 := by omega
          have hsub2 : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
          rw [hsub1]; rw [hsub2] at h1 ⊢; nlinarith
      have hsgn : -((-1 : R⟦X⟧) ^ m) = (-1 : R⟦X⟧) ^ (m + 1) := by rw [pow_succ]; ring
      calc (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) - 1) / 2) -
            (X : R⟦X⟧) ^ (2 * (2 * (m + 1) - 1)) *
              ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (3 * m - 1) / 2))
          = (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) - 1) / 2) +
              (-((-1 : R⟦X⟧) ^ m)) *
                ((X : R⟦X⟧) ^ (2 * (2 * (m + 1) - 1)) * (X : R⟦X⟧) ^ (m * (3 * m - 1) / 2)) := by ring
        _ = (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1) + (m + 1) * m / 2) +
              (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1) + (m + 1) * m / 2 + (m + 1)) := by
              rw [← pow_add, he1, he2, hsgn]
        _ = _ := by rw [pow_add, pow_add]; ring
  have hβ_eq : ∀ n, β3tilde n = PowerSeries.invOfUnit
      (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
    intro n
    rw [(hdrop.congr_alpha hα_match) n, ← rogersSelbergPair4 R n]
  have hpair3 : IsBaileyPair ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) α3
      (fun n ↦ PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) := by
    intro n; dsimp only; rw [← hβ_eq n]
  have hlim := eulerProdPow2_mul_bailey_sq R hpair3
  have hR : psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * α3 r)) =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 5)) := by
    have hft := fTheta_neg_eq_psSum_pairs R (k := 7) (s := 2) (by decide) (by decide)
    rw [show 7 - 2 = 5 by decide] at hft
    rw [hft]
    refine psSum_congr fun r ↦ ?_
    dsimp only [α3, P]
    have hinv := mul_invOfUnit_of_eq_one h1X2
    have he1 : 2 * r * r + 2 * r + r * (3 * r - 1) / 2 = jtpPowExp 7 2 (r : ℤ) := by
      have h1 := jtpPowExp_nat (k := 7) (s := 2) (by decide) (by decide) r
      have h2 := two_mul_pentPred r
      cases r with
      | zero => simp at h1 ⊢; omega
      | succ t =>
        have hsub : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
        have hle : 2 * 2 * (t + 1) ≤ 7 * ((t + 1) * (t + 1 + 1)) := by nlinarith
        rw [hsub] at h2 ⊢
        zify [hle] at h1; zify at h2 ⊢; nlinarith
    have he2 : jtpPowExp 7 2 (r : ℤ) + (4 * r + 2) = jtpPowExp 7 2 (-(r + 1 : ℤ)) := by
      have h1 := jtpPowExp_nat (k := 7) (s := 2) (by decide) (by decide) r
      have h2 := jtpPowExp_neg_nat (k := 7) (s := 2) (by decide) (by decide) (r + 1)
      rw [show -((r + 1 : ℕ) : ℤ) = -(r + 1 : ℤ) by push_cast; rfl] at h2
      have hle : 2 * 2 * r ≤ 7 * (r * (r + 1)) := by nlinarith
      simp only [Nat.add_sub_cancel] at h2
      zify [hle] at h1; zify at h2 ⊢; linarith
    calc (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) *
          ((1 - (X : R⟦X⟧) ^ (4 * r + 2)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ 2) 1 *
            ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (3 * r - 1) / 2))))
        = ((1 - (X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ 2) 1) *
            ((-1 : R⟦X⟧) ^ r *
              (((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * (X : R⟦X⟧) ^ (r * (3 * r - 1) / 2)) -
               ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * (X : R⟦X⟧) ^ (r * (3 * r - 1) / 2)) *
                 (X : R⟦X⟧) ^ (4 * r + 2))) := by ring
      _ = _ := by rw [hinv, one_mul, ← pow_add, he1, ← pow_add, he2]
  rw [hR] at hlim
  exact hlim

/-- Catalog ID: LN_p024_qs_03 -/
theorem p24_qs_03 :
    p24Series3 R =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 5)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series3 R)

/-- Cleared-denominator form of `LN_p024_qs_05`:
`f(-q²) * ∑_{n ≥ 0} q^{2n² + 2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n) = f(-q, -q⁶)`.
Derived from `unitBaileyPair_q` via `bailey_lemma_weak` and `bressoud_change_base`. -/
theorem eulerProdPow2_mul_p24Series5 :
    eulerProdPow R 2 * p24Series5 R = fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 6)) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have h1pX : (1 + (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have h1X2 : (1 - (X : R⟦X⟧) ^ 2).constantCoeff = 1 := by simp
  have hw := bailey_lemma_weak PowerSeries.constantCoeff_X (unitBaileyPair_q R)
  have hβw : ∀ n, ∑ k ∈ Finset.range (n + 1),
        (X : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 * unitBaileyBeta R k =
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 := by
    intro n
    rw [Finset.sum_eq_single 0]
    · simp [unitBaileyBeta]
    · intro k _ hk0
      cases k with | zero => exact absurd rfl hk0 | succ m => simp [unitBaileyBeta]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hb := isBaileyPair_mul_const (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1)
    (bressoud_change_base PowerSeries.constantCoeff_X (hw.congr_beta hβw))
  have hβ : ∀ n, PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
        (PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) * X)) X (2 * n)) 1 *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R⟦X⟧) ^ (n - k) * (X : R⟦X⟧) ^ ((n - k) * (n - k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - k)) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) =
      PowerSeries.invOfUnit
        (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
    intro n
    have hsum : ∑ k ∈ Finset.range (n + 1),
        (-1 : R⟦X⟧) ^ (n - k) * (X : R⟦X⟧) ^ ((n - k) * (n - k)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 := by
      rw [← bressoud_change_base_kernel_zero PowerSeries.constantCoeff_X n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hQ _)
        (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X _)]
    rw [hsum, show (X : R⟦X⟧) * X = X ^ 2 by ring, ← mul_assoc]
    have hcc1 : (qPochhammer (-((X : R⟦X⟧) ^ 2)) X (2 * n)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) (2 * n)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hQ n
    rw [invOfUnit_mul_invOfUnit h1pX hcc1, invOfUnit_mul_invOfUnit (by simp [h1pX, hcc1]) hcc2,
      qPochhammer_neg_X_denom_succ]
  have hlim := eulerProdPow2_mul_bailey_sq R (hb.congr_beta hβ)
  have hR : psSum (fun r ↦ (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) *
        (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
          ((X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
            ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
              (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2)))))) =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 6)) := by
    have hft := fTheta_neg_eq_psSum_pairs R (k := 7) (s := 1) (by decide) (by decide)
    rw [pow_one, show 7 - 1 = 6 by decide] at hft
    rw [hft]
    refine psSum_congr fun r ↦ ?_
    have hinv_comb : (1 - (X : R⟦X⟧) ^ 2) *
        (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1) = 1 := by
      rw [invOfUnit_mul_invOfUnit h1pX h1X, show (1 + (X : R⟦X⟧)) * (1 - X) = 1 - X ^ 2 by ring,
        mul_invOfUnit_of_eq_one h1X2]
    have he1 : 2 * r * r + 2 * r + r + r * r + r * (r - 1) / 2 = jtpPowExp 7 1 (r : ℤ) := by
      have h1 := jtpPowExp_nat (k := 7) (s := 1) (by decide) (by decide) r
      have h2 := two_mul_triPred r
      cases r with
      | zero => simp at h1 ⊢; omega
      | succ t =>
        have hle : 2 * 1 * (t + 1) ≤ 7 * ((t + 1) * (t + 1 + 1)) := by nlinarith
        simp only [Nat.add_sub_cancel] at h2 ⊢
        zify [hle] at h1; zify at h2 ⊢; nlinarith
    have he2 : jtpPowExp 7 1 (r : ℤ) + (2 * r + 1) = jtpPowExp 7 1 (-(r + 1 : ℤ)) := by
      have h1 := jtpPowExp_nat (k := 7) (s := 1) (by decide) (by decide) r
      have h2 := jtpPowExp_neg_nat (k := 7) (s := 1) (by decide) (by decide) (r + 1)
      rw [show -((r + 1 : ℕ) : ℤ) = -(r + 1 : ℤ) by push_cast; rfl] at h2
      have hle : 2 * 1 * r ≤ 7 * (r * (r + 1)) := by nlinarith
      simp only [Nat.add_sub_cancel] at h2
      zify [hle] at h1; zify at h2 ⊢; linarith
    calc (1 - (X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) *
          (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
            ((X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
              ((1 - (X : R⟦X⟧) ^ (2 * r + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
                (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1) / 2)))))
        = ((1 - (X : R⟦X⟧) ^ 2) *
            (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1)) *
            ((-1 : R⟦X⟧) ^ r *
              (((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * (X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
                  (X : R⟦X⟧) ^ (r * (r - 1) / 2)) -
               ((X : R⟦X⟧) ^ (2 * r * r + 2 * r) * (X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
                  (X : R⟦X⟧) ^ (r * (r - 1) / 2)) * (X : R⟦X⟧) ^ (2 * r + 1))) := by ring
      _ = _ := by rw [hinv_comb, one_mul, ← pow_add, ← pow_add, ← pow_add, he1, ← pow_add, he2]
  rw [hR] at hlim
  exact hlim

/-- Catalog ID: LN_p024_qs_05 -/
theorem p24_qs_05 :
    p24Series5 R =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 6)) * PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p24Series5 R)

end Mod7P24

end LostNotebook.Wave3.SlaterP24
