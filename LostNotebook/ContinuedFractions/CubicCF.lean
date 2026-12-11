/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.QContinuedFraction
public import LostNotebook.Core.HeineBailey
public import LostNotebook.FortyIdentities.Basic

/-!
# Ramanujan's Cubic Continued Fraction (Lost Notebook p. 366 & p. 44)

This module proves all 9 `cubic_cf` catalog entries for Ramanujan's cubic continued fraction
$$\tilde{G}_3(q) = \cfrac{1}{1 + \cfrac{q + q^2}{1 + \cfrac{q^2 + q^4}{1 + \cfrac{q^3 + q^6}{1 + \cdots}}}}$$
(`cubicCF R` in `R⟦X⟧`), together with formal disproofs of the two genuine Ramanujan manuscript
slips on p. 366 (`LN_p366_eq15b1` and `LN_p366_eq15c1`).

## Main results
* `LN_p366_eq15a`: `cubicCF R * (q³; q⁶)_∞³ = (q; q²)_∞` (plus `eulerProd` and `[Field K]` forms).
* `LN_p366_mod_neg`: `cubicCF(q) * cubicCF(-q) = cubicCF(q²)`.
* `LN_p366_eq15b1`: corrected `ψ(q⁹) (1 + q cubicCF(q³)) = ψ(q) cubicCF(q³)` plus formal disproof
  of Ramanujan's slip (`ψ(q³)` in place of `ψ(q⁹)`).
* `LN_p366_eq15c1`: corrected `φ(-q) = φ(-q⁹) (1 - 2 q cubicCF(q³))` plus formal disproof of
  Ramanujan's slip (`φ(-q³)` in place of `φ(-q⁹)`).
* `LN_p366_mod_q2`: `cubicCF(q)² + 2 q cubicCF(q) cubicCF(q²)² = cubicCF(q²)`.
* `LN_p366_eq15d1`: `(1 - 3 q cubicCF(q³) + 4 q³ cubicCF(q³)³) f(-q⁹)³ = cubicCF(q³) f(-q)³`.
* `LN_p366_eq15b2`: `ψ(q³)⁴ (1 + q cubicCF(q)³) = ψ(q)⁴ cubicCF(q)³`.
* `LN_p366_eq15c2`: `φ(-q)⁴ = φ(-q³)⁴ (1 - 8 q cubicCF(q)³)`.
* `LN_p366_eq15d2`: `((1 + 4 q cubicCF(q)³)³ - 27 q cubicCF(q)³) f(-q³)¹² = cubicCF(q)³ f(-q)¹²`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Part 1: Finite q-Binomial Theorem and Auxiliary Hypergeometric Sums -/

section FiniteQBinomial

variable {R : Type*} [CommRing R]

/-- **Finite q-Binomial Theorem** in unit-inverse form over any commutative ring `R`:
for `q : R⟦X⟧` with `q.constantCoeff = 0`, any `z : R⟦X⟧`, and any `n : ℕ`,
`(-z; q)_n / (q; q)_n = ∑_{k=0}^n q^{k(k-1)/2} z^k / ((q; q)_k (q; q)_{n-k})`. -/
theorem qPochhammer_neg_mul_invOfUnit {q : R⟦X⟧} (hq : q.constantCoeff = 0)
    (z : R⟦X⟧) (n : ℕ) :
    qPochhammer (-z) q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 =
      ∑ k ∈ Finset.range (n + 1),
        q ^ (k * (k - 1) / 2) * z ^ k *
          PowerSeries.invOfUnit (qPochhammer q q k) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 := by
  induction n with
  | zero =>
    simp [invOfUnit_one_eq_one]
  | succ n ih =>
    have h1q : (1 - q ^ (n + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero n), hq]
    apply (isUnit_of_constantCoeff_eq_one h1q).mul_left_cancel
    rw [Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (n + 2),
        (1 - q ^ (n + 1)) * (q ^ (k * (k - 1) / 2) * z ^ k *
          PowerSeries.invOfUnit (qPochhammer q q k) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (n + 1 - k)) 1) =
        (if k ≤ n then
            q ^ (k * (k - 1) / 2) * z ^ k *
              PowerSeries.invOfUnit (qPochhammer q q k) 1 *
              PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1
          else 0) +
        (if 1 ≤ k then
            q ^ n * z *
              (q ^ ((k - 1) * (k - 1 - 1) / 2) * z ^ (k - 1) *
                PowerSeries.invOfUnit (qPochhammer q q (k - 1)) 1 *
                PowerSeries.invOfUnit (qPochhammer q q (n + 1 - k)) 1)
          else 0) := by
      intro k hk
      have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hu : IsUnit (qPochhammer q q k * qPochhammer q q (n + 1 - k)) :=
        isUnit_of_constantCoeff_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq])
      apply hu.mul_right_cancel
      have hinvk := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq k)
      have hinvnk := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (n + 1 - k))
      have hLHS : (1 - q ^ (n + 1)) * (q ^ (k * (k - 1) / 2) * z ^ k *
            PowerSeries.invOfUnit (qPochhammer q q k) 1 *
            PowerSeries.invOfUnit (qPochhammer q q (n + 1 - k)) 1) *
            (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          (1 - q ^ (n + 1)) * q ^ (k * (k - 1) / 2) * z ^ k := by
        calc _ = (1 - q ^ (n + 1)) * q ^ (k * (k - 1) / 2) * z ^ k *
              (PowerSeries.invOfUnit (qPochhammer q q k) 1 * qPochhammer q q k) *
              (PowerSeries.invOfUnit (qPochhammer q q (n + 1 - k)) 1 *
                qPochhammer q q (n + 1 - k)) := by ring
          _ = _ := by rw [hinvk, hinvnk, mul_one, mul_one]
      rw [hLHS, add_mul]
      have hA : (if k ≤ n then
            q ^ (k * (k - 1) / 2) * z ^ k *
              PowerSeries.invOfUnit (qPochhammer q q k) 1 *
              PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1
          else 0) * (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          (1 - q ^ (n + 1 - k)) * q ^ (k * (k - 1) / 2) * z ^ k := by
        by_cases hkn : k ≤ n
        · rw [ite_eq_left hkn]
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub]
          have hinv' := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (n - k))
          have hpq : qPochhammer q q (n - k + 1) = qPochhammer q q (n - k) * (1 - q ^ (n - k + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          calc _ = (1 - q ^ (n - k + 1)) * q ^ (k * (k - 1) / 2) * z ^ k *
                (PowerSeries.invOfUnit (qPochhammer q q k) 1 * qPochhammer q q k) *
                (PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * qPochhammer q q (n - k)) := by
                  rw [hpq]; ring
            _ = _ := by rw [hinvk, hinv', mul_one, mul_one]
        · rw [ite_eq_right hkn, zero_mul]
          have hkeq : k = n + 1 := by omega
          rw [hkeq, Nat.sub_self, pow_zero, sub_self, zero_mul, zero_mul]
      have hB : (if 1 ≤ k then
            q ^ n * z *
              (q ^ ((k - 1) * (k - 1 - 1) / 2) * z ^ (k - 1) *
                PowerSeries.invOfUnit (qPochhammer q q (k - 1)) 1 *
                PowerSeries.invOfUnit (qPochhammer q q (n + 1 - k)) 1)
          else 0) * (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          q ^ (n + 1 - k) * (1 - q ^ k) * q ^ (k * (k - 1) / 2) * z ^ k := by
        by_cases h1 : 1 ≤ k
        · rw [ite_eq_left h1]
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hinvj := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq j)
          have hpq : qPochhammer q q (j + 1) = qPochhammer q q j * (1 - q ^ (j + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hexp : n + j * (j - 1) / 2 = (n + 1 - (j + 1)) + (j + 1) * j / 2 := by
            have htri : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
              cases j with
              | zero => rfl
              | succ t =>
                simp only [Nat.add_sub_cancel]
                have h2 : 2 ∣ (t + 1) * t := by
                  simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
                have h1' : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
                omega
            omega
          calc _ = (1 - q ^ (j + 1)) * (q ^ n * q ^ (j * (j - 1) / 2)) * (z * z ^ j) *
                (PowerSeries.invOfUnit (qPochhammer q q j) 1 * qPochhammer q q j) *
                (PowerSeries.invOfUnit (qPochhammer q q (n + 1 - (j + 1))) 1 *
                  qPochhammer q q (n + 1 - (j + 1))) := by
                  rw [hpq]; ring
            _ = (1 - q ^ (j + 1)) * q ^ (n + j * (j - 1) / 2) * z ^ (j + 1) := by
                  rw [hinvj, hinvnk, mul_one, mul_one, ← pow_add, ← pow_succ']
            _ = q ^ (n + 1 - (j + 1)) * (1 - q ^ (j + 1)) * q ^ ((j + 1) * j / 2) * z ^ (j + 1) := by
                  rw [hexp, pow_add]; ring
        · rw [ite_eq_right h1, zero_mul]
          have hk0 : k = 0 := by omega
          rw [hk0, pow_zero, sub_self, mul_zero, zero_mul, zero_mul]
      rw [hA, hB]
      have hqadd : q ^ (n + 1 - k) * q ^ k = q ^ (n + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      linear_combination q ^ (k * (k - 1) / 2) * z ^ k * hqadd
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.range (n + 2),
        (if k ≤ n then
            q ^ (k * (k - 1) / 2) * z ^ k *
              PowerSeries.invOfUnit (qPochhammer q q k) 1 *
              PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1
          else 0) =
        ∑ k ∈ Finset.range (n + 1),
          q ^ (k * (k - 1) / 2) * z ^ k *
            PowerSeries.invOfUnit (qPochhammer q q k) 1 *
            PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hsum2 : ∑ k ∈ Finset.range (n + 2),
        (if 1 ≤ k then
            q ^ n * z *
              (q ^ ((k - 1) * (k - 1 - 1) / 2) * z ^ (k - 1) *
                PowerSeries.invOfUnit (qPochhammer q q (k - 1)) 1 *
                PowerSeries.invOfUnit (qPochhammer q q (n + 1 - k)) 1)
          else 0) =
        q ^ n * z *
          ∑ j ∈ Finset.range (n + 1),
            q ^ (j * (j - 1) / 2) * z ^ j *
              PowerSeries.invOfUnit (qPochhammer q q j) 1 *
              PowerSeries.invOfUnit (qPochhammer q q (n - j)) 1 := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [hsum1, hsum2, ← ih]
    have huN : IsUnit (qPochhammer q q (n + 1)) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hq (n + 1))
    apply huN.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (n + 1))
    have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq n)
    have hpq : qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hpz : qPochhammer (-z) q (n + 1) = qPochhammer (-z) q n * (1 + z * q ^ n) := by
      rw [qPochhammer_succ]; ring
    calc (1 - q ^ (n + 1)) * (qPochhammer (-z) q (n + 1) *
            PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1) *
            qPochhammer q q (n + 1)
        = (1 - q ^ (n + 1)) * qPochhammer (-z) q (n + 1) *
            (PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * qPochhammer q q (n + 1)) := by ring
      _ = (1 - q ^ (n + 1)) * (qPochhammer (-z) q n * (1 + z * q ^ n)) := by
            rw [hinv1, mul_one, hpz]
      _ = (qPochhammer (-z) q n + q ^ n * z * qPochhammer (-z) q n) * (1 - q ^ (n + 1)) *
            (PowerSeries.invOfUnit (qPochhammer q q n) 1 * qPochhammer q q n) := by
            rw [hinv0, mul_one]; ring
      _ = (qPochhammer (-z) q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 +
            q ^ n * z * (qPochhammer (-z) q n * PowerSeries.invOfUnit (qPochhammer q q n) 1)) *
            qPochhammer q q (n + 1) := by
            rw [hpq]; ring

/-- Auxiliary series `∑_{n ≥ 0} (-X^{n+c}; X)_n / (X; X)_n * X^n` unifying `cubicH 1` (`c = 1`)
and the two pieces of `cubicH 0` (`c = 0` and `c = 2`). -/
noncomputable def cubicAuxSum (R : Type*) [CommRing R] (c : ℕ) : R⟦X⟧ :=
  psSum fun n ↦
    qPochhammer (-((X : R⟦X⟧) ^ (n + c))) X n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * (X : R⟦X⟧) ^ n

lemma coeff_cubicAuxSum_term_zero (c n d : ℕ) (hd : d < n) :
    (qPochhammer (-((X : R⟦X⟧) ^ (n + c))) X n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * (X : R⟦X⟧) ^ n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd

/-- Master evaluation of `cubicAuxSum R c * eulerProd R`:
`(∑_{n ≥ 0} (-X^{n+c}; X)_n / (X; X)_n * X^n) * (X; X)_∞ = ∑_{k ≥ 0} X^{k(3k + 2c + 1)/2}`. -/
theorem cubicAuxSum_mul_eulerProd (c : ℕ) :
    cubicAuxSum R c * eulerProd R =
      psSum fun k ↦ (X : R⟦X⟧) ^ (k * (3 * k + 2 * c + 1) / 2) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  let G : ℕ → ℕ → R⟦X⟧ := fun k m ↦
    (X : R⟦X⟧) ^ (k * (3 * k + 2 * c + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
      (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 * ((X : R⟦X⟧) ^ (k + 1)) ^ m)
  have hG_ord : ∀ k m d, d < k + m → (G k m).coeff d = 0 := by
    intro k m d hd
    dsimp only [G]
    rw [← pow_mul]
    have hre : (X : R⟦X⟧) ^ (k * (3 * k + 2 * c + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 * X ^ ((k + 1) * m)) =
        (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1) *
          X ^ (k * (3 * k + 2 * c + 1) / 2 + (k + 1) * m) := by
      rw [pow_add]; ring
    rw [hre]
    have hle : k + m ≤ k * (3 * k + 2 * c + 1) / 2 + (k + 1) * m := by
      have hk : k ≤ k * (3 * k + 2 * c + 1) / 2 := by
        have h1 : 2 * k ≤ k * (3 * k + 2 * c + 1) := by
          cases k with
          | zero => simp
          | succ t => nlinarith
        omega
      have hm : m ≤ (k + 1) * m := by nlinarith
      omega
    exact coeff_mul_pow_eq_zero_of_lt hX (lt_of_lt_of_le hd hle)
  have haux_eq : cubicAuxSum R c = psSum (fun k ↦ psSum (fun m ↦ G k m)) := by
    ext d
    rw [cubicAuxSum, coeff_psSum, map_sum, coeff_psSum, map_sum]
    have hexp_term : ∀ n : ℕ,
        qPochhammer (-((X : R⟦X⟧) ^ (n + c))) X n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * (X : R⟦X⟧) ^ n =
        ∑ k ∈ Finset.range (n + 1), G k (n - k) := by
      intro n
      rw [qPochhammer_neg_mul_invOfUnit hX ((X : R⟦X⟧) ^ (n + c)) n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [G]
      rw [← pow_mul, ← pow_mul]
      have hexp : k * (k - 1) / 2 + (n + c) * k + n =
          k * (3 * k + 2 * c + 1) / 2 + (k + 1) * (n - k) := by
        have htri : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          cases k with
          | zero => rfl
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have htri2 : 2 * (k * (3 * k + 2 * c + 1) / 2) = k * (3 * k + 2 * c + 1) := by
          apply Nat.mul_div_cancel'
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (3 * (t + t) + 2 * c + 1), by ring⟩
          · exact ⟨(2 * t + 1) * (3 * t + c + 2), by ring⟩
        have hsub : k + (n - k) = n := Nat.add_sub_cancel' hkn
        cases k with
        | zero => simp
        | succ t =>
          simp only [Nat.add_sub_cancel] at htri ⊢
          nlinarith
      calc (X : R⟦X⟧) ^ (k * (k - 1) / 2) * X ^ ((n + c) * k) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 * X ^ n
          = X ^ (k * (k - 1) / 2 + (n + c) * k + n) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 := by
                rw [pow_add, pow_add]; ring
        _ = X ^ (k * (3 * k + 2 * c + 1) / 2 + (k + 1) * (n - k)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 := by rw [hexp]
        _ = _ := by rw [pow_add]; ring
    simp_rw [hexp_term, map_sum, coeff_psSum, map_sum]
    have hL : (∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1), (G k (n - k)).coeff d) =
        ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1 - k), (G k m).coeff d := by
      have h1 : ∀ n ∈ Finset.range (d + 1),
          (∑ k ∈ Finset.range (n + 1), (G k (n - k)).coeff d) =
          ∑ k ∈ Finset.range (d + 1), if k ≤ n then (G k (n - k)).coeff d else 0 := by
        intro n hn
        have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨m + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro _ _; rfl
    rw [hL]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    exact hG_ord k m d (by omega)
  rw [haux_eq, mul_comm, ← psSum_mul_left (eulerProd R)]
  · refine psSum_congr fun k ↦ ?_
    have hXk : ((X : R⟦X⟧) ^ (k + 1)).constantCoeff = 0 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero k)]
    have heuler := euler_qBinom_zero (q := (X : R⟦X⟧)) (z := (X : R⟦X⟧) ^ (k + 1)) hX hXk
    have hinner : psSum (fun m ↦ G k m) =
        (X : R⟦X⟧) ^ (k * (3 * k + 2 * c + 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          psSum (fun m ↦ PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
            ((X : R⟦X⟧) ^ (k + 1)) ^ m) := by
      rw [← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hXk hd)]
    have hsplit : eulerProd R =
        qPochhammer (X : R⟦X⟧) X k * qPochhammerInf ((X : R⟦X⟧) ^ (k + 1)) X := by
      have h := qPochhammerInf_eq_qPochhammer_mul_shift (a := (X : R⟦X⟧)) (q := X) hX k
      rwa [← pow_succ'] at h
    have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (a := (X : R⟦X⟧)) (q := X) hX k)
    rw [hinner, hsplit]
    calc qPochhammer (X : R⟦X⟧) X k * qPochhammerInf ((X : R⟦X⟧) ^ (k + 1)) X *
          ((X : R⟦X⟧) ^ (k * (3 * k + 2 * c + 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            psSum (fun m ↦ PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
              ((X : R⟦X⟧) ^ (k + 1)) ^ m))
        = (X : R⟦X⟧) ^ (k * (3 * k + 2 * c + 1) / 2) *
            (qPochhammer (X : R⟦X⟧) X k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) *
            (qPochhammerInf ((X : R⟦X⟧) ^ (k + 1)) X *
              psSum (fun m ↦ PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
                ((X : R⟦X⟧) ^ (k + 1)) ^ m)) := by ring
      _ = (X : R⟦X⟧) ^ (k * (3 * k + 2 * c + 1) / 2) := by rw [hinv, heuler, mul_one, mul_one]
  · intro k d hd
    rw [coeff_psSum, map_sum]
    exact Finset.sum_eq_zero fun m _ ↦ hG_ord k m d (by omega)

end FiniteQBinomial

/-! ### Part 2: Positive Pentagonal Theta Series `f(q, q²)` via Jacobi Triple Product -/

section PositivePentagonal

open LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- The unsigned pentagonal theta series `f(q, q²) = ∑_{m ∈ ℤ} q^{m(3m+1)/2}`. -/
noncomputable def cubicPentSeries : R⟦X⟧ :=
  psSum (fun k ↦ (X : R⟦X⟧) ^ (k * (3 * k + 1) / 2)) +
    psSum (fun k ↦ (X : R⟦X⟧) ^ ((k + 1) * (3 * k + 2) / 2))

theorem map_cubicPentSeries {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cubicPentSeries R) = cubicPentSeries S := by
  simp [cubicPentSeries, map_add, map_psSum]

/-- Exponent `3 * m(m+1)/2 - m = m(3m+1)/2 ∈ ℕ` for `m ∈ ℤ`. -/
def cubicPentExp (m : ℤ) : ℕ :=
  (3 * (triInt m : ℤ) - m).toNat

lemma cubicPentExp_cast (m : ℤ) : (cubicPentExp m : ℤ) = 3 * (triInt m : ℤ) - m := by
  simpa [cubicPentExp, jtpPowExp] using jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) m

lemma two_mul_cubicPentExp (m : ℤ) : (2 : ℤ) * (cubicPentExp m : ℤ) = m * (3 * m + 1) := by
  have h1 := cubicPentExp_cast m
  have h2 := two_mul_triInt m
  linarith

lemma cubicPentExp_ofNat (k : ℕ) : cubicPentExp (k : ℤ) = k * (3 * k + 1) / 2 := by
  have h1 := two_mul_cubicPentExp (k : ℤ)
  have h2 : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (3 * (t + t) + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
  have h2' : (2 : ℤ) * ((k * (3 * k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) := by
    exact_mod_cast h2
  omega

lemma cubicPentExp_neg_succ (k : ℕ) : cubicPentExp (-(k + 1 : ℤ)) = (k + 1) * (3 * k + 2) / 2 := by
  have h1 := two_mul_cubicPentExp (-(k + 1 : ℤ))
  have h2 : 2 * ((k + 1) * (3 * k + 2) / 2) = (k + 1) * (3 * k + 2) := by
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(t + t + 1) * (3 * t + 1), by ring⟩
    · exact ⟨(t + 1) * (3 * (2 * t + 1) + 2), by ring⟩
  have h2' : (2 : ℤ) * (((k + 1) * (3 * k + 2) / 2 : ℕ) : ℤ) =
      ((k : ℤ) + 1) * (3 * (k : ℤ) + 2) := by
    exact_mod_cast h2
  have h3 : (-(k + 1 : ℤ)) * (3 * (-(k + 1 : ℤ)) + 1) = ((k : ℤ) + 1) * (3 * (k : ℤ) + 2) := by ring
  omega

lemma cubicPentExp_injective : Function.Injective cubicPentExp := by
  intro m₁ m₂ h
  have h1 := two_mul_cubicPentExp m₁
  have h2 := two_mul_cubicPentExp m₂
  have hfac : (m₁ - m₂) * (3 * (m₁ + m₂) + 1) = 0 := by
    have : (cubicPentExp m₁ : ℤ) = (cubicPentExp m₂ : ℤ) := by exact_mod_cast h
    nlinarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · omega
  · omega

lemma coeff_cubicPentSeries (d : ℕ) :
    (cubicPentSeries R).coeff d =
      ∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ), if cubicPentExp m = d then (1 : R) else 0 := by
  unfold cubicPentSeries
  rw [map_add, coeff_psSum, coeff_psSum, map_sum, map_sum]
  simp_rw [PowerSeries.coeff_X_pow]
  have hpos : (∑ k ∈ Finset.range (d + 1), if d = k * (3 * k + 1) / 2 then (1 : R) else 0) =
      ∑ m ∈ (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)).filter (fun m ↦ 0 ≤ m),
        if cubicPentExp m = d then (1 : R) else 0 := by
    have hsub : (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)).filter (fun m ↦ 0 ≤ m) =
        (Finset.range (d + 2)).map ⟨Nat.cast, Nat.cast_injective⟩ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨⟨_, hle⟩, h0⟩
        refine ⟨m.toNat, ?_, Int.toNat_of_nonneg h0⟩
        omega
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hsub, Finset.sum_map, Function.Embedding.coeFn_mk]
    conv_rhs => rw [Finset.sum_range_succ]
    have htop : cubicPentExp ((d + 1 : ℕ) : ℤ) ≠ d := by
      rw [cubicPentExp_ofNat]
      have hle : 2 * (d + 1) ≤ (d + 1) * (3 * (d + 1) + 1) := by nlinarith
      omega
    rw [ite_eq_right htop, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cubicPentExp_ofNat, eq_comm]
  have hneg : (∑ k ∈ Finset.range (d + 1), if d = (k + 1) * (3 * k + 2) / 2 then (1 : R) else 0) =
      ∑ m ∈ (Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ)).filter (fun m ↦ ¬ 0 ≤ m),
        if cubicPentExp m = d then (1 : R) else 0 := by
    refine Finset.sum_bij (fun k _ ↦ -((k : ℤ) + 1)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro a _ b _ h
      have h' : (a : ℤ) = (b : ℤ) := by omega
      exact Int.ofNat_inj.mp h'
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨(-m - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro k _
      simp only [cubicPentExp_neg_succ, eq_comm]
  rw [hpos, hneg, Finset.sum_filter_add_sum_filter_not]

private noncomputable def negUnitT : (LaurentPolynomial ℤ)ˣ where
  val := -T (-1 : ℤ)
  inv := -T (1 : ℤ)
  val_inv := by rw [neg_mul_neg, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [neg_mul_neg, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

private lemma negUnitT_zpow (m : ℤ) :
    ((negUnitT ^ m).val : LaurentPolynomial ℤ) = (m.negOnePow : ℤ) • T (-m) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    change (-T (-1 : ℤ) : LaurentPolynomial ℤ) ^ n = ((n : ℤ).negOnePow : ℤ) • T (-(n : ℤ))
    rw [neg_eq_neg_one_mul, mul_pow, LaurentPolynomial.T_pow, Int.coe_negOnePow_natCast,
      zsmul_eq_mul]
    simp [mul_neg, mul_one]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (-T (1 : ℤ) : LaurentPolynomial ℤ) ^ n = ((-(n : ℤ)).negOnePow : ℤ) • T (-(-(n : ℤ)))
    rw [neg_eq_neg_one_mul, mul_pow, LaurentPolynomial.T_pow, Int.negOnePow_neg,
      Int.coe_negOnePow_natCast, neg_neg, zsmul_eq_mul]
    simp [mul_one]

private def IsSlopeBoundedCubic (P : Polynomial (LaurentPolynomial ℤ)) : Prop :=
  ∀ (a : ℕ) (m : ℤ), (P.coeff a).coeff m ≠ 0 → m ≤ (a : ℤ)

private lemma isSlopeBoundedCubic_one : IsSlopeBoundedCubic 1 := by
  intro a m h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Polynomial.coeff_one, ite_eq_left rfl] at h
    have hm : m = 0 := by
      by_contra hne
      apply h
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      exact ite_eq_right (Ne.symm hne)
    omega
  · simp [Polynomial.coeff_one, ha] at h

private lemma isSlopeBoundedCubic_sub {P Q : Polynomial (LaurentPolynomial ℤ)}
    (hP : IsSlopeBoundedCubic P) (hQ : IsSlopeBoundedCubic Q) : IsSlopeBoundedCubic (P - Q) := by
  intro a m h
  rw [Polynomial.coeff_sub] at h
  change (P.coeff a).coeff m - (Q.coeff a).coeff m ≠ 0 at h
  by_cases h1 : (P.coeff a).coeff m = 0
  · exact hQ a m (fun h2 ↦ h (by rw [h1, h2, sub_self]))
  · exact hP a m h1

private lemma isSlopeBoundedCubic_mul {P Q : Polynomial (LaurentPolynomial ℤ)}
    (hP : IsSlopeBoundedCubic P) (hQ : IsSlopeBoundedCubic Q) : IsSlopeBoundedCubic (P * Q) := by
  intro a m h
  rw [Polynomial.coeff_mul] at h
  have hex : ∃ kl ∈ HasAntidiagonal.antidiagonal a,
      (P.coeff kl.1 * Q.coeff kl.2).coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → LaurentPolynomial ℤ),
        (∀ x ∈ s, (f x).coeff m = 0) → (∑ x ∈ s, f x).coeff m = 0 := by
      intro s f hf
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        change (f x).coeff m + (∑ y ∈ s, f y).coeff m = 0
        rw [hf x (Finset.mem_insert_self x s), ih (fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
          add_zero]
    exact hsum _ _ hall
  obtain ⟨kl, hkl, hmul⟩ := hex
  have ha_eq : kl.1 + kl.2 = a := HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [AddMonoidAlgebra.coeff_mul] at hmul
  have hne : ∃ m₁ ∈ (P.coeff kl.1).coeff.support, ∃ m₂ ∈ (Q.coeff kl.2).coeff.support,
      m₁ + m₂ = m := by
    by_contra hno
    push Not at hno
    apply hmul
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
    exact ite_eq_right (hno m₁ hm₁ m₂ hm₂)
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_eq⟩ := hne
  have h1 := hP kl.1 m₁ (Finsupp.mem_support_iff.mp hm₁)
  have h2 := hQ kl.2 m₂ (Finsupp.mem_support_iff.mp hm₂)
  omega

private lemma isSlopeBoundedCubic_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (LaurentPolynomial ℤ))
    (hf : ∀ i ∈ s, IsSlopeBoundedCubic (f i)) : IsSlopeBoundedCubic (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSlopeBoundedCubic_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact isSlopeBoundedCubic_mul (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSlopeBoundedCubic_C_T_mul_X_pow {n : ℤ} {j : ℕ} (h : n ≤ (j : ℤ)) :
    IsSlopeBoundedCubic (Polynomial.C (LaurentPolynomial.T n) * Polynomial.X ^ j) := by
  intro a m hm
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hm
  split_ifs at hm with haj
  · subst haj
    rw [mul_one, LaurentPolynomial.T_apply] at hm
    by_cases hnm : n = m
    · omega
    · simp [hnm] at hm
  · simp at hm

private lemma cubicPentSeries_eq_prod_int :
    eulerProdPow ℤ 3 * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 3) *
        qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 3) =
      cubicPentSeries ℤ := by
  have hqX3 : ((X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have hqX : (X : (LaurentPolynomial ℤ)⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  let ψ : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
    LaurentPolynomial.eval₂ LaurentPolynomial.C negUnitT
  have hψT : ∀ m : ℤ, ψ (T m) = (m.negOnePow : ℤ) • T (-m) := fun m ↦ by
    simp only [ψ, LaurentPolynomial.eval₂_T, negUnitT_zpow]
  have hψ_coeff : ∀ (p : LaurentPolynomial ℤ) (z : ℤ),
      (ψ p).coeff z = (z.negOnePow : ℤ) * p.coeff (-z) := by
    intro p z
    induction p using LaurentPolynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add]
      change (ψ p).coeff z + (ψ q).coeff z = (z.negOnePow : ℤ) * (p.coeff (-z) + q.coeff (-z))
      rw [ihp, ihq]; ring
    | C_mul_T m c =>
      rw [map_mul, hψT, show ψ (LaurentPolynomial.C c) = LaurentPolynomial.C c by simp [ψ]]
      have h1 : LaurentPolynomial.C c * ((m.negOnePow : ℤ) • T (-m)) =
          (c * (m.negOnePow : ℤ)) • T (-m) := by
        rw [← LaurentPolynomial.smul_eq_C_mul, smul_smul]
      rw [h1]
      change (c * (m.negOnePow : ℤ)) * (T (-m) : LaurentPolynomial ℤ).coeff z =
        (z.negOnePow : ℤ) * (LaurentPolynomial.C c * T m : LaurentPolynomial ℤ).coeff (-z)
      have hc : (LaurentPolynomial.C c * T m : LaurentPolynomial ℤ).coeff (-z) =
          if m = -z then c else 0 := by
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        exact Finsupp.single_apply
      rw [LaurentPolynomial.T_apply, hc]
      by_cases hmz : -m = z
      · subst hmz
        have h1' : m = -(-m) := by ring
        rw [ite_eq_left rfl, ite_eq_left h1', Int.negOnePow_neg]
        ring
      · have hne : m ≠ -z := fun h ↦ hmz (by omega)
        rw [ite_eq_right hmz, ite_eq_right hne, mul_zero, mul_zero]
  let Φ : Polynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial ℤ :=
    Polynomial.eval₂RingHom ψ (T (3 : ℤ))
  have hΦ_X_pow : ∀ n : ℕ, (Φ Polynomial.X) ^ n = T (3 * (n : ℤ)) := fun n ↦ by
    simp only [Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, LaurentPolynomial.T_pow]
    congr 1; ring
  have hΦ_coeff : ∀ (P : Polynomial (LaurentPolynomial ℤ)) (z : ℤ),
      (Φ P).coeff z = ∑ a ∈ Finset.range (P.natDegree + 1),
        (ψ (P.coeff a)).coeff (z - 3 * (a : ℤ)) := by
    intro P z
    have hsumP : P = ∑ a ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff a) * Polynomial.X ^ a := by
      conv_lhs => rw [Polynomial.as_sum_range P]
      refine Finset.sum_congr rfl fun a _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
    conv_lhs => rw [hsumP]
    rw [map_sum]
    have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → LaurentPolynomial ℤ),
        (∑ a ∈ s, f a).coeff z = ∑ a ∈ s, (f a).coeff z := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (f a).coeff z + (∑ x ∈ s, f x).coeff z = _
        rw [ih]
    rw [hsum_coeff]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_pow, show Φ (Polynomial.C (P.coeff a)) = ψ (P.coeff a) by simp [Φ],
      hΦ_X_pow, mul_comm]
    have hTmul : ∀ (q : LaurentPolynomial ℤ), (T (3 * (a : ℤ)) * q).coeff z =
        q.coeff (z - 3 * (a : ℤ)) := by
      intro q
      induction q using LaurentPolynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rw [mul_add]
        change (T (3 * (a : ℤ)) * q₁).coeff z + (T (3 * (a : ℤ)) * q₂).coeff z =
          q₁.coeff (z - 3 * (a : ℤ)) + q₂.coeff (z - 3 * (a : ℤ))
        rw [ih₁, ih₂]
      | C_mul_T r c =>
        have hre : T (3 * (a : ℤ)) * (LaurentPolynomial.C c * T r) =
            LaurentPolynomial.C c * T (r + 3 * (a : ℤ)) := by
          rw [LaurentPolynomial.T_add]; ring
        rw [hre]
        have hc : ∀ (s t : ℤ), (LaurentPolynomial.C c * T s : LaurentPolynomial ℤ).coeff t =
            if s = t then c else 0 := fun s t ↦ by
          rw [← LaurentPolynomial.single_eq_C_mul_T]
          exact Finsupp.single_apply
        rw [hc, hc]
        by_cases h : r + 3 * (a : ℤ) = z
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    exact hTmul (ψ (P.coeff a))
  ext d
  set N := d + 1
  have hLHS_stab :
      (eulerProdPow ℤ 3 * qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 3) *
        qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 3)).coeff d =
      (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) N *
        qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 3) N *
        qPochhammer (-X : ℤ⟦X⟧) (X ^ 3) N).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)).symm)
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)).symm))
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)).symm)
  rw [hLHS_stab]
  let P_N : Polynomial (LaurentPolynomial ℤ) :=
    qPochhammer (Polynomial.X : Polynomial (LaurentPolynomial ℤ)) Polynomial.X N *
      qPochhammer (Polynomial.C (T (1 : ℤ) : LaurentPolynomial ℤ) * Polynomial.X)
        Polynomial.X N *
      qPochhammer (Polynomial.C (T (-1 : ℤ) : LaurentPolynomial ℤ))
        Polynomial.X N
  let Q_N : Polynomial ℤ :=
    qPochhammer ((Polynomial.X : Polynomial ℤ) ^ 3) (Polynomial.X ^ 3) N *
      qPochhammer (-((Polynomial.X : Polynomial ℤ) ^ 2)) (Polynomial.X ^ 3) N *
      qPochhammer (-Polynomial.X : Polynomial ℤ) (Polynomial.X ^ 3) N
  have hQ_coe : (qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) N *
      qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 3) N *
      qPochhammer (-X : ℤ⟦X⟧) (X ^ 3) N).coeff d = Q_N.coeff d := by
    have htoPS : Polynomial.coeToPowerSeries.ringHom Q_N =
        qPochhammer ((X : ℤ⟦X⟧) ^ 3) (X ^ 3) N *
          qPochhammer (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 3) N *
          qPochhammer (-X : ℤ⟦X⟧) (X ^ 3) N := by
      simp only [Q_N, map_mul, map_qPochhammer, map_neg, map_pow,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [← htoPS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  have htoLaurent_coeff : ∀ (P : Polynomial ℤ) (k : ℕ),
      (Polynomial.toLaurent P).coeff (k : ℤ) = P.coeff k := by
    intro P k
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, Polynomial.coeff_add]
      change (Polynomial.toLaurent p).coeff (k : ℤ) + (Polynomial.toLaurent q).coeff (k : ℤ) = _
      rw [ihp, ihq]
    | monomial j c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single (j : ℤ) c) (k : ℤ) = _
      rw [Finsupp.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j : ℤ) ≠ (k : ℤ) := by omega
        have hne' : k ≠ j := Ne.symm hjk
        simp [hne, hne']
  have hΦ_PN : Φ P_N = Polynomial.toLaurent Q_N := by
    have hA : Φ (qPochhammer (Polynomial.X : Polynomial (LaurentPolynomial ℤ)) Polynomial.X N) =
        Polynomial.toLaurent (qPochhammer ((Polynomial.X : Polynomial ℤ) ^ 3) (Polynomial.X ^ 3) N) := by
      rw [map_qPochhammer, map_qPochhammer]
      unfold qPochhammer
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← pow_succ', hΦ_X_pow, Polynomial.toLaurent_X_pow, ← pow_succ', LaurentPolynomial.T_pow]
      congr 2; push_cast; ring
    have hB : Φ (qPochhammer (Polynomial.C (T (1 : ℤ)) * Polynomial.X) Polynomial.X N) =
        Polynomial.toLaurent (qPochhammer (-((Polynomial.X : Polynomial ℤ) ^ 2)) (Polynomial.X ^ 3) N) := by
      rw [map_qPochhammer, map_qPochhammer]
      unfold qPochhammer
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hT1 : Φ (Polynomial.C (T (1 : ℤ))) = -T (-1 : ℤ) := by
        simp [Φ, hψT]
      rw [map_mul, hT1, mul_assoc, ← pow_succ', hΦ_X_pow, map_neg, Polynomial.toLaurent_X_pow,
        Polynomial.toLaurent_X_pow, neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add,
        ← LaurentPolynomial.T_add, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 2; push_cast; ring
    have hC : Φ (qPochhammer (Polynomial.C (T (-1 : ℤ))) Polynomial.X N) =
        Polynomial.toLaurent (qPochhammer (-Polynomial.X : Polynomial ℤ) (Polynomial.X ^ 3) N) := by
      rw [map_qPochhammer, map_qPochhammer]
      unfold qPochhammer
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hTm1 : Φ (Polynomial.C (T (-1 : ℤ))) = -T (1 : ℤ) := by
        simp [Φ, hψT]
      rw [hTm1, hΦ_X_pow, map_neg, Polynomial.toLaurent_X, Polynomial.toLaurent_X_pow,
        neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add, ← LaurentPolynomial.T_add,
        LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 2; push_cast; ring
    simp only [P_N, Q_N, map_mul, hA, hB, hC]
  rw [hQ_coe, ← htoLaurent_coeff Q_N d, ← hΦ_PN, hΦ_coeff]
  have hSB : IsSlopeBoundedCubic P_N := by
    refine isSlopeBoundedCubic_mul (isSlopeBoundedCubic_mul ?_ ?_) ?_
    · refine isSlopeBoundedCubic_prod _ _ fun j _ ↦ isSlopeBoundedCubic_sub isSlopeBoundedCubic_one ?_
      rw [← pow_succ']
      simpa using isSlopeBoundedCubic_C_T_mul_X_pow (n := 0) (j := j + 1) (by omega)
    · refine isSlopeBoundedCubic_prod _ _ fun j _ ↦ isSlopeBoundedCubic_sub isSlopeBoundedCubic_one ?_
      rw [mul_assoc, ← pow_succ']
      exact isSlopeBoundedCubic_C_T_mul_X_pow (n := 1) (j := j + 1) (by omega)
    · refine isSlopeBoundedCubic_prod _ _ fun j _ ↦ isSlopeBoundedCubic_sub isSlopeBoundedCubic_one ?_
      exact isSlopeBoundedCubic_C_T_mul_X_pow (n := -1) (j := j) (by omega)
  have htail : ∀ a, d < a → (ψ (P_N.coeff a)).coeff ((d : ℤ) - 3 * (a : ℤ)) = 0 := by
    intro a ha
    rw [hψ_coeff]
    by_contra hne
    have hcoeff_ne : (P_N.coeff a).coeff (-((d : ℤ) - 3 * (a : ℤ))) ≠ 0 := by
      intro h0; exact hne (by rw [h0, mul_zero])
    have hle := hSB a _ hcoeff_ne
    omega
  have hmatch : ∀ a ≤ d, P_N.coeff a = (jtpSeries ℤ).coeff a := by
    intro a ha
    rw [← jacobi_triple_product]
    have htoPS : Polynomial.coeToPowerSeries.ringHom P_N =
        qPochhammer (X : (LaurentPolynomial ℤ)⟦X⟧) X N *
          qPochhammer (PowerSeries.C (T 1) * X) X N *
          qPochhammer (PowerSeries.C (T (-1))) X N := by
      simp only [P_N, map_mul, map_qPochhammer, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C]
    rw [← Polynomial.coeff_coe P_N a, ← Polynomial.coeToPowerSeries.ringHom_apply, htoPS]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega))
        (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)))
      (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega))
  have hrestrict :
      (∑ a ∈ Finset.range (P_N.natDegree + 1),
        (ψ (P_N.coeff a)).coeff ((d : ℤ) - 3 * (a : ℤ))) =
      ∑ a ∈ Finset.range (d + 1),
        (ψ ((jtpSeries ℤ).coeff a)).coeff ((d : ℤ) - 3 * (a : ℤ)) := by
    set M := max (P_N.natDegree + 1) (d + 1)
    have h1 : (∑ a ∈ Finset.range (P_N.natDegree + 1),
          (ψ (P_N.coeff a)).coeff ((d : ℤ) - 3 * (a : ℤ))) =
        ∑ a ∈ Finset.range M, (ψ (P_N.coeff a)).coeff ((d : ℤ) - 3 * (a : ℤ)) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun a _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      rfl
    have h2 : (∑ a ∈ Finset.range (d + 1),
          (ψ (P_N.coeff a)).coeff ((d : ℤ) - 3 * (a : ℤ))) =
        ∑ a ∈ Finset.range M, (ψ (P_N.coeff a)).coeff ((d : ℤ) - 3 * (a : ℤ)) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun a _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      exact htail a (by omega)
    rw [h1, ← h2]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hmatch a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  rw [hrestrict, coeff_cubicPentSeries]
  have hRHS_eq :
      (∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ), if cubicPentExp m = d then (1 : ℤ) else 0) =
      ∑ a ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
          if triInt m = a ∧ cubicPentExp m = d then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmd : cubicPentExp m = d
    · have htri_le : triInt m ≤ d := by
        have h1 := two_mul_cubicPentExp m
        have h2 := two_mul_triInt m
        have h3 : (2 : ℤ) * ((cubicPentExp m : ℤ) - (triInt m : ℤ)) = 2 * m * m := by linarith
        have hnn : (0 : ℤ) ≤ 2 * m * m := by nlinarith
        omega
      rw [ite_eq_left hmd, Finset.sum_eq_single (triInt m)]
      · simp [hmd]
      · intro a _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hmd]
      exact (Finset.sum_eq_zero fun a _ ↦ by simp [hmd]).symm
  rw [hRHS_eq]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [hψ_coeff, coeff_jtpSeries_coeff]
  set m₀ : ℤ := 3 * (a : ℤ) - (d : ℤ)
  have hm₀_neg : -((d : ℤ) - 3 * (a : ℤ)) = m₀ := by dsimp [m₀]; ring
  rw [hm₀_neg]
  by_cases htri : triInt m₀ = a
  · rw [ite_eq_left htri]
    have hsign : (((d : ℤ) - 3 * (a : ℤ)).negOnePow : ℤ) * (m₀.negOnePow : ℤ) = 1 := by
      have hneg : (d : ℤ) - 3 * (a : ℤ) = -m₀ := by dsimp [m₀]; ring
      rw [hneg, Int.negOnePow_neg]
      simp [Int.negOnePow_def]
    rw [Int.cast_id, hsign]
    have hpent : cubicPentExp m₀ = d := by
      have hc := cubicPentExp_cast m₀
      have hm₀_def : m₀ = 3 * (a : ℤ) - (d : ℤ) := rfl
      rw [htri] at hc
      omega
    have hm₀_mem : m₀ ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) := by
      rw [Finset.mem_Icc]
      by_contra hnot
      have hgt : d + 1 < m₀.natAbs := by omega
      have h1 := jtpPowExp_gt_of_natAbs_gt (k := 3) (r := 1) (by decide) (by decide) hgt
      have h2 : cubicPentExp m₀ = jtpPowExp 3 1 m₀ := by simp [cubicPentExp, jtpPowExp]
      omega
    rw [Finset.sum_eq_single m₀]
    · rw [ite_eq_left ⟨htri, hpent⟩]
    · intro m _ hne
      have hcond : ¬ (triInt m = a ∧ cubicPentExp m = d) := by
        rintro ⟨h1, h2⟩
        have hc := cubicPentExp_cast m
        rw [h1, h2] at hc
        exact hne (by dsimp [m₀]; omega)
      rw [ite_eq_right hcond]
    · intro hnot
      exact absurd hm₀_mem hnot
  · rw [ite_eq_right htri, mul_zero]
    refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    have hcond : ¬ (triInt m = a ∧ cubicPentExp m = d) := by
      rintro ⟨h1, h2⟩
      have hc := cubicPentExp_cast m
      rw [h1, h2] at hc
      have heq : m = m₀ := by dsimp [m₀]; omega
      exact htri (heq ▸ h1)
    rw [ite_eq_right hcond]

/-- **Jacobi Triple Product for `f(q, q²)`** over any commutative ring `R`:
`(q³; q³)_∞ * (-q²; q³)_∞ * (-q; q³)_∞ = f(q, q²)`. -/
theorem cubicPentSeries_eq_prod :
    eulerProdPow R 3 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
        qPochhammerInf (-X : R⟦X⟧) (X ^ 3) =
      cubicPentSeries R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) cubicPentSeries_eq_prod_int
  simpa [map_mul, map_neg, map_pow, map_eulerProdPow, map_qPochhammerInf, map_cubicPentSeries] using h

/-- Quotient-cleared product formula for `f(q, q²)`:
`f(q, q²) * (q; q²)_∞ = (q³; q³)_∞ * (q³; q⁶)_∞`. -/
theorem cubicPentSeries_mul_qPochhammerInf :
    cubicPentSeries R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      eulerProdPow R 3 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) := by
  rw [← cubicPentSeries_eq_prod]
  have h3 : qPochhammerInf (-X : R⟦X⟧) X =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
        qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3) := by
    have hm := qPochhammerInf_multisection (a := (-X : R⟦X⟧)) (q := X)
      PowerSeries.constantCoeff_X (m := 3) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
      pow_one] at hm
    have h2 : (-X : R⟦X⟧) * X = -(X ^ 2) := by ring
    have h3' : (-X : R⟦X⟧) * X ^ 2 = -(X ^ 3) := by ring
    rwa [h2, h3'] at hm
  have hodd3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3) = 1 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (euler_odd_distinct R)
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      PowerSeries.expand_X, map_neg, map_pow, PowerSeries.expand_X, ← pow_mul] at h
    exact h
  have hu : IsUnit (qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3)) :=
    isUnit_qPochhammerInf (by simp)
  apply hu.mul_right_cancel
  calc eulerProdPow R 3 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
          qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3)
      = eulerProdPow R 3 * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          (qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
            qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3))) := by ring
    _ = eulerProdPow R 3 * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) := by
          rw [← h3]
    _ = eulerProdPow R 3 := by rw [euler_odd_distinct, mul_one]
    _ = eulerProdPow R 3 * (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
          qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3)) := by rw [hodd3, mul_one]
    _ = _ := by ring

end PositivePentagonal

/-! ### Part 3: Master Recurrence and `LN_p366_eq15a` / `LN_p366_mod_neg` -/

section CubicCFProduct

variable (R : Type*) [CommRing R]

/-- The `n`-th summand `(-X^k; X)_{2n} * X^n / (X²; X²)_n` of the cubic continued fraction
auxiliary sequence `H_k(q)`. -/
noncomputable def cubicHTerm (k n : ℕ) : R⟦X⟧ :=
  qPochhammer (-((X : R⟦X⟧) ^ k)) X (2 * n) * (X : R⟦X⟧) ^ n *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1

/-- The auxiliary sequence `H_k(q) = ∑_{n ≥ 0} (-X^k; X)_{2n} * X^n / (X²; X²)_n`. -/
noncomputable def cubicH (k : ℕ) : R⟦X⟧ :=
  psSum (cubicHTerm R k)

lemma coeff_cubicHTerm_eq_zero_of_lt {k n d : ℕ} (hd : d < n) :
    (cubicHTerm R k n).coeff d = 0 := by
  unfold cubicHTerm
  have hre : qPochhammer (-((X : R⟦X⟧) ^ k)) X (2 * n) * (X : R⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
      (qPochhammer (-((X : R⟦X⟧) ^ k)) X (2 * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) * (X : R⟦X⟧) ^ n := by
    ring
  rw [hre]
  exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd

private lemma cubicHTerm_sub_succ (k m : ℕ) :
    cubicHTerm R k (m + 1) - cubicHTerm R (k + 1) (m + 1) =
      ((X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1))) * cubicHTerm R (k + 2) m := by
  unfold cubicHTerm
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hu : IsUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hX2 (m + 1))
  apply hu.mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 (m + 1))
  have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 m)
  have hp_den : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m * (1 - (X : R⟦X⟧) ^ (2 * (m + 1))) := by
    rw [qPochhammer_succ, ← pow_mul, ← pow_add]
    congr 2; ring
  have hp1 : qPochhammer (-((X : R⟦X⟧) ^ k)) X (2 * (m + 1)) =
      (1 + (X : R⟦X⟧) ^ k) * (1 + X ^ (k + 1)) * qPochhammer (-((X : R⟦X⟧) ^ (k + 2))) X (2 * m) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, qPochhammer_succ', qPochhammer_succ']
    have h1 : -((X : R⟦X⟧) ^ k) * X = -(X ^ (k + 1)) := by rw [pow_succ]; ring
    have h2 : -((X : R⟦X⟧) ^ (k + 1)) * X = -(X ^ (k + 2)) := by rw [pow_succ]; ring
    rw [h1, h2]
    ring
  have hp2 : qPochhammer (-((X : R⟦X⟧) ^ (k + 1))) X (2 * (m + 1)) =
      (1 + (X : R⟦X⟧) ^ (k + 1)) * (1 + X ^ (k + 2 * (m + 1))) *
        qPochhammer (-((X : R⟦X⟧) ^ (k + 2))) X (2 * m) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, qPochhammer_succ, qPochhammer_succ']
    have h2 : -((X : R⟦X⟧) ^ (k + 1)) * X = -(X ^ (k + 2)) := by rw [pow_succ]; ring
    have h3 : -((X : R⟦X⟧) ^ (k + 1)) * X ^ (2 * m + 1) = -(X ^ (k + 2 * (m + 1))) := by
      rw [neg_mul, ← pow_add]
      congr 2; ring
    rw [h2, h3]
    ring
  have hpow_diff : ((1 + (X : R⟦X⟧) ^ k) - (1 + X ^ (k + 2 * (m + 1)))) * (1 + X ^ (k + 1)) *
      X ^ (m + 1) =
      (X ^ (k + 1) + X ^ (2 * (k + 1))) * (1 - X ^ (2 * (m + 1))) * X ^ m := by
    have h1 : (X : R⟦X⟧) ^ (k + 2 * (m + 1)) = X ^ k * X ^ (2 * (m + 1)) := by rw [pow_add]
    have h2 : (X : R⟦X⟧) ^ (k + 1) = X ^ k * X := pow_succ _ _
    have h3 : (X : R⟦X⟧) ^ (2 * (k + 1)) = X ^ (k + 1) * X ^ (k + 1) := by
      rw [← pow_add, two_mul]
    have h4 : (X : R⟦X⟧) ^ (m + 1) = X * X ^ m := pow_succ' _ _
    rw [h1, h3, h2, h4]
    ring
  calc (qPochhammer (-((X : R⟦X⟧) ^ k)) X (2 * (m + 1)) * X ^ (m + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) 1 -
        qPochhammer (-((X : R⟦X⟧) ^ (k + 1))) X (2 * (m + 1)) * X ^ (m + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) 1) *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)
      = (qPochhammer (-((X : R⟦X⟧) ^ k)) X (2 * (m + 1)) -
          qPochhammer (-((X : R⟦X⟧) ^ (k + 1))) X (2 * (m + 1))) * X ^ (m + 1) *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) 1 *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) := by ring
    _ = ((1 + (X : R⟦X⟧) ^ k) - (1 + X ^ (k + 2 * (m + 1)))) * (1 + X ^ (k + 1)) *
          X ^ (m + 1) * qPochhammer (-((X : R⟦X⟧) ^ (k + 2))) X (2 * m) := by
          rw [hinv1, mul_one, hp1, hp2]; ring
    _ = (X ^ (k + 1) + X ^ (2 * (k + 1))) * (1 - X ^ (2 * (m + 1))) * X ^ m *
          qPochhammer (-((X : R⟦X⟧) ^ (k + 2))) X (2 * m) *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) := by
          rw [hpow_diff, hinv0, mul_one]
    _ = _ := by rw [hp_den]; ring

/-- Fundamental 3-term recurrence of the cubic continued fraction sequence `H_k(q)`:
`H_k(q) = H_{k+1}(q) + (q^{k+1} + q^{2(k+1)}) * H_{k+2}(q)`. -/
theorem cubicH_recurrence (k : ℕ) :
    cubicH R k =
      cubicH R (k + 1) + ((X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1))) * cubicH R (k + 2) := by
  have hsub : cubicH R k - cubicH R (k + 1) =
      ((X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1))) * cubicH R (k + 2) := by
    rw [cubicH, cubicH, cubicH,
      psSum_succ (fun n d hd ↦ coeff_cubicHTerm_eq_zero_of_lt R hd),
      psSum_succ (fun n d hd ↦ coeff_cubicHTerm_eq_zero_of_lt R hd)]
    have h0 : cubicHTerm R k 0 = cubicHTerm R (k + 1) 0 := by simp [cubicHTerm]
    rw [h0, add_sub_add_left_eq_sub, ← psSum_sub,
      ← psSum_mul_left _ (fun n d hd ↦ coeff_cubicHTerm_eq_zero_of_lt R hd)]
    exact psSum_congr (cubicHTerm_sub_succ R k)
  linear_combination hsub

/-- Evaluation `H_1(q) * f(-q) = ψ(q³)`. -/
theorem cubicH_one_mul_eulerProd :
    cubicH R 1 * eulerProd R = (ramanujanPsi R).expand 3 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hH1 : cubicH R 1 = cubicAuxSum R 1 := by
    unfold cubicH cubicAuxSum
    refine psSum_congr fun n ↦ ?_
    unfold cubicHTerm
    have hu : IsUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hX2 n)
    apply hu.mul_right_cancel
    have hinv2 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 n)
    have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hX n)
    have hneg : qPochhammer (X : R⟦X⟧) X n * qPochhammer (-X : R⟦X⟧) X n =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n :=
      qPochhammer_neg_mul (X : R⟦X⟧) X n
    have hadd : qPochhammer (-X : R⟦X⟧) X (2 * n) =
        qPochhammer (-X : R⟦X⟧) X n * qPochhammer (-((X : R⟦X⟧) ^ (n + 1))) X n := by
      have h := qPochhammer_add (-X : R⟦X⟧) X n n
      rw [← two_mul] at h
      have hpow : (-X : R⟦X⟧) * X ^ n = -(X ^ (n + 1)) := by rw [pow_succ']; ring
      rwa [hpow] at h
    calc qPochhammer (-((X : R⟦X⟧) ^ 1)) X (2 * n) * X ^ n *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n
        = qPochhammer (-X : R⟦X⟧) X (2 * n) * X ^ n *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) := by rw [pow_one]; ring
      _ = qPochhammer (-((X : R⟦X⟧) ^ (n + 1))) X n * qPochhammer (-X : R⟦X⟧) X n * X ^ n *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * qPochhammer (X : R⟦X⟧) X n) := by
            rw [hinv2, hinv1, mul_one, mul_one, hadd]; ring
      _ = _ := by rw [← hneg]; ring
  rw [hH1, cubicAuxSum_mul_eulerProd]
  classical
  ext d
  rw [coeff_psSum, map_sum]
  simp_rw [PowerSeries.coeff_X_pow]
  have hexp : ∀ k : ℕ, k * (3 * k + 2 * 1 + 1) / 2 = 3 * triNat k := fun k ↦ by
    have h1 := two_mul_triNat k
    have h2 : k * (3 * k + 2 * 1 + 1) = 3 * (k * (k + 1)) := by ring
    omega
  simp_rw [hexp]
  by_cases h3 : 3 ∣ d
  · obtain ⟨m, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
    by_cases hex : ∃ k : ℕ, triNat k = m
    · rw [ite_eq_left hex]
      obtain ⟨k, rfl⟩ := hex
      have hkle : k < 3 * triNat k + 1 := by
        have := two_mul_triNat k
        nlinarith
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne
        have : 3 * triNat k ≠ 3 * triNat j := fun h ↦ hne (triNat_injective (by omega)).symm
        exact ite_eq_right this
      · intro hnot; exact absurd (Finset.mem_range.mpr hkle) hnot
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : 3 * m ≠ 3 * triNat k := fun h ↦ hex ⟨k, by omega⟩
      exact ite_eq_right hne
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : d ≠ 3 * triNat k := fun h ↦ h3 ⟨triNat k, h⟩
    exact ite_eq_right hne

/-- Evaluation `H_0(q) * f(-q) = f(q, q²)`. -/
theorem cubicH_zero_mul_eulerProd :
    cubicH R 0 * eulerProd R = cubicPentSeries R := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hH0 : cubicH R 0 = cubicAuxSum R 0 + (X : R⟦X⟧) * cubicAuxSum R 2 := by
    rw [cubicH, cubicAuxSum, cubicAuxSum,
      psSum_succ (fun n d hd ↦ coeff_cubicHTerm_eq_zero_of_lt R hd),
      psSum_succ (coeff_cubicAuxSum_term_zero 0),
      ← psSum_mul_left (X : R⟦X⟧) (coeff_cubicAuxSum_term_zero 2)]
    have h0 : cubicHTerm R 0 0 =
        qPochhammer (-((X : R⟦X⟧) ^ (0 + 0))) X 0 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X 0) 1 * (X : R⟦X⟧) ^ 0 := by
      simp [cubicHTerm]
    rw [h0, add_assoc, ← psSum_add]
    congr 1
    refine psSum_congr fun m ↦ ?_
    unfold cubicHTerm
    have hu : IsUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hX2 (m + 1))
    apply hu.mul_right_cancel
    have hinv2 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 (m + 1))
    have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hX (m + 1))
    have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hX m)
    have hneg : qPochhammer (X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) :=
      qPochhammer_neg_mul (X : R⟦X⟧) X (m + 1)
    have hpX : qPochhammer (X : R⟦X⟧) X (m + 1) =
        qPochhammer (X : R⟦X⟧) X m * (1 - (X : R⟦X⟧) ^ (m + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hnum_split : qPochhammer (-((X : R⟦X⟧) ^ 0)) X (2 * (m + 1)) =
        (qPochhammer (-((X : R⟦X⟧) ^ (m + 1))) X (m + 1) +
          (1 - (X : R⟦X⟧) ^ (m + 1)) * qPochhammer (-((X : R⟦X⟧) ^ (m + 2))) X m) *
          qPochhammer (-X : R⟦X⟧) X (m + 1) := by
      rw [pow_zero, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, qPochhammer_succ']
      have hadd : qPochhammer (-1 * (X : R⟦X⟧)) X (2 * m + 1) =
          qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer (-((X : R⟦X⟧) ^ (m + 2))) X m := by
        rw [neg_one_mul, show 2 * m + 1 = (m + 1) + m by ring, qPochhammer_add]
        congr 2
        rw [neg_mul, ← pow_succ']
      have hsucc : qPochhammer (-((X : R⟦X⟧) ^ (m + 1))) X (m + 1) =
          (1 + (X : R⟦X⟧) ^ (m + 1)) * qPochhammer (-((X : R⟦X⟧) ^ (m + 2))) X m := by
        rw [qPochhammer_succ']
        have h1 : -((X : R⟦X⟧) ^ (m + 1)) * X = -(X ^ (m + 2)) := by rw [pow_succ]; ring
        rw [h1]; ring
      rw [hadd, hsucc]
      ring
    calc qPochhammer (-((X : R⟦X⟧) ^ 0)) X (2 * (m + 1)) * X ^ (m + 1) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) 1 *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)
        = qPochhammer (-((X : R⟦X⟧) ^ 0)) X (2 * (m + 1)) * X ^ (m + 1) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) 1 *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) := by ring
      _ = qPochhammer (-((X : R⟦X⟧) ^ (m + 1))) X (m + 1) * X ^ (m + 1) *
            qPochhammer (-X : R⟦X⟧) X (m + 1) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1)) 1 *
              qPochhammer (X : R⟦X⟧) X (m + 1)) +
          qPochhammer (-((X : R⟦X⟧) ^ (m + 2))) X m * (X * X ^ m) *
            (1 - X ^ (m + 1)) * qPochhammer (-X : R⟦X⟧) X (m + 1) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 * qPochhammer (X : R⟦X⟧) X m) := by
            rw [hinv2, hinv1, hinv0, mul_one, mul_one, mul_one, hnum_split, ← pow_succ']; ring
      _ = (qPochhammer (-((X : R⟦X⟧) ^ (m + 1 + 0))) X (m + 1) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1)) 1 * X ^ (m + 1) +
          X * (qPochhammer (-((X : R⟦X⟧) ^ (m + 2))) X m *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 * X ^ m)) *
          (qPochhammer (X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1)) := by
            rw [Nat.add_zero]
            conv_rhs => rw [add_mul]
            congr 1
            · ring
            · rw [hpX]; ring
      _ = _ := by rw [hneg]
  rw [hH0, add_mul, mul_assoc, cubicAuxSum_mul_eulerProd, cubicAuxSum_mul_eulerProd, cubicPentSeries]
  congr 1
  rw [← psSum_mul_left (X : R⟦X⟧)]
  · refine psSum_congr fun k ↦ ?_
    rw [← pow_succ']
    congr 1
    have h1 : 2 * (k * (3 * k + 2 * 2 + 1) / 2) = k * (3 * k + 2 * 2 + 1) := by
      apply Nat.mul_div_cancel'
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (3 * (t + t) + 5), by ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 4), by ring⟩
    have h2 : 2 * ((k + 1) * (3 * k + 2) / 2) = (k + 1) * (3 * k + 2) := by
      apply Nat.mul_div_cancel'
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * (3 * t + 1), by ring⟩
      · exact ⟨(t + 1) * (3 * (2 * t + 1) + 2), by ring⟩
    have h3 : (k + 1) * (3 * k + 2) = k * (3 * k + 2 * 2 + 1) + 2 := by ring
    omega
  · intro k d hd
    rw [PowerSeries.coeff_X_pow]
    have hk : k ≤ k * (3 * k + 2 * 2 + 1) / 2 := by
      have : 2 * k ≤ k * (3 * k + 2 * 2 + 1) := by
        cases k with
        | zero => simp
        | succ t => nlinarith
      omega
    exact ite_eq_right (by omega)

/-- Key theta-quotient relation: `cubicCF(q) * f(q, q²) = ψ(q³)`. -/
theorem cubicCF_mul_cubicPentSeries :
    cubicCF R * cubicPentSeries R = (ramanujanPsi R).expand 3 (by decide) := by
  let a : ℕ → R⟦X⟧ := fun k ↦ if k = 0 then 1 else (X : R⟦X⟧) ^ k + X ^ (2 * k)
  let b : ℕ → R⟦X⟧ := fun _ ↦ 1
  have ha : ∀ k : ℕ, (a (k + 1)).constantCoeff = 0 := fun k ↦ by
    dsimp only [a]
    have h2 : 2 * (k + 1) ≠ 0 := by omega
    simp [map_pow, zero_pow h2]
  have hb : ∀ k : ℕ, (b k).constantCoeff = 1 := fun _ ↦ map_one _
  have hrec : ∀ k : ℕ, cubicH R k = b k * cubicH R (k + 1) + a (k + 1) * cubicH R (k + 2) := fun k ↦ by
    dsimp only [a, b]
    simpa only [one_mul, Nat.succ_ne_zero, ↓reduceIte] using cubicH_recurrence R k
  have hcf : cubicH R 0 * cfLimit a b = a 0 * cubicH R 1 :=
    cfLimit_of_recurrence ha hb hrec
  change cubicH R 0 * cubicCF R = 1 * cubicH R 1 at hcf
  rw [one_mul] at hcf
  calc cubicCF R * cubicPentSeries R
      = cubicCF R * (cubicH R 0 * eulerProd R) := by rw [cubicH_zero_mul_eulerProd]
    _ = (cubicH R 0 * cubicCF R) * eulerProd R := by ring
    _ = cubicH R 1 * eulerProd R := by rw [hcf]
    _ = (ramanujanPsi R).expand 3 (by decide) := cubicH_one_mul_eulerProd R

/-- Catalog ID: LN_p366_eq15a
**Product Representation of Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366, eq. (15a),
also p. 44, Order 6 Case (iv)) over any commutative ring `R`:
`cubicCF R * (q³; q⁶)_∞³ = (q; q²)_∞`. -/
theorem LN_p366_eq15a :
    cubicCF R * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 3 =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  have hpsi3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * (ramanujanPsi R).expand 3 (by decide) =
      eulerProdPow R 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
    rw [map_mul, expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul, expand_eulerProdPow R (by decide) (by decide)] at h
    exact h
  have heul3 : eulerProdPow R 3 =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * eulerProdPow R 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (eulerProd_split_even_odd R)
    rw [← eulerProdPow_eq_expand R (by decide), map_mul,
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul, expand_eulerProdPow R (by decide) (by decide)] at h
    exact h
  have hmul : eulerProdPow R 6 * (cubicCF R * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 3) =
      eulerProdPow R 6 * qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    have hu : IsUnit (cubicPentSeries R) := by
      rw [← cubicPentSeries_eq_prod]
      exact ((isUnit_eulerProdPow R (by decide)).mul (isUnit_qPochhammerInf (by simp))).mul
        (isUnit_qPochhammerInf (by simp))
    apply hu.mul_left_cancel
    calc cubicPentSeries R * (eulerProdPow R 6 * (cubicCF R * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 3))
        = (cubicCF R * cubicPentSeries R) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 2 * eulerProdPow R 6) := by ring
      _ = (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * (ramanujanPsi R).expand 3 (by decide)) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 2 * eulerProdPow R 6) := by
            rw [cubicCF_mul_cubicPentSeries]; ring
      _ = eulerProdPow R 6 * ((qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * eulerProdPow R 6) *
            qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6)) := by rw [hpsi3]; ring
      _ = eulerProdPow R 6 * (eulerProdPow R 3 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6)) := by
            rw [← heul3]
      _ = eulerProdPow R 6 * (cubicPentSeries R * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) := by
            rw [← cubicPentSeries_mul_qPochhammerInf]
      _ = cubicPentSeries R * (eulerProdPow R 6 * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) := by ring
  exact (isUnit_eulerProdPow R (by decide)).mul_left_cancel hmul

/-- Euler-product form of `LN_p366_eq15a`:
`cubicCF R * f(-q²) * f(-q³)³ = f(-q) * f(-q⁶)³`. -/
theorem LN_p366_eq15a_eulerProd :
    cubicCF R * eulerProdPow R 2 * (eulerProdPow R 3) ^ 3 =
      eulerProd R * (eulerProdPow R 6) ^ 3 := by
  have heul3 : eulerProdPow R 3 =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * eulerProdPow R 6 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (eulerProd_split_even_odd R)
    rw [← eulerProdPow_eq_expand R (by decide), map_mul,
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul, expand_eulerProdPow R (by decide) (by decide)] at h
    exact h
  calc cubicCF R * eulerProdPow R 2 * (eulerProdPow R 3) ^ 3
      = (cubicCF R * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 3) *
          eulerProdPow R 2 * (eulerProdPow R 6) ^ 3 := by rw [heul3]; ring
    _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2) * (eulerProdPow R 6) ^ 3 := by
          rw [LN_p366_eq15a]
    _ = eulerProd R * (eulerProdPow R 6) ^ 3 := by rw [← eulerProd_split_even_odd]

/-- Field division form of `LN_p366_eq15a`:
`cubicCF K = (q; q²)_∞ * ((q³; q⁶)_∞³)⁻¹` over any field `K`. -/
theorem LN_p366_eq15a_div {K : Type*} [Field K] :
    cubicCF K =
      qPochhammerInf (X : K⟦X⟧) (X ^ 2) *
        (qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 6) ^ 3)⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_qPochhammerInf (by simp)).pow 3) (LN_p366_eq15a K)

/-- Catalog ID: LN_p366_mod_neg
**Sign-Flip Modular Equation for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366 &
p. 44 Case (v), Chan 1995) over any commutative ring `R`:
`cubicCF(q) * cubicCF(-q) = cubicCF(q²)`. -/
theorem LN_p366_mod_neg :
    cubicCF R * negSubst R (cubicCF R) = (cubicCF R).expand 2 (by decide) := by
  have h1 := LN_p366_eq15a R
  have hneg : negSubst R (cubicCF R) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6) ^ 3 =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) := by
    have h := congrArg (negSubst R) h1
    rw [map_mul, map_pow, negSubst_qPochhammerInf, negSubst_qPochhammerInf, map_pow, map_pow,
      map_pow, negSubst_X] at h
    have h2 : (-X : R⟦X⟧) ^ 2 = X ^ 2 := by ring
    have h3 : (-X : R⟦X⟧) ^ 3 = -(X ^ 3) := by ring
    have h6 : (-X : R⟦X⟧) ^ 6 = X ^ 6 := by ring
    rwa [h2, h3, h6] at h
  have hexp : (cubicCF R).expand 2 (by decide) *
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) ^ 3 =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h1
    rw [map_mul, map_pow, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) (by simp), map_pow, map_pow, map_pow,
      PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h
  have hpair1 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 2) (by simp)
    rwa [← pow_mul] at h
  have hpair3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6) =
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧) ^ 3) (q := X ^ 6) (by simp)
    rwa [← pow_mul, ← pow_mul] at h
  have hmul : (cubicCF R * negSubst R (cubicCF R)) *
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) ^ 3 =
      (cubicCF R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) ^ 3 := by
    calc (cubicCF R * negSubst R (cubicCF R)) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) ^ 3
        = (cubicCF R * negSubst R (cubicCF R)) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
              qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6)) ^ 3 := by rw [hpair3]
      _ = (cubicCF R * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 3) *
            (negSubst R (cubicCF R) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 6) ^ 3) := by ring
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) := by
            rw [h1, hneg]
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := hpair1
      _ = (cubicCF R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) ^ 3 :=
            hexp.symm
  exact ((isUnit_qPochhammerInf (by simp)).pow 3).mul_right_cancel hmul

end CubicCFProduct

/-! ### Part 4: 3-Dissections of `ψ(q)` and `φ(-q)`, `LN_p366_eq15b1`, `LN_p366_eq15c1`, and Slips -/

section DissectionsAndSlips

variable (R : Type*) [CommRing R]

open Classical in
lemma coeff_cubicPentSeries_eq_ite (d : ℕ) :
    (cubicPentSeries R).coeff d =
      if ∃ m : ℤ, cubicPentExp m = d then (1 : R) else 0 := by
  classical
  rw [coeff_cubicPentSeries]
  by_cases hex : ∃ m : ℤ, cubicPentExp m = d
  · rw [ite_eq_left hex]
    obtain ⟨m₀, hm₀⟩ := hex
    have hm₀_mem : m₀ ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ) := by
      rw [Finset.mem_Icc]
      by_contra hnot
      have hgt : d + 1 < m₀.natAbs := by omega
      have h1 := jtpPowExp_gt_of_natAbs_gt (k := 3) (r := 1) (by decide) (by decide) hgt
      have h2 : cubicPentExp m₀ = jtpPowExp 3 1 m₀ := by simp [cubicPentExp, jtpPowExp]
      omega
    rw [Finset.sum_eq_single m₀]
    · simp [hm₀]
    · intro m _ hne
      have : cubicPentExp m ≠ d := fun h ↦ hne (cubicPentExp_injective (h.trans hm₀.symm))
      exact ite_eq_right this
    · intro hnot; exact absurd hm₀_mem hnot
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have : cubicPentExp m ≠ d := fun h ↦ hex ⟨m, h⟩
    exact ite_eq_right this

/-- **3-Dissection of Ramanujan's `ψ(q)`**:
`ψ(q) = f(q³, q⁶) + q * ψ(q⁹)`. -/
theorem ramanujanPsi_dissect_three :
    ramanujanPsi R =
      (cubicPentSeries R).expand 3 (by decide) + X * (ramanujanPsi R).expand 9 (by decide) := by
  classical
  have htri_mod0 : ∀ r : ℕ, triNat (3 * r) = 3 * cubicPentExp (r : ℤ) := fun r ↦ by
    have h1 := two_mul_triNat (3 * r)
    have h2 := two_mul_cubicPentExp (r : ℤ)
    have h1' : (2 : ℤ) * (triNat (3 * r) : ℤ) = (3 * (r : ℤ)) * (3 * (r : ℤ) + 1) := by
      exact_mod_cast h1
    have h3 : (3 * (r : ℤ)) * (3 * (r : ℤ) + 1) = 3 * ((r : ℤ) * (3 * (r : ℤ) + 1)) := by ring
    omega
  have htri_mod1 : ∀ r : ℕ, triNat (3 * r + 1) = 9 * triNat r + 1 := fun r ↦ by
    have h1 := two_mul_triNat (3 * r + 1)
    have h2 := two_mul_triNat r
    nlinarith
  have htri_mod2 : ∀ r : ℕ, triNat (3 * r + 2) = 3 * cubicPentExp (-(r + 1 : ℤ)) := fun r ↦ by
    have h1 := two_mul_triNat (3 * r + 2)
    have h2 := two_mul_cubicPentExp (-(r + 1 : ℤ))
    have h1' : (2 : ℤ) * (triNat (3 * r + 2) : ℤ) = (3 * (r : ℤ) + 2) * (3 * (r : ℤ) + 3) := by
      exact_mod_cast h1
    have h3 : (3 * (r : ℤ) + 2) * (3 * (r : ℤ) + 3) =
        3 * ((-(r + 1 : ℤ)) * (3 * (-(r + 1 : ℤ)) + 1)) := by ring
    omega
  ext d
  rw [map_add, coeff_ramanujanPsi]
  by_cases h3 : 3 ∣ d
  · obtain ⟨m, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_cubicPentSeries_eq_ite]
    have hX0 : (X * (ramanujanPsi R).expand 9 (by decide)).coeff (3 * m) = 0 := by
      cases hm : 3 * m with
      | zero => simp
      | succ t =>
        rw [PowerSeries.coeff_succ_X_mul]
        exact PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by omega)
    rw [hX0, add_zero]
    have hiff : (∃ k : ℕ, triNat k = 3 * m) ↔ (∃ t : ℤ, cubicPentExp t = m) := by
      constructor
      · rintro ⟨k, hk⟩
        have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · have hk' : k = 3 * (k / 3) := by omega
          rw [hk', htri_mod0] at hk
          exact ⟨(k / 3 : ℕ), by omega⟩
        · have hk' : k = 3 * (k / 3) + 1 := by omega
          rw [hk', htri_mod1] at hk
          omega
        · have hk' : k = 3 * (k / 3) + 2 := by omega
          rw [hk', htri_mod2] at hk
          exact ⟨-((k / 3 : ℕ) + 1 : ℤ), by omega⟩
      · rintro ⟨t, ht⟩
        rcases le_or_gt 0 t with h0 | h0
        · lift t to ℕ using h0
          exact ⟨3 * t, by rw [htri_mod0, ht]⟩
        · have hpos : 0 ≤ -t - 1 := by omega
          lift (-t - 1) to ℕ using hpos with r hr
          have ht' : t = -(r + 1 : ℤ) := by omega
          rw [ht'] at ht
          exact ⟨3 * r + 2, by rw [htri_mod2, ht]⟩
    by_cases h : ∃ t : ℤ, cubicPentExp t = m
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hk ↦ h (hiff.mp hk)), ite_eq_right h]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3, zero_add]
    cases d with
    | zero => exact absurd (dvd_zero 3) h3
    | succ t =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_cases h9 : 9 ∣ t
      · obtain ⟨m, rfl⟩ := h9
        rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
        have hiff : (∃ k : ℕ, triNat k = 9 * m + 1) ↔ (∃ r : ℕ, triNat r = m) := by
          constructor
          · rintro ⟨k, hk⟩
            have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · have hk' : k = 3 * (k / 3) := by omega
              rw [hk', htri_mod0] at hk
              omega
            · have hk' : k = 3 * (k / 3) + 1 := by omega
              rw [hk', htri_mod1] at hk
              exact ⟨k / 3, by omega⟩
            · have hk' : k = 3 * (k / 3) + 2 := by omega
              rw [hk', htri_mod2] at hk
              omega
          · rintro ⟨r, hr⟩
            exact ⟨3 * r + 1, by rw [htri_mod1, hr]⟩
        by_cases h : ∃ r : ℕ, triNat r = m
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hk ↦ h (hiff.mp hk)), ite_eq_right h]
      · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9]
        have hnex : ¬ ∃ k : ℕ, triNat k = t + 1 := by
          rintro ⟨k, hk⟩
          have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hrem with h0 | h1 | h2
          · have hk' : k = 3 * (k / 3) := by omega
            rw [hk', htri_mod0] at hk
            exact h3 ⟨cubicPentExp (k / 3 : ℕ), hk.symm⟩
          · have hk' : k = 3 * (k / 3) + 1 := by omega
            rw [hk', htri_mod1] at hk
            exact h9 ⟨triNat (k / 3), by omega⟩
          · have hk' : k = 3 * (k / 3) + 2 := by omega
            rw [hk', htri_mod2] at hk
            exact h3 ⟨cubicPentExp (-((k / 3 : ℕ) + 1 : ℤ)), hk.symm⟩
        rw [ite_eq_right hnex]

/-- Catalog ID: LN_p366_eq15b1
**Corrected `ψ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15b), first equality; `q ↦ q³` denominator-cleared form) over any commutative ring `R`:
`ψ(q⁹) * (1 + q * cubicCF(q³)) = ψ(q) * cubicCF(q³)`. -/
theorem LN_p366_eq15b1 :
    (ramanujanPsi R).expand 9 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) =
      ramanujanPsi R * (cubicCF R).expand 3 (by decide) := by
  have hcf3 : (cubicCF R).expand 3 (by decide) * (cubicPentSeries R).expand 3 (by decide) =
      (ramanujanPsi R).expand 9 (by decide) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (cubicCF_mul_cubicPentSeries R)
    rw [map_mul, expand_expand_eq] at h
    exact h
  calc (ramanujanPsi R).expand 9 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide))
      = (ramanujanPsi R).expand 9 (by decide) +
          X * (ramanujanPsi R).expand 9 (by decide) * (cubicCF R).expand 3 (by decide) := by ring
    _ = ((cubicPentSeries R).expand 3 (by decide) +
          X * (ramanujanPsi R).expand 9 (by decide)) * (cubicCF R).expand 3 (by decide) := by
          rw [← hcf3]; ring
    _ = ramanujanPsi R * (cubicCF R).expand 3 (by decide) := by
          rw [← ramanujanPsi_dissect_three]

/-- Field division form of `LN_p366_eq15b1` (`q ↦ q³`):
`cubicCF(q³)⁻¹ = ψ(q) * ψ(q⁹)⁻¹ - q`. -/
theorem LN_p366_eq15b1_div {K : Type*} [Field K] :
    ((cubicCF K).expand 3 (by decide))⁻¹ =
      ramanujanPsi K * ((ramanujanPsi K).expand 9 (by decide))⁻¹ - X := by
  have hC : IsUnit ((cubicCF K).expand 3 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr (isUnit_cubicCF K)
  have hP : IsUnit ((ramanujanPsi K).expand 9 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K)
  have hCinv : (cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hPinv : (ramanujanPsi K).expand 9 (by decide) * ((ramanujanPsi K).expand 9 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply (hC.mul hP).mul_left_cancel
  calc (cubicCF K).expand 3 (by decide) * (ramanujanPsi K).expand 9 (by decide) *
        ((cubicCF K).expand 3 (by decide))⁻¹
      = (ramanujanPsi K).expand 9 (by decide) *
          ((cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹) := by ring
    _ = (ramanujanPsi K).expand 9 (by decide) := by rw [hCinv, mul_one]
    _ = ramanujanPsi K * (cubicCF K).expand 3 (by decide) -
          X * (cubicCF K).expand 3 (by decide) * (ramanujanPsi K).expand 9 (by decide) := by
          linear_combination LN_p366_eq15b1 K
    _ = ramanujanPsi K * (cubicCF K).expand 3 (by decide) *
          ((ramanujanPsi K).expand 9 (by decide) * ((ramanujanPsi K).expand 9 (by decide))⁻¹) -
          X * (cubicCF K).expand 3 (by decide) * (ramanujanPsi K).expand 9 (by decide) := by
          rw [hPinv, mul_one]
    _ = _ := by ring

/-- Exact coefficient discrepancy for Ramanujan's manuscript slip in `LN_p366_eq15b1` (p. 366,
eq. (15b): denominator `ψ(q)` instead of `ψ(q³)`, i.e., `ψ(q³)` instead of `ψ(q⁹)` after `q ↦ q³`).
In the cleared difference, the `q³` coefficient is `+1` (corresponding to `q^{2/3}` before clearing `q`). -/
theorem LN_p366_eq15b1_slip_coeff :
    ((ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) -
      ramanujanPsi R * (cubicCF R).expand 3 (by decide)).coeff 3 = 1 := by
  classical
  have hfac : (ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) -
      ramanujanPsi R * (cubicCF R).expand 3 (by decide) =
      ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)) *
        (1 + X * (cubicCF R).expand 3 (by decide)) := by
    linear_combination LN_p366_eq15b1 R
  rw [hfac, PowerSeries.coeff_mul]
  have h0 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 0 = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have h1 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 1 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), sub_self]
  have h2 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 2 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), sub_self]
  have h3 : ((ramanujanPsi R).expand 3 (by decide) - (ramanujanPsi R).expand 9 (by decide)).coeff 3 = 1 := by
    have hc3 : ((ramanujanPsi R).expand 3 (by decide)).coeff 3 = (ramanujanPsi R).coeff 1 := by
      simpa using PowerSeries.coeff_expand_mul 3 (by decide) (ramanujanPsi R) 1
    rw [map_sub, hc3, coeff_ramanujanPsi, ite_eq_left ⟨1, rfl⟩,
      PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), sub_zero]
  have hr0 : (1 + X * (cubicCF R).expand 3 (by decide)).coeff 0 = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [Finset.sum_eq_single (3, 0)]
  · rw [h3, hr0, mul_one]
  · intro kl hkl hne
    have hsum : kl.1 + kl.2 = 3 := HasAntidiagonal.mem_antidiagonal.mp hkl
    have hlt : kl.1 < 3 := by
      rcases kl with ⟨a, b⟩
      by_contra hge
      have ha : a = 3 := by omega
      have hb : b = 0 := by omega
      exact hne (by subst ha; subst hb; rfl)
    interval_cases kl.1
    · rw [h0, zero_mul]
    · rw [h1, zero_mul]
    · rw [h2, zero_mul]
  · intro hnot
    exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by decide : 3 + 0 = 3)) hnot

/-- Formal disproof of Ramanujan's manuscript slip in `LN_p366_eq15b1` over any nontrivial
commutative ring `R`: `ψ(q³) * (1 + q * cubicCF(q³)) ≠ ψ(q) * cubicCF(q³)`. -/
theorem LN_p366_eq15b1_slip_ne [Nontrivial R] :
    (ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) ≠
      ramanujanPsi R * (cubicCF R).expand 3 (by decide) := by
  intro h
  have h0 : ((ramanujanPsi R).expand 3 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide)) -
      ramanujanPsi R * (cubicCF R).expand 3 (by decide)).coeff 3 = 0 := by
    rw [h, sub_self, map_zero]
  rw [LN_p366_eq15b1_slip_coeff] at h0
  exact one_ne_zero h0

/-- **3-Dissection of `φ(-q)`**:
`φ(-q) = φ(-q⁹) - 2 * q * jtpPowSeries R 18 3`. -/
theorem negSubst_ramanujanPhi_dissect_three :
    negSubst R (ramanujanPhi R) =
      (negSubst R (ramanujanPhi R)).expand 9 (by decide) - 2 * X * jtpPowSeries R 18 3 := by
  have hjtp_sq : ∀ m : ℤ, (jtpPowExp 18 3 m : ℤ) + 1 = (3 * m + 1) ^ 2 := fun m ↦ by
    have hc := jtpPowExp_cast (k := 18) (r := 3) (by decide) (by decide) m
    have h2 := two_mul_triInt m
    push_cast at hc
    nlinarith
  have hjtp_inj : Function.Injective (jtpPowExp 18 3) := by
    intro m₁ m₂ h
    have h1 := hjtp_sq m₁
    have h2 := hjtp_sq m₂
    have hfac : (3 * m₁ + 1 - (3 * m₂ + 1)) * (3 * m₁ + 1 + (3 * m₂ + 1)) = 0 := by
      have : (jtpPowExp 18 3 m₁ : ℤ) = (jtpPowExp 18 3 m₂ : ℤ) := by exact_mod_cast h
      nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
  have hjtp_coeff : ∀ (t : ℕ) (m : ℤ), jtpPowExp 18 3 m = t →
      (jtpPowSeries R 18 3).coeff t = (m.negOnePow : R) := by
    intro t m hm
    rw [jtpPowSeries, PowerSeries.coeff_mk]
    have hmem : m ∈ Finset.Icc (-(t + 1 : ℤ)) (t + 1 : ℤ) := by
      rw [Finset.mem_Icc]
      by_contra hnot
      have hgt : t + 1 < m.natAbs := by omega
      have := jtpPowExp_gt_of_natAbs_gt (k := 18) (r := 3) (by decide) (by decide) hgt
      omega
    rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro k _ hne
      have : jtpPowExp 18 3 k ≠ t := fun h ↦ hne (hjtp_inj (h.trans hm.symm))
      exact ite_eq_right this
    · intro hnot; exact absurd hmem hnot
  have hjtp_coeff_zero : ∀ t : ℕ, (¬ ∃ m : ℤ, jtpPowExp 18 3 m = t) →
      (jtpPowSeries R 18 3).coeff t = 0 := by
    intro t hnex
    rw [jtpPowSeries, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    exact ite_eq_right fun h ↦ hnex ⟨m, h⟩
  have h2X : ∀ (f : R⟦X⟧) (n : ℕ), (2 * X * f).coeff (n + 1) = 2 * f.coeff n := fun f n ↦ by
    rw [mul_assoc, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
  ext d
  rw [map_sub, coeff_negSubst, coeff_ramanujanPhi]
  by_cases hd0 : d = 0
  · subst hd0
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [ite_eq_right hd0]
    by_cases hsq : IsSquare d
    · rw [ite_eq_left hsq]
      obtain ⟨k, rfl⟩ := hsq
      have hk0 : k ≠ 0 := fun h ↦ hd0 (by simp [h])
      have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · obtain ⟨r, rfl⟩ : ∃ r, k = 3 * r := ⟨k / 3, by omega⟩
        have hr0 : r * r ≠ 0 := fun h ↦ hk0 (by nlinarith)
        have h9 : 3 * r * (3 * r) = 9 * (r * r) := by ring
        rw [h9, PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi,
          ite_eq_right hr0, ite_eq_left ⟨r, rfl⟩]
        have hJ0 : (2 * X * jtpPowSeries R 18 3).coeff (9 * (r * r)) = 0 := by
          cases hrr : 9 * (r * r) with
          | zero => exact absurd hrr (by omega)
          | succ t =>
            rw [h2X]
            have hnex : ¬ ∃ m : ℤ, jtpPowExp 18 3 m = t := by
              rintro ⟨m, hm⟩
              have hsq' := hjtp_sq m
              have : (t : ℤ) + 1 = 9 * ((r * r : ℕ) : ℤ) := by exact_mod_cast hrr.symm
              rw [hm] at hsq'
              have hdiv : (3 : ℤ) ∣ (3 * m + 1) ^ 2 := ⟨3 * ((r * r : ℕ) : ℤ), by linarith⟩
              have hmod : (3 * m + 1) ^ 2 % 3 = 1 := by
                have : (3 * m + 1) ^ 2 = 3 * (3 * m ^ 2 + 2 * m) + 1 := by ring
                omega
              omega
            rw [hjtp_coeff_zero t hnex, mul_zero]
        rw [hJ0, sub_zero]
        have hpow : (-1 : R) ^ (9 * (r * r)) = (-1 : R) ^ (r * r) := by
          rw [show 9 * (r * r) = 2 * (4 * (r * r)) + r * r by ring, pow_add, pow_mul,
            neg_one_sq, one_pow, one_mul]
        rw [hpow]
      · obtain ⟨r, rfl⟩ : ∃ r, k = 3 * r + 1 := ⟨k / 3, by omega⟩
        have hnot9 : ¬ 9 ∣ (3 * r + 1) * (3 * r + 1) := by
          intro h
          have : (3 * r + 1) * (3 * r + 1) = 3 * (3 * r * r + 2 * r) + 1 := by ring
          omega
        rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ hnot9, zero_sub]
        have hexp : (3 * r + 1) * (3 * r + 1) = jtpPowExp 18 3 (r : ℤ) + 1 := by
          have h1' := hjtp_sq (r : ℤ)
          have h2' : (((3 * r + 1) * (3 * r + 1) : ℕ) : ℤ) = (3 * (r : ℤ) + 1) ^ 2 := by
            push_cast; ring
          omega
        rw [hexp, h2X, hjtp_coeff _ (r : ℤ) rfl]
        have hsign : (-1 : R) ^ (jtpPowExp 18 3 (r : ℤ) + 1) = -((r : ℤ).negOnePow : R) := by
          rw [← hexp, Int.coe_negOnePow_natCast]
          push_cast
          rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have hp : (3 * (t + t) + 1) * (3 * (t + t) + 1) = 2 * (18 * t * t + 6 * t) + 1 := by ring
            have hr : t + t = 2 * t := by ring
            rw [hp, hr, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, one_mul, pow_one]
          · have hp : (3 * (2 * t + 1) + 1) * (3 * (2 * t + 1) + 1) =
                2 * (18 * t * t + 24 * t + 8) := by ring
            rw [hp, pow_mul, neg_one_sq, one_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
              neg_neg]
        rw [hsign]; ring
      · obtain ⟨r, rfl⟩ : ∃ r, k = 3 * r + 2 := ⟨k / 3, by omega⟩
        have hnot9 : ¬ 9 ∣ (3 * r + 2) * (3 * r + 2) := by
          intro h
          have : (3 * r + 2) * (3 * r + 2) = 3 * (3 * r * r + 4 * r + 1) + 1 := by ring
          omega
        rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ hnot9, zero_sub]
        have hexp : (3 * r + 2) * (3 * r + 2) = jtpPowExp 18 3 (-(r + 1 : ℤ)) + 1 := by
          have h1' := hjtp_sq (-(r + 1 : ℤ))
          have h2' : (((3 * r + 2) * (3 * r + 2) : ℕ) : ℤ) = (3 * (-(r + 1 : ℤ)) + 1) ^ 2 := by
            push_cast; ring
          omega
        rw [hexp, h2X, hjtp_coeff _ (-(r + 1 : ℤ)) rfl]
        have hsign : (-1 : R) ^ (jtpPowExp 18 3 (-(r + 1 : ℤ)) + 1) =
            -(((-(r + 1 : ℤ)).negOnePow : ℤ) : R) := by
          rw [← hexp, Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_one]
          simp only [Int.coe_negOnePow_natCast, Units.val_mul, Units.val_neg, Units.val_one,
            Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_pow]
          rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have hp : (3 * (t + t) + 2) * (3 * (t + t) + 2) =
                2 * (18 * t * t + 12 * t + 2) := by ring
            have hr : t + t = 2 * t := by ring
            rw [hp, hr, pow_mul, pow_mul, neg_one_sq, one_pow]; ring
          · have hp : (3 * (2 * t + 1) + 2) * (3 * (2 * t + 1) + 2) =
                2 * (18 * t * t + 30 * t + 12) + 1 := by ring
            rw [hp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, pow_succ, pow_mul,
              neg_one_sq, one_pow, one_mul]
            ring
        rw [hsign]; ring
    · rw [ite_eq_right hsq, mul_zero]
      have h1 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide)).coeff d = 0 := by
        by_cases h9 : 9 ∣ d
        · obtain ⟨m, rfl⟩ := h9
          have hm0 : m ≠ 0 := fun h ↦ hd0 (by simp [h])
          have hnsq : ¬ IsSquare m := by
            rintro ⟨r, rfl⟩
            exact hsq ⟨3 * r, by ring⟩
          rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi,
            ite_eq_right hm0, ite_eq_right hnsq, mul_zero]
        · exact PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9
      have h2 : (2 * X * jtpPowSeries R 18 3).coeff d = 0 := by
        cases d with
        | zero => exact absurd rfl hd0
        | succ t =>
          rw [h2X]
          have hnex : ¬ ∃ m : ℤ, jtpPowExp 18 3 m = t := by
            rintro ⟨m, hm⟩
            apply hsq
            refine ⟨(3 * m + 1).natAbs, ?_⟩
            have hsq' := hjtp_sq m
            rw [hm] at hsq'
            have habs : ((3 * m + 1).natAbs : ℤ) ^ 2 = (3 * m + 1) ^ 2 := Int.natAbs_sq _
            have hZ : ((t + 1 : ℕ) : ℤ) =
                (((3 * m + 1).natAbs * (3 * m + 1).natAbs : ℕ) : ℤ) := by
              rw [Nat.cast_mul, ← sq, habs, Nat.cast_add, Nat.cast_one, hsq']
            exact_mod_cast hZ
          rw [hjtp_coeff_zero t hnex, mul_zero]
      rw [h1, h2, sub_self]

/-- Catalog ID: LN_p366_eq15c1
**Corrected `φ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15c), first equality; `q ↦ q³` denominator-cleared form) over any commutative ring `R`:
`φ(-q) = φ(-q⁹) * (1 - 2 * q * cubicCF(q³))`. -/
theorem LN_p366_eq15c1 :
    negSubst R (ramanujanPhi R) =
      (negSubst R (ramanujanPhi R)).expand 9 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by
  have hphi9 : (negSubst R (ramanujanPhi R)).expand 9 (by decide) =
      eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 2 := by
    have h1 := congrArg (PowerSeries.expand 9 (by decide)) (negSubst_ramanujanPhi_eq_prod R)
    rw [map_mul, ← eulerProdPow_eq_expand R (by decide),
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul] at h1
    have h2 := congrArg (PowerSeries.expand 9 (by decide)) (eulerProd_split_even_odd R)
    rw [← eulerProdPow_eq_expand R (by decide), map_mul,
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, ← pow_mul, expand_eulerProdPow R (by decide) (by decide)] at h2
    rw [h1, h2]; ring
  have hcf3 : (cubicCF R).expand 3 (by decide) *
      qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3 =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p366_eq15a R)
    rw [map_mul, map_pow, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) (by simp), map_pow, map_pow, map_pow,
      PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h
  have hmulti : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 18) *
        qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) *
        qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 18) := by
    have h := qPochhammerInf_multisection (a := (X : R⟦X⟧) ^ 3) (q := X ^ 6) (by simp)
      (m := 3) (by decide)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      ← pow_mul, ← pow_add] at h
    exact h
  have hjtp := jacobi_triple_product_pow R (k := 18) (r := 3) (by decide) (by decide)
  rw [show 18 - 3 = 15 by decide] at hjtp
  have hprod : (negSubst R (ramanujanPhi R)).expand 9 (by decide) *
      (cubicCF R).expand 3 (by decide) = jtpPowSeries R 18 3 := by
    apply ((isUnit_qPochhammerInf (a := (X : R⟦X⟧) ^ 9) (q := X ^ 18) (by simp)).pow 3).mul_right_cancel
    calc (negSubst R (ramanujanPhi R)).expand 9 (by decide) * (cubicCF R).expand 3 (by decide) *
            qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3
        = (eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 2) *
            ((cubicCF R).expand 3 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3) := by
            rw [hphi9]; ring
      _ = (eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 2) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 18) *
              qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) *
              qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 18)) := by rw [hcf3, hmulti]
      _ = (eulerProdPow R 18 * qPochhammerInf ((X : R⟦X⟧) ^ 15) (X ^ 18) *
            qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 18)) *
            qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3 := by ring
      _ = jtpPowSeries R 18 3 * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 18) ^ 3 := by rw [hjtp]
  calc negSubst R (ramanujanPhi R)
      = (negSubst R (ramanujanPhi R)).expand 9 (by decide) - 2 * X * jtpPowSeries R 18 3 :=
          negSubst_ramanujanPhi_dissect_three R
    _ = (negSubst R (ramanujanPhi R)).expand 9 (by decide) -
          2 * X * ((negSubst R (ramanujanPhi R)).expand 9 (by decide) *
            (cubicCF R).expand 3 (by decide)) := by rw [hprod]
    _ = (negSubst R (ramanujanPhi R)).expand 9 (by decide) *
          (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by ring

/-- Field division form of `LN_p366_eq15c1` (`q ↦ q³`):
`2 * q * cubicCF(q³) = 1 - φ(-q) * φ(-q⁹)⁻¹`. -/
theorem LN_p366_eq15c1_div {K : Type*} [Field K] :
    2 * X * (cubicCF K).expand 3 (by decide) =
      1 - negSubst K (ramanujanPhi K) * ((negSubst K (ramanujanPhi K)).expand 9 (by decide))⁻¹ := by
  have hP : IsUnit ((negSubst K (ramanujanPhi K)).expand 9 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K))
  have hPinv : (negSubst K (ramanujanPhi K)).expand 9 (by decide) *
      ((negSubst K (ramanujanPhi K)).expand 9 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply hP.mul_left_cancel
  calc (negSubst K (ramanujanPhi K)).expand 9 (by decide) *
        (2 * X * (cubicCF K).expand 3 (by decide))
      = (negSubst K (ramanujanPhi K)).expand 9 (by decide) - negSubst K (ramanujanPhi K) := by
          linear_combination LN_p366_eq15c1 K
    _ = (negSubst K (ramanujanPhi K)).expand 9 (by decide) -
          negSubst K (ramanujanPhi K) *
            ((negSubst K (ramanujanPhi K)).expand 9 (by decide) *
              ((negSubst K (ramanujanPhi K)).expand 9 (by decide))⁻¹) := by rw [hPinv, mul_one]
    _ = _ := by ring

/-- Exact coefficient discrepancy for Ramanujan's manuscript slip in `LN_p366_eq15c1` (p. 366,
eq. (15c): denominator `φ(-q)` instead of `φ(-q³)`, i.e., `φ(-q³)` instead of `φ(-q⁹)` after `q ↦ q³`).
In the cleared difference, the `q³` coefficient is `+2` (corresponding to `q¹` before `q ↦ q³`). -/
theorem LN_p366_eq15c1_slip_coeff :
    (negSubst R (ramanujanPhi R) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide))).coeff 3 = 2 := by
  have hfac : negSubst R (ramanujanPhi R) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) =
      ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
        (negSubst R (ramanujanPhi R)).expand 3 (by decide)) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by
    linear_combination LN_p366_eq15c1 R
  rw [hfac, PowerSeries.coeff_mul]
  have h0 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 0 = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have h1 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 1 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide), sub_self]
  have h2 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 2 = 0 := by
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide),
      PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by decide), sub_self]
  have h3 : ((negSubst R (ramanujanPhi R)).expand 9 (by decide) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 3 = 2 := by
    have hc3 : ((negSubst R (ramanujanPhi R)).expand 3 (by decide)).coeff 3 =
        (negSubst R (ramanujanPhi R)).coeff 1 := by
      simpa using PowerSeries.coeff_expand_mul 3 (by decide) (negSubst R (ramanujanPhi R)) 1
    rw [map_sub, PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ (by decide), hc3,
      coeff_negSubst, coeff_ramanujanPhi, ite_eq_right (by decide), ite_eq_left ⟨1, rfl⟩]
    ring
  have hr0 : (1 - 2 * X * (cubicCF R).expand 3 (by decide)).coeff 0 = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [Finset.sum_eq_single (3, 0)]
  · rw [h3, hr0, mul_one]
  · intro kl hkl hne
    have hsum : kl.1 + kl.2 = 3 := HasAntidiagonal.mem_antidiagonal.mp hkl
    have hlt : kl.1 < 3 := by
      rcases kl with ⟨a, b⟩
      by_contra hge
      have ha : a = 3 := by omega
      have hb : b = 0 := by omega
      exact hne (by subst ha; subst hb; rfl)
    interval_cases kl.1
    · rw [h0, zero_mul]
    · rw [h1, zero_mul]
    · rw [h2, zero_mul]
  · intro hnot
    exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (by decide : 3 + 0 = 3)) hnot

/-- Formal disproof of Ramanujan's manuscript slip in `LN_p366_eq15c1` over any commutative ring
`R` with `(2 : R) ≠ 0`: `φ(-q) ≠ φ(-q³) * (1 - 2 * q * cubicCF(q³))`. -/
theorem LN_p366_eq15c1_slip_ne (h2 : (2 : R) ≠ 0) :
    negSubst R (ramanujanPhi R) ≠
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide)) := by
  intro h
  have h0 : (negSubst R (ramanujanPhi R) -
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (1 - 2 * X * (cubicCF R).expand 3 (by decide))).coeff 3 = 0 := by
    rw [sub_eq_zero.mpr h, map_zero]
  rw [LN_p366_eq15c1_slip_coeff] at h0
  exact h2 h0

end DissectionsAndSlips

/-! ### Part 5: Duplication Modular Equation (`LN_p366_mod_q2`) and `LN_p366_eq15d1` -/

section ModQ2And15d1

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p366_mod_q2
**Duplication Modular Equation for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
proved by H. H. Chan 1995) over any commutative ring `R`:
`cubicCF(q)² + 2 * q * cubicCF(q) * cubicCF(q²)² = cubicCF(q²)`. -/
theorem LN_p366_mod_q2 :
    (cubicCF R) ^ 2 + 2 * X * cubicCF R * ((cubicCF R).expand 2 (by decide)) ^ 2 =
      (cubicCF R).expand 2 (by decide) := by
  suffices hZ : (cubicCF ℤ) ^ 2 + 2 * X * cubicCF ℤ * ((cubicCF ℤ).expand 2 (by decide)) ^ 2 =
      (cubicCF ℤ).expand 2 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_cubicCF, map_expand] using h
  have h1 := LN_p366_eq15c1 ℤ
  have hneg : ramanujanPhi ℤ = (ramanujanPhi ℤ).expand 9 (by decide) *
      (1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) := by
    have h := congrArg (negSubst ℤ) h1
    rw [negSubst_negSubst, map_mul, map_sub, map_one, map_mul, map_mul, map_ofNat, negSubst_X,
      negSubst_expand_odd ℤ (k := 9) (by decide) ⟨4, rfl⟩, negSubst_negSubst,
      negSubst_expand_odd ℤ (k := 3) (by decide) ⟨1, rfl⟩] at h
    convert h using 2
    ring
  have hexp2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide) *
        (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) h1
    rw [map_mul, map_sub, map_one, map_mul, map_mul, map_ofNat, PowerSeries.expand_X,
      expand_expand_eq, expand_expand_eq] at h
    exact h
  have hphi9_prod : (ramanujanPhi ℤ).expand 9 (by decide) *
      (negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) =
      ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 := by
    have h := congrArg (PowerSeries.expand 9 (by decide)) (ramanujanPhi_mul_negSubst ℤ)
    rw [map_mul, map_pow, expand_expand_eq] at h
    exact h
  have hmul : ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
      ((1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) *
        (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide))) =
      ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
        (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) ^ 2 := by
    calc ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
          ((1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) *
            (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide)))
        = ((ramanujanPhi ℤ).expand 9 (by decide) *
            (1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide))) *
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 9 (by decide) *
            (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide))) := by rw [← hphi9_prod]; ring
      _ = ramanujanPhi ℤ * negSubst ℤ (ramanujanPhi ℤ) := by rw [← hneg, ← h1]
      _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide)) ^ 2 := ramanujanPhi_mul_negSubst ℤ
      _ = ((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2 *
            (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) ^ 2 := by rw [hexp2]; ring
  have hu : IsUnit (((negSubst ℤ (ramanujanPhi ℤ)).expand 18 (by decide)) ^ 2) :=
    ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ))).pow 2
  have hsq : (1 + 2 * X * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide)) *
      (1 - 2 * X * (cubicCF ℤ).expand 3 (by decide)) =
      (1 - 2 * X ^ 2 * (cubicCF ℤ).expand 6 (by decide)) ^ 2 :=
    hu.mul_left_cancel hmul
  have hneg3 : (cubicCF ℤ).expand 3 (by decide) * (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide) =
      (cubicCF ℤ).expand 6 (by decide) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p366_mod_neg ℤ)
    rw [map_mul, expand_expand_eq] at h
    exact h
  have h2Xeq : (2 : ℤ⟦X⟧) * X *
      ((negSubst ℤ (cubicCF ℤ)).expand 3 (by decide) - (cubicCF ℤ).expand 3 (by decide)) =
      2 * X * (2 * X ^ 3 * ((cubicCF ℤ).expand 6 (by decide)) ^ 2) := by
    linear_combination hsq + 4 * X ^ 2 * hneg3
  have hdiff3 : (negSubst ℤ (cubicCF ℤ)).expand 3 (by decide) - (cubicCF ℤ).expand 3 (by decide) =
      2 * X ^ 3 * ((cubicCF ℤ).expand 6 (by decide)) ^ 2 := by
    ext d
    have hd := congrArg (PowerSeries.coeff (d + 1)) h2Xeq
    have hcoeff2X : ∀ f : ℤ⟦X⟧, ((2 : ℤ⟦X⟧) * X * f).coeff (d + 1) = 2 * f.coeff d := fun f ↦ by
      rw [mul_assoc, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
    rw [hcoeff2X, hcoeff2X] at hd
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hd
  have hexp3 : ((cubicCF ℤ) ^ 2 + 2 * X * cubicCF ℤ * ((cubicCF ℤ).expand 2 (by decide)) ^ 2).expand 3
      (by decide) = ((cubicCF ℤ).expand 2 (by decide)).expand 3 (by decide) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X, expand_expand_eq]
    have h6 : (cubicCF ℤ).expand (2 * 3) (by decide) = (cubicCF ℤ).expand 6 (by decide) := rfl
    rw [h6]
    linear_combination -(cubicCF ℤ).expand 3 (by decide) * hdiff3 + hneg3
  ext n
  have hn := congrArg (PowerSeries.coeff (3 * n)) hexp3
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
  exact hn

/-- Classical theta product identity `ψ(q) * φ(-q)² = f(-q)³`. -/
theorem ramanujanPsi_mul_negSubst_ramanujanPhi_sq :
    ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2 = (eulerProd R) ^ 3 := by
  have hu : IsUnit (eulerProd R * (eulerProdPow R 2) ^ 2) :=
    (isUnit_eulerProd R).mul ((isUnit_eulerProdPow R (by decide)).pow 2)
  apply hu.mul_left_cancel
  calc eulerProd R * (eulerProdPow R 2) ^ 2 * (ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2)
      = (eulerProd R * ramanujanPsi R) *
          (negSubst R (ramanujanPhi R) * eulerProdPow R 2) ^ 2 := by ring
    _ = (eulerProdPow R 2) ^ 2 * ((eulerProd R) ^ 2) ^ 2 := by
          rw [ramanujanPsi_mul_eulerProd, negSubst_ramanujanPhi_mul_eulerProdPow_two]
    _ = eulerProd R * (eulerProdPow R 2) ^ 2 * (eulerProd R) ^ 3 := by ring

/-- Catalog ID: LN_p366_eq15d1
**Level-3 Eta-Quotient Identity for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15d), first equality; `q ↦ q³` denominator-cleared form) over any commutative ring `R`:
`(1 - 3 q cubicCF(q³) + 4 q³ cubicCF(q³)³) * f(-q⁹)³ = cubicCF(q³) * f(-q)³`. -/
theorem LN_p366_eq15d1 :
    (1 - 3 * X * (cubicCF R).expand 3 (by decide) +
        4 * X ^ 3 * ((cubicCF R).expand 3 (by decide)) ^ 3) * (eulerProdPow R 9) ^ 3 =
      (cubicCF R).expand 3 (by decide) * (eulerProd R) ^ 3 := by
  have h1 := LN_p366_eq15b1 R
  have h2 := LN_p366_eq15c1 R
  have h9 : (ramanujanPsi R).expand 9 (by decide) *
      ((negSubst R (ramanujanPhi R)).expand 9 (by decide)) ^ 2 = (eulerProdPow R 9) ^ 3 := by
    have h := congrArg (PowerSeries.expand 9 (by decide))
      (ramanujanPsi_mul_negSubst_ramanujanPhi_sq R)
    rw [map_mul, map_pow, map_pow, ← eulerProdPow_eq_expand R (by decide)] at h
    exact h
  calc (1 - 3 * X * (cubicCF R).expand 3 (by decide) +
          4 * X ^ 3 * ((cubicCF R).expand 3 (by decide)) ^ 3) * (eulerProdPow R 9) ^ 3
      = ((ramanujanPsi R).expand 9 (by decide) * (1 + X * (cubicCF R).expand 3 (by decide))) *
          ((negSubst R (ramanujanPhi R)).expand 9 (by decide) *
            (1 - 2 * X * (cubicCF R).expand 3 (by decide))) ^ 2 := by rw [← h9]; ring
    _ = (ramanujanPsi R * (cubicCF R).expand 3 (by decide)) * (negSubst R (ramanujanPhi R)) ^ 2 := by
          rw [h1, ← h2]
    _ = (cubicCF R).expand 3 (by decide) *
          (ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2) := by ring
    _ = (cubicCF R).expand 3 (by decide) * (eulerProd R) ^ 3 := by
          rw [ramanujanPsi_mul_negSubst_ramanujanPhi_sq]

/-- Field division form of `LN_p366_eq15d1` (`q ↦ q³`):
`cubicCF(q³)⁻¹ + 4 q³ cubicCF(q³)² = 3 q + f(-q)³ * (f(-q⁹)³)⁻¹`. -/
theorem LN_p366_eq15d1_div {K : Type*} [Field K] :
    ((cubicCF K).expand 3 (by decide))⁻¹ + 4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 2 =
      3 * X + (eulerProd K) ^ 3 * ((eulerProdPow K 9) ^ 3)⁻¹ := by
  have hC : IsUnit ((cubicCF K).expand 3 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr (isUnit_cubicCF K)
  have hF : IsUnit ((eulerProdPow K 9) ^ 3) := (isUnit_eulerProdPow K (by decide)).pow 3
  have hCinv : (cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hFinv : (eulerProdPow K 9) ^ 3 * ((eulerProdPow K 9) ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hF; exact hF.ne_zero)
  apply (hC.mul hF).mul_left_cancel
  calc (cubicCF K).expand 3 (by decide) * (eulerProdPow K 9) ^ 3 *
        (((cubicCF K).expand 3 (by decide))⁻¹ +
          4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 2)
      = (eulerProdPow K 9) ^ 3 *
          ((cubicCF K).expand 3 (by decide) * ((cubicCF K).expand 3 (by decide))⁻¹) +
          4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 3 * (eulerProdPow K 9) ^ 3 := by ring
    _ = (1 + 4 * X ^ 3 * ((cubicCF K).expand 3 (by decide)) ^ 3) * (eulerProdPow K 9) ^ 3 := by
          rw [hCinv, mul_one]; ring
    _ = 3 * X * (cubicCF K).expand 3 (by decide) * (eulerProdPow K 9) ^ 3 +
          (cubicCF K).expand 3 (by decide) * (eulerProd K) ^ 3 := by
          linear_combination LN_p366_eq15d1 K
    _ = 3 * X * (cubicCF K).expand 3 (by decide) * (eulerProdPow K 9) ^ 3 +
          (cubicCF K).expand 3 (by decide) * (eulerProd K) ^ 3 *
            ((eulerProdPow K 9) ^ 3 * ((eulerProdPow K 9) ^ 3)⁻¹) := by rw [hFinv, mul_one]
    _ = _ := by ring

end ModQ2And15d1

/-! ### Part 6: Cubic Norm Engine and `LN_p366_eq15b2`, `LN_p366_eq15c2`, `LN_p366_eq15d2` -/

section CubicNorm

/-- Scaling endomorphism `q ↦ c * q` on `R⟦X⟧`. -/
private noncomputable def scalePSCube {R : Type*} [CommRing R] (c : R) : R⟦X⟧ →+* R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ c ^ n * f.coeff n
  map_one' := by ext n; cases n <;> simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]; ring
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]

@[simp]
private lemma coeff_scalePSCube {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) (n : ℕ) :
    (scalePSCube c f).coeff n = c ^ n * f.coeff n := by
  simp [scalePSCube]

@[simp]
private lemma scalePSCube_X {R : Type*} [CommRing R] (c : R) :
    scalePSCube c (X : R⟦X⟧) = PowerSeries.C c * X := by
  ext n
  rw [coeff_scalePSCube, PowerSeries.coeff_C_mul]
  rcases eq_or_ne n 1 with rfl | hne
  · simp
  · simp [PowerSeries.coeff_X, hne]

private lemma scalePSCube_expand_of_pow_eq_one {R : Type*} [CommRing R] {c : R} {k : ℕ}
    (hk : k ≠ 0) (hc : c ^ k = 1) (f : R⟦X⟧) :
    scalePSCube c (f.expand k hk) = f.expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_scalePSCube, pow_mul, hc, one_pow, one_mul]
  · rw [coeff_scalePSCube, PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, mul_zero]

private lemma scalePSCube_expand_two {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    scalePSCube c (f.expand 2 (by decide)) = (scalePSCube (c ^ 2) f).expand 2 (by decide) := by
  ext n
  by_cases hdiv : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_scalePSCube, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      coeff_scalePSCube, pow_mul]
  · rw [coeff_scalePSCube, PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv,
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv, mul_zero]

private lemma prod_one_sub_omega_mul {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) (y : S) :
    ∏ j ∈ Finset.range 3, (1 - ω ^ j * y) = 1 - y ^ 3 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one]
  linear_combination (-y + ω * y ^ 2) * hsum - y ^ 3 * h3

private lemma prod_one_add_omega_mul {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) (y : S) :
    ∏ j ∈ Finset.range 3, (1 + ω ^ j * y) = 1 + y ^ 3 := by
  have h := prod_one_sub_omega_mul h3 hsum (-y)
  have h1 : ∀ j ∈ Finset.range 3, 1 + ω ^ j * y = 1 - ω ^ j * (-y) := fun j _ ↦ by ring
  rw [Finset.prod_congr rfl h1, h]
  ring

/-- Cubic norm of Euler's product:
`(∏ j < 3, f(-ω^j q)) * f(-q⁹) = f(-q³)⁴`. -/
private lemma prod_scalePSCube_eulerProd {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9 =
      (eulerProdPow S 3) ^ 4 := by
  have hpow : ∀ (k : ℕ), ¬ 3 ∣ k →
      ∏ j ∈ Finset.range 3, ((1 : S⟦X⟧) - PowerSeries.C ((ω ^ j) ^ k) * X ^ k) =
        1 - X ^ (3 * k) := by
    intro k hk
    have hωk3 : (ω ^ k) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
    have hωksum : 1 + ω ^ k + (ω ^ k) ^ 2 = 0 := by
      have hm : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hmod : ∀ t : ℕ, ω ^ t = ω ^ (t % 3) := fun t ↦ by
        conv_lhs => rw [← Nat.div_add_mod t 3, pow_add, pow_mul, h3, one_pow, one_mul]
      rw [← pow_mul, hmod k, hmod (k * 2)]
      have h2 : (k * 2) % 3 = (k % 3 * 2) % 3 := by omega
      rw [h2]
      rcases hm with h | h <;> rw [h] <;> norm_num <;> linear_combination hsum
    have hC3 : (PowerSeries.C (ω ^ k) : S⟦X⟧) ^ 3 = 1 := by rw [← map_pow, hωk3, map_one]
    have hCsum : (1 : S⟦X⟧) + PowerSeries.C (ω ^ k) + (PowerSeries.C (ω ^ k)) ^ 2 = 0 := by
      rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, hωksum, map_zero]
    have hprod := prod_one_sub_omega_mul hC3 hCsum (X ^ k : S⟦X⟧)
    rw [← pow_mul, mul_comm k 3] at hprod
    rw [← hprod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_pow, ← pow_mul, mul_comm j k, pow_mul]
  ext d
  set M := d + 1
  set N := 3 * M
  have hqX : (X : S⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hqX3 : ((X : S⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have hqX9 : ((X : S⟦X⟧) ^ 9).constantCoeff = 0 := by simp
  have hL : ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9).coeff d =
      ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (qPochhammer (X : S⟦X⟧) X N)) *
        qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq ?_ ?_
    · intro k hk
      refine coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun j _ t ht ↦ ?_
      rw [coeff_scalePSCube, coeff_scalePSCube]
      congr 1
      exact (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)).symm
    · intro k hk
      exact (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX9 (by omega)).symm
  have hR : ((eulerProdPow S 3) ^ 4).coeff d =
      (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) N *
        (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3).coeff d := by
    have h4 : (eulerProdPow S 3) ^ 4 = eulerProdPow S 3 * (eulerProdPow S 3) ^ 3 := by ring
    rw [h4]
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun k hk ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)).symm) ?_
    have hpow_eq : ∀ (a b : S⟦X⟧) (m k : ℕ), (∀ t ≤ k, a.coeff t = b.coeff t) →
        (a ^ m).coeff k = (b ^ m).coeff k := by
      intro a b m
      induction m with
      | zero => intro k _; simp
      | succ m ih =>
        intro k h
        rw [pow_succ, pow_succ]
        exact coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ ih t (fun s hs ↦ h s (hs.trans ht))) h
    intro k hk
    exact hpow_eq _ _ 3 k fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hqX3 (by omega)).symm
  rw [hL, hR]
  congr 1
  have hfin_prod :
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (qPochhammer (X : S⟦X⟧) X (3 * M))) =
        (∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 := by
    have hstep : ∀ j ∈ Finset.range 3,
        scalePSCube (ω ^ j) (qPochhammer (X : S⟦X⟧) X (3 * M)) =
          ∏ k ∈ Finset.range (3 * M),
            ((1 : S⟦X⟧) - PowerSeries.C ((ω ^ j) ^ (k + 1)) * X ^ (k + 1)) := by
      intro j _
      rw [map_qPochhammer, qPochhammer]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [scalePSCube_X, mul_pow, ← map_pow]
      have h1 : PowerSeries.C (ω ^ j) * (X : S⟦X⟧) *
          (PowerSeries.C ((ω ^ j) ^ k) * X ^ k) =
          PowerSeries.C ((ω ^ j) ^ (k + 1)) * X ^ (k + 1) := by
        rw [pow_succ', pow_succ', map_mul]; ring
      rw [h1]
    rw [Finset.prod_congr rfl hstep, Finset.prod_comm]
    have hsplit : ∀ f : ℕ → S⟦X⟧,
        (∏ k ∈ Finset.range (3 * M), f k) =
          (∏ r ∈ Finset.range 2, ∏ t ∈ Finset.range M, f (3 * t + r)) *
            (∏ t ∈ Finset.range M, f (3 * t + 2)) := by
      intro f
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.prod_range_add, ih]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero]
        ring
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [qPochhammer]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hndvd : ¬ 3 ∣ (3 * t + r + 1) := by omega
      rw [hpow _ hndvd]
      congr 2
      rw [← pow_mul, ← pow_add]
      congr 1; ring
    · rw [qPochhammer, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hterm : ∀ j ∈ Finset.range 3,
          ((1 : S⟦X⟧) - PowerSeries.C ((ω ^ j) ^ (3 * t + 2 + 1)) * X ^ (3 * t + 2 + 1)) =
            1 - (X : S⟦X⟧) ^ 3 * (X ^ 3) ^ t := by
        intro j _
        have h1 : (ω ^ j) ^ (3 * t + 2 + 1) = 1 := by
          rw [show 3 * t + 2 + 1 = 3 * (t + 1) by ring, ← pow_mul,
            show j * (3 * (t + 1)) = 3 * (j * (t + 1)) by ring, pow_mul, h3, one_pow]
        rw [h1, map_one, one_mul, ← pow_mul, ← pow_add]
        congr 2; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hfin_prod]
  have hmulti := qPochhammer_multisection (a := (X : S⟦X⟧) ^ 3) (q := (X : S⟦X⟧) ^ 3) 3 M
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    ← pow_mul] at hmulti
  have h3eq : (∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
      qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M = qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) (3 * M) := by
    rw [hmulti]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    norm_num
    have h6 : (X : S⟦X⟧) ^ 3 * X ^ 3 = X ^ 6 := by rw [← pow_add]
    have h9 : (X : S⟦X⟧) ^ 3 * X ^ 6 = X ^ 9 := by rw [← pow_add]
    rw [h6, h9]
  calc (∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 *
          qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M
      = ((∏ r ∈ Finset.range 2, qPochhammer ((X : S⟦X⟧) ^ (3 * (r + 1))) (X ^ 9) M) *
          qPochhammer ((X : S⟦X⟧) ^ 9) (X ^ 9) M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 := by ring
    _ = qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) (3 * M) *
          (qPochhammer ((X : S⟦X⟧) ^ 3) (X ^ 3) M) ^ 3 := by rw [h3eq]

private lemma prod_scalePSCube_eulerProdPow2 {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) * eulerProdPow S 18 =
      (eulerProdPow S 6) ^ 4 := by
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
  have hω2_sum : 1 + ω ^ 2 + (ω ^ 2) ^ 2 = 0 := by
    have h4 : (ω ^ 2) ^ 2 = ω := by
      calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
        _ = ω := by rw [h3, one_mul]
    rw [h4]; linear_combination hsum
  have h := congrArg (PowerSeries.expand 2 (by decide))
    (prod_scalePSCube_eulerProd (S := S) hω2_3 hω2_sum)
  rw [map_mul, map_prod, map_pow, expand_eulerProdPow S (by decide) (by decide),
    expand_eulerProdPow S (by decide) (by decide)] at h
  convert h using 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eulerProdPow_eq_expand S (by decide), scalePSCube_expand_two, ← pow_mul, mul_comm j 2,
    pow_mul]

private lemma prod_scalePSCube_ramanujanPsi {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (ramanujanPsi S).expand 9 (by decide) *
        (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) =
      ((ramanujanPsi S).expand 3 (by decide)) ^ 4 := by
  have hf1 := prod_scalePSCube_eulerProd (S := S) h3 hsum
  have hf2 := prod_scalePSCube_eulerProdPow2 (S := S) h3 hsum
  have hrel : (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) *
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) =
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_mul, ramanujanPsi_mul_eulerProd, map_pow]
  have hpsi3 : eulerProdPow S 3 * (ramanujanPsi S).expand 3 (by decide) =
      (eulerProdPow S 6) ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_mul_eulerProd S)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand S (by decide),
      expand_eulerProdPow S (by decide) (by decide)] at h
    exact h
  have hpsi9 : eulerProdPow S 9 * (ramanujanPsi S).expand 9 (by decide) =
      (eulerProdPow S 18) ^ 2 := by
    have h := congrArg (PowerSeries.expand 9 (by decide)) (ramanujanPsi_mul_eulerProd S)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand S (by decide),
      expand_eulerProdPow S (by decide) (by decide)] at h
    exact h
  have hu : IsUnit ((eulerProdPow S 3) ^ 4 * (eulerProdPow S 18) ^ 2) :=
    ((isUnit_eulerProdPow S (by decide)).pow 4).mul ((isUnit_eulerProdPow S (by decide)).pow 2)
  apply hu.mul_left_cancel
  calc (eulerProdPow S 3) ^ 4 * (eulerProdPow S 18) ^ 2 *
        ((ramanujanPsi S).expand 9 (by decide) *
          ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S))
      = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9) *
          (eulerProdPow S 18) ^ 2 *
          ((ramanujanPsi S).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) := by rw [hf1]
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) *
          (eulerProdPow S 18) ^ 2 * (eulerProdPow S 9 * (ramanujanPsi S).expand 9 (by decide)) := by
          ring
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) * eulerProdPow S 18) ^ 2 *
          (eulerProdPow S 18) ^ 2 := by rw [hrel, hpsi9]; ring
    _ = ((eulerProdPow S 6) ^ 2) ^ 4 * (eulerProdPow S 18) ^ 2 := by rw [hf2]; ring
    _ = (eulerProdPow S 3 * (ramanujanPsi S).expand 3 (by decide)) ^ 4 *
          (eulerProdPow S 18) ^ 2 := by rw [hpsi3]
    _ = (eulerProdPow S 3) ^ 4 * (eulerProdPow S 18) ^ 2 *
          ((ramanujanPsi S).expand 3 (by decide)) ^ 4 := by ring

private lemma prod_scalePSCube_negSubst_ramanujanPhi {S : Type*} [CommRing S] {ω : S}
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
        (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) =
      ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 := by
  have hf1 := prod_scalePSCube_eulerProd (S := S) h3 hsum
  have hf2 := prod_scalePSCube_eulerProdPow2 (S := S) h3 hsum
  have hrel : (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) *
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) =
      (∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← map_mul, negSubst_ramanujanPhi_mul_eulerProdPow_two, map_pow]
  have hphi3 : (negSubst S (ramanujanPhi S)).expand 3 (by decide) * eulerProdPow S 6 =
      (eulerProdPow S 3) ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 (by decide))
      (negSubst_ramanujanPhi_mul_eulerProdPow_two S)
    rw [map_mul, map_pow, expand_eulerProdPow S (by decide) (by decide),
      ← eulerProdPow_eq_expand S (by decide)] at h
    exact h
  have hphi9 : (negSubst S (ramanujanPhi S)).expand 9 (by decide) * eulerProdPow S 18 =
      (eulerProdPow S 9) ^ 2 := by
    have h := congrArg (PowerSeries.expand 9 (by decide))
      (negSubst_ramanujanPhi_mul_eulerProdPow_two S)
    rw [map_mul, map_pow, expand_eulerProdPow S (by decide) (by decide),
      ← eulerProdPow_eq_expand S (by decide)] at h
    exact h
  have hu : IsUnit ((eulerProdPow S 6) ^ 4 * (eulerProdPow S 9) ^ 2) :=
    ((isUnit_eulerProdPow S (by decide)).pow 4).mul ((isUnit_eulerProdPow S (by decide)).pow 2)
  apply hu.mul_left_cancel
  calc (eulerProdPow S 6) ^ 4 * (eulerProdPow S 9) ^ 2 *
        ((negSubst S (ramanujanPhi S)).expand 9 (by decide) *
          ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S)))
      = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) * eulerProdPow S 18) *
          (eulerProdPow S 9) ^ 2 *
          ((negSubst S (ramanujanPhi S)).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) := by rw [hf2]
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S))) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProdPow S 2)) *
          (eulerProdPow S 9) ^ 2 *
          ((negSubst S (ramanujanPhi S)).expand 9 (by decide) * eulerProdPow S 18) := by ring
    _ = ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (eulerProd S)) * eulerProdPow S 9) ^ 2 *
          (eulerProdPow S 9) ^ 2 := by rw [hrel, hphi9]; ring
    _ = ((eulerProdPow S 3) ^ 2) ^ 4 * (eulerProdPow S 9) ^ 2 := by rw [hf1]; ring
    _ = ((negSubst S (ramanujanPhi S)).expand 3 (by decide) * eulerProdPow S 6) ^ 4 *
          (eulerProdPow S 9) ^ 2 := by rw [hphi3]
    _ = (eulerProdPow S 6) ^ 4 * (eulerProdPow S 9) ^ 2 *
          ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 := by ring

private lemma omega3_exists_complex :
    ∃ ω : ℂ, ω ^ 3 = 1 ∧ 1 + ω + ω ^ 2 = 0 := by
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3), ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have h3 : ω ^ 3 = 1 := by
      dsimp [ω]; rw [← Complex.exp_nat_mul]
      have harg : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_two_pi_mul_I]
    have hne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have h3n : (n : ℂ) * 3 = 1 := by
        apply mul_right_cancel₀ hpiI
        calc (n : ℂ) * 3 * (2 * Real.pi * Complex.I)
            = 3 * ((n : ℂ) * (2 * Real.pi * Complex.I)) := by ring
          _ = 3 * (2 * Real.pi * Complex.I / 3) := by rw [← hn]
          _ = 1 * (2 * Real.pi * Complex.I) := by ring
      have h3nZ : n * 3 = 1 := by exact_mod_cast h3n
      omega
    have hfac : (1 - ω) * (1 + ω + ω ^ 2) = 0 := by
      calc (1 - ω) * (1 + ω + ω ^ 2) = 1 - ω ^ 3 := by ring
        _ = 0 := by rw [h3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne.symm)

private lemma LN_p366_eq15b2_of_omega (S : Type*) [CommRing S] (ω : S)
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    ((ramanujanPsi S).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF S) ^ 3) =
      (ramanujanPsi S) ^ 4 * (cubicCF S) ^ 3 := by
  have h15b := LN_p366_eq15b1 S
  have hstep : ∀ j ∈ Finset.range 3,
      (ramanujanPsi S).expand 9 (by decide) *
        (1 + (PowerSeries.C ω) ^ j * (X * (cubicCF S).expand 3 (by decide))) =
      scalePSCube (ω ^ j) (ramanujanPsi S) * (cubicCF S).expand 3 (by decide) := by
    intro j _
    have hωj3 : (ω ^ j) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
    have hωj9 : (ω ^ j) ^ 9 = 1 := by
      rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hωj3, one_pow]
    have h := congrArg (scalePSCube (ω ^ j)) h15b
    rw [map_mul, map_add, map_one, map_mul, map_mul, scalePSCube_X,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj9,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj3] at h
    simpa only [map_pow, mul_assoc] using h
  have hprod := Finset.prod_congr (s₁ := Finset.range 3) rfl hstep
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  have hC3 : (PowerSeries.C ω : S⟦X⟧) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  have hCsum : (1 : S⟦X⟧) + PowerSeries.C ω + (PowerSeries.C ω) ^ 2 = 0 := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, hsum, map_zero]
  rw [prod_one_add_omega_mul hC3 hCsum] at hprod
  have hexp3 : (((ramanujanPsi S).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF S) ^ 3)).expand 3
      (by decide) = ((ramanujanPsi S) ^ 4 * (cubicCF S) ^ 3).expand 3 (by decide) := by
    simp only [map_mul, map_add, map_one, map_pow, PowerSeries.expand_X, expand_expand_eq]
    calc ((ramanujanPsi S).expand 9 (by decide)) ^ 4 *
          (1 + X ^ 3 * ((cubicCF S).expand 3 (by decide)) ^ 3)
        = (ramanujanPsi S).expand 9 (by decide) *
            (((ramanujanPsi S).expand 9 (by decide)) ^ 3 *
              (1 + (X * (cubicCF S).expand 3 (by decide)) ^ 3)) := by rw [mul_pow]; ring
      _ = (ramanujanPsi S).expand 9 (by decide) *
            ((∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) *
              ((cubicCF S).expand 3 (by decide)) ^ 3) := by rw [hprod]
      _ = ((ramanujanPsi S).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (ramanujanPsi S)) *
            ((cubicCF S).expand 3 (by decide)) ^ 3 := by ring
      _ = ((ramanujanPsi S).expand 3 (by decide)) ^ 4 *
            ((cubicCF S).expand 3 (by decide)) ^ 3 := by rw [prod_scalePSCube_ramanujanPsi h3 hsum]
  ext n
  have hn := congrArg (PowerSeries.coeff (3 * n)) hexp3
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
  exact hn

/-- Catalog ID: LN_p366_eq15b2
**Cubed `ψ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15b), second equality) over any commutative ring `R`:
`ψ(q³)⁴ * (1 + q * cubicCF(q)³) = ψ(q)⁴ * cubicCF(q)³`. -/
theorem LN_p366_eq15b2 (R : Type*) [CommRing R] :
    ((ramanujanPsi R).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF R) ^ 3) =
      (ramanujanPsi R) ^ 4 * (cubicCF R) ^ 3 := by
  suffices hZ : ((ramanujanPsi ℤ).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF ℤ) ^ 3) =
      (ramanujanPsi ℤ) ^ 4 * (cubicCF ℤ) ^ 3 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_add, map_one, map_pow, PowerSeries.map_X, map_ramanujanPsi, map_cubicCF,
      map_expand] using h
  obtain ⟨ω, h3, hsum⟩ := omega3_exists_complex
  have hC := LN_p366_eq15b2_of_omega ℂ ω h3 hsum
  ext d
  apply Int.cast_injective (α := ℂ)
  have hmap : PowerSeries.map (Int.castRingHom ℂ)
      (((ramanujanPsi ℤ).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF ℤ) ^ 3)) =
      PowerSeries.map (Int.castRingHom ℂ) ((ramanujanPsi ℤ) ^ 4 * (cubicCF ℤ) ^ 3) := by
    simpa [map_mul, map_add, map_one, map_pow, PowerSeries.map_X, map_ramanujanPsi, map_cubicCF,
      map_expand] using hC
  have hd := congrArg (PowerSeries.coeff d) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd
  exact hd

/-- Field division form of `LN_p366_eq15b2`:
`(cubicCF(q)³)⁻¹ = ψ(q)⁴ * (ψ(q³)⁴)⁻¹ - q`. -/
theorem LN_p366_eq15b2_div {K : Type*} [Field K] :
    ((cubicCF K) ^ 3)⁻¹ =
      (ramanujanPsi K) ^ 4 * (((ramanujanPsi K).expand 3 (by decide)) ^ 4)⁻¹ - X := by
  have hC : IsUnit ((cubicCF K) ^ 3) := (isUnit_cubicCF K).pow 3
  have hP : IsUnit (((ramanujanPsi K).expand 3 (by decide)) ^ 4) :=
    ((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K)).pow 4
  have hCinv : (cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hPinv : ((ramanujanPsi K).expand 3 (by decide)) ^ 4 *
      (((ramanujanPsi K).expand 3 (by decide)) ^ 4)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply (hC.mul hP).mul_left_cancel
  calc (cubicCF K) ^ 3 * ((ramanujanPsi K).expand 3 (by decide)) ^ 4 * ((cubicCF K) ^ 3)⁻¹
      = ((ramanujanPsi K).expand 3 (by decide)) ^ 4 *
          ((cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹) := by ring
    _ = ((ramanujanPsi K).expand 3 (by decide)) ^ 4 := by rw [hCinv, mul_one]
    _ = (ramanujanPsi K) ^ 4 * (cubicCF K) ^ 3 -
          X * (cubicCF K) ^ 3 * ((ramanujanPsi K).expand 3 (by decide)) ^ 4 := by
          linear_combination LN_p366_eq15b2 K
    _ = (ramanujanPsi K) ^ 4 * (cubicCF K) ^ 3 *
          (((ramanujanPsi K).expand 3 (by decide)) ^ 4 *
            (((ramanujanPsi K).expand 3 (by decide)) ^ 4)⁻¹) -
          X * (cubicCF K) ^ 3 * ((ramanujanPsi K).expand 3 (by decide)) ^ 4 := by
          rw [hPinv, mul_one]
    _ = _ := by ring

private lemma LN_p366_eq15c2_of_omega (S : Type*) [CommRing S] (ω : S)
    (h3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) :
    (negSubst S (ramanujanPhi S)) ^ 4 =
      ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 * (1 - 8 * X * (cubicCF S) ^ 3) := by
  have h15c := LN_p366_eq15c1 S
  have hstep : ∀ j ∈ Finset.range 3,
      scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S)) =
      (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
        (1 - (PowerSeries.C ω) ^ j * (2 * X * (cubicCF S).expand 3 (by decide))) := by
    intro j _
    have hωj3 : (ω ^ j) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]
    have hωj9 : (ω ^ j) ^ 9 = 1 := by
      rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hωj3, one_pow]
    have h := congrArg (scalePSCube (ω ^ j)) h15c
    rw [map_mul, map_sub, map_one, map_mul, map_mul, map_ofNat, scalePSCube_X,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj9,
      scalePSCube_expand_of_pow_eq_one (by decide) hωj3] at h
    rw [h, map_pow]
    congr 1
    ring
  have hprod := Finset.prod_congr (s₁ := Finset.range 3) rfl hstep
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  have hC3 : (PowerSeries.C ω : S⟦X⟧) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  have hCsum : (1 : S⟦X⟧) + PowerSeries.C ω + (PowerSeries.C ω) ^ 2 = 0 := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, hsum, map_zero]
  rw [prod_one_sub_omega_mul hC3 hCsum] at hprod
  have hexp3 : ((negSubst S (ramanujanPhi S)) ^ 4).expand 3 (by decide) =
      (((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4 *
        (1 - 8 * X * (cubicCF S) ^ 3)).expand 3 (by decide) := by
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.expand_X, expand_expand_eq]
    calc ((negSubst S (ramanujanPhi S)).expand 3 (by decide)) ^ 4
        = (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
            ∏ j ∈ Finset.range 3, scalePSCube (ω ^ j) (negSubst S (ramanujanPhi S)) :=
            (prod_scalePSCube_negSubst_ramanujanPhi h3 hsum).symm
      _ = (negSubst S (ramanujanPhi S)).expand 9 (by decide) *
            (((negSubst S (ramanujanPhi S)).expand 9 (by decide)) ^ 3 *
              (1 - (2 * X * (cubicCF S).expand 3 (by decide)) ^ 3)) := by rw [hprod]
      _ = ((negSubst S (ramanujanPhi S)).expand 9 (by decide)) ^ 4 *
            (1 - 8 * X ^ 3 * ((cubicCF S).expand 3 (by decide)) ^ 3) := by ring
  ext n
  have hn := congrArg (PowerSeries.coeff (3 * n)) hexp3
  rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hn
  exact hn

/-- Catalog ID: LN_p366_eq15c2
**Cubed `φ`-Quotient Formula for Ramanujan's Cubic Continued Fraction** (Lost Notebook p. 366,
eq. (15c), second equality) over any commutative ring `R`:
`φ(-q)⁴ = φ(-q³)⁴ * (1 - 8 * q * cubicCF(q)³)`. -/
theorem LN_p366_eq15c2 (R : Type*) [CommRing R] :
    (negSubst R (ramanujanPhi R)) ^ 4 =
      ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) ^ 4 * (1 - 8 * X * (cubicCF R) ^ 3) := by
  suffices hZ : (negSubst ℤ (ramanujanPhi ℤ)) ^ 4 =
      ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) ^ 4 * (1 - 8 * X * (cubicCF ℤ) ^ 3) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.map_X, map_negSubst,
      map_ramanujanPhi, map_cubicCF, map_expand] using h
  obtain ⟨ω, h3, hsum⟩ := omega3_exists_complex
  have hC := LN_p366_eq15c2_of_omega ℂ ω h3 hsum
  ext d
  apply Int.cast_injective (α := ℂ)
  have hmap : PowerSeries.map (Int.castRingHom ℂ) ((negSubst ℤ (ramanujanPhi ℤ)) ^ 4) =
      PowerSeries.map (Int.castRingHom ℂ)
        (((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)) ^ 4 *
          (1 - 8 * X * (cubicCF ℤ) ^ 3)) := by
    simpa [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.map_X, map_negSubst,
      map_ramanujanPhi, map_cubicCF, map_expand] using hC
  have hd := congrArg (PowerSeries.coeff d) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd
  exact hd

/-- Field division form of `LN_p366_eq15c2`:
`8 * q * cubicCF(q)³ = 1 - φ(-q)⁴ * (φ(-q³)⁴)⁻¹`. -/
theorem LN_p366_eq15c2_div {K : Type*} [Field K] :
    8 * X * (cubicCF K) ^ 3 =
      1 - (negSubst K (ramanujanPhi K)) ^ 4 *
        (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4)⁻¹ := by
  have hP : IsUnit (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4) :=
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K))).pow 4
  have hPinv : ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 *
      (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hP; exact hP.ne_zero)
  apply hP.mul_left_cancel
  calc ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 * (8 * X * (cubicCF K) ^ 3)
      = ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 -
          (negSubst K (ramanujanPhi K)) ^ 4 := by linear_combination LN_p366_eq15c2 K
    _ = ((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 -
          (negSubst K (ramanujanPhi K)) ^ 4 *
            (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4 *
              (((negSubst K (ramanujanPhi K)).expand 3 (by decide)) ^ 4)⁻¹) := by rw [hPinv, mul_one]
    _ = _ := by ring

/-- Catalog ID: LN_p366_eq15d2
**Cubed Level-3 Eta-Quotient Identity for Ramanujan's Cubic Continued Fraction** (Lost Notebook
p. 366, eq. (15d), second equality) over any commutative ring `R`:
`((1 + 4 q cubicCF(q)³)³ - 27 q cubicCF(q)³) * f(-q³)¹² = cubicCF(q)³ * f(-q)¹²`. -/
theorem LN_p366_eq15d2 (R : Type*) [CommRing R] :
    ((1 + 4 * X * (cubicCF R) ^ 3) ^ 3 - 27 * X * (cubicCF R) ^ 3) * (eulerProdPow R 3) ^ 12 =
      (cubicCF R) ^ 3 * (eulerProd R) ^ 12 := by
  have hb := LN_p366_eq15b2 R
  have hc := LN_p366_eq15c2 R
  have hrel1 : ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2 = (eulerProd R) ^ 3 :=
    ramanujanPsi_mul_negSubst_ramanujanPhi_sq R
  have hrel3 : (ramanujanPsi R).expand 3 (by decide) *
      ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) ^ 2 = (eulerProdPow R 3) ^ 3 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hrel1
    rw [map_mul, map_pow, map_pow, ← eulerProdPow_eq_expand R (by decide)] at h
    exact h
  calc ((1 + 4 * X * (cubicCF R) ^ 3) ^ 3 - 27 * X * (cubicCF R) ^ 3) * (eulerProdPow R 3) ^ 12
      = (((ramanujanPsi R).expand 3 (by decide)) ^ 4 * (1 + X * (cubicCF R) ^ 3)) *
          (((negSubst R (ramanujanPhi R)).expand 3 (by decide)) ^ 4 *
            (1 - 8 * X * (cubicCF R) ^ 3)) ^ 2 := by
          have h12 : (eulerProdPow R 3) ^ 12 = ((eulerProdPow R 3) ^ 3) ^ 4 := by ring
          rw [h12, ← hrel3]; ring
    _ = ((ramanujanPsi R) ^ 4 * (cubicCF R) ^ 3) * ((negSubst R (ramanujanPhi R)) ^ 4) ^ 2 := by
          rw [hb, ← hc]
    _ = (cubicCF R) ^ 3 * (ramanujanPsi R * (negSubst R (ramanujanPhi R)) ^ 2) ^ 4 := by ring
    _ = (cubicCF R) ^ 3 * (eulerProd R) ^ 12 := by rw [hrel1]; ring

/-- Field division form of `LN_p366_eq15d2`:
`(1 + 4 q cubicCF(q)³)³ * (cubicCF(q)³)⁻¹ = 27 q + f(-q)¹² * (f(-q³)¹²)⁻¹`. -/
theorem LN_p366_eq15d2_div {K : Type*} [Field K] :
    (1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * ((cubicCF K) ^ 3)⁻¹ =
      27 * X + (eulerProd K) ^ 12 * ((eulerProdPow K 3) ^ 12)⁻¹ := by
  have hC : IsUnit ((cubicCF K) ^ 3) := (isUnit_cubicCF K).pow 3
  have hF : IsUnit ((eulerProdPow K 3) ^ 12) := (isUnit_eulerProdPow K (by decide)).pow 12
  have hCinv : (cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hC; exact hC.ne_zero)
  have hFinv : (eulerProdPow K 3) ^ 12 * ((eulerProdPow K 3) ^ 12)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.isUnit_iff_constantCoeff] at hF; exact hF.ne_zero)
  apply (hC.mul hF).mul_left_cancel
  calc (cubicCF K) ^ 3 * (eulerProdPow K 3) ^ 12 *
        ((1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * ((cubicCF K) ^ 3)⁻¹)
      = (1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * (eulerProdPow K 3) ^ 12 *
          ((cubicCF K) ^ 3 * ((cubicCF K) ^ 3)⁻¹) := by ring
    _ = (1 + 4 * X * (cubicCF K) ^ 3) ^ 3 * (eulerProdPow K 3) ^ 12 := by rw [hCinv, mul_one]
    _ = 27 * X * (cubicCF K) ^ 3 * (eulerProdPow K 3) ^ 12 +
          (cubicCF K) ^ 3 * (eulerProd K) ^ 12 := by linear_combination LN_p366_eq15d2 K
    _ = 27 * X * (cubicCF K) ^ 3 * (eulerProdPow K 3) ^ 12 +
          (cubicCF K) ^ 3 * (eulerProd K) ^ 12 *
            ((eulerProdPow K 3) ^ 12 * ((eulerProdPow K 3) ^ 12)⁻¹) := by rw [hFinv, mul_one]
    _ = _ := by ring

end CubicNorm

end LostNotebook
