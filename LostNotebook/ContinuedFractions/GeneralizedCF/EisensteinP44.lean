/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.QContinuedFraction
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.FortyIdentities.Basic

/-!
# Generalized q-Continued Fractions: Eisenstein–Heine & Book p. 44 Cases (i), (ii), (vi)

Canonical continued fractions and false theta definitions, homogeneous finite `q`-binomial theorem
and Lebesgue's identity, `LN_p043_eisenstein`, `LN_p044_qcf_i`, `LN_p044_qcf_ii`, and
`LN_p044_qcf_vi`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Section 1: Canonical Continued Fractions and False Theta Definitions -/

section Definitions

variable (R : Type*) [CommRing R]

/-- Book p. 44 master continued fraction `qcf_p44(a, b, q)`:
`1 / (1 + (q² + a q) / (1 + (q⁴ + b q²) / (1 + (q⁶ + a q³) / (1 + (q⁸ + b q⁴) / ...))))`. -/
noncomputable def qcfP44 (a b : R) : R⟦X⟧ :=
  cfLimit
    (fun k ↦ if k = 0 then 1
      else (X : R⟦X⟧) ^ (2 * k) + PowerSeries.C (if k % 2 = 1 then a else b) * X ^ k)
    (fun _ ↦ 1)

/-- Book p. 44 half-exponent specialization `qcf_p44(0, b, q^{1/2})`:
`1 / (1 + q / (1 + (q² + b q) / (1 + q³ / (1 + (q⁴ + b q²) / ...))))`. -/
noncomputable def qcfP44Half (b : R) : R⟦X⟧ :=
  cfLimit
    (fun k ↦ if k = 0 then 1
      else if k % 2 = 1 then (X : R⟦X⟧) ^ k
      else (X : R⟦X⟧) ^ k + PowerSeries.C b * X ^ (k / 2))
    (fun _ ↦ 1)

/-- Book p. 43 Eisenstein–Heine continued fraction:
`1 / (1 + a q / (1 + (a q² + q) / (1 + a q³ / (1 + (a q⁴ + q²) / ...))))`. -/
noncomputable def qcfEisenstein (a : R⟦X⟧) : R⟦X⟧ :=
  cfLimit
    (fun k ↦ if k = 0 then 1
      else if k % 2 = 1 then a * (X : R⟦X⟧) ^ k
      else a * (X : R⟦X⟧) ^ k + X ^ (k / 2))
    (fun _ ↦ 1)

/-- Book p. 54 bottom alternating continued fraction:
`1 / (1 - q / (1 + q / (1 - q³ / (1 + q³ / (1 - q⁵ / (1 + q⁵ / ...))))))`. -/
noncomputable def qcfAlt54 : R⟦X⟧ :=
  cfLimit
    (fun k ↦ if k = 0 then 1
      else if k % 2 = 1 then -((X : R⟦X⟧) ^ k)
      else (X : R⟦X⟧) ^ (k - 1))
    (fun _ ↦ 1)

/-- Rogers's order-4 false theta function:
`Ψ(q³, q) = ∑_{n ≥ 0} (-1)^n q^{n(n+1)/2} = 1 - q + q³ - q⁶ + q¹⁰ - ...`. -/
noncomputable def falseTheta31 : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ triNat n

/-- Rogers's order-6 false theta function:
`Ψ(-q⁵, -q) = ∑_{n ≥ 0} (-1)^n q^{n(3n+2)} (1 + q^{2n+1}) = 1 + q - q⁵ - q⁸ + q¹⁶ + q²¹ - ...`. -/
noncomputable def falseThetaNeg51 : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * (3 * n + 2)) * (1 + (X : R⟦X⟧) ^ (2 * n + 1))

private lemma qcfP44_ha (a b : R) :
    ∀ k : ℕ,
      (if k + 1 = 0 then (1 : R⟦X⟧)
        else X ^ (2 * (k + 1)) + PowerSeries.C (if (k + 1) % 2 = 1 then a else b) * X ^ (k + 1)
      ).constantCoeff = 0 := fun k ↦ by
  have h1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have h2 : 2 * (k + 1) ≠ 0 := by omega
  simp [map_pow, zero_pow h1, zero_pow h2]

private lemma qcfP44Half_ha (b : R) :
    ∀ k : ℕ,
      (if k + 1 = 0 then (1 : R⟦X⟧)
        else if (k + 1) % 2 = 1 then (X : R⟦X⟧) ^ (k + 1)
        else X ^ (k + 1) + PowerSeries.C b * X ^ ((k + 1) / 2)).constantCoeff = 0 := fun k ↦ by
  have h1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  simp only [h1, ↓reduceIte]
  split_ifs with hmod
  · simp [map_pow, zero_pow h1]
  · have hhalf : (k + 1) / 2 ≠ 0 := by omega
    simp [map_pow, zero_pow h1, zero_pow hhalf]

private lemma qcfEisenstein_ha (a : R⟦X⟧) :
    ∀ k : ℕ,
      (if k + 1 = 0 then (1 : R⟦X⟧)
        else if (k + 1) % 2 = 1 then a * (X : R⟦X⟧) ^ (k + 1)
        else a * X ^ (k + 1) + X ^ ((k + 1) / 2)).constantCoeff = 0 := fun k ↦ by
  have h1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  simp only [h1, ↓reduceIte]
  split_ifs with hmod
  · simp [map_pow, zero_pow h1]
  · have hhalf : (k + 1) / 2 ≠ 0 := by omega
    simp [map_pow, zero_pow h1, zero_pow hhalf]

lemma qcfAlt54_ha :
    ∀ k : ℕ,
      (if k + 1 = 0 then (1 : R⟦X⟧)
        else if (k + 1) % 2 = 1 then -((X : R⟦X⟧) ^ (k + 1))
        else (X : R⟦X⟧) ^ (k + 1 - 1)).constantCoeff = 0 := fun k ↦ by
  have h1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  simp only [h1, ↓reduceIte]
  split_ifs with hmod
  · simp [map_pow, zero_pow h1]
  · have hk : k ≠ 0 := by omega
    simp [map_pow, zero_pow hk]

@[simp]
theorem constantCoeff_qcfP44 (a b : R) : (qcfP44 R a b).constantCoeff = 1 := by
  rw [qcfP44, constantCoeff_cfLimit (map_one _)]
  simp

@[simp]
theorem constantCoeff_qcfP44Half (b : R) : (qcfP44Half R b).constantCoeff = 1 := by
  rw [qcfP44Half, constantCoeff_cfLimit (map_one _)]
  simp

@[simp]
theorem constantCoeff_qcfEisenstein (a : R⟦X⟧) : (qcfEisenstein R a).constantCoeff = 1 := by
  rw [qcfEisenstein, constantCoeff_cfLimit (map_one _)]
  simp

@[simp]
theorem constantCoeff_qcfAlt54 : (qcfAlt54 R).constantCoeff = 1 := by
  rw [qcfAlt54, constantCoeff_cfLimit (map_one _)]
  simp

theorem qcfP44Half_one_eq_qcfEisenstein_one :
    qcfP44Half R 1 = qcfEisenstein R 1 := by
  unfold qcfP44Half qcfEisenstein
  congr 1
  ext k
  split_ifs <;> simp

end Definitions

/-! ### Section 2: Homogeneous Finite q-Binomial Theorem and Lebesgue's Identity -/

section FiniteQBinomAndLebesgue

variable {R : Type*} [CommRing R]

lemma X_pow_mul_cancel {f g : R⟦X⟧} {k : ℕ}
    (h : (X : R⟦X⟧) ^ k * f = X ^ k * g) : f = g := by
  ext d
  have hd := congrArg (PowerSeries.coeff (d + k)) h
  simpa [PowerSeries.coeff_X_pow_mul'] using hd

private lemma half_succ_mul (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ t =>
    simp only [Nat.add_sub_cancel]
    have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
    have h2 : 2 ∣ (t + 1) * t := by
      simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
    omega

private lemma triNat_add_half (k m : ℕ) :
    triNat (k + m) + k * (k - 1) / 2 = k * k + k * m + triNat m := by
  have h1 := two_mul_triNat (k + m)
  have h2 := two_mul_triNat m
  have h3 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    cases k with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
  have h4 : k * (k - 1) + k = k * k := by
    cases k with
    | zero => simp
    | succ t => simp; ring
  have hpoly : (k + m) * (k + m + 1) + k * (k - 1) =
      2 * (k * k + k * m) + m * (m + 1) := by
    cases k with
    | zero => simp
    | succ t => simp; ring
  omega

/-- **Homogeneous Finite q-Binomial Theorem** (over any `CommRing R`, `q.constantCoeff = 0`):
$$\frac{\prod_{k < N} (x - y q^k)}{(q; q)_N}
  = \sum_{j = 0}^N \frac{(-1)^j q^{\binom{j}{2}} y^j x^{N - j}}{(q; q)_j (q; q)_{N - j}}.$$ -/
theorem qPochhammerHom_eq_sum_qBinom (x y : R⟦X⟧) {q : R⟦X⟧}
    (hq : q.constantCoeff = 0) (N : ℕ) :
    qPochhammerHom x y q N * PowerSeries.invOfUnit (qPochhammer q q N) 1 =
      ∑ j ∈ Finset.range (N + 1),
        (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N - j) *
          PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1 := by
  induction N with
  | zero => simp [invOfUnit_one_eq_one]
  | succ N ih =>
    have h1q : (1 - q ^ (N + 1)).constantCoeff = 1 := by
      simp [map_pow, hq, zero_pow (Nat.succ_ne_zero N)]
    apply (isUnit_of_constantCoeff_eq_one h1q).mul_left_cancel
    have hLHS : (1 - q ^ (N + 1)) *
        (qPochhammerHom x y q (N + 1) * PowerSeries.invOfUnit (qPochhammer q q (N + 1)) 1) =
        (x - y * q ^ N) * (qPochhammerHom x y q N * PowerSeries.invOfUnit (qPochhammer q q N) 1) := by
      have hpq : qPochhammer q q (N + 1) = qPochhammer q q N * (1 - q ^ (N + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      rw [qPochhammerHom_succ, hpq,
        ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq N) h1q]
      have hinv := mul_invOfUnit_of_eq_one h1q
      calc (1 - q ^ (N + 1)) * (qPochhammerHom x y q N * (x - y * q ^ N) *
              (PowerSeries.invOfUnit (qPochhammer q q N) 1 *
                PowerSeries.invOfUnit (1 - q ^ (N + 1)) 1))
          = ((1 - q ^ (N + 1)) * PowerSeries.invOfUnit (1 - q ^ (N + 1)) 1) *
              ((x - y * q ^ N) *
                (qPochhammerHom x y q N * PowerSeries.invOfUnit (qPochhammer q q N) 1)) := by ring
        _ = _ := by rw [hinv, one_mul]
    rw [hLHS, ih]
    conv_rhs => rw [Finset.mul_sum]
    have hsplit : ∀ j ∈ Finset.range (N + 2),
        (1 - q ^ (N + 1)) *
          ((-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) *
            PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) 1) =
        (if j ≤ N then
            (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1
          else 0) +
        (if 1 ≤ j then
            (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2 + (N + 1 - j)) * y ^ j * x ^ (N + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q (j - 1) * qPochhammer q q (N + 1 - j)) 1
          else 0) := by
      intro j hj
      have hjle : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hu : IsUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) :=
        isUnit_of_constantCoeff_eq_one
          (by simp [constantCoeff_qPochhammer_eq_one hq])
      apply hu.mul_right_cancel
      have hinv := invOfUnit_mul_of_eq_one
        (u := qPochhammer q q j * qPochhammer q q (N + 1 - j))
        (by simp [constantCoeff_qPochhammer_eq_one hq])
      have hL : (1 - q ^ (N + 1)) *
            ((-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) 1) *
            (qPochhammer q q j * qPochhammer q q (N + 1 - j)) =
          (1 - q ^ (N + 1)) * (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) := by
        calc _ = (1 - q ^ (N + 1)) * (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j *
              x ^ (N + 1 - j) *
              (PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) 1 *
                (qPochhammer q q j * qPochhammer q q (N + 1 - j))) := by ring
          _ = _ := by rw [hinv, mul_one]
      rw [hL, add_mul]
      have hA : (if j ≤ N then
            (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1
          else 0) * (qPochhammer q q j * qPochhammer q q (N + 1 - j)) =
          (1 - q ^ (N + 1 - j)) * (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j *
            x ^ (N + 1 - j) := by
        by_cases hle : j ≤ N
        · rw [ite_eq_left hle]
          have hsub : N + 1 - j = (N - j) + 1 := by omega
          have hpq : qPochhammer q q (N + 1 - j) =
              qPochhammer q q (N - j) * (1 - q ^ (N + 1 - j)) := by
            rw [hsub, qPochhammer_succ, ← pow_succ']
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q j * qPochhammer q q (N - j))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          calc (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) *
                PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1 *
                (qPochhammer q q j * qPochhammer q q (N + 1 - j))
              = (1 - q ^ (N + 1 - j)) * (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j *
                  x ^ (N + 1 - j) *
                  (PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1 *
                    (qPochhammer q q j * qPochhammer q q (N - j))) := by rw [hpq]; ring
            _ = _ := by rw [hinv', mul_one]
        · rw [ite_eq_right hle, zero_mul]
          have hjeq : j = N + 1 := by omega
          rw [hjeq, Nat.sub_self, pow_zero, sub_self, zero_mul, zero_mul, zero_mul, zero_mul]
      have hB : (if 1 ≤ j then
            (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2 + (N + 1 - j)) * y ^ j * x ^ (N + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q (j - 1) * qPochhammer q q (N + 1 - j)) 1
          else 0) * (qPochhammer q q j * qPochhammer q q (N + 1 - j)) =
          q ^ (N + 1 - j) * (1 - q ^ j) * (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j *
            x ^ (N + 1 - j) := by
        by_cases h1 : 1 ≤ j
        · rw [ite_eq_left h1]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hpq : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1)))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          calc (-1 : R⟦X⟧) ^ (k + 1) * q ^ ((k + 1) * k / 2 + (N + 1 - (k + 1))) *
                y ^ (k + 1) * x ^ (N + 1 - (k + 1)) *
                PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1))) 1 *
                (qPochhammer q q (k + 1) * qPochhammer q q (N + 1 - (k + 1)))
              = q ^ (N + 1 - (k + 1)) * (1 - q ^ (k + 1)) * (-1 : R⟦X⟧) ^ (k + 1) *
                  q ^ ((k + 1) * k / 2) * y ^ (k + 1) * x ^ (N + 1 - (k + 1)) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1))) 1 *
                    (qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1)))) := by
                  rw [hpq, pow_add]; ring
            _ = _ := by rw [hinv', mul_one]
        · rw [ite_eq_right h1, zero_mul]
          have hj0 : j = 0 := by omega
          rw [hj0, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [hA, hB]
      have hqadd : q ^ (N + 1 - j) * q ^ j = q ^ (N + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hjle]
      calc (1 - q ^ (N + 1)) * (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j)
          = ((1 - q ^ (N + 1 - j)) + q ^ (N + 1 - j) * (1 - q ^ j)) *
              (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) := by
              have : (1 - q ^ (N + 1 - j)) + q ^ (N + 1 - j) * (1 - q ^ j) = 1 - q ^ (N + 1) := by
                linear_combination -hqadd
              rw [this]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (N + 2),
        (if j ≤ N then
            (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1
          else 0) =
        x * ∑ j ∈ Finset.range (N + 1),
          (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2) * y ^ j * x ^ (N - j) *
            PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1 := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_left hjle, show N + 1 - j = (N - j) + 1 by omega, pow_succ]
      ring
    have hsum2 : ∑ j ∈ Finset.range (N + 2),
        (if 1 ≤ j then
            (-1 : R⟦X⟧) ^ j * q ^ (j * (j - 1) / 2 + (N + 1 - j)) * y ^ j * x ^ (N + 1 - j) *
              PowerSeries.invOfUnit (qPochhammer q q (j - 1) * qPochhammer q q (N + 1 - j)) 1
          else 0) =
        -(y * q ^ N) * ∑ k ∈ Finset.range (N + 1),
          (-1 : R⟦X⟧) ^ k * q ^ (k * (k - 1) / 2) * y ^ k * x ^ (N - k) *
            PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N - k)) 1 := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hexp : (k + 1) * k / 2 + (N - k) = k * (k - 1) / 2 + N := by
        have := half_succ_mul k; omega
      rw [hexp, pow_add, pow_succ, pow_succ]
      ring
    rw [hsum1, hsum2]
    ring

/-- **Lebesgue's Identity** (valid over any `CommRing R` for arbitrary `a : R⟦X⟧`):
$$\sum_{n=0}^{\infty} \frac{q^{n(n+1)/2} (-a; q)_n}{(q; q)_n}
  = (-q; q)_{\infty} (-a q; q^2)_{\infty}.$$ -/
theorem lebesgue_identity (a : R⟦X⟧) :
    psSum (fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-a) X n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) =
      qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf (-a * X) (X ^ 2) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hqbin : ∀ n : ℕ,
      qPochhammer (-a) (X : R⟦X⟧) n * PowerSeries.invOfUnit (qPochhammer X X n) 1 =
        ∑ k ∈ Finset.range (n + 1),
          a ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X (n - k)) 1 := by
    intro n
    have h := qPochhammerHom_eq_sum_qBinom (1 : R⟦X⟧) (-a) hX n
    have hhom : qPochhammerHom (1 : R⟦X⟧) (-a) X n = qPochhammer (-a) X n := by
      simp [qPochhammerHom, qPochhammer]
    rw [hhom] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ k * (-a) ^ k = a ^ k := by
      rw [← mul_pow]; simp
    calc (-1 : R⟦X⟧) ^ k * X ^ (k * (k - 1) / 2) * (-a) ^ k * 1 ^ (n - k) *
          PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X (n - k)) 1
        = ((-1 : R⟦X⟧) ^ k * (-a) ^ k) * X ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X (n - k)) 1 := by ring
      _ = _ := by rw [hsign]
  -- Define double-sum term `F k m` (corresponding to `n = k + m`)
  let F : ℕ → ℕ → R⟦X⟧ := fun k m ↦
    a ^ k * (X : R⟦X⟧) ^ (k * k + k * m + triNat m) *
      PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X m) 1
  have hF_ord : ∀ k m d, d < k + m → (F k m).coeff d = 0 := by
    intro k m d hd
    dsimp only [F]
    have hle : k + m ≤ k * k + k * m + triNat m := by
      have hm := two_mul_triNat m
      nlinarith
    have hre : a ^ k * (X : R⟦X⟧) ^ (k * k + k * m + triNat m) *
          PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X m) 1 =
        (a ^ k * PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X m) 1) *
          X ^ (k * k + k * m + triNat m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hX (by omega)
  -- Step 1: LHS equals `psSum (fun k ↦ psSum (fun m ↦ F k m))`
  have hLHS : psSum (fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-a) X n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) =
      psSum (fun k ↦ psSum (fun m ↦ F k m)) := by
    ext d
    simp only [coeff_psSum, map_sum]
    have hterm : ∀ n ∈ Finset.range (d + 1),
        ((X : R⟦X⟧) ^ triNat n * qPochhammer (-a) X n *
          PowerSeries.invOfUnit (qPochhammer X X n) 1).coeff d =
        ∑ k ∈ Finset.range (n + 1), (F k (n - k)).coeff d := by
      intro n _
      rw [mul_assoc, hqbin n, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1
      dsimp only [F]
      have hexp : triNat n + k * (k - 1) / 2 = k * k + k * (n - k) + triNat (n - k) := by
        have h := triNat_add_half k (n - k)
        rwa [Nat.add_sub_cancel' hkn] at h
      calc (X : R⟦X⟧) ^ triNat n * (a ^ k * X ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X (n - k)) 1)
          = a ^ k * (X ^ triNat n * X ^ (k * (k - 1) / 2)) *
              PowerSeries.invOfUnit (qPochhammer X X k * qPochhammer X X (n - k)) 1 := by ring
        _ = _ := by rw [← pow_add, hexp]
    rw [Finset.sum_congr rfl hterm]
    -- Compare the two finite sums over `k + m ≤ d` vs `k ≤ d, m ≤ d`
    have hsub1 : ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1), (F k (n - k)).coeff d =
        ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 ≤ d),
          (F p.1 p.2).coeff d := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun s ↦ (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
        have h1 : s₁.2 = s₂.2 := congrArg Prod.fst h
        have h2 : s₁.1 - s₁.2 = s₂.1 - s₂.2 := congrArg Prod.snd h
        exact Sigma.ext (by omega) (heq_of_eq h1)
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
        · exact Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)
      · intro _ _; rfl
    rw [hsub1, ← Finset.sum_product']
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    simp only [Finset.mem_filter, hp, true_and, not_le] at hnot
    exact hF_ord p.1 p.2 d hnot
  -- Step 2: Evaluate the inner sum over `m` via `euler_qBinom_alt`
  have hinner : ∀ k : ℕ,
      psSum (fun m ↦ F k m) =
        qPochhammerInf (-X : R⟦X⟧) X *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            (-a * X) ^ k) := by
    intro k
    have hXk1 : (-(X : R⟦X⟧) ^ (k + 1)).constantCoeff = 0 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero k)]
    have heul := euler_qBinom_alt (R := R) hX hXk1
    have hfactor : psSum (fun m ↦ F k m) =
        a ^ k * (X : R⟦X⟧) ^ (k * k) * PowerSeries.invOfUnit (qPochhammer X X k) 1 *
          qPochhammerInf (-(X : R⟦X⟧) ^ (k + 1)) X := by
      rw [← heul, ← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hXk1 hd)]
      refine psSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hX k)
        (constantCoeff_qPochhammer_eq_one hX m)]
      have hsign : (-1 : R⟦X⟧) ^ m * (-(X : R⟦X⟧) ^ (k + 1)) ^ m = (X ^ (k + 1)) ^ m := by
        rw [← mul_pow]; simp
      have hexp : k * k + (m * (m - 1) / 2 + (k + 1) * m) = k * k + k * m + triNat m := by
        have h1 := two_mul_triNat m
        have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
          cases m with
          | zero => simp
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have h3 : m * (m - 1) + 2 * m = m * (m + 1) := by
          cases m with
          | zero => simp
          | succ t => simp; ring
        have h4 : (k + 1) * m = k * m + m := by ring
        omega
      calc a ^ k * (X : R⟦X⟧) ^ (k * k + k * m + triNat m) *
            (PowerSeries.invOfUnit (qPochhammer X X k) 1 *
              PowerSeries.invOfUnit (qPochhammer X X m) 1)
          = a ^ k * (X ^ (k * k) * (X ^ (m * (m - 1) / 2) * (X ^ (k + 1)) ^ m)) *
              (PowerSeries.invOfUnit (qPochhammer X X k) 1 *
                PowerSeries.invOfUnit (qPochhammer X X m) 1) := by
              rw [← pow_mul, ← pow_add, ← pow_add, hexp]
        _ = _ := by rw [← hsign]; ring
    rw [hfactor]
    have hshift := qPochhammerInf_eq_qPochhammer_mul_shift (a := (-X : R⟦X⟧)) hX k
    have hnegX : (-X : R⟦X⟧) * X ^ k = -(X ^ (k + 1)) := by rw [pow_succ']; ring
    rw [hnegX] at hshift
    have hpoch_sq : qPochhammer (X : R⟦X⟧) X k * qPochhammer (-X) X k =
        qPochhammer (X ^ 2) (X ^ 2) k := qPochhammer_neg_mul X X k
    have hinv_comb : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
        PowerSeries.invOfUnit (qPochhammer (-X) X k) 1 =
        PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hX k)
        (constantCoeff_qPochhammer_eq_one (by simp) k), hpoch_sq]
    have hnegX_cc : (-X : R⟦X⟧).constantCoeff = 0 := by simp
    have hinv_neg := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := X) hnegX_cc k)
    have hsign_k : (-1 : R⟦X⟧) ^ k * (-a * X) ^ k = a ^ k * X ^ k := by
      rw [← mul_pow]; simp [mul_pow]
    have hexp_k : 2 * (k * (k - 1) / 2) + k = k * k := by
      cases k with
      | zero => simp
      | succ t =>
        simp only [Nat.add_sub_cancel]
        have h2 : 2 * ((t + 1) * t / 2) = (t + 1) * t :=
          Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        linarith
    calc a ^ k * (X : R⟦X⟧) ^ (k * k) * PowerSeries.invOfUnit (qPochhammer X X k) 1 *
          qPochhammerInf (-(X : R⟦X⟧) ^ (k + 1)) X
        = a ^ k * X ^ (k * k) * PowerSeries.invOfUnit (qPochhammer X X k) 1 *
            (PowerSeries.invOfUnit (qPochhammer (-X) X k) 1 * qPochhammer (-X) X k) *
            qPochhammerInf (-(X : R⟦X⟧) ^ (k + 1)) X := by rw [hinv_neg, mul_one]
      _ = (qPochhammer (-X) X k * qPochhammerInf (-(X : R⟦X⟧) ^ (k + 1)) X) *
            (a ^ k * X ^ (k * k) *
              (PowerSeries.invOfUnit (qPochhammer X X k) 1 *
                PowerSeries.invOfUnit (qPochhammer (-X) X k) 1)) := by ring
      _ = qPochhammerInf (-X) X *
            (a ^ k * X ^ (k * k) * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k) 1) := by
            rw [← hshift, hinv_comb]
      _ = qPochhammerInf (-X) X *
            (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * (a ^ k * X ^ k) *
              PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k) 1) := by
            rw [← pow_mul, show a ^ k * X ^ (k * k) = X ^ (2 * (k * (k - 1) / 2) + k) * a ^ k by
              rw [hexp_k]; ring, pow_add]; ring
      _ = _ := by rw [← hsign_k]; ring
  -- Step 3: Evaluate the outer sum over `k` via `euler_qBinom_alt` at `q = X²`
  rw [hLHS, psSum_congr hinner, psSum_mul_left (qPochhammerInf (-X : R⟦X⟧) X)]
  · rw [euler_qBinom_alt hX2 (by simp : (-a * (X : R⟦X⟧)).constantCoeff = 0)]
  · intro k d hd
    exact coeff_mul_pow_eq_zero_of_lt (by simp : (-a * (X : R⟦X⟧)).constantCoeff = 0) hd

end FiniteQBinomAndLebesgue

/-! ### Section 3: Eisenstein–Heine CF (`LN_p043_eisenstein`) and Order-4 Case (i) (`LN_p044_qcf_i`) -/

section EisensteinAndCaseI

variable (R : Type*) [CommRing R]

/-- The `n`-th term of the Eisenstein–Heine recurrence family `eisenSeries`. -/
noncomputable def eisenTerm (a : R⟦X⟧) (k n : ℕ) : R⟦X⟧ :=
  if k % 2 = 0 then
    (X : R⟦X⟧) ^ (triNat n + (k / 2) * n) * qPochhammer (-a * X ^ (k / 2)) X n *
      PowerSeries.invOfUnit (qPochhammer X X n) 1
  else
    (X : R⟦X⟧) ^ (triNat n + (k / 2) * n) * qPochhammer (-a * X ^ (k / 2 + 1)) X n *
      PowerSeries.invOfUnit (qPochhammer X X n) 1

/-- Master recurrence series for the Eisenstein–Heine continued fraction `qcfEisenstein R a`. -/
noncomputable def eisenSeries (a : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  psSum (eisenTerm R a k)

private lemma coeff_eisenTerm_eq_zero_of_lt (a : R⟦X⟧) (k n d : ℕ) (hd : d < n) :
    (eisenTerm R a k n).coeff d = 0 := by
  have hle : n ≤ triNat n + (k / 2) * n := by
    have hnt : n ≤ triNat n := by
      cases n with
      | zero => simp [triNat]
      | succ t => have := two_mul_triNat (t + 1); nlinarith
    omega
  unfold eisenTerm
  split_ifs
  · rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  · rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private lemma eisenSeries_recurrence (a : R⟦X⟧) (k : ℕ) :
    eisenSeries R a k =
      1 * eisenSeries R a (k + 1) +
        (if k + 1 = 0 then (1 : R⟦X⟧)
          else if (k + 1) % 2 = 1 then a * X ^ (k + 1)
          else a * X ^ (k + 1) + X ^ ((k + 1) / 2)) *
        eisenSeries R a (k + 2) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  rw [one_mul]
  have hsub : eisenSeries R a k - eisenSeries R a (k + 1) =
      (if (k + 1) % 2 = 1 then a * (X : R⟦X⟧) ^ (k + 1)
        else a * X ^ (k + 1) + X ^ ((k + 1) / 2)) * eisenSeries R a (k + 2) := by
    rw [eisenSeries, eisenSeries, eisenSeries,
      psSum_succ (coeff_eisenTerm_eq_zero_of_lt R a k),
      psSum_succ (coeff_eisenTerm_eq_zero_of_lt R a (k + 1))]
    have h0k : eisenTerm R a k 0 = 1 := by
      unfold eisenTerm; split_ifs <;> simp [triNat, invOfUnit_one_eq_one]
    have h0k1 : eisenTerm R a (k + 1) 0 = 1 := by
      unfold eisenTerm; split_ifs <;> simp [triNat, invOfUnit_one_eq_one]
    rw [h0k, h0k1, add_sub_add_left_eq_sub, ← psSum_sub,
      ← psSum_mul_left _ (coeff_eisenTerm_eq_zero_of_lt R a (k + 2))]
    refine psSum_congr fun r ↦ ?_
    have hu : IsUnit (qPochhammer (X : R⟦X⟧) X (r + 1)) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hX (r + 1))
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := X) hX (r + 1))
    have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := X) hX r)
    have hpq : qPochhammer (X : R⟦X⟧) X (r + 1) = qPochhammer X X r * (1 - X ^ (r + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have htri : triNat (r + 1) = triNat r + r + 1 := by
      have h1 := two_mul_triNat (r + 1)
      have h2 := two_mul_triNat r
      linarith
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : (m + m) % 2 = 0 := by omega
      have hodd : (m + m + 1) % 2 = 1 := by omega
      have hev2 : (m + m + 2) % 2 = 0 := by omega
      have hd0 : (m + m) / 2 = m := by omega
      have hd1 : (m + m + 1) / 2 = m := by omega
      have hd2 : (m + m + 2) / 2 = m + 1 := by omega
      simp only [eisenTerm, hev, hodd, hev2, hd0, hd1, hd2, ↓reduceIte,
        show ¬ (1 = 0) by decide]
      have hp1 : qPochhammer (-a * (X : R⟦X⟧) ^ m) X (r + 1) =
          (1 + a * X ^ m) * qPochhammer (-a * X ^ (m + 1)) X r := by
        rw [qPochhammer_succ', show -a * X ^ m * X = -a * X ^ (m + 1) by rw [pow_succ]; ring]
        ring
      have hp2 : qPochhammer (-a * (X : R⟦X⟧) ^ (m + 1)) X (r + 1) =
          qPochhammer (-a * X ^ (m + 1)) X r * (1 + a * X ^ (m + 1 + r)) := by
        rw [qPochhammer_succ, show -a * X ^ (m + 1) * X ^ r = -(a * X ^ (m + 1 + r)) by
          rw [pow_add]; ring]
        ring
      have hexp : triNat (r + 1) + m * (r + 1) + m =
          (m + m + 1) + (triNat r + (m + 1) * r) := by
        linarith [htri, show m * (r + 1) = m * r + m by ring,
          show (m + 1) * r = m * r + r by ring]
      have hdiff : (1 + a * (X : R⟦X⟧) ^ m) - (1 + a * X ^ (m + 1 + r)) =
          a * X ^ m * (1 - X ^ (r + 1)) := by
        rw [show m + 1 + r = m + (r + 1) by omega, pow_add]; ring
      calc ((X : R⟦X⟧) ^ (triNat (r + 1) + m * (r + 1)) * qPochhammer (-a * X ^ m) X (r + 1) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 -
            X ^ (triNat (r + 1) + m * (r + 1)) * qPochhammer (-a * X ^ (m + 1)) X (r + 1) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1) * qPochhammer X X (r + 1)
          = X ^ (triNat (r + 1) + m * (r + 1)) *
              (qPochhammer (-a * X ^ m) X (r + 1) - qPochhammer (-a * X ^ (m + 1)) X (r + 1)) *
              (PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 * qPochhammer X X (r + 1)) := by
              ring
        _ = X ^ (triNat (r + 1) + m * (r + 1)) * qPochhammer (-a * X ^ (m + 1)) X r *
              ((1 + a * X ^ m) - (1 + a * X ^ (m + 1 + r))) := by
              rw [hinv1, mul_one, hp1, hp2]; ring
        _ = a * (X ^ (triNat (r + 1) + m * (r + 1)) * X ^ m) *
              qPochhammer (-a * X ^ (m + 1)) X r * (1 - X ^ (r + 1)) := by
              rw [hdiff]; ring
        _ = a * X ^ (m + m + 1) * X ^ (triNat r + (m + 1) * r) *
              qPochhammer (-a * X ^ (m + 1)) X r *
              (PowerSeries.invOfUnit (qPochhammer X X r) 1 * qPochhammer X X r) *
              (1 - X ^ (r + 1)) := by
              rw [hinv0, mul_one, ← pow_add, hexp, pow_add]; ring
        _ = _ := by rw [hpq]; ring
    · have hodd : (2 * m + 1) % 2 = 1 := by omega
      have hev : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hodd2 : (2 * m + 1 + 2) % 2 = 1 := by omega
      have hd0 : (2 * m + 1) / 2 = m := by omega
      have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hd2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
      simp only [eisenTerm, hodd, hev, hodd2, hd0, hd1, hd2, ↓reduceIte,
        show ¬ (1 = 0) by decide, show ¬ (0 = 1) by decide]
      have hp1 : qPochhammer (-a * (X : R⟦X⟧) ^ (m + 1)) X (r + 1) =
          (1 + a * X ^ (m + 1)) * qPochhammer (-a * X ^ (m + 1 + 1)) X r := by
        rw [qPochhammer_succ',
          show -a * X ^ (m + 1) * X = -a * X ^ (m + 1 + 1) by rw [pow_succ]; ring]
        ring
      have hexp1 : triNat (r + 1) + (m + 1) * (r + 1) =
          (triNat (r + 1) + m * (r + 1)) + (r + 1) := by ring
      have hexp2 : triNat (r + 1) + m * (r + 1) =
          (m + 1) + (triNat r + (m + 1) * r) := by
        linarith [htri, show m * (r + 1) = m * r + m by ring,
          show (m + 1) * r = m * r + r by ring]
      have ha_fac : (X : R⟦X⟧) ^ (m + 1) * (1 + a * X ^ (m + 1)) =
          a * X ^ (2 * m + 1 + 1) + X ^ (m + 1) := by
        rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, pow_add]; ring
      have hpow_diff : (X : R⟦X⟧) ^ (triNat (r + 1) + m * (r + 1)) -
          X ^ (triNat (r + 1) + (m + 1) * (r + 1)) =
          X ^ (m + 1) * X ^ (triNat r + (m + 1) * r) * (1 - X ^ (r + 1)) := by
        rw [hexp1, pow_add (X : R⟦X⟧) (triNat (r + 1) + m * (r + 1)), hexp2, pow_add]; ring
      calc ((X : R⟦X⟧) ^ (triNat (r + 1) + m * (r + 1)) *
              qPochhammer (-a * X ^ (m + 1)) X (r + 1) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 -
            X ^ (triNat (r + 1) + (m + 1) * (r + 1)) *
              qPochhammer (-a * X ^ (m + 1)) X (r + 1) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1) * qPochhammer X X (r + 1)
          = (X ^ (triNat (r + 1) + m * (r + 1)) - X ^ (triNat (r + 1) + (m + 1) * (r + 1))) *
              qPochhammer (-a * X ^ (m + 1)) X (r + 1) *
              (PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 * qPochhammer X X (r + 1)) := by
              ring
        _ = (X ^ (m + 1) * (1 + a * X ^ (m + 1))) * X ^ (triNat r + (m + 1) * r) *
              qPochhammer (-a * X ^ (m + 1 + 1)) X r * (1 - X ^ (r + 1)) := by
              rw [hinv1, mul_one, hpow_diff, hp1]; ring
        _ = (a * X ^ (2 * m + 1 + 1) + X ^ (m + 1)) * X ^ (triNat r + (m + 1) * r) *
              qPochhammer (-a * X ^ (m + 1 + 1)) X r *
              (PowerSeries.invOfUnit (qPochhammer X X r) 1 * qPochhammer X X r) *
              (1 - X ^ (r + 1)) := by
              rw [ha_fac, hinv0, mul_one]
        _ = _ := by rw [hpq]; ring
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  linear_combination hsub

/-- **General Eisenstein–Heine Continued Fraction Theorem** (Book p. 43, arbitrary `a : R⟦X⟧`):
`qcfEisenstein R a * (-a q; q²)_∞ = (-a q²; q²)_∞`. -/
theorem qcfEisenstein_mul_qPochhammerInf (a : R⟦X⟧) :
    qcfEisenstein R a * qPochhammerInf (-a * X) (X ^ 2) =
      qPochhammerInf (-a * X ^ 2) (X ^ 2) := by
  have hcf := cfLimit_of_recurrence
    (a := fun k ↦ if k = 0 then (1 : R⟦X⟧)
      else if k % 2 = 1 then a * X ^ k else a * X ^ k + X ^ (k / 2))
    (b := fun _ ↦ (1 : R⟦X⟧))
    (G := eisenSeries R a)
    (qcfEisenstein_ha R a) (fun _ ↦ map_one _) (eisenSeries_recurrence R a)
  change eisenSeries R a 0 * qcfEisenstein R a =
    (if (0 : ℕ) = 0 then (1 : R⟦X⟧) else if 0 % 2 = 1 then a * X ^ 0 else a * X ^ 0 + X ^ (0 / 2)) *
      eisenSeries R a 1 at hcf
  simp only [↓reduceIte, one_mul] at hcf
  have h0 : eisenSeries R a 0 =
      qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf (-a * X) (X ^ 2) := by
    rw [← lebesgue_identity a]
    unfold eisenSeries
    refine psSum_congr fun n ↦ ?_
    simp [eisenTerm]
  have h1 : eisenSeries R a 1 =
      qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf (-a * X ^ 2) (X ^ 2) := by
    have h := lebesgue_identity (a * (X : R⟦X⟧))
    have hmul : -(a * (X : R⟦X⟧)) * X = -a * X ^ 2 := by ring
    rw [hmul] at h
    rw [← h]
    unfold eisenSeries
    refine psSum_congr fun n ↦ ?_
    simp only [eisenTerm, show ¬ (1 % 2 = 0) by decide, ↓reduceIte,
      show 1 / 2 = 0 by decide, zero_mul, add_zero, zero_add, pow_one, neg_mul]
  rw [h0, h1] at hcf
  have hu : IsUnit (qPochhammerInf (-X : R⟦X⟧) X) := isUnit_qPochhammerInf (by simp)
  apply hu.mul_left_cancel
  calc qPochhammerInf (-X : R⟦X⟧) X * (qcfEisenstein R a * qPochhammerInf (-a * X) (X ^ 2))
      = qPochhammerInf (-X) X * qPochhammerInf (-a * X) (X ^ 2) * qcfEisenstein R a := by ring
    _ = qPochhammerInf (-X) X * qPochhammerInf (-a * X ^ 2) (X ^ 2) := hcf

/-- Catalog ID: LN_p043_eisenstein
**Book p. 43 Eisenstein–Heine Continued Fraction** (at `a = q`) over any commutative ring `R`:
`qcfEisenstein R X * (-q²; q²)_∞ = (-q³; q²)_∞`. -/
theorem LN_p043_eisenstein :
    qcfEisenstein R X * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 2) := by
  have h := qcfEisenstein_mul_qPochhammerInf R X
  have h2 : -(X : R⟦X⟧) * X = -(X ^ 2) := by ring
  have h3 : -(X : R⟦X⟧) * X ^ 2 = -(X ^ 3) := by ring
  rwa [h2, h3] at h

/-- Field division form of `LN_p043_eisenstein`:
`qcfEisenstein K X = (-q³; q²)_∞ / (-q²; q²)_∞`. -/
theorem LN_p043_eisenstein_div {K : Type*} [Field K] :
    qcfEisenstein K X =
      qPochhammerInf (-((X : K⟦X⟧) ^ 3)) (X ^ 2) *
        (qPochhammerInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2))⁻¹ := by
  have h1 := LN_p043_eisenstein K
  have h2 : qPochhammerInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2) *
      (qPochhammerInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc qcfEisenstein K X
      = qcfEisenstein K X * (qPochhammerInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2) *
          (qPochhammerInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2))⁻¹) := by rw [h2, mul_one]
    _ = (qcfEisenstein K X * qPochhammerInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2)) *
          (qPochhammerInf (-((X : K⟦X⟧) ^ 2)) (X ^ 2))⁻¹ := by ring
    _ = _ := by rw [h1]

/-- Catalog ID: LN_p044_qcf_i
**Book p. 44, Order 4 Case (i)** (`a = 0, b = 1, q ↦ q^{1/2}`) over any commutative ring `R`:
$$\cfrac{1}{1 + \cfrac{q}{1 + \cfrac{q^2 + q}{1 + \cfrac{q^3}{1 + \cfrac{q^4 + q^2}{1 + \cdots}}}}}
  \cdot (q^2; q^4)_{\infty}^2 = (q; q^4)_{\infty} (q^3; q^4)_{\infty}.$$ -/
theorem LN_p044_qcf_i :
    qcfP44Half R 1 * (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) ^ 2 =
      qPochhammerInf (X : R⟦X⟧) (X ^ 4) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 4) := by
  have heis : qcfP44Half R 1 * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) := by
    rw [qcfP44Half_one_eq_qcfEisenstein_one]
    simpa using qcfEisenstein_mul_qPochhammerInf R 1
  have hneg : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X) (X ^ 2) =
      qPochhammerInf (X ^ 2) (X ^ 4) := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 2) (by simp)
    rwa [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
  have hsplit : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf X (X ^ 4) * qPochhammerInf (X ^ 3) (X ^ 4) := by
    have h := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧)) (q := X ^ 2) (by simp)
    rwa [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by rw [← pow_succ']] at h
  have hodd2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = 1 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (euler_odd_distinct R)
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X] at h
    simpa [map_neg, map_pow, PowerSeries.expand_X, ← pow_mul] using h
  calc qcfP44Half R 1 * (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) ^ 2
      = qcfP44Half R 1 * (qPochhammerInf X (X ^ 2) * qPochhammerInf (-X) (X ^ 2)) *
          qPochhammerInf (X ^ 2) (X ^ 4) := by rw [hneg]; ring
    _ = qPochhammerInf X (X ^ 2) * qPochhammerInf (X ^ 2) (X ^ 4) *
          (qcfP44Half R 1 * qPochhammerInf (-X) (X ^ 2)) := by ring
    _ = qPochhammerInf X (X ^ 2) *
          (qPochhammerInf (X ^ 2) (X ^ 4) * qPochhammerInf (-(X ^ 2)) (X ^ 2)) := by
          rw [heis]; ring
    _ = qPochhammerInf X (X ^ 2) := by rw [hodd2, mul_one]
    _ = qPochhammerInf X (X ^ 4) * qPochhammerInf (X ^ 3) (X ^ 4) := hsplit

/-- Field division form of `LN_p044_qcf_i`:
`qcfP44Half K 1 = (q; q⁴)_∞ (q³; q⁴)_∞ / (q²; q⁴)_∞²`. -/
theorem LN_p044_qcf_i_div {K : Type*} [Field K] :
    qcfP44Half K 1 =
      qPochhammerInf (X : K⟦X⟧) (X ^ 4) * qPochhammerInf ((X : K⟦X⟧) ^ 3) (X ^ 4) *
        ((qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) ^ 2)⁻¹ := by
  have h1 := LN_p044_qcf_i K
  have h2 : (qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) ^ 2 *
      ((qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc qcfP44Half K 1
      = qcfP44Half K 1 * ((qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) ^ 2 *
          ((qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) ^ 2)⁻¹) := by rw [h2, mul_one]
    _ = (qcfP44Half K 1 * (qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) ^ 2) *
          ((qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) ^ 2)⁻¹ := by ring
    _ = _ := by rw [h1]

end EisensteinAndCaseI

/-! ### Section 4: Order-4 Case (ii) (`LN_p044_qcf_ii`) -/

section CaseII

variable (R : Type*) [CommRing R]

private noncomputable def p44HalfNegTerm (k n : ℕ) : R⟦X⟧ :=
  if k % 2 = 0 then
    (X : R⟦X⟧) ^ (triNat n + (k / 2) * n) *
      (∏ j ∈ Finset.range n, (-1 + (X : R⟦X⟧) ^ (k / 2 + j))) *
      PowerSeries.invOfUnit (qPochhammer X X n) 1
  else
    (X : R⟦X⟧) ^ (triNat n + (k / 2) * n) *
      (∏ j ∈ Finset.range n, (-1 + (X : R⟦X⟧) ^ (k / 2 + 1 + j))) *
      PowerSeries.invOfUnit (qPochhammer X X n) 1

private noncomputable def p44HalfNegSeries (k : ℕ) : R⟦X⟧ :=
  psSum (p44HalfNegTerm R k)

private lemma coeff_p44HalfNegTerm_eq_zero_of_lt (k n d : ℕ) (hd : d < n) :
    (p44HalfNegTerm R k n).coeff d = 0 := by
  have hle : n ≤ triNat n + (k / 2) * n := by
    have hnt : n ≤ triNat n := by
      cases n with
      | zero => simp [triNat]
      | succ t => have := two_mul_triNat (t + 1); nlinarith
    omega
  unfold p44HalfNegTerm
  split_ifs
  · rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  · rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private lemma p44HalfNegSeries_recurrence (k : ℕ) :
    p44HalfNegSeries R k =
      1 * p44HalfNegSeries R (k + 1) +
        (if k + 1 = 0 then (1 : R⟦X⟧)
          else if (k + 1) % 2 = 1 then (X : R⟦X⟧) ^ (k + 1)
          else X ^ (k + 1) + PowerSeries.C (-1 : R) * X ^ ((k + 1) / 2)) *
        p44HalfNegSeries R (k + 2) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  rw [one_mul]
  have hsub : p44HalfNegSeries R k - p44HalfNegSeries R (k + 1) =
      (if (k + 1) % 2 = 1 then (X : R⟦X⟧) ^ (k + 1)
        else X ^ (k + 1) + PowerSeries.C (-1 : R) * X ^ ((k + 1) / 2)) *
        p44HalfNegSeries R (k + 2) := by
    rw [p44HalfNegSeries, p44HalfNegSeries, p44HalfNegSeries,
      psSum_succ (coeff_p44HalfNegTerm_eq_zero_of_lt R k),
      psSum_succ (coeff_p44HalfNegTerm_eq_zero_of_lt R (k + 1))]
    have h0k : p44HalfNegTerm R k 0 = 1 := by
      unfold p44HalfNegTerm; split_ifs <;> simp [triNat, invOfUnit_one_eq_one]
    have h0k1 : p44HalfNegTerm R (k + 1) 0 = 1 := by
      unfold p44HalfNegTerm; split_ifs <;> simp [triNat, invOfUnit_one_eq_one]
    rw [h0k, h0k1, add_sub_add_left_eq_sub, ← psSum_sub,
      ← psSum_mul_left _ (coeff_p44HalfNegTerm_eq_zero_of_lt R (k + 2))]
    refine psSum_congr fun r ↦ ?_
    have hu : IsUnit (qPochhammer (X : R⟦X⟧) X (r + 1)) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hX (r + 1))
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := X) hX (r + 1))
    have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := X) hX r)
    have hpq : qPochhammer (X : R⟦X⟧) X (r + 1) = qPochhammer X X r * (1 - X ^ (r + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have htri : triNat (r + 1) = triNat r + r + 1 := by
      have h1 := two_mul_triNat (r + 1)
      have h2 := two_mul_triNat r
      linarith
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : (m + m) % 2 = 0 := by omega
      have hodd : (m + m + 1) % 2 = 1 := by omega
      have hev2 : (m + m + 2) % 2 = 0 := by omega
      have hd0 : (m + m) / 2 = m := by omega
      have hd1 : (m + m + 1) / 2 = m := by omega
      have hd2 : (m + m + 2) / 2 = m + 1 := by omega
      simp only [p44HalfNegTerm, hev, hodd, hev2, hd0, hd1, hd2, ↓reduceIte,
        show ¬ (1 = 0) by decide]
      have hp1 : ∏ j ∈ Finset.range (r + 1), (-1 + (X : R⟦X⟧) ^ (m + j)) =
          (-1 + X ^ m) * ∏ j ∈ Finset.range r, (-1 + (X : R⟦X⟧) ^ (m + 1 + j)) := by
        rw [Finset.prod_range_succ', add_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
      have hp2 : ∏ j ∈ Finset.range (r + 1), (-1 + (X : R⟦X⟧) ^ (m + 1 + j)) =
          (∏ j ∈ Finset.range r, (-1 + (X : R⟦X⟧) ^ (m + 1 + j))) * (-1 + X ^ (m + 1 + r)) :=
        Finset.prod_range_succ _ r
      have hdiff : (-1 + (X : R⟦X⟧) ^ m) - (-1 + X ^ (m + 1 + r)) = X ^ m * (1 - X ^ (r + 1)) := by
        rw [show m + 1 + r = m + (r + 1) by omega, pow_add]; ring
      have hexp : triNat (r + 1) + m * (r + 1) + m =
          (m + m + 1) + (triNat r + (m + 1) * r) := by
        linarith [htri, show m * (r + 1) = m * r + m by ring,
          show (m + 1) * r = m * r + r by ring]
      calc ((X : R⟦X⟧) ^ (triNat (r + 1) + m * (r + 1)) *
              (∏ j ∈ Finset.range (r + 1), (-1 + X ^ (m + j))) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 -
            X ^ (triNat (r + 1) + m * (r + 1)) *
              (∏ j ∈ Finset.range (r + 1), (-1 + X ^ (m + 1 + j))) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1) * qPochhammer X X (r + 1)
          = X ^ (triNat (r + 1) + m * (r + 1)) *
              ((∏ j ∈ Finset.range (r + 1), (-1 + X ^ (m + j))) -
                ∏ j ∈ Finset.range (r + 1), (-1 + X ^ (m + 1 + j))) *
              (PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 * qPochhammer X X (r + 1)) := by
              ring
        _ = X ^ (triNat (r + 1) + m * (r + 1)) *
              (∏ j ∈ Finset.range r, (-1 + X ^ (m + 1 + j))) *
              ((-1 + X ^ m) - (-1 + X ^ (m + 1 + r))) := by
              rw [hinv1, mul_one, hp1, hp2]; ring
        _ = (X ^ (triNat (r + 1) + m * (r + 1)) * X ^ m) *
              (∏ j ∈ Finset.range r, (-1 + X ^ (m + 1 + j))) * (1 - X ^ (r + 1)) := by
              rw [hdiff]; ring
        _ = X ^ (m + m + 1) * X ^ (triNat r + (m + 1) * r) *
              (∏ j ∈ Finset.range r, (-1 + X ^ (m + 1 + j))) *
              (PowerSeries.invOfUnit (qPochhammer X X r) 1 * qPochhammer X X r) *
              (1 - X ^ (r + 1)) := by
              rw [hinv0, mul_one, ← pow_add, hexp, pow_add]
        _ = _ := by rw [hpq]; ring
    · have hodd : (2 * m + 1) % 2 = 1 := by omega
      have hev : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hodd2 : (2 * m + 1 + 2) % 2 = 1 := by omega
      have hd0 : (2 * m + 1) / 2 = m := by omega
      have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hd2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
      simp only [p44HalfNegTerm, hodd, hev, hodd2, hd0, hd1, hd2, ↓reduceIte,
        show ¬ (1 = 0) by decide, show ¬ (0 = 1) by decide]
      have hp1 : ∏ j ∈ Finset.range (r + 1), (-1 + (X : R⟦X⟧) ^ (m + 1 + j)) =
          (-1 + X ^ (m + 1)) * ∏ j ∈ Finset.range r, (-1 + (X : R⟦X⟧) ^ (m + 1 + 1 + j)) := by
        rw [Finset.prod_range_succ', add_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
      have hexp1 : triNat (r + 1) + (m + 1) * (r + 1) =
          (triNat (r + 1) + m * (r + 1)) + (r + 1) := by ring
      have hexp2 : triNat (r + 1) + m * (r + 1) =
          (m + 1) + (triNat r + (m + 1) * r) := by
        linarith [htri, show m * (r + 1) = m * r + m by ring,
          show (m + 1) * r = m * r + r by ring]
      have ha_fac : (X : R⟦X⟧) ^ (m + 1) * (-1 + X ^ (m + 1)) =
          X ^ (2 * m + 1 + 1) + PowerSeries.C (-1 : R) * X ^ (m + 1) := by
        rw [map_neg, map_one, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, pow_add]; ring
      have hpow_diff : (X : R⟦X⟧) ^ (triNat (r + 1) + m * (r + 1)) -
          X ^ (triNat (r + 1) + (m + 1) * (r + 1)) =
          X ^ (m + 1) * X ^ (triNat r + (m + 1) * r) * (1 - X ^ (r + 1)) := by
        rw [hexp1, pow_add (X : R⟦X⟧) (triNat (r + 1) + m * (r + 1)), hexp2, pow_add]; ring
      calc ((X : R⟦X⟧) ^ (triNat (r + 1) + m * (r + 1)) *
              (∏ j ∈ Finset.range (r + 1), (-1 + X ^ (m + 1 + j))) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 -
            X ^ (triNat (r + 1) + (m + 1) * (r + 1)) *
              (∏ j ∈ Finset.range (r + 1), (-1 + X ^ (m + 1 + j))) *
              PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1) * qPochhammer X X (r + 1)
          = (X ^ (triNat (r + 1) + m * (r + 1)) - X ^ (triNat (r + 1) + (m + 1) * (r + 1))) *
              (∏ j ∈ Finset.range (r + 1), (-1 + X ^ (m + 1 + j))) *
              (PowerSeries.invOfUnit (qPochhammer X X (r + 1)) 1 * qPochhammer X X (r + 1)) := by
              ring
        _ = (X ^ (m + 1) * (-1 + X ^ (m + 1))) * X ^ (triNat r + (m + 1) * r) *
              (∏ j ∈ Finset.range r, (-1 + X ^ (m + 1 + 1 + j))) * (1 - X ^ (r + 1)) := by
              rw [hinv1, mul_one, hpow_diff, hp1]; ring
        _ = (X ^ (2 * m + 1 + 1) + PowerSeries.C (-1 : R) * X ^ (m + 1)) *
              X ^ (triNat r + (m + 1) * r) *
              (∏ j ∈ Finset.range r, (-1 + X ^ (m + 1 + 1 + j))) *
              (PowerSeries.invOfUnit (qPochhammer X X r) 1 * qPochhammer X X r) *
              (1 - X ^ (r + 1)) := by
              rw [ha_fac, hinv0, mul_one]
        _ = _ := by rw [hpq]; ring
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  linear_combination hsub

/-- Catalog ID: LN_p044_qcf_ii
**Book p. 44, Order 4 Case (ii)** (`a = 0, b = -1, q ↦ q^{1/2}`) over any commutative ring `R`:
$$\cfrac{1}{1 + \cfrac{q}{1 + \cfrac{q^2 - q}{1 + \cfrac{q^3}{1 + \cfrac{q^4 - q^2}{1 + \cdots}}}}}
  = \sum_{n=0}^{\infty} (-1)^n q^{n(n+1)/2} = \Psi(q^3, q).$$ -/
theorem LN_p044_qcf_ii : qcfP44Half R (-1) = falseTheta31 R := by
  have hcf := cfLimit_of_recurrence
    (a := fun k ↦ if k = 0 then (1 : R⟦X⟧)
      else if k % 2 = 1 then X ^ k else X ^ k + PowerSeries.C (-1 : R) * X ^ (k / 2))
    (b := fun _ ↦ (1 : R⟦X⟧))
    (G := p44HalfNegSeries R)
    (qcfP44Half_ha R (-1)) (fun _ ↦ map_one _) (p44HalfNegSeries_recurrence R)
  change p44HalfNegSeries R 0 * qcfP44Half R (-1) =
    (if (0 : ℕ) = 0 then (1 : R⟦X⟧)
      else if 0 % 2 = 1 then X ^ 0 else X ^ 0 + PowerSeries.C (-1 : R) * X ^ (0 / 2)) *
      p44HalfNegSeries R 1 at hcf
  simp only [↓reduceIte, one_mul] at hcf
  have h0 : p44HalfNegSeries R 0 = 1 := by
    rw [p44HalfNegSeries, psSum_succ (coeff_p44HalfNegTerm_eq_zero_of_lt R 0)]
    have ht0 : p44HalfNegTerm R 0 0 = 1 := by simp [p44HalfNegTerm, triNat, invOfUnit_one_eq_one]
    have ht_succ : psSum (fun n ↦ p44HalfNegTerm R 0 (n + 1)) = 0 := by
      have hz : ∀ n, p44HalfNegTerm R 0 (n + 1) = 0 := fun n ↦ by
        simp [p44HalfNegTerm, Finset.prod_range_succ']
      rw [psSum_congr hz]
      ext d; simp [coeff_psSum]
    rw [ht0, ht_succ, add_zero]
  have h1 : p44HalfNegSeries R 1 = falseTheta31 R := by
    unfold p44HalfNegSeries falseTheta31
    refine psSum_congr fun n ↦ ?_
    have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
    have hprod : ∏ j ∈ Finset.range n, (-1 + (X : R⟦X⟧) ^ (1 + j)) =
        (-1 : R⟦X⟧) ^ n * qPochhammer X X n := by
      have hfactor : ∀ j ∈ Finset.range n,
          -1 + (X : R⟦X⟧) ^ (1 + j) = (-1 : R⟦X⟧) * (1 - X * X ^ j) := fun j _ ↦ by
        rw [pow_add, pow_one]; ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, qPochhammer]
    simp only [p44HalfNegTerm, show ¬ (1 % 2 = 0) by decide, ↓reduceIte,
      show 1 / 2 = 0 by decide, zero_mul, add_zero, zero_add, hprod]
    calc (X : R⟦X⟧) ^ triNat n * ((-1 : R⟦X⟧) ^ n * qPochhammer X X n) *
          PowerSeries.invOfUnit (qPochhammer X X n) 1
        = (-1 : R⟦X⟧) ^ n * X ^ triNat n *
            (qPochhammer X X n * PowerSeries.invOfUnit (qPochhammer X X n) 1) := by ring
      _ = (-1 : R⟦X⟧) ^ n * X ^ triNat n := by
            rw [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX n), mul_one]
  rw [h0, h1, one_mul] at hcf
  exact hcf

end CaseII

/-! ### Section 5: Master Book p. 44 Recurrence and Order-6 Case (vi) (`LN_p044_qcf_vi`) -/

section MasterP44AndCaseVI

variable (R : Type*) [CommRing R]

def p44rA (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k
def p44rB (k : ℕ) : ℕ := if k % 2 = 0 then k else k + 1

/-- The `n`-th term of the universal master series for Book p. 44 `qcfP44 R A B`. -/
noncomputable def p44Term (A B : R) (k n : ℕ) : R⟦X⟧ :=
  (∏ j ∈ Finset.range n,
      (PowerSeries.C A + (X : R⟦X⟧) ^ (p44rA k + 2 * j)) *
        (PowerSeries.C B + (X : R⟦X⟧) ^ (p44rB k + 2 * j))) *
    (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1

/-- Universal master recurrence series for Book p. 44 `qcfP44 R A B`. -/
noncomputable def p44Series (A B : R) (k : ℕ) : R⟦X⟧ :=
  psSum (p44Term R A B k)

private lemma coeff_p44Term_eq_zero_of_lt (A B : R) (k n d : ℕ) (hd : d < n) :
    (p44Term R A B k n).coeff d = 0 := by
  unfold p44Term
  have hre : (∏ j ∈ Finset.range n,
        (PowerSeries.C A + (X : R⟦X⟧) ^ (p44rA k + 2 * j)) *
          (PowerSeries.C B + (X : R⟦X⟧) ^ (p44rB k + 2 * j))) *
      (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
      ((∏ j ∈ Finset.range n,
        (PowerSeries.C A + (X : R⟦X⟧) ^ (p44rA k + 2 * j)) *
          (PowerSeries.C B + (X : R⟦X⟧) ^ (p44rB k + 2 * j))) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) * X ^ n := by ring
  rw [hre]
  exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd

/-- Universal 3-term recurrence for `p44Series R A B`:
`p44Series k = p44Series (k + 1) + (q^{2(k+1)} + (A or B) q^{k+1}) * p44Series (k + 2)`. -/
theorem p44Series_recurrence (A B : R) (k : ℕ) :
    p44Series R A B k =
      1 * p44Series R A B (k + 1) +
        (if k + 1 = 0 then (1 : R⟦X⟧)
          else X ^ (2 * (k + 1)) +
            PowerSeries.C (if (k + 1) % 2 = 1 then A else B) * X ^ (k + 1)) *
        p44Series R A B (k + 2) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [one_mul]
  have hsub : p44Series R A B k - p44Series R A B (k + 1) =
      ((X : R⟦X⟧) ^ (2 * (k + 1)) +
        PowerSeries.C (if (k + 1) % 2 = 1 then A else B) * X ^ (k + 1)) *
      p44Series R A B (k + 2) := by
    rw [p44Series, p44Series, p44Series,
      psSum_succ (coeff_p44Term_eq_zero_of_lt R A B k),
      psSum_succ (coeff_p44Term_eq_zero_of_lt R A B (k + 1))]
    have h0k : p44Term R A B k 0 = 1 := by simp [p44Term, invOfUnit_one_eq_one]
    have h0k1 : p44Term R A B (k + 1) 0 = 1 := by simp [p44Term, invOfUnit_one_eq_one]
    rw [h0k, h0k1, add_sub_add_left_eq_sub, ← psSum_sub,
      ← psSum_mul_left _ (coeff_p44Term_eq_zero_of_lt R A B (k + 2))]
    refine psSum_congr fun m ↦ ?_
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
    rcases Nat.even_or_odd k with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hrA0 : p44rA (s + s) = 2 * s + 1 := by unfold p44rA; rw [ite_eq_left (by omega)]; omega
      have hrB0 : p44rB (s + s) = 2 * s := by unfold p44rB; rw [ite_eq_left (by omega)]; omega
      have hrA1 : p44rA (s + s + 1) = 2 * s + 1 := by
        unfold p44rA; rw [ite_eq_right (by omega)]; omega
      have hrB1 : p44rB (s + s + 1) = 2 * s + 2 := by
        unfold p44rB; rw [ite_eq_right (by omega)]; omega
      have hrA2 : p44rA (s + s + 2) = 2 * s + 3 := by
        unfold p44rA; rw [ite_eq_left (by omega)]; omega
      have hrB2 : p44rB (s + s + 2) = 2 * s + 2 := by
        unfold p44rB; rw [ite_eq_left (by omega)]; omega
      have hmod1 : (s + s + 1) % 2 = 1 := by omega
      simp only [p44Term, hrA0, hrB0, hrA1, hrB1, hrA2, hrB2, hmod1, ↓reduceIte,
        Finset.prod_mul_distrib]
      have hpA : ∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 1 + 2 * j)) =
          (PowerSeries.C A + X ^ (2 * s + 1)) *
            ∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j)) := by
        rw [Finset.prod_range_succ', mul_zero, add_zero, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
      have hpB0 : ∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + (X : R⟦X⟧) ^ (2 * s + 2 * j)) =
          (PowerSeries.C B + X ^ (2 * s)) *
            ∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j)) := by
        rw [Finset.prod_range_succ', mul_zero, add_zero, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
      have hpB1 : ∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + (X : R⟦X⟧) ^ (2 * s + 2 + 2 * j)) =
          (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
            (PowerSeries.C B + X ^ (2 * s + 2 + 2 * m)) :=
        Finset.prod_range_succ _ m
      have hdiffB : (PowerSeries.C B + (X : R⟦X⟧) ^ (2 * s)) -
          (PowerSeries.C B + X ^ (2 * s + 2 + 2 * m)) = X ^ (2 * s) * (1 - X ^ (2 * (m + 1))) := by
        rw [show 2 * s + 2 + 2 * m = 2 * s + 2 * (m + 1) by omega, pow_add]; ring
      have ha_fac : (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 1)) * X ^ (2 * s) * X =
          X ^ (2 * (s + s + 1)) + PowerSeries.C A * X ^ (s + s + 1) := by
        rw [show 2 * (s + s + 1) = (2 * s + 1) + 2 * s + 1 by omega,
          show s + s + 1 = 2 * s + 1 by omega, pow_add, pow_add, pow_add]; ring
      calc ((∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 1 + 2 * j))) *
              (∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + X ^ (2 * s + 2 * j))) *
              X ^ (m + 1) * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 -
            (∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + X ^ (2 * s + 1 + 2 * j))) *
              (∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
              X ^ (m + 1) * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1) *
            qPochhammer (X ^ 2) (X ^ 2) (m + 1)
          = (∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + X ^ (2 * s + 1 + 2 * j))) *
              ((∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + X ^ (2 * s + 2 * j))) -
                ∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
              X ^ (m + 1) *
              (PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 *
                qPochhammer (X ^ 2) (X ^ 2) (m + 1)) := by ring
        _ = (PowerSeries.C A + X ^ (2 * s + 1)) * X ^ (2 * s) * X *
              ((∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
                (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) * X ^ m) *
              (1 - X ^ (2 * (m + 1))) := by
              rw [hinv1, mul_one, hpA, hpB0, hpB1, pow_succ]
              have : (PowerSeries.C B + (X : R⟦X⟧) ^ (2 * s)) *
                  (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) -
                  (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
                  (PowerSeries.C B + X ^ (2 * s + 2 + 2 * m)) =
                  (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
                  ((PowerSeries.C B + X ^ (2 * s)) - (PowerSeries.C B + X ^ (2 * s + 2 + 2 * m))) := by
                ring
              rw [this, hdiffB]; ring
        _ = (X ^ (2 * (s + s + 1)) + PowerSeries.C A * X ^ (s + s + 1)) *
              ((∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
                (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) * X ^ m) *
              (PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1 *
                qPochhammer (X ^ 2) (X ^ 2) m) *
              (1 - X ^ (2 * (m + 1))) := by rw [ha_fac, hinv0, mul_one]
        _ = _ := by rw [hpq]; ring
    · have hrA0 : p44rA (2 * s + 1) = 2 * s + 1 := by
        unfold p44rA; rw [ite_eq_right (by omega)]
      have hrB0 : p44rB (2 * s + 1) = 2 * s + 2 := by
        unfold p44rB; rw [ite_eq_right (by omega)]
      have hrA1 : p44rA (2 * s + 1 + 1) = 2 * s + 3 := by
        unfold p44rA; rw [ite_eq_left (by omega)]
      have hrB1 : p44rB (2 * s + 1 + 1) = 2 * s + 2 := by
        unfold p44rB; rw [ite_eq_left (by omega)]
      have hrA2 : p44rA (2 * s + 1 + 2) = 2 * s + 3 := by
        unfold p44rA; rw [ite_eq_right (by omega)]
      have hrB2 : p44rB (2 * s + 1 + 2) = 2 * s + 4 := by
        unfold p44rB; rw [ite_eq_right (by omega)]
      have hmod1 : (2 * s + 1 + 1) % 2 ≠ 1 := by omega
      simp only [p44Term, hrA0, hrB0, hrA1, hrB1, hrA2, hrB2, hmod1, ↓reduceIte,
        Finset.prod_mul_distrib]
      have hpB : ∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + (X : R⟦X⟧) ^ (2 * s + 2 + 2 * j)) =
          (PowerSeries.C B + X ^ (2 * s + 2)) *
            ∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 4 + 2 * j)) := by
        rw [Finset.prod_range_succ', mul_zero, add_zero, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
      have hpA0 : ∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 1 + 2 * j)) =
          (PowerSeries.C A + X ^ (2 * s + 1)) *
            ∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j)) := by
        rw [Finset.prod_range_succ', mul_zero, add_zero, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
      have hpA1 : ∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 3 + 2 * j)) =
          (∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
            (PowerSeries.C A + X ^ (2 * s + 3 + 2 * m)) :=
        Finset.prod_range_succ _ m
      have hdiffA : (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 1)) -
          (PowerSeries.C A + X ^ (2 * s + 3 + 2 * m)) =
          X ^ (2 * s + 1) * (1 - X ^ (2 * (m + 1))) := by
        rw [show 2 * s + 3 + 2 * m = (2 * s + 1) + 2 * (m + 1) by omega, pow_add]; ring
      have hb_fac : (PowerSeries.C B + (X : R⟦X⟧) ^ (2 * s + 2)) * X ^ (2 * s + 1) * X =
          X ^ (2 * (2 * s + 1 + 1)) + PowerSeries.C B * X ^ (2 * s + 1 + 1) := by
        rw [show 2 * (2 * s + 1 + 1) = (2 * s + 2) + (2 * s + 1) + 1 by omega,
          show 2 * s + 1 + 1 = (2 * s + 1) + 1 by omega, pow_add, pow_add, pow_add]; ring
      calc ((∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 1 + 2 * j))) *
              (∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
              X ^ (m + 1) * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 -
            (∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
              (∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
              X ^ (m + 1) * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1) *
            qPochhammer (X ^ 2) (X ^ 2) (m + 1)
          = ((∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + X ^ (2 * s + 1 + 2 * j))) -
                ∏ j ∈ Finset.range (m + 1), (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
              (∏ j ∈ Finset.range (m + 1), (PowerSeries.C B + X ^ (2 * s + 2 + 2 * j))) *
              X ^ (m + 1) *
              (PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 *
                qPochhammer (X ^ 2) (X ^ 2) (m + 1)) := by ring
        _ = (PowerSeries.C B + X ^ (2 * s + 2)) * X ^ (2 * s + 1) * X *
              ((∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
                (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 4 + 2 * j))) * X ^ m) *
              (1 - X ^ (2 * (m + 1))) := by
              rw [hinv1, mul_one, hpB, hpA0, hpA1, pow_succ (X : R⟦X⟧) m]
              have : (PowerSeries.C A + (X : R⟦X⟧) ^ (2 * s + 1)) *
                  (∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) -
                  (∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
                  (PowerSeries.C A + X ^ (2 * s + 3 + 2 * m)) =
                  (∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
                  ((PowerSeries.C A + X ^ (2 * s + 1)) - (PowerSeries.C A + X ^ (2 * s + 3 + 2 * m))) := by
                ring
              rw [this, hdiffA]; ring
        _ = (X ^ (2 * (2 * s + 1 + 1)) + PowerSeries.C B * X ^ (2 * s + 1 + 1)) *
              ((∏ j ∈ Finset.range m, (PowerSeries.C A + X ^ (2 * s + 3 + 2 * j))) *
                (∏ j ∈ Finset.range m, (PowerSeries.C B + X ^ (2 * s + 4 + 2 * j))) * X ^ m) *
              (PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1 *
                qPochhammer (X ^ 2) (X ^ 2) m) *
              (1 - X ^ (2 * (m + 1))) := by rw [hb_fac, hinv0, mul_one]
        _ = _ := by rw [hpq]; ring
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  linear_combination hsub

/-- **Master Book p. 44 Evaluation Theorem**:
`p44Series R A B 0 * qcfP44 R A B = p44Series R A B 1`. -/
theorem p44Series_zero_mul_qcfP44 (A B : R) :
    p44Series R A B 0 * qcfP44 R A B = p44Series R A B 1 := by
  have h := cfLimit_of_recurrence
    (a := fun k ↦ if k = 0 then (1 : R⟦X⟧)
      else X ^ (2 * k) + PowerSeries.C (if k % 2 = 1 then A else B) * X ^ k)
    (b := fun _ ↦ (1 : R⟦X⟧))
    (G := p44Series R A B)
    (qcfP44_ha R A B) (fun _ ↦ map_one _) (p44Series_recurrence R A B)
  change p44Series R A B 0 * qcfP44 R A B =
    (if (0 : ℕ) = 0 then (1 : R⟦X⟧)
      else X ^ (2 * 0) + PowerSeries.C (if 0 % 2 = 1 then A else B) * X ^ 0) *
      p44Series R A B 1 at h
  simpa using h

/-- Catalog ID: LN_p044_qcf_vi
**Book p. 44, Order 6 Case (vi)** (`a = -1, b = -1`) over any commutative ring `R`:
$$\cfrac{1}{1 + \cfrac{q^2 - q}{1 + \cfrac{q^4 - q^2}{1 + \cfrac{q^6 - q^3}{1 + \cdots}}}}
  = \sum_{n=0}^{\infty} (-1)^n q^{n(3n+2)} (1 + q^{2n+1}) = \Psi(-q^5, -q).$$ -/
theorem LN_p044_qcf_vi : qcfP44 R (-1) (-1) = falseThetaNeg51 R := by
  have hcf := p44Series_zero_mul_qcfP44 R (-1) (-1)
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h0 : p44Series R (-1) (-1) 0 = 1 := by
    rw [p44Series, psSum_succ (coeff_p44Term_eq_zero_of_lt R (-1) (-1) 0)]
    have ht0 : p44Term R (-1) (-1) 0 0 = 1 := by simp [p44Term, invOfUnit_one_eq_one]
    have ht_succ : psSum (fun n ↦ p44Term R (-1) (-1) 0 (n + 1)) = 0 := by
      have hz : ∀ n, p44Term R (-1) (-1) 0 (n + 1) = 0 := fun n ↦ by
        simp [p44Term, p44rB, Finset.prod_range_succ']
      rw [psSum_congr hz]
      ext d; simp [coeff_psSum]
    rw [ht0, ht_succ, add_zero]
  have h1 : p44Series R (-1) (-1) 1 =
      psSum (fun n ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) n * X ^ n) := by
    unfold p44Series
    refine psSum_congr fun n ↦ ?_
    unfold p44Term
    have hrA1 : p44rA 1 = 1 := rfl
    have hrB1 : p44rB 1 = 2 := rfl
    rw [hrA1, hrB1, map_neg, map_one]
    have hprod : ∏ j ∈ Finset.range n,
          ((-1 + (X : R⟦X⟧) ^ (1 + 2 * j)) * (-1 + X ^ (2 + 2 * j))) =
        qPochhammer X (X ^ 2) n * qPochhammer (X ^ 2) (X ^ 2) n := by
      simp only [qPochhammer, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h1' : (X : R⟦X⟧) ^ (1 + 2 * j) = X * (X ^ 2) ^ j := by
        rw [pow_add, pow_one, pow_mul]
      have h2' : (X : R⟦X⟧) ^ (2 + 2 * j) = X ^ 2 * (X ^ 2) ^ j := by
        rw [pow_add, pow_mul]
      rw [h1', h2']; ring
    rw [hprod]
    calc qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer (X ^ 2) (X ^ 2) n * X ^ n *
          PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1
        = qPochhammer X (X ^ 2) n * X ^ n *
            (qPochhammer (X ^ 2) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1) := by ring
      _ = qPochhammer X (X ^ 2) n * X ^ n := by
            rw [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX2 n), mul_one]
  -- Apply `rogers_fine_identity` at `a = X, b = 0, q = X^2, t = X`
  have hrf := rogers_fine_identity (X : R⟦X⟧) 0 hX2 PowerSeries.constantCoeff_X
  have hsum_eq : psSum (fun n ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) n * X ^ n) =
      1 + (1 - X) * X * rogersFineLHS (X : R⟦X⟧) 0 (X ^ 2) X := by
    have hord : ∀ n d, d < n → (qPochhammer (X : R⟦X⟧) (X ^ 2) n * X ^ n).coeff d = 0 :=
      fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd
    rw [psSum_succ hord, qPochhammer_zero, pow_zero, mul_one, rogersFineLHS,
      ← psSum_mul_left _ (coeff_rogersFineLHSTerm_eq_zero_of_lt _ _ _ PowerSeries.constantCoeff_X)]
    congr 1
    refine psSum_congr fun m ↦ ?_
    unfold rogersFineLHSTerm
    rw [zero_mul, qPochhammer_zero_left, invOfUnit_one_eq_one, mul_one, qPochhammer_succ', pow_succ']
    ring
  have hrf_rhs : (1 - X) * X * rogersFineRHS (X : R⟦X⟧) 0 (X ^ 2) X =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * X ^ (3 * n * n + 4 * n + 1) * (1 - X ^ (4 * n + 4))) := by
    rw [rogersFineRHS,
      ← psSum_mul_left _ (coeff_rogersFineRHSTerm_eq_zero_of_lt _ _ _ PowerSeries.constantCoeff_X)]
    refine psSum_congr fun n ↦ ?_
    unfold rogersFineRHSTerm
    rw [zero_mul, qPochhammer_zero_left, one_mul, qPochhammer_succ' (X : R⟦X⟧) (X ^ 2) n]
    have hhom : qPochhammerHom (0 : R⟦X⟧) (X * X * X ^ 2) (X ^ 2) n =
        (-1 : R⟦X⟧) ^ n * X ^ (n * n + 3 * n) := by
      unfold qPochhammerHom
      have hf : ∀ k ∈ Finset.range n,
          (0 : R⟦X⟧) - X * X * X ^ 2 * (X ^ 2) ^ k = (-1 : R⟦X⟧) * X ^ (4 + 2 * k) := fun k _ ↦ by
        rw [pow_add, pow_mul]; ring
      rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      clear hf
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have h1X : ((1 : R⟦X⟧) - X).constantCoeff = 1 := by simp
    have hX3 : ((X : R⟦X⟧) * X ^ 2).constantCoeff = 0 := by simp
    have hinv_cancel : ((1 : R⟦X⟧) - X) * qPochhammer (X * X ^ 2) (X ^ 2) n *
        PowerSeries.invOfUnit (((1 : R⟦X⟧) - X) * qPochhammer (X * X ^ 2) (X ^ 2) n) 1 = 1 :=
      mul_invOfUnit_of_eq_one (by
        rw [map_mul, h1X, constantCoeff_qPochhammer_eq_one hX3 n, one_mul])
    have hexp1 : (n * n + 3 * n) + n + 2 * (n * n) + 1 = 3 * n * n + 4 * n + 1 := by ring
    have hexp2 : X * X * (X ^ 2) ^ (2 * n + 1) = (X : R⟦X⟧) ^ (4 * n + 4) := by
      rw [← pow_mul, show (X : R⟦X⟧) * X = X ^ 2 by ring, ← pow_add]
      congr 1; ring
    rw [hhom, hexp2]
    calc (1 - X) * X * (qPochhammer (X * X ^ 2) (X ^ 2) n *
            ((-1 : R⟦X⟧) ^ n * X ^ (n * n + 3 * n)) * X ^ n * (X ^ 2) ^ (n * n) *
            (1 - X ^ (4 * n + 4)) *
            PowerSeries.invOfUnit ((1 - X) * qPochhammer (X * X ^ 2) (X ^ 2) n) 1)
        = (-1 : R⟦X⟧) ^ n * (X ^ (n * n + 3 * n) * X ^ n * (X ^ 2) ^ (n * n) * X) *
            (1 - X ^ (4 * n + 4)) *
            ((1 - X) * qPochhammer (X * X ^ 2) (X ^ 2) n *
              PowerSeries.invOfUnit ((1 - X) * qPochhammer (X * X ^ 2) (X ^ 2) n) 1) := by ring
      _ = (-1 : R⟦X⟧) ^ n * (X ^ (n * n + 3 * n) * X ^ n * X ^ (2 * (n * n)) * X ^ 1) *
            (1 - X ^ (4 * n + 4)) := by rw [hinv_cancel, mul_one, ← pow_mul, pow_one]
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, hexp1]
  have htele : 1 + psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * X ^ (3 * n * n + 4 * n + 1) *
        (1 - X ^ (4 * n + 4))) = falseThetaNeg51 R := by
    have hordA : ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * X ^ (n * (3 * n + 2))).coeff d = 0 := fun n d hd ↦ by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith)]
    have hsplit_lhs : psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * X ^ (3 * n * n + 4 * n + 1) *
          (1 - X ^ (4 * n + 4))) =
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * X ^ (3 * n * n + 4 * n + 1)) +
          psSum (fun n ↦ (-1 : R⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (3 * (n + 1) + 2))) := by
      rw [← psSum_add]
      refine psSum_congr fun n ↦ ?_
      have hexp : (3 * n * n + 4 * n + 1) + (4 * n + 4) = (n + 1) * (3 * (n + 1) + 2) := by ring
      rw [mul_sub, mul_one, mul_assoc ((-1 : R⟦X⟧) ^ n), ← pow_add, hexp, pow_succ]
      ring
    have hsplit_rhs : falseThetaNeg51 R =
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * X ^ (n * (3 * n + 2))) +
          psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * X ^ (3 * n * n + 4 * n + 1)) := by
      rw [falseThetaNeg51, ← psSum_add]
      refine psSum_congr fun n ↦ ?_
      have hexp : n * (3 * n + 2) + (2 * n + 1) = 3 * n * n + 4 * n + 1 := by ring
      rw [mul_add, mul_one, mul_assoc ((-1 : R⟦X⟧) ^ n), ← pow_add, hexp]
    rw [hsplit_lhs, hsplit_rhs, psSum_succ hordA]
    simp only [pow_zero, Nat.zero_mul, one_mul]
    ring
  rw [h0, one_mul, h1, hsum_eq, hrf, hrf_rhs, htele] at hcf
  exact hcf

end MasterP44AndCaseVI

end LostNotebook
