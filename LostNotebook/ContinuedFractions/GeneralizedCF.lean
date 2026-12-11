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
# Generalized q-Continued Fractions from Ramanujan's Lost Notebook (pp. 43, 44, 54)

This module formalizes all 7 `generalized_qcf` catalog entries from Ramanujan's Lost Notebook
over any commutative ring `R` (with field division forms over any field `K`), with zero `sorry`
and zero custom axioms:

* `LN_p043_eisenstein`: Book p. 43 Eisenstein–Heine continued fraction (proved in full generality
  for any formal power series `a`, via Lebesgue's identity, and instantiated at `a = q`).
* `LN_p044_qcf_i`: Book p. 44, Order 4 Case (i) (`a = 0, b = 1, q ↦ q^{1/2}`).
* `LN_p044_qcf_ii`: Book p. 44, Order 4 Case (ii) (`a = 0, b = -1, q ↦ q^{1/2}`) for Rogers's
  false theta series `Ψ(q³, q) = ∑_{n ≥ 0} (-1)^n q^{n(n+1)/2}`.
* `LN_p044_qcf_vi`: Book p. 44, Order 6 Case (vi) (`a = -1, b = -1`) for the order-6 Rogers false
  theta series `Ψ(-q⁵, -q) = ∑_{n ≥ 0} (-1)^n q^{n(3n+2)} (1 + q^{2n+1})`.
* `LN_p044_qcf_viii`: Book p. 44, Order 8 Case (viii) (`a = 1, b = 0`), product formula for the
  Ramanujan–Göllnitz–Gordon continued fraction, together with both Göllnitz–Gordon sum-product
  identities and the equivalence `gollitzGordonCF R = qcfP44 R 1 0`.
* `LN_p044_gg_theta`: Book p. 44 flagship theta-quotient identity for the Ramanujan–Göllnitz–Gordon
  continued fraction `ψ(q⁴) (1 - q ṽ(q)²) = φ(q²) ṽ(q)`.
* `LN_p054_cf_trans`: Book p. 54 bottom Bauer–Muir alternating continued fraction transformation
  `1 / (1 - q / (1 + q / (1 - q³ / (1 + q³ / ...)))) = 1 + q * R(q⁴)`.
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

private lemma qcfAlt54_ha :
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

private lemma X_pow_mul_cancel {f g : R⟦X⟧} {k : ℕ}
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
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one, ← pow_mul]
    rw [show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring,
      show (X : R⟦X⟧) * X ^ 4 = X ^ 5 by ring,
      show (X : R⟦X⟧) * X ^ 6 = X ^ 7 by ring]
    ring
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
