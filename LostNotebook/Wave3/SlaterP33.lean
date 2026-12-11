/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.BilateralTheta
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Book p. 33: Parametric Bailey/Watson and Eulerian Theta-Quotient Identities

Formal proofs of all four cataloged Rogers–Ramanujan–Slater & Bailey identities from Book p. 33
of Ramanujan's Lost Notebook (`catalog/pages/lost_notebook_qseries_lambert.json`), over any
commutative ring `R`, entirely within formal power series `R⟦X⟧`:

* `LN_p033_qs_01` (`p33_qs_01`): master parametric Bailey/Watson theta expansion
  `∑_{n ≥ 0} x^{2n²} (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n} = f(a x³, a⁻¹ x³) / f(-x²)`.
* `LN_p033_qs_02` (`p33_qs_02`): `∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x; x)_{2n} = f(x², x⁴) / f(-x, -x³)`.
* `LN_p033_qs_03` (`p33_qs_03`): `∑_{n ≥ 0} x^{2n²} (x; x²)_n² / (x²; x²)_{2n} = f(x, x²) / ψ(x)`.
* `LN_p033_qs_04` (`p33_qs_04`): `∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x⁴; x⁴)_n = f(x, x²) / f(-x⁴)`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.Wave3.SlaterP33

open LostNotebook
open LostNotebook.Core.BilateralTheta

/-! ### Section 1: Power-Series Expansion Helpers and Finite Homogeneous q-Binomial Theorem -/

section Helpers

variable {R : Type*} [CommRing R]

private lemma constantCoeff_expand {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    (f.expand k hk).constantCoeff = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp

private lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧}
    (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk = PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have hcc : (u.expand k hk).constantCoeff = 1 := by rw [constantCoeff_expand, hu]
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hcc]

private lemma expand_qPochhammer {k : ℕ} (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer]

private lemma expand_psSum {k : ℕ} (hk : k ≠ 0) {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    (psSum f).expand k hk = psSum (fun n ↦ (f n).expand k hk) := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  ext d
  by_cases hdiv : k ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, coeff_psSum, coeff_psSum, map_sum, map_sum]
    have hle : m + 1 ≤ k * m + 1 := by nlinarith
    symm
    refine (Finset.sum_subset (Finset.range_mono hle) fun n _ hnot ↦ ?_).symm.trans ?_
    · rw [Finset.mem_range, not_lt] at hnot
      rw [PowerSeries.coeff_expand_mul]
      exact hf n m hnot
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, coeff_psSum, map_sum]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv

private lemma expand_injective {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun f : R⟦X⟧ ↦ f.expand k hk) := by
  intro f g h
  ext d
  have hd := congrArg (PowerSeries.coeff (k * d)) h
  rwa [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at hd

private lemma eq_mul_invOfUnit_of_mul_eq {u a b : R⟦X⟧} (hu : u.constantCoeff = 1)
    (h : u * a = b) : a = b * PowerSeries.invOfUnit u 1 := by
  apply (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel
  calc u * a = b := h
    _ = b * (u * PowerSeries.invOfUnit u 1) := by rw [mul_invOfUnit_of_eq_one hu, mul_one]
    _ = u * (b * PowerSeries.invOfUnit u 1) := by ring

private lemma two_mul_triPred (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  cases k with
  | zero => rfl
  | succ t =>
    simp only [Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)

/-- **Finite Homogeneous q-Binomial Theorem** over `R⟦X⟧`:
`∑_{k=0}^N (Q; Q)_N / ((Q; Q)_k (Q; Q)_{N-k}) * Q^{k(k-1)/2} * y^k * z^{N-k} = ∏_{j=0}^{N-1} (z + y Q^j)`. -/
private theorem finite_qBinom_hom {Q : R⟦X⟧} (hQ : Q.constantCoeff = 0) (y z : R⟦X⟧) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        qPochhammer Q Q N *
          PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N - k)) 1 *
          Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N - k) =
      ∏ j ∈ Finset.range N, (z + y * Q ^ j) := by
  induction N with
  | zero => simp [invOfUnit_one_eq_one]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, mul_comm _ (z + y * Q ^ N), add_mul, Finset.mul_sum,
      Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (N + 2),
        qPochhammer Q Q (N + 1) *
          PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k)) 1 *
          Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N + 1 - k) =
        (if k ≤ N then
            z * (qPochhammer Q Q N *
              PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N - k)) 1 *
              Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N - k))
          else 0) +
        (if 1 ≤ k then
            y * Q ^ N * (qPochhammer Q Q N *
              PowerSeries.invOfUnit (qPochhammer Q Q (k - 1) * qPochhammer Q Q (N + 1 - k)) 1 *
              Q ^ ((k - 1) * (k - 1 - 1) / 2) * y ^ (k - 1) * z ^ (N + 1 - k))
          else 0) := by
      intro k hk
      have hkle : k ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcc : (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hQ]
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
      have hinv := invOfUnit_mul_of_eq_one hcc
      have hQsucc : qPochhammer Q Q (N + 1) = qPochhammer Q Q N * (1 - Q ^ (N + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have hLHS : qPochhammer Q Q (N + 1) *
            PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k)) 1 *
            Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N + 1 - k) *
            (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k)) =
          (1 - Q ^ (N + 1)) * qPochhammer Q Q N * Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N + 1 - k) := by
        calc _ = qPochhammer Q Q (N + 1) * Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N + 1 - k) *
                (PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k)) 1 *
                  (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k))) := by ring
          _ = _ := by rw [hinv, mul_one, hQsucc]; ring
      rw [hLHS, add_mul]
      have hA : (if k ≤ N then
            z * (qPochhammer Q Q N *
              PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N - k)) 1 *
              Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N - k))
          else 0) * (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k)) =
          (1 - Q ^ (N + 1 - k)) * qPochhammer Q Q N * Q ^ (k * (k - 1) / 2) * y ^ k *
            z ^ (N + 1 - k) := by
        by_cases hle : k ≤ N
        · rw [ite_eq_left hle]
          have hsub : N + 1 - k = (N - k) + 1 := by omega
          have hcc' : (qPochhammer Q Q k * qPochhammer Q Q (N - k)).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hQ]
          have hinv' := invOfUnit_mul_of_eq_one hcc'
          have hqp : qPochhammer Q Q (N + 1 - k) = qPochhammer Q Q (N - k) * (1 - Q ^ (N + 1 - k)) := by
            conv_lhs => rw [hsub, qPochhammer_succ, ← pow_succ', ← hsub]
          have hzp : z * z ^ (N - k) = z ^ (N + 1 - k) := by rw [hsub, pow_succ']
          calc _ = (1 - Q ^ (N + 1 - k)) * qPochhammer Q Q N * Q ^ (k * (k - 1) / 2) * y ^ k *
                  (z * z ^ (N - k)) *
                  (PowerSeries.invOfUnit (qPochhammer Q Q k * qPochhammer Q Q (N - k)) 1 *
                    (qPochhammer Q Q k * qPochhammer Q Q (N - k))) := by
                  rw [hqp]; ring
            _ = _ := by rw [hinv', mul_one, hzp]
        · have hkN : k = N + 1 := by omega
          rw [ite_eq_right hle, hkN, Nat.sub_self, pow_zero, sub_self]; simp
      have hB : (if 1 ≤ k then
            y * Q ^ N * (qPochhammer Q Q N *
              PowerSeries.invOfUnit (qPochhammer Q Q (k - 1) * qPochhammer Q Q (N + 1 - k)) 1 *
              Q ^ ((k - 1) * (k - 1 - 1) / 2) * y ^ (k - 1) * z ^ (N + 1 - k))
          else 0) * (qPochhammer Q Q k * qPochhammer Q Q (N + 1 - k)) =
          Q ^ (N + 1 - k) * (1 - Q ^ k) * qPochhammer Q Q N * Q ^ (k * (k - 1) / 2) * y ^ k *
            z ^ (N + 1 - k) := by
        by_cases h1 : 1 ≤ k
        · rw [ite_eq_left h1]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hcc' : (qPochhammer Q Q m * qPochhammer Q Q (N + 1 - (m + 1))).constantCoeff = 1 := by
            simp [constantCoeff_qPochhammer_eq_one hQ]
          have hinv' := invOfUnit_mul_of_eq_one hcc'
          have hqp : qPochhammer Q Q (m + 1) = qPochhammer Q Q m * (1 - Q ^ (m + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hexp : N + m * (m - 1) / 2 = (N + 1 - (m + 1)) + (m + 1) * m / 2 := by
            have h1' := two_mul_triPred m
            have h2' := two_mul_triPred (m + 1)
            simp only [Nat.add_sub_cancel] at h2'
            have hmul : (m + 1) * m = m * (m - 1) + 2 * m := by
              cases m with
              | zero => simp
              | succ t => simp; ring
            omega
          have hQpow : Q ^ N * Q ^ (m * (m - 1) / 2) =
              Q ^ (N + 1 - (m + 1)) * Q ^ ((m + 1) * m / 2) := by
            rw [← pow_add, ← pow_add, hexp]
          have hyp : y * y ^ m = y ^ (m + 1) := (pow_succ' y m).symm
          calc _ = (Q ^ N * Q ^ (m * (m - 1) / 2)) * (1 - Q ^ (m + 1)) * qPochhammer Q Q N *
                  (y * y ^ m) * z ^ (N + 1 - (m + 1)) *
                  (PowerSeries.invOfUnit (qPochhammer Q Q m * qPochhammer Q Q (N + 1 - (m + 1))) 1 *
                    (qPochhammer Q Q m * qPochhammer Q Q (N + 1 - (m + 1)))) := by
                  rw [hqp]; ring
            _ = _ := by rw [hinv', mul_one, hQpow, hyp]; ring
        · have hk0 : k = 0 := by omega
          rw [ite_eq_right h1, hk0, pow_zero, sub_self]; simp
      rw [hA, hB]
      have hQadd : Q ^ (N + 1 - k) * Q ^ k = Q ^ (N + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      have hpoly : (1 - Q ^ (N + 1)) = (1 - Q ^ (N + 1 - k)) + Q ^ (N + 1 - k) * (1 - Q ^ k) := by
        linear_combination hQadd
      linear_combination hpoly * (qPochhammer Q Q N * Q ^ (k * (k - 1) / 2) * y ^ k * z ^ (N + 1 - k))
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

end Helpers

/-! ### Section 2: Master Parametric Identity (`LN_p033_qs_01`) -/

section MasterP33

variable (R : Type*) [CommRing R]

/-- The parametric LHS series of Book p. 33, Entry 1 (`LN_p033_qs_01`):
`∑_{n ≥ 0} x^{2n²} (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n}`. -/
noncomputable def p33Series1 (a : Rˣ) : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n) *
      qPochhammer (-(PowerSeries.C (a : R) * (X : R⟦X⟧))) (X ^ 2) n *
      qPochhammer (-(PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧))) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1

/-- Master Bailey pair relative to `(1, x²)` for any unit `a : Rˣ`:
`α_0 = 1`, `α_r = (a^r + a^{-r}) x^{r²}` for `r ≥ 1`, and
`β_n = (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n}`. -/
private theorem masterBaileyPairP33 (a : Rˣ) :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ if r = 0 then 1 else
        (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
          (X : R⟦X⟧) ^ (r * r))
      (fun n ↦
        qPochhammer (-(PowerSeries.C (a : R) * (X : R⟦X⟧))) (X ^ 2) n *
        qPochhammer (-(PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧))) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1) := by
  intro n
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  set ca : R⟦X⟧ := PowerSeries.C (a : R)
  set cb : R⟦X⟧ := PowerSeries.C ((a⁻¹ : Rˣ) : R)
  have hab : ca * cb = 1 := by
    simp only [ca, cb, ← map_mul, Units.mul_inv, map_one]
  -- Multiply both sides by `cb^n * X^{3n² - 2n}` (valid for n ≥ 1; handle n = 0 separately)
  cases n with
  | zero =>
    simp [invOfUnit_one_eq_one]
  | succ m =>
    set n := m + 1
    have hn1 : 1 ≤ n := Nat.succ_pos m
    have hE_cast : 2 * n ≤ 3 * n * n := by nlinarith
    set E := 3 * n * n - 2 * n
    -- Specialize finite_qBinom_hom at N = 2n, Q = X^2, y = 1, z = cb * X^{2n - 1}
    have hfin := finite_qBinom_hom hQ (1 : R⟦X⟧) (cb * (X : R⟦X⟧) ^ (2 * n - 1)) (2 * n)
    -- Product side equals `cb^n * X^E * (-ca*X; X^2)_n * (-cb*X; X^2)_n`
    have hprod : ∏ j ∈ Finset.range (2 * n), (cb * (X : R⟦X⟧) ^ (2 * n - 1) + 1 * ((X : R⟦X⟧) ^ 2) ^ j) =
        cb ^ n * (X : R⟦X⟧) ^ E *
          qPochhammer (-(ca * (X : R⟦X⟧))) (X ^ 2) n *
          qPochhammer (-(cb * (X : R⟦X⟧))) (X ^ 2) n := by
      have hsplit : ∏ j ∈ Finset.range (2 * n), (cb * (X : R⟦X⟧) ^ (2 * n - 1) + 1 * ((X : R⟦X⟧) ^ 2) ^ j) =
          (∏ j ∈ Finset.range n, (cb * (X : R⟦X⟧) ^ (2 * n - 1) + (X : R⟦X⟧) ^ (2 * j))) *
          (∏ i ∈ Finset.range n, (cb * (X : R⟦X⟧) ^ (2 * n - 1) + (X : R⟦X⟧) ^ (2 * (n + i)))) := by
        rw [show 2 * n = n + n by omega, Finset.prod_range_add]
        congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by rw [one_mul, ← pow_mul]
      rw [hsplit]
      -- First product: reverse index `j = n - 1 - i`
      have hp1 : ∏ j ∈ Finset.range n, (cb * (X : R⟦X⟧) ^ (2 * n - 1) + (X : R⟦X⟧) ^ (2 * j)) =
          (X : R⟦X⟧) ^ (n * (n - 1)) * qPochhammer (-(cb * (X : R⟦X⟧))) (X ^ 2) n := by
        have hrev : ∏ j ∈ Finset.range n, (cb * (X : R⟦X⟧) ^ (2 * n - 1) + (X : R⟦X⟧) ^ (2 * j)) =
            ∏ i ∈ Finset.range n, ((X : R⟦X⟧) ^ (2 * (n - 1 - i)) *
              (1 - (-(cb * (X : R⟦X⟧))) * ((X : R⟦X⟧) ^ 2) ^ i)) := by
          refine Finset.prod_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j1 hj1 j2 hj2 h; rw [Finset.mem_range] at hj1 hj2; omega
          · intro i hi; rw [Finset.mem_range] at hi; exact ⟨n - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj
            rw [Finset.mem_range] at hj
            have hinv_idx : n - 1 - (n - 1 - j) = j := by omega
            rw [hinv_idx, ← pow_mul, neg_mul, sub_neg_eq_add, mul_add, mul_one]
            have hexp : 2 * j + (1 + 2 * (n - 1 - j)) = 2 * n - 1 := by omega
            calc cb * (X : R⟦X⟧) ^ (2 * n - 1) + (X : R⟦X⟧) ^ (2 * j)
                = (X : R⟦X⟧) ^ (2 * j) + cb * (X : R⟦X⟧) ^ (2 * j + (1 + 2 * (n - 1 - j))) := by
                  rw [hexp]; ring
              _ = _ := by rw [pow_add, pow_add, pow_one]; ring
        rw [hrev, Finset.prod_mul_distrib, ← qPochhammer]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        have hsum : ∑ i ∈ Finset.range n, 2 * (n - 1 - i) = n * (n - 1) := by
          have hrev_sum : ∑ i ∈ Finset.range n, 2 * (n - 1 - i) = ∑ j ∈ Finset.range n, 2 * j := by
            refine Finset.sum_bij (fun i _ ↦ n - 1 - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
            · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
            · intro j hj; rw [Finset.mem_range] at hj; exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i _; rfl
          rw [hrev_sum, ← Finset.mul_sum, mul_comm 2, Finset.sum_range_id_mul_two]
        exact hsum
      -- Second product: factor out `cb * X^{2n - 1}`
      have hp2 : ∏ i ∈ Finset.range n, (cb * (X : R⟦X⟧) ^ (2 * n - 1) + (X : R⟦X⟧) ^ (2 * (n + i))) =
          cb ^ n * (X : R⟦X⟧) ^ (n * (2 * n - 1)) * qPochhammer (-(ca * (X : R⟦X⟧))) (X ^ 2) n := by
        have hfac : ∏ i ∈ Finset.range n, (cb * (X : R⟦X⟧) ^ (2 * n - 1) + (X : R⟦X⟧) ^ (2 * (n + i))) =
            ∏ i ∈ Finset.range n, ((cb * (X : R⟦X⟧) ^ (2 * n - 1)) *
              (1 - (-(ca * (X : R⟦X⟧))) * ((X : R⟦X⟧) ^ 2) ^ i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← pow_mul, neg_mul, sub_neg_eq_add]
          have hexp : (2 * n - 1) + (1 + 2 * i) = 2 * (n + i) := by omega
          have hpowX : (X : R⟦X⟧) ^ (2 * (n + i)) = (X : R⟦X⟧) ^ (2 * n - 1) * X * (X : R⟦X⟧) ^ (2 * i) := by
            rw [← hexp, pow_add, pow_add, pow_one, mul_assoc]
          have h2 : (X : R⟦X⟧) ^ (2 * (n + i)) =
              cb * (X : R⟦X⟧) ^ (2 * n - 1) * (ca * X * (X : R⟦X⟧) ^ (2 * i)) := by
            rw [hpowX, ← one_mul ((X : R⟦X⟧) ^ (2 * n - 1) * X * (X : R⟦X⟧) ^ (2 * i)), ← hab]
            ring
          rw [h2]
          ring
        rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow,
          ← pow_mul, mul_comm (2 * n - 1) n, ← qPochhammer]
      rw [hp1, hp2]
      have hE_eq : n * (n - 1) + n * (2 * n - 1) = E := by
        dsimp only [E]
        zify [hE_cast, hn1, show 1 ≤ 2 * n by omega]
        ring
      calc (X : R⟦X⟧) ^ (n * (n - 1)) * qPochhammer (-(cb * X)) (X ^ 2) n *
            (cb ^ n * (X : R⟦X⟧) ^ (n * (2 * n - 1)) * qPochhammer (-(ca * X)) (X ^ 2) n)
          = cb ^ n * ((X : R⟦X⟧) ^ (n * (n - 1)) * (X : R⟦X⟧) ^ (n * (2 * n - 1))) *
              qPochhammer (-(ca * X)) (X ^ 2) n * qPochhammer (-(cb * X)) (X ^ 2) n := by ring
        _ = _ := by rw [← pow_add, hE_eq]
    -- Sum side: pair `k = n + r` and `k = n - r` after dividing by `(X^2; X^2)_{2n}`
    have hcc2n : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hQ (2 * n)
    have hsum_eq : cb ^ n * (X : R⟦X⟧) ^ E *
        (∑ r ∈ Finset.range (n + 1),
          (if r = 0 then (1 : R⟦X⟧) else
            (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
              (X : R⟦X⟧) ^ (r * r)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
              qPochhammer (1 * (X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1) =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 *
          ∑ k ∈ Finset.range (2 * n + 1),
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
                  qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n - k)) 1 *
              ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * 1 ^ k * (cb * (X : R⟦X⟧) ^ (2 * n - 1)) ^ (2 * n - k) := by
      let g : ℕ → R⟦X⟧ := fun k ↦
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n - k)) 1 *
          ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * (cb * (X : R⟦X⟧) ^ (2 * n - 1)) ^ (2 * n - k)
      have hsimp_rhs : ∀ k ∈ Finset.range (2 * n + 1),
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 *
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n) *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
                  qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n - k)) 1 *
              ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * 1 ^ k *
              (cb * (X : R⟦X⟧) ^ (2 * n - 1)) ^ (2 * n - k)) = g k := by
        intro k _
        have hinv2n := invOfUnit_mul_of_eq_one hcc2n
        dsimp only [g]
        rw [one_pow, mul_one]
        calc _ = (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 *
                  qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) * g k := by dsimp only [g]; ring
          _ = g k := by rw [hinv2n, one_mul]
      conv_rhs => rw [Finset.mul_sum, Finset.sum_congr rfl hsimp_rhs]
      have hsplit_g : ∑ k ∈ Finset.range (2 * n + 1), g k =
          g n + ∑ j ∈ Finset.range n, (g (n + (j + 1)) + g (n - (j + 1))) := by
        have hrange : Finset.range (2 * n + 1) =
            {n} ∪ ((Finset.range n).image (fun j ↦ n + (j + 1)) ∪
              (Finset.range n).image (fun j ↦ n - (j + 1))) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
          constructor
          · intro hk
            rcases lt_trichotomy k n with hlt | rfl | hgt
            · right; right; exact ⟨n - k - 1, by omega, by omega⟩
            · left; rfl
            · right; left; exact ⟨k - n - 1, by omega, by omega⟩
          · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
        have hd1 : Disjoint ({n} : Finset ℕ)
            ((Finset.range n).image (fun j ↦ n + (j + 1)) ∪
              (Finset.range n).image (fun j ↦ n - (j + 1))) := by
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
          rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩) <;> omega
        have hd2 : Disjoint ((Finset.range n).image (fun j ↦ n + (j + 1)))
            ((Finset.range n).image (fun j ↦ n - (j + 1))) := by
          rw [Finset.disjoint_left]
          rintro z hz1 hz2
          simp only [Finset.mem_image, Finset.mem_range] at hz1 hz2
          rcases hz1 with ⟨a, ha, rfl⟩
          rcases hz2 with ⟨b, hb, hb'⟩
          omega
        rw [hrange, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
          Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a ha b hb h ↦ by
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega),
          Finset.sum_add_distrib]
      rw [hsplit_g, Finset.sum_range_succ', ite_eq_left rfl, one_mul, one_mul, Nat.sub_zero,
        add_zero, mul_add, add_comm, Finset.mul_sum]
      have hexp_k : ∀ k ≤ 2 * n,
          2 * (k * (k - 1) / 2) + (2 * n - 1) * (2 * n - k) =
            E + (if n ≤ k then (k - n) * (k - n) else (n - k) * (n - k)) := by
        intro k hk
        dsimp only [E]
        rw [two_mul_triPred]
        split_ifs with hnk
        · have hk1 : 1 ≤ k := by omega
          zify [hk, hk1, hnk, hE_cast, show 1 ≤ 2 * n by omega]
          ring
        · cases k with
          | zero =>
            simp only [Nat.zero_sub, Nat.zero_mul, zero_add, Nat.sub_zero]
            zify [hE_cast, show 1 ≤ 2 * n by omega]
            ring
          | succ t =>
            have hle : t + 1 ≤ n := by omega
            zify [hk, hle, hE_cast, show 1 ≤ 2 * n by omega, show 1 ≤ t + 1 by omega]
            ring
      congr 1
      · dsimp only [g]
        have h2n : 2 * n - n = n := by omega
        have he := hexp_k n (by omega)
        rw [ite_eq_left le_rfl, Nat.sub_self, zero_mul, add_zero, h2n] at he
        rw [h2n, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * n - 1) n]
        calc cb ^ n * (X : R⟦X⟧) ^ E *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1
            = PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
                (X : R⟦X⟧) ^ (2 * (n * (n - 1) / 2) + n * (2 * n - 1)) * cb ^ n := by
                rw [mul_comm n (2 * n - 1), he]; ring
          _ = _ := by rw [pow_add]; ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        set r := j + 1
        rw [ite_eq_right (Nat.succ_ne_zero j)]
        have hca : PowerSeries.C ((a : R) ^ r) = ca ^ r := by simp [ca]
        have hcb : PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r) = cb ^ r := by simp [cb]
        rw [hca, hcb]
        have hcb_pos : cb ^ n * ca ^ r = cb ^ (n - r) := by
          have hnr : n = (n - r) + r := by omega
          conv_lhs => rw [hnr, pow_add]
          calc cb ^ (n - r) * cb ^ r * ca ^ r = cb ^ (n - r) * (ca * cb) ^ r := by rw [mul_pow]; ring
            _ = cb ^ (n - r) := by rw [hab, one_pow, mul_one]
        have hcb_neg : cb ^ n * cb ^ r = cb ^ (n + r) := (pow_add cb n r).symm
        have he1 := hexp_k (n + r) (by omega)
        rw [ite_eq_left (by omega), show n + r - n = r by omega] at he1
        have he2 := hexp_k (n - r) (by omega)
        rw [ite_eq_right (by omega), show n - (n - r) = r by omega] at he2
        have hsub1 : 2 * n - (n + r) = n - r := by omega
        have hsub2 : 2 * n - (n - r) = n + r := by omega
        rw [hsub1] at he1
        rw [hsub2] at he2
        have hcomm : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n + r) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) =
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n + r) := mul_comm _ _
        dsimp only [g]
        rw [hsub1, hsub2, hcomm, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm (2 * n - 1) (n - r), mul_comm (2 * n - 1) (n + r)]
        have hX1 : (X : R⟦X⟧) ^ (2 * ((n + r) * (n + r - 1) / 2)) *
            (X : R⟦X⟧) ^ ((n - r) * (2 * n - 1)) = (X : R⟦X⟧) ^ E * (X : R⟦X⟧) ^ (r * r) := by
          rw [← pow_add, ← pow_add, mul_comm (n - r) (2 * n - 1), he1]
        have hX2 : (X : R⟦X⟧) ^ (2 * ((n - r) * (n - r - 1) / 2)) *
            (X : R⟦X⟧) ^ ((n + r) * (2 * n - 1)) = (X : R⟦X⟧) ^ E * (X : R⟦X⟧) ^ (r * r) := by
          rw [← pow_add, ← pow_add, mul_comm (n + r) (2 * n - 1), he2]
        calc cb ^ n * (X : R⟦X⟧) ^ E *
              ((ca ^ r + cb ^ r) * (X : R⟦X⟧) ^ (r * r) *
                PowerSeries.invOfUnit
                  (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
                    qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1)
            = (cb ^ n * ca ^ r) * ((X : R⟦X⟧) ^ E * (X : R⟦X⟧) ^ (r * r)) *
                PowerSeries.invOfUnit
                  (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
                    qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1 +
              (cb ^ n * cb ^ r) * ((X : R⟦X⟧) ^ E * (X : R⟦X⟧) ^ (r * r)) *
                PowerSeries.invOfUnit
                  (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
                    qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1 := by ring
          _ = cb ^ (n - r) *
                ((X : R⟦X⟧) ^ (2 * ((n + r) * (n + r - 1) / 2)) * (X : R⟦X⟧) ^ ((n - r) * (2 * n - 1))) *
                PowerSeries.invOfUnit
                  (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
                    qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1 +
              cb ^ (n + r) *
                ((X : R⟦X⟧) ^ (2 * ((n - r) * (n - r - 1) / 2)) * (X : R⟦X⟧) ^ ((n + r) * (2 * n - 1))) *
                PowerSeries.invOfUnit
                  (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
                    qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1 := by
                rw [hcb_pos, hcb_neg, hX1, hX2]
          _ = _ := by ring
    -- Combine hsum_eq, hfin, hprod and cancel `cb^n * X^E`
    have hcomb : cb ^ n * (X : R⟦X⟧) ^ E *
        (qPochhammer (-(ca * (X : R⟦X⟧))) (X ^ 2) n *
          qPochhammer (-(cb * (X : R⟦X⟧))) (X ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1) =
        cb ^ n * (X : R⟦X⟧) ^ E *
        (∑ r ∈ Finset.range (n + 1),
          (if r = 0 then (1 : R⟦X⟧) else
            (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
              (X : R⟦X⟧) ^ (r * r)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
              qPochhammer (1 * (X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1) := by
      rw [hsum_eq, hfin, hprod]
      ring
    -- Cancel `cb^n` using `ca^n * cb^n = 1`
    have hX_eq : (X : R⟦X⟧) ^ E *
        (qPochhammer (-(ca * (X : R⟦X⟧))) (X ^ 2) n *
          qPochhammer (-(cb * (X : R⟦X⟧))) (X ^ 2) n *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1) =
        (X : R⟦X⟧) ^ E *
        (∑ r ∈ Finset.range (n + 1),
          (if r = 0 then (1 : R⟦X⟧) else
            (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
              (X : R⟦X⟧) ^ (r * r)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (n - r) *
              qPochhammer (1 * (X : R⟦X⟧) ^ 2) (X ^ 2) (n + r)) 1) := by
      have h1 := congrArg (ca ^ n * ·) hcomb
      have hcacb : ca ^ n * cb ^ n = 1 := by rw [← mul_pow, hab, one_pow]
      simpa [← mul_assoc, hcacb] using h1
    ext d
    have hd := congrArg (PowerSeries.coeff (d + E)) hX_eq
    simpa [PowerSeries.coeff_X_pow_mul'] using hd

/-- Parametric Jacobi Triple Product evaluation:
`f(a x³, a⁻¹ x³) = 1 + ∑_{r ≥ 1} (a^r + a^{-r}) x^{3r²}` for any unit `a : Rˣ`. -/
private theorem fTheta_param_cube (a : Rˣ) :
    fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
      (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) =
      psSum fun r ↦
        (if r = 0 then (1 : R⟦X⟧) else
          (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
            (X : R⟦X⟧) ^ (3 * (r * r))) := by
  let ev : LaurentPolynomial R →+* R := LaurentPolynomial.eval₂ (RingHom.id R) a
  have hevT : ∀ m : ℤ, ev (LaurentPolynomial.T m) = (a ^ m : Rˣ) := fun m ↦ by
    simp [ev]
  have h1 := congrArg (fun f ↦ (PowerSeries.map ev f).expand 3 (by decide))
    (jacobi_triple_product_symm R)
  have hLHS : (PowerSeries.map ev
      (eulerProdPow (LaurentPolynomial R) 2 *
        qPochhammerInf (-(PowerSeries.C (LaurentPolynomial.T 1) * (X : (LaurentPolynomial R)⟦X⟧))) (X ^ 2) *
        qPochhammerInf (-(PowerSeries.C (LaurentPolynomial.T (-1)) * (X : (LaurentPolynomial R)⟦X⟧))) (X ^ 2))).expand 3 (by decide) =
      fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
        (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) := by
    have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    simp only [map_mul, map_neg, map_pow, map_eulerProdPow, map_qPochhammerInf, PowerSeries.map_C,
      PowerSeries.map_X, hevT, zpow_one, zpow_neg_one]
    rw [show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl,
      expand_qPochhammerInf (by decide) hX2, expand_qPochhammerInf (by decide) hX2,
      expand_qPochhammerInf (by decide) hX2]
    simp only [map_mul, map_neg, map_pow, PowerSeries.expand_C, PowerSeries.expand_X]
    have hmul : PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3 *
        (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) = (X : R⟦X⟧) ^ 6 := by
      have hab : PowerSeries.C (a : R) * PowerSeries.C ((a⁻¹ : Rˣ) : R) = (1 : R⟦X⟧) := by
        rw [← map_mul, Units.mul_inv, map_one]
      calc _ = (PowerSeries.C (a : R) * PowerSeries.C ((a⁻¹ : Rˣ) : R)) *
                ((X : R⟦X⟧) ^ 3 * (X : R⟦X⟧) ^ 3) := by ring
        _ = (X : R⟦X⟧) ^ 6 := by rw [hab, one_mul, ← pow_add]
    have h6 : ((X : R⟦X⟧) ^ 3) ^ 2 = (X : R⟦X⟧) ^ 6 := by ring
    unfold fTheta
    rw [hmul, h6]
    ring
  rw [hLHS] at h1
  rw [h1]
  ext d
  rw [coeff_psSum, map_sum]
  by_cases hdiv : 3 ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, jtpSymmSeries, PowerSeries.coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · rw [ite_eq_right hm0]
      by_cases hsq : ∃ k : ℕ, k * k = m
      · obtain ⟨k, rfl⟩ := hsq
        have hk0 : k ≠ 0 := fun h ↦ hm0 (by simp [h])
        have hex : ∃ t : ℕ, t * t = k * k := ⟨k, rfl⟩
        rw [dite_eq_left hex]
        have hch : hex.choose = k := by
          have hsq' := hex.choose_spec
          nlinarith
        rw [hch, map_add, hevT (k : ℤ), hevT (-(k : ℤ)), zpow_natCast, zpow_neg, zpow_natCast,
          ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        symm
        rw [Finset.sum_eq_single k]
        · rw [ite_eq_right hk0, ← map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_left rfl, mul_one]
        · intro r _ hne
          by_cases hr0 : r = 0
          · subst hr0; rw [ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right (by omega)]
          · rw [ite_eq_right hr0, ← map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
              ite_eq_right (by intro heq; apply hne; nlinarith), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
      · rw [dite_eq_right hsq, map_zero]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr0 : r = 0
        · subst hr0; rw [ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right (by omega)]
        · rw [ite_eq_right hr0, ← map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_right (by intro heq; exact hsq ⟨r, by omega⟩), mul_zero]
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hdiv]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0
      rw [ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right (by intro h; exact hdiv ⟨0, by omega⟩)]
    · rw [ite_eq_right hr0, ← map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (by intro h; exact hdiv ⟨r * r, h⟩), mul_zero]

/-- Cleared-denominator form of `LN_p033_qs_01`:
`f(-x²) * ∑_{n ≥ 0} x^{2n²} (-a x; x²)_n (-a⁻¹ x; x²)_n / (x²; x²)_{2n} = f(a x³, a⁻¹ x³)`. -/
theorem eulerProdPow2_mul_p33Series1 (a : Rˣ) :
    eulerProdPow R 2 * p33Series1 R a =
      fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
        (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := bailey_pair_limit hQ (masterBaileyPairP33 R a)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl] at hlim
  have hL : psSum (fun k ↦ (1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * k) *
      (qPochhammer (-(PowerSeries.C (a : R) * (X : R⟦X⟧))) (X ^ 2) k *
        qPochhammer (-(PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧))) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1)) =
      p33Series1 R a := by
    unfold p33Series1
    refine psSum_congr fun k ↦ ?_
    rw [one_pow, one_mul, ← pow_mul, show 2 * (k * k) = 2 * k * k by ring]
    ring
  have hR : psSum (fun r ↦ (1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * r) *
      (if r = 0 then (1 : R⟦X⟧) else
        (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
          (X : R⟦X⟧) ^ (r * r))) =
      fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
        (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) := by
    rw [fTheta_param_cube R a]
    refine psSum_congr fun r ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [ite_eq_right hr0, ite_eq_right hr0, one_pow, one_mul, ← pow_mul]
      calc (X : R⟦X⟧) ^ (2 * (r * r)) *
            ((PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
              (X : R⟦X⟧) ^ (r * r))
          = (PowerSeries.C ((a : R) ^ r) + PowerSeries.C (((a⁻¹ : Rˣ) : R) ^ r)) *
              ((X : R⟦X⟧) ^ (2 * (r * r)) * (X : R⟦X⟧) ^ (r * r)) := by ring
        _ = _ := by rw [← pow_add, show 2 * (r * r) + r * r = 3 * (r * r) by ring]
  rw [← hL, ← hR]
  exact hlim

/-- Catalog ID: LN_p033_qs_01 -/
theorem p33_qs_01 (a : Rˣ) :
    p33Series1 R a =
      fTheta (PowerSeries.C (a : R) * (X : R⟦X⟧) ^ 3)
        (PowerSeries.C ((a⁻¹ : Rˣ) : R) * (X : R⟦X⟧) ^ 3) *
      PowerSeries.invOfUnit (eulerProdPow R 2) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow2_mul_p33Series1 R a)

end MasterP33

/-! ### Section 3: Second Entry (`LN_p033_qs_02`) via `a = i` Specialization -/

section Entry2P33

variable (R : Type*) [CommRing R]

/-- The LHS Eulerian series of Book p. 33, Entry 2 (`LN_p033_qs_02`):
`∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x; x)_{2n}`. -/
noncomputable def p33Series2 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n)) 1

private theorem map_p33Series2 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (p33Series2 R) = p33Series2 S := by
  unfold p33Series2
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc := constantCoeff_qPochhammer_eq_one (a := (X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (2 * n)
  simp only [map_mul, map_pow, map_neg, PowerSeries.map_X, map_qPochhammer,
    map_invOfUnit_of_eq_one φ hcc]

/-- Product identity: `f(-x) * f(x², x⁴) = f(-x, -x³) * φ(-x⁶)`. -/
private theorem eulerProd_mul_fTheta_two_four :
    eulerProd R * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3)) *
        (negSubst R (ramanujanPhi R)).expand 6 (by decide) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX6 : ((X : R⟦X⟧) ^ 6).constantCoeff = 0 := by simp
  -- Step 1: `f(-x, -x³) = (x; x²)_∞ * (x⁴; x⁴)_∞`
  have hf13 : fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 := by
    have hsplit : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 4) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 4) := by
      have hm := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := X ^ 2) hX2 (m := 2) (by decide)
      rw [hm]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
      rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring]
    unfold fTheta
    rw [show (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 3)) = X ^ 4 by ring, neg_neg, neg_neg, hsplit,
      show qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 4) = eulerProdPow R 4 from rfl]
  -- Step 2: `(-x²; x²)_∞ = (-x²; x⁶)_∞ * (-x⁴; x⁶)_∞ * (-x⁶; x⁶)_∞`
  have hneg2 : qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6) := by
    have hm := qPochhammerInf_multisection (a := (-((X : R⟦X⟧) ^ 2))) (q := X ^ 2) hX2 (m := 3) (by decide)
    rw [hm]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
    rw [show ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring,
      show -((X : R⟦X⟧) ^ 2) * X ^ 2 = -((X : R⟦X⟧) ^ 4) by ring,
      show -((X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ 2) ^ 2 = -((X : R⟦X⟧) ^ 6) by ring]
  -- Step 3: Euler odd-distinct at `x²`: `(x²; x⁴)_∞ * (-x²; x²)_∞ = 1`
  have heod2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = 1 := by
    have h := congrArg (fun f ↦ f.expand 2 (by decide)) (euler_odd_distinct R)
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X] at h
    simpa [map_neg, map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] using h
  -- Step 4: Euler odd-distinct at `x⁶` gives `φ(-x⁶) * (-x⁶; x⁶)_∞ = (x⁶; x⁶)_∞`
  have hphi6 : (negSubst R (ramanujanPhi R)).expand 6 (by decide) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6) = eulerProdPow R 6 := by
    have hphi := congrArg (fun f ↦ f.expand 6 (by decide)) (negSubst_ramanujanPhi_eq_prod R)
    have heod6 := congrArg (fun f ↦ f.expand 6 (by decide)) (euler_odd_distinct R)
    rw [map_mul, show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) (by simp)] at hphi
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X] at heod6
    simp only [map_neg, map_pow, PowerSeries.expand_X] at hphi heod6
    rw [hphi, mul_assoc, heod6, mul_one]
    rfl
  -- Step 5: `(x; x)_∞ = (x; x²)_∞ * (x²; x⁴)_∞ * (x⁴; x⁴)_∞`
  have heuler_split : eulerProd R =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 := by
    have h1 := eulerProd_split_even_odd R
    have h2 := congrArg (fun f ↦ f.expand 2 (by decide)) (eulerProd_split_even_odd R)
    rw [show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl,
      show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl,
      map_mul, expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) (by simp)] at h2
    simp only [map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h2
    rw [h1, show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl, h2]
    unfold eulerProdPow
    ring
  -- Multiply both sides by `(-x²; x²)_∞` (a unit)
  have hu : IsUnit (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2)) :=
    isUnit_qPochhammerInf (by simp)
  apply hu.mul_right_cancel
  rw [hf13, heuler_split]
  have hf24 : fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) * eulerProdPow R 6 := by
    unfold fTheta
    rw [show (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 4 = X ^ 6 by ring]
    rfl
  rw [hf24]
  calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 *
        (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
          eulerProdPow R 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2)
      = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 *
          (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2)) *
          (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
            eulerProdPow R 6) := by ring
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 *
          (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
            ((negSubst R (ramanujanPhi R)).expand 6 (by decide) *
              qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6))) := by rw [heod2, mul_one, hphi6]
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 *
          (negSubst R (ramanujanPhi R)).expand 6 (by decide) *
          (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
            qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6)) := by ring
    _ = _ := by rw [← hneg2]

/-- Core identity over `ℤ`: `f(-x) * p33Series2 ℤ = φ(-x⁶)`, proved by specializing
`LN_p033_qs_01` at `a = i ∈ ℤ[i]` (`GaussianInt`). -/
private theorem eulerProd_mul_p33Series2_int :
    eulerProd ℤ * p33Series2 ℤ = (negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide) := by
  let giUnit : GaussianIntˣ :=
    { val := ⟨0, 1⟩
      inv := ⟨0, -1⟩
      val_inv := by ext <;> decide
      inv_val := by ext <;> decide }
  have h1 := eulerProdPow2_mul_p33Series1 GaussianInt giUnit
  -- LHS of `h1` equals `(eulerProd ℤ * p33Series2 ℤ).expand 2` mapped to `GaussianInt`
  let ι : ℤ →+* GaussianInt := Int.castRingHom GaussianInt
  have hι_inj : Function.Injective ι := by
    intro a b h
    have hre := congrArg Zsqrtd.re h
    simpa [ι] using hre
  have hLHS : eulerProdPow GaussianInt 2 * p33Series1 GaussianInt giUnit =
      (PowerSeries.map ι (eulerProd ℤ * p33Series2 ℤ)).expand 2 (by decide) := by
    rw [map_mul, map_eulerProd, map_p33Series2, map_mul]
    congr 1
    · rw [eulerProdPow_eq_expand GaussianInt (by decide)]
    · have hord : ∀ n d, d < n →
          ((X : GaussianInt⟦X⟧) ^ (n * n) * qPochhammer (-X : GaussianInt⟦X⟧) (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer (X : GaussianInt⟦X⟧) X (2 * n)) 1).coeff d = 0 := by
        intro n d hd
        rw [show (X : GaussianInt⟦X⟧) ^ (n * n) * qPochhammer (-X : GaussianInt⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (X : GaussianInt⟦X⟧) X (2 * n)) 1 =
            (qPochhammer (-X : GaussianInt⟦X⟧) (X ^ 2) n *
              PowerSeries.invOfUnit (qPochhammer (X : GaussianInt⟦X⟧) X (2 * n)) 1) *
              (X : GaussianInt⟦X⟧) ^ (n * n) by ring]
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
      rw [p33Series2, expand_psSum (by decide) hord, p33Series1]
      refine psSum_congr fun n ↦ ?_
      have hcc : (qPochhammer (X : GaussianInt⟦X⟧) X (2 * n)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (2 * n)
      rw [map_mul, map_mul, map_pow, PowerSeries.expand_X, expand_qPochhammer (by decide),
        expand_invOfUnit_of_eq_one (by decide) hcc, expand_qPochhammer (by decide)]
      simp only [map_neg, map_pow, PowerSeries.expand_X]
      rw [← pow_mul, show 2 * (n * n) = 2 * n * n by ring,
        show ((X : GaussianInt⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring]
      -- Show `(-i X; X^2)_n * (i X; X^2)_n = (-X^2; X^4)_n`
      have hpoch : qPochhammer (-(PowerSeries.C (giUnit : GaussianInt) * (X : GaussianInt⟦X⟧))) (X ^ 2) n *
          qPochhammer (-(PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) * (X : GaussianInt⟦X⟧))) (X ^ 2) n =
          qPochhammer (-((X : GaussianInt⟦X⟧) ^ 2)) (X ^ 4) n := by
        unfold qPochhammer
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hi2 : (PowerSeries.C (giUnit : GaussianInt) : GaussianInt⟦X⟧) *
            PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        have hiadd : (PowerSeries.C (giUnit : GaussianInt) : GaussianInt⟦X⟧) +
            PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) = 0 := by
          rw [← map_add]
          have h0 : (giUnit : GaussianInt) + ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) = 0 := by
            ext <;> decide
          rw [h0, map_zero]
        have hX4 : (X : GaussianInt⟦X⟧) ^ 2 * ((X : GaussianInt⟦X⟧) ^ 4) ^ k =
            ((X : GaussianInt⟦X⟧) * ((X : GaussianInt⟦X⟧) ^ 2) ^ k) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
          ring
        calc (1 - -(PowerSeries.C (giUnit : GaussianInt) * X) * (X ^ 2) ^ k) *
              (1 - -(PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) * X) * (X ^ 2) ^ k)
            = 1 + (PowerSeries.C (giUnit : GaussianInt) + PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt)) *
                (X * (X ^ 2) ^ k) +
                (PowerSeries.C (giUnit : GaussianInt) * PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt)) *
                (X * (X ^ 2) ^ k) ^ 2 := by ring
          _ = 1 - -((X : GaussianInt⟦X⟧) ^ 2) * ((X : GaussianInt⟦X⟧) ^ 4) ^ k := by
                rw [hiadd, hi2, zero_mul, add_zero, one_mul, neg_mul, sub_neg_eq_add, hX4]
      linear_combination (X : GaussianInt⟦X⟧) ^ (2 * n * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : GaussianInt⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1 * hpoch
  -- RHS of `h1` equals `((negSubst ℤ (ramanujanPhi ℤ)).expand 6).expand 2` mapped to `GaussianInt`
  have hRHS : fTheta (PowerSeries.C (giUnit : GaussianInt) * (X : GaussianInt⟦X⟧) ^ 3)
        (PowerSeries.C ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) * (X : GaussianInt⟦X⟧) ^ 3) =
      (PowerSeries.map ι ((negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide))).expand 2 (by decide) := by
    rw [fTheta_param_cube GaussianInt giUnit]
    have hpow_gi : ∀ r : ℕ,
        (giUnit : GaussianInt) ^ r + ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) ^ r =
          if Even r then (2 * (-1 : ℤ) ^ (r / 2) : ℤ) else 0 := by
      intro r
      have hsq1 : (giUnit : GaussianInt) ^ 2 = -1 := by ext <;> decide
      have hsq2 : ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) ^ 2 = -1 := by ext <;> decide
      have hadd0 : (giUnit : GaussianInt) + ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt) = 0 := by
        ext <;> decide
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hev : Even (t + t) := ⟨t, rfl⟩
        rw [ite_eq_left hev, show (t + t) / 2 = t by omega, show t + t = 2 * t by omega,
          pow_mul, pow_mul, hsq1, hsq2]
        push_cast; ring
      · have hnev : ¬ Even (2 * t + 1) := by intro ⟨s, hs⟩; omega
        rw [ite_eq_right hnev, pow_succ, pow_succ, pow_mul, pow_mul, hsq1, hsq2]
        calc (-1 : GaussianInt) ^ t * (giUnit : GaussianInt) +
              (-1 : GaussianInt) ^ t * ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt)
            = (-1 : GaussianInt) ^ t *
                ((giUnit : GaussianInt) + ((giUnit⁻¹ : GaussianIntˣ) : GaussianInt)) := by ring
          _ = 0 := by rw [hadd0, mul_zero]
    refine PowerSeries.ext fun d ↦ ?_
    rw [coeff_psSum, map_sum]
    by_cases h12 : 12 ∣ d
    · obtain ⟨m, rfl⟩ := h12
      have h2 : 12 * m = 2 * (6 * m) := by ring
      rw [h2, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul,
        coeff_negSubst, coeff_ramanujanPhi]
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · rw [ite_eq_right hm0]
        by_cases hsq : IsSquare m
        · obtain ⟨k, rfl⟩ := hsq
          have hk0 : k ≠ 0 := fun h ↦ hm0 (by simp [h])
          rw [ite_eq_left ⟨k, rfl⟩]
          rw [Finset.sum_eq_single (2 * k)]
          · rw [ite_eq_right (by omega), ← map_add, hpow_gi (2 * k),
              ite_eq_left ⟨k, by omega⟩, show 2 * k / 2 = k by omega, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_X_pow, ite_eq_left (by ring), mul_one]
            have hsign : (-1 : ℤ) ^ (k * k) = (-1 : ℤ) ^ k := by
              have h2k : 2 ∣ k * (k - 1) := by
                cases k with | zero => simp | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
              obtain ⟨s, hs⟩ := h2k
              have hkk : k * k = k + 2 * s := by
                cases k with | zero => omega | succ t => simp at hs; nlinarith
              rw [hkk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
            rw [hsign]; simp [ι]; ring
          · intro r _ hne
            by_cases hr0 : r = 0
            · subst hr0; rw [ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right (by omega)]
            · rw [ite_eq_right hr0, ← map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
                ite_eq_right (by intro heq; apply hne; nlinarith), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
        · rw [ite_eq_right hsq, mul_zero, map_zero]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hr0 : r = 0
          · subst hr0; rw [ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right (by omega)]
          · rw [ite_eq_right hr0, ← map_add, hpow_gi r]
            split_ifs with hev
            · obtain ⟨k, rfl⟩ := hev
              rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
                ite_eq_right (by intro heq; exact hsq ⟨k, by nlinarith⟩), mul_zero]
            · simp
    · have hRHS0 : ((PowerSeries.map ι ((negSubst ℤ (ramanujanPhi ℤ)).expand 6 (by decide))).expand 2 (by decide)).coeff d = 0 := by
        by_cases h2 : 2 ∣ d
        · obtain ⟨s, rfl⟩ := h2
          rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map,
            PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ (by intro ⟨t, ht⟩; exact h12 ⟨t, by omega⟩),
            map_zero]
        · exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2
      rw [hRHS0]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr0 : r = 0
      · subst hr0; rw [ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right (by intro h; exact h12 ⟨0, by omega⟩)]
      · rw [ite_eq_right hr0, ← map_add, hpow_gi r]
        split_ifs with hev
        · obtain ⟨k, rfl⟩ := hev
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            ite_eq_right (by intro heq; exact h12 ⟨k * k, by nlinarith⟩), mul_zero]
        · simp
  rw [hLHS, hRHS] at h1
  have h2 := expand_injective (by decide : 2 ≠ 0) h1
  refine PowerSeries.ext fun d ↦ hι_inj ?_
  have hd := congrArg (PowerSeries.coeff d) h2
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd

/-- Cleared-denominator form of `LN_p033_qs_02`:
`f(-x, -x³) * ∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x; x)_{2n} = f(x², x⁴)`. -/
theorem fTheta_neg_one_three_mul_p33Series2 :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3)) * p33Series2 R =
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) := by
  have hlift : eulerProd R * p33Series2 R = (negSubst R (ramanujanPhi R)).expand 6 (by decide) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) eulerProd_mul_p33Series2_int
    rw [map_mul, map_eulerProd, map_p33Series2] at h
    rw [h]
    ext d
    by_cases h6 : 6 ∣ d
    · obtain ⟨m, rfl⟩ := h6
      rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
        coeff_negSubst, coeff_negSubst, map_mul, map_pow, map_neg, map_one,
        ← PowerSeries.coeff_map, map_ramanujanPhi]
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ h6,
        PowerSeries.coeff_expand_of_not_dvd 6 (by decide) _ h6, map_zero]
  apply (isUnit_eulerProd R).mul_left_cancel
  rw [eulerProd_mul_fTheta_two_four R, ← hlift]
  ring

/-- Catalog ID: LN_p033_qs_02 -/
theorem p33_qs_02 :
    p33Series2 R =
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 4) *
        PowerSeries.invOfUnit (fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 3))) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_fTheta_eq_one (by simp) (by simp))
    (fTheta_neg_one_three_mul_p33Series2 R)

end Entry2P33

/-! ### Section 4: Third Entry (`LN_p033_qs_03`) via `a = -1` Specialization -/

section Entry3P33

variable (R : Type*) [CommRing R]

/-- The LHS Eulerian series of Book p. 33, Entry 3 (`LN_p033_qs_03`):
`∑_{n ≥ 0} x^{2n²} (x; x²)_n² / (x²; x²)_{2n}`. -/
noncomputable def p33Series3 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (2 * n * n) * qPochhammer (X : R⟦X⟧) (X ^ 2) n ^ 2 *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * n)) 1

/-- Product identity: `f(-x³) * (x³; x⁶)_∞ = (x; x²)_∞ * f(x, x²)`, equivalently
`f(-x³, -x³) = (x; x²)_∞ * f(x, x²)`. -/
private theorem fTheta_neg_cube_eq_odd_mul_fTheta_one_two :
    fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 3)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by
  have hneg : qPochhammerInf (-X : R⟦X⟧) X =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 3) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3) := by
    have hm := qPochhammerInf_multisection (a := (-X : R⟦X⟧)) (q := X)
      PowerSeries.constantCoeff_X (m := 3) (by decide)
    rw [hm]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
    rw [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring,
      show (-X : R⟦X⟧) * (X : R⟦X⟧) ^ 2 = -((X : R⟦X⟧) ^ 3) by ring]
  have heod3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3) = 1 := by
    have h := congrArg (fun f ↦ f.expand 3 (by decide)) (euler_odd_distinct R)
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X] at h
    simpa [map_neg, map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] using h
  have hsplit3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) := by
    have h := congrArg (fun f ↦ f.expand 3 (by decide)) (eulerProd_split_even_odd R)
    rw [show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl,
      show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl,
      map_mul, expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) (by simp)] at h
    simpa [map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring] using h
  -- Multiply both sides by `(-x; x)_∞` (a unit)
  apply (isUnit_qPochhammerInf (a := (-X : R⟦X⟧)) (q := X) (by simp)).mul_right_cancel
  unfold fTheta
  rw [show (-((X : R⟦X⟧) ^ 3)) * (-((X : R⟦X⟧) ^ 3)) = X ^ 6 by ring,
    show (X : R⟦X⟧) * (X : R⟦X⟧) ^ 2 = X ^ 3 by ring, neg_neg]
  calc qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) *
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) * qPochhammerInf (-X : R⟦X⟧) X
      = qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6)) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 3)) := by
          rw [hneg]; ring
    _ = qPochhammerInf (-X : R⟦X⟧) (X ^ 3) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 3) *
          qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) := by
          rw [heod3, ← hsplit3, euler_odd_distinct R]
    _ = _ := by ring

/-- Cleared-denominator form of `LN_p033_qs_03`:
`ψ(x) * ∑_{n ≥ 0} x^{2n²} (x; x²)_n² / (x²; x²)_{2n} = f(x, x²)`. -/
theorem ramanujanPsi_mul_p33Series3 :
    ramanujanPsi R * p33Series3 R = fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by
  have h1 := eulerProdPow2_mul_p33Series1 R (-1 : Rˣ)
  have hser : p33Series1 R (-1 : Rˣ) = p33Series3 R := by
    unfold p33Series1 p33Series3
    refine psSum_congr fun n ↦ ?_
    simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, map_neg, map_one, neg_one_mul,
      neg_neg]
    ring
  rw [hser] at h1
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, map_neg, map_one, neg_one_mul] at h1
  apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) PowerSeries.constantCoeff_X).mul_left_cancel
  calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (ramanujanPsi R * p33Series3 R)
      = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R) * p33Series3 R := by ring
    _ = eulerProdPow R 2 * p33Series3 R := by rw [ramanujanPsi_mul_qPochhammerInf]
    _ = fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 3)) := h1
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) :=
          fTheta_neg_cube_eq_odd_mul_fTheta_one_two R

/-- Catalog ID: LN_p033_qs_03 -/
theorem p33_qs_03 :
    p33Series3 R =
      fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (ramanujanPsi R) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_ramanujanPsi R) (ramanujanPsi_mul_p33Series3 R)

end Entry3P33

/-! ### Section 5: Fourth Entry (`LN_p033_qs_04`) via 1-Parameter Bailey Chain -/

section Entry4P33

variable (R : Type*) [CommRing R]

/-- The LHS Eulerian series of Book p. 33, Entry 6 (`LN_p033_qs_04`):
`∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x⁴; x⁴)_n`. -/
noncomputable def p33Series4 : R⟦X⟧ :=
  psSum fun n ↦
    (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Slater's Bailey pair `C(1)` at base `X²`:
`α_0 = 1`, `α_r = 2 (-1)^r X^{2r²}` for `r ≥ 1`, and `β_n = 1 / (X⁴; X⁴)_n`.
Derived directly from `unitBaileyPair` expanded to `X²` via `bailey_lemma_one_param`
with `ρ = -1, c = -X²`. -/
private theorem slaterPairC1_sq :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ if r = 0 then (1 : R⟦X⟧) else 2 * (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r))
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  -- Step 1: Expand `unitBaileyPair R` to base `X^2`
  have hunit2 : IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (unitBaileyAlpha R r).expand 2 (by decide))
      (unitBaileyBeta R) := by
    intro n
    have h := congrArg (fun f ↦ f.expand 2 (by decide)) (unitBaileyPair R n)
    have hbeta : (unitBaileyBeta R n).expand 2 (by decide) = unitBaileyBeta R n := by
      cases n <;> simp [unitBaileyBeta]
    rw [hbeta, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcc : (qPochhammer (X : R⟦X⟧) X (n - r) *
        qPochhammer (1 * (X : R⟦X⟧)) X (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
    rw [map_mul, expand_invOfUnit_of_eq_one (by decide) hcc, map_mul,
      expand_qPochhammer (by decide), expand_qPochhammer (by decide)]
    simp [PowerSeries.expand_X]
  -- Step 2: Apply `bailey_lemma_one_param` with `ρ = -1, c = -X^2`
  have h1 := bailey_lemma_one_param (a := (1 : R⟦X⟧)) (ρ := (-1 : R⟦X⟧))
    (c := -((X : R⟦X⟧) ^ 2)) (q := (X : R⟦X⟧) ^ 2) (by simp) hQ (by ring) hunit2
  -- Simplify α' and β'
  have hα : ∀ r, qPochhammer (-1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2) r *
        (-(-((X : R⟦X⟧) ^ 2))) ^ r * ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) r) 1 *
        (unitBaileyAlpha R r).expand 2 (by decide) =
      if r = 0 then (1 : R⟦X⟧) else 2 * (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r) := by
    intro r
    cases r with
    | zero => simp [unitBaileyAlpha, invOfUnit_one_eq_one]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), neg_neg]
      have hpoch_num : qPochhammer (-1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2) (m + 1) =
          2 * qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) m := by
        rw [qPochhammer_succ', neg_one_mul]
        norm_num
      have hpoch_den : qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) (m + 1) =
          qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) m * (1 + (X : R⟦X⟧) ^ (2 * (m + 1))) := by
        rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add,
          show 2 + 2 * m = 2 * (m + 1) by ring]
      have hunit_α : (unitBaileyAlpha R (m + 1)).expand 2 (by decide) =
          (-1 : R⟦X⟧) ^ (m + 1) * ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2) *
            (1 + (X : R⟦X⟧) ^ (2 * (m + 1))) := by
        simp only [unitBaileyAlpha, map_mul, map_add, map_neg, map_one, map_pow,
          PowerSeries.expand_X]
        rw [← pow_mul, ← pow_mul]
      have hcc_den : (qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) (m + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one (by simp) (m + 1)
      have hinv := mul_invOfUnit_of_eq_one hcc_den
      have hexp : 2 * (m + 1) + 2 * ((m + 1) * m / 2) + 2 * ((m + 1) * m / 2) =
          2 * (m + 1) * (m + 1) := by
        have h2 := two_mul_triPred (m + 1)
        simp only [Nat.add_sub_cancel] at h2
        nlinarith
      rw [hpoch_num, hunit_α, Nat.add_sub_cancel]
      calc 2 * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m * ((X : R⟦X⟧) ^ 2) ^ (m + 1) *
            ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2) *
            PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1 *
            ((-1 : R⟦X⟧) ^ (m + 1) * ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2) *
              (1 + (X : R⟦X⟧) ^ (2 * (m + 1))))
          = 2 * (-1 : R⟦X⟧) ^ (m + 1) *
              (((X : R⟦X⟧) ^ 2) ^ (m + 1) * ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2) *
                ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2)) *
              ((qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m * (1 + (X : R⟦X⟧) ^ (2 * (m + 1)))) *
                PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1) := by ring
        _ = 2 * (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (2 * (m + 1) * (m + 1)) := by
              rw [← hpoch_den, hinv, mul_one, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, hexp]
  have hβ : ∀ n, PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) ((X : R⟦X⟧) ^ 2) n) 1 *
        ∑ k ∈ Finset.range (n + 1),
          qPochhammer (-1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2) k * (-(-((X : R⟦X⟧) ^ 2))) ^ k *
            ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) (n - k)) 1 *
            unitBaileyBeta R k =
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
    intro n
    rw [Finset.sum_eq_single 0]
    · simp only [qPochhammer_zero, pow_zero, zero_mul, Nat.zero_div, mul_one, one_mul,
        Nat.sub_zero, unitBaileyBeta]
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp) n)
        (constantCoeff_qPochhammer_eq_one hQ n)]
      congr 1
      unfold qPochhammer
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h4 : (X : R⟦X⟧) ^ 4 * ((X : R⟦X⟧) ^ 4) ^ k = ((X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 2) ^ k) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
        ring
      rw [h4]; ring
    · intro k _ hk0
      cases k with | zero => exact absurd rfl hk0 | succ m => simp [unitBaileyBeta]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  intro n
  dsimp only
  have h1n := h1 n
  dsimp only at h1n
  rw [← hβ n, h1n]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [hα r]

/-- Cleared-denominator form of `LN_p033_qs_04`:
`f(-x⁴) * ∑_{n ≥ 0} x^{n²} (-x; x²)_n / (x⁴; x⁴)_n = f(x, x²)`. -/
theorem eulerProdPow4_mul_p33Series4 :
    eulerProdPow R 4 * p33Series4 R = fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by
  have hQ : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim := bailey_pair_limit_one_param (a := (1 : R⟦X⟧)) (ρ := (-X : R⟦X⟧))
    (c := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (by simp) hQ (by ring) (slaterPairC1_sq R)
  rw [one_mul, show qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = eulerProdPow R 2 from rfl] at hlim
  -- Simplify LHS sum to `p33Series4 R`
  have hL : psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (-(-X : R⟦X⟧)) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) =
      p33Series4 R := by
    unfold p33Series4
    refine psSum_congr fun k ↦ ?_
    rw [neg_neg, ← pow_mul, two_mul_triPred]
    have hkk : k + k * (k - 1) = k * k := by
      cases k with | zero => simp | succ t => simp; ring
    calc qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (X : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1
        = ((X : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1))) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1 := by ring
      _ = _ := by rw [← pow_add, hkk]
  -- Simplify RHS sum to `f(-x³, -x³)`
  have hR : psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (-(-X : R⟦X⟧)) ^ r *
        ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) r) 1 *
        (if r = 0 then (1 : R⟦X⟧) else 2 * (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r))) =
      fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 3)) := by
    have hft := fTheta_param_cube R (-1 : Rˣ)
    simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, map_neg, map_one, neg_one_mul] at hft
    rw [hft]
    refine psSum_congr fun r ↦ ?_
    have hcc : (qPochhammer (-X : R⟦X⟧) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) r
    have hinv := mul_invOfUnit_of_eq_one hcc
    have hcancel : qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (-(-X : R⟦X⟧)) ^ r *
        ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) r) 1 = (X : R⟦X⟧) ^ (r * r) := by
      rw [neg_neg, ← pow_mul, two_mul_triPred]
      have hrr : r + r * (r - 1) = r * r := by
        cases r with | zero => simp | succ t => simp; ring
      calc qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1)) *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) r) 1
          = (qPochhammer (-X : R⟦X⟧) (X ^ 2) r *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) r) 1) *
              ((X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * (r - 1))) := by ring
        _ = (X : R⟦X⟧) ^ (r * r) := by rw [hinv, one_mul, ← pow_add, hrr]
    rw [hcancel]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [ite_eq_right hr0, ite_eq_right hr0]
      have hCneg : PowerSeries.C ((-1 : R) ^ r) = (-1 : R⟦X⟧) ^ r := by simp
      rw [hCneg]
      calc (X : R⟦X⟧) ^ (r * r) * (2 * (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r))
          = ((-1 : R⟦X⟧) ^ r + (-1 : R⟦X⟧) ^ r) *
              ((X : R⟦X⟧) ^ (r * r) * (X : R⟦X⟧) ^ (2 * r * r)) := by ring
        _ = _ := by rw [← pow_add, show r * r + 2 * r * r = 3 * (r * r) by ring]
  rw [hL, hR] at hlim
  -- Multiply both sides of `hlim` by `(-x²; x²)_∞`:
  -- `(x²; x²)_∞ * (-x²; x²)_∞ = (x⁴; x⁴)_∞` and `(-x; x²)_∞ * (-x²; x²)_∞ = (-x; x)_∞`,
  -- while `(-x; x)_∞ * f(-x³, -x³) = f(x, x²)`.
  have hprod4 : eulerProdPow R 2 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow R 4 := by
    have h := congrArg (fun f ↦ f.expand 2 (by decide)) (eulerProd_mul_neg R)
    rw [show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl,
      show eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) from rfl,
      map_mul, expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      expand_qPochhammerInf (by decide) (by simp)] at h
    simpa [map_neg, map_pow, PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
      eulerProdPow] using h
  have hneg_split : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) =
      qPochhammerInf (-X : R⟦X⟧) X := by
    have hm := qPochhammerInf_multisection (a := (-X : R⟦X⟧)) (q := X)
      PowerSeries.constantCoeff_X (m := 2) (by decide)
    rw [hm]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
    rw [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by ring]
  calc eulerProdPow R 4 * p33Series4 R
      = qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) * (eulerProdPow R 2 * p33Series4 R) := by
          rw [← hprod4]; ring
    _ = qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
          (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 3))) := by
          rw [hlim]
    _ = qPochhammerInf (-X : R⟦X⟧) X *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2)) := by
          rw [fTheta_neg_cube_eq_odd_mul_fTheta_one_two, ← hneg_split]; ring
    _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) *
          fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by ring
    _ = fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) := by rw [euler_odd_distinct R, one_mul]

/-- Catalog ID: LN_p033_qs_04 -/
theorem p33_qs_04 :
    p33Series4 R =
      fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) * PowerSeries.invOfUnit (eulerProdPow R 4) 1 :=
  eq_mul_invOfUnit_of_mul_eq (constantCoeff_eulerProdPow R (by decide))
    (eulerProdPow4_mul_p33Series4 R)

end Entry4P33

end LostNotebook.Wave3.SlaterP33
