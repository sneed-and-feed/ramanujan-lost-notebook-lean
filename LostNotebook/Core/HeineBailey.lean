/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core

/-!
# Basic Hypergeometric Series, Rogers–Fine Identity, Heine's Transformations, and Bailey's Lemma

This module provides the core q-hypergeometric and Bailey-chain engine over `R⟦X⟧` for any
commutative ring `R`, without requiring field division or analytic convergence hypotheses.

## Main definitions
* `LostNotebook.psSum f`: coefficient-stabilizing formal infinite sum `∑_{n ≥ 0} f n` in `R⟦X⟧`.
* `LostNotebook.qBinomSeries a q z`: formal q-binomial series `∑_{n ≥ 0} (a; q)_n / (q; q)_n * z^n`.
* `LostNotebook.basicHypergeom upper lower q z`: general formal basic hypergeometric series `ᵣφₛ`.
* `LostNotebook.qHypergeom₂₁ a b c q z`: Heine's basic hypergeometric series `₂φ₁(a, b; c; q, z)`.
* `LostNotebook.qPochhammerHom x y q n`: homogeneous q-Pochhammer product `∏_{k < n} (x - y q^k)`.
* `LostNotebook.rogersFineLHS`, `LostNotebook.rogersFineRHS`: both sides of the Rogers–Fine identity.
* `LostNotebook.IsBaileyPair a q α β`: Bailey pair predicate relative to `(a, q)`.

## Main results
* `LostNotebook.hasSum_psSum`, `LostNotebook.psSum_swap`: topological convergence & Fubini swap.
* `LostNotebook.qBinom_mul_qPochhammerInf`: formal **q-Binomial Theorem**.
* `LostNotebook.euler_qBinom_zero`, `LostNotebook.euler_qBinom_alt`: Euler's two q-exponential
  identities.
* `LostNotebook.heine_transform₁`, `LostNotebook.heine_transform₂`, `LostNotebook.heine_transform₃`:
  **Heine's 1st, 2nd, and 3rd transformations** for `₂φ₁` (plus unit-inverse forms).
* `LostNotebook.rogers_fine_identity`: formal **Rogers–Fine identity**.
* `LostNotebook.qChuVandermonde`, `LostNotebook.qPfaffSaalschutz`: finite q-hypergeometric
  summation theorems.
* `LostNotebook.bailey_transform`: **Bailey's transform**.
* `LostNotebook.bailey_lemma_weak`, `LostNotebook.bailey_lemma_one_param`,
  `LostNotebook.bailey_lemma_two_param`: **Bailey's Lemma** (limiting, 1-parameter, and 2-parameter
  forms generating new Bailey pairs).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Unit-Inverse and q-Pochhammer Helpers -/

section Helpers

variable {R S : Type*} [CommRing R] [CommRing S]

lemma isUnit_of_constantCoeff_eq_one {u : R⟦X⟧} (hu : u.constantCoeff = 1) : IsUnit u := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hu]
  exact isUnit_one

lemma invOfUnit_mul_of_eq_one {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    PowerSeries.invOfUnit u 1 * u = 1 :=
  PowerSeries.invOfUnit_mul u 1 (by simp [hu])

lemma mul_invOfUnit_of_eq_one {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    u * PowerSeries.invOfUnit u 1 = 1 :=
  PowerSeries.mul_invOfUnit u 1 (by simp [hu])

lemma invOfUnit_one_eq_one : PowerSeries.invOfUnit (1 : R⟦X⟧) 1 = 1 := by
  have h := invOfUnit_mul_of_eq_one (u := (1 : R⟦X⟧)) (map_one _)
  simpa using h

lemma invOfUnit_mul_invOfUnit {u v : R⟦X⟧} (hu : u.constantCoeff = 1) (hv : v.constantCoeff = 1) :
    PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 =
      PowerSeries.invOfUnit (u * v) 1 := by
  have huv : (u * v).constantCoeff = 1 := by simp [hu, hv]
  apply (isUnit_of_constantCoeff_eq_one huv).mul_right_cancel
  calc PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1 * (u * v)
      = (PowerSeries.invOfUnit u 1 * u) * (PowerSeries.invOfUnit v 1 * v) := by ring
    _ = 1 * 1 := by rw [invOfUnit_mul_of_eq_one hu, invOfUnit_mul_of_eq_one hv]
    _ = 1 := one_mul 1
    _ = PowerSeries.invOfUnit (u * v) 1 * (u * v) := (invOfUnit_mul_of_eq_one huv).symm

lemma map_invOfUnit_of_eq_one (φ : R →+* S) {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by
  have hmu : (PowerSeries.map φ u).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hu, map_one]
  apply (isUnit_of_constantCoeff_eq_one hmu).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hmu]

lemma constantCoeff_qPochhammer_eq_one {a q : R⟦X⟧} (ha : a.constantCoeff = 0) (n : ℕ) :
    (qPochhammer a q n).constantCoeff = 1 := by
  simp [qPochhammer, map_prod, ha]

lemma constantCoeff_qPochhammer_mul_eq_one {a q : R⟦X⟧} (hq : q.constantCoeff = 0) (n : ℕ) :
    (qPochhammer (a * q) q n).constantCoeff = 1 :=
  constantCoeff_qPochhammer_eq_one (by simp [hq]) n

lemma qPochhammerInf_eq_qPochhammer_mul_shift {a q : R⟦X⟧} (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammerInf a q = qPochhammer a q n * qPochhammerInf (a * q ^ n) q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, qPochhammer_succ, mul_assoc]
    congr 1
    rw [qPochhammerInf_shift hq, mul_assoc, pow_succ]

lemma coeff_mul_pow_eq_zero_of_lt {a z : R⟦X⟧} (hz : z.constantCoeff = 0) {n d : ℕ}
    (hd : d < n) : (a * z ^ n).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hle : kl.2 ≤ d := (HasAntidiagonal.mem_antidiagonal.mp hkl) ▸ Nat.le_add_left kl.2 kl.1
  rw [coeff_pow_eq_zero_of_lt hz (lt_of_le_of_lt hle hd), mul_zero]

lemma coeff_pow_mul_pow_eq_zero_of_lt {z w : R⟦X⟧} (hz : z.constantCoeff = 0)
    (hw : w.constantCoeff = 0) {m n d : ℕ} (hd : d < m + n) :
    (z ^ m * w ^ n).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
  rcases lt_or_ge kl.1 m with h1 | h1
  · rw [coeff_pow_eq_zero_of_lt hz h1, zero_mul]
  · have h2 : kl.2 < n := by omega
    rw [coeff_pow_eq_zero_of_lt hw h2, mul_zero]

lemma coeff_mul_eq_zero_of_right_forall_le {f g : R⟦X⟧} {d : ℕ}
    (hg : ∀ j ≤ d, g.coeff j = 0) : (f * g).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hle : kl.2 ≤ d := (HasAntidiagonal.mem_antidiagonal.mp hkl) ▸ Nat.le_add_left kl.2 kl.1
  rw [hg kl.2 hle, mul_zero]

end Helpers

/-! ### Coefficient-Stabilizing Formal Infinite Sums (`psSum`) -/

section FormalSums

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Formal infinite sum `∑_{n ≥ 0} f n` in `R⟦X⟧`, defined coefficientwise by truncation at
`d + 1`. Exact whenever `(f n).coeff d = 0` for all `d < n`. -/
noncomputable def psSum (f : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (∑ n ∈ Finset.range (d + 1), f n).coeff d

@[simp]
theorem coeff_psSum (f : ℕ → R⟦X⟧) (d : ℕ) :
    (psSum f).coeff d = (∑ n ∈ Finset.range (d + 1), f n).coeff d :=
  PowerSeries.coeff_mk d _

/-- Finite truncation lemma: for any `N > d`, `psSum f` and `∑ n < N, f n` agree at degree `d`. -/
theorem coeff_psSum_eq_sum {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0)
    {d N : ℕ} (hN : d < N) :
    (psSum f).coeff d = (∑ n ∈ Finset.range N, f n).coeff d := by
  rw [coeff_psSum, map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_mono hN) fun n _ hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact hf n d hn

/-- Topological convergence of `psSum f` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_psSum [TopologicalSpace R] {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    HasSum f (psSum f) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (d + 1)) fun s hs ↦ ?_
  rw [coeff_psSum, map_sum, map_sum]
  symm
  refine Finset.sum_subset hs fun n _ hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact hf n d hn

theorem psSum_congr {f g : ℕ → R⟦X⟧} (h : ∀ n, f n = g n) : psSum f = psSum g := by
  ext d
  simp [coeff_psSum, h]

theorem psSum_add (f g : ℕ → R⟦X⟧) : psSum (fun n ↦ f n + g n) = psSum f + psSum g := by
  ext d
  simp [coeff_psSum, Finset.sum_add_distrib]

theorem psSum_sub (f g : ℕ → R⟦X⟧) : psSum (fun n ↦ f n - g n) = psSum f - psSum g := by
  ext d
  simp [coeff_psSum, Finset.sum_sub_distrib]

theorem psSum_neg (f : ℕ → R⟦X⟧) : psSum (fun n ↦ -f n) = -psSum f := by
  ext d
  simp [coeff_psSum]

theorem psSum_mul_left (c : R⟦X⟧) {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum (fun n ↦ c * f n) = c * psSum f := by
  ext d
  rw [coeff_psSum, ← Finset.mul_sum]
  refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ ?_
  exact (coeff_psSum_eq_sum hf (by omega)).symm

theorem psSum_mul_right {f : ℕ → R⟦X⟧} (c : R⟦X⟧) (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum (fun n ↦ f n * c) = psSum f * c := by
  simpa [mul_comm] using psSum_mul_left c hf

theorem psSum_succ {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = f 0 + psSum (fun n ↦ f (n + 1)) := by
  ext d
  rw [map_add, coeff_psSum_eq_sum hf (N := d + 2) (by omega), coeff_psSum,
    Finset.sum_range_succ', map_add, add_comm]

theorem map_psSum (φ : R →+* S) (f : ℕ → R⟦X⟧) :
    PowerSeries.map φ (psSum f) = psSum (fun n ↦ PowerSeries.map φ (f n)) := by
  ext d
  rw [PowerSeries.coeff_map, coeff_psSum, coeff_psSum, ← PowerSeries.coeff_map, map_sum]

/-- **Formal Fubini / Double-Sum Interchange**:
Iterated `psSum` commutes coefficientwise. -/
theorem psSum_swap (F : ℕ → ℕ → R⟦X⟧) :
    psSum (fun m ↦ psSum (fun n ↦ F m n)) = psSum (fun n ↦ psSum (fun m ↦ F m n)) := by
  ext d
  simp only [coeff_psSum, map_sum]
  exact Finset.sum_comm

end FormalSums

/-! ### Formal q-Binomial Theorem and Euler's q-Exponential Identities -/

section QBinomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `n`-th term `(a; q)_n / (q; q)_n * z^n` of the q-binomial series. -/
noncomputable def qBinomTerm (a q z : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n

/-- The formal q-binomial series `∑_{n ≥ 0} (a; q)_n / (q; q)_n * z^n`. -/
noncomputable def qBinomSeries (a q z : R⟦X⟧) : R⟦X⟧ :=
  psSum (qBinomTerm a q z)

lemma coeff_qBinomTerm_eq_zero_of_lt (a q : R⟦X⟧) {z : R⟦X⟧} (hz : z.constantCoeff = 0)
    (n d : ℕ) (hd : d < n) : (qBinomTerm a q z n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt hz hd

lemma map_qBinomSeries (φ : R →+* S) (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0)
    (z : R⟦X⟧) :
    PowerSeries.map φ (qBinomSeries a q z) =
      qBinomSeries (PowerSeries.map φ a) (PowerSeries.map φ q) (PowerSeries.map φ z) := by
  unfold qBinomSeries
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  simp only [qBinomTerm, map_mul, map_pow, map_qPochhammer,
    map_invOfUnit_of_eq_one φ (constantCoeff_qPochhammer_eq_one hq n)]

/-- Functional equation for the formal q-binomial series:
`(1 - z) * qBinomSeries a q z = (1 - a * z) * qBinomSeries a q (q * z)`. -/
theorem qBinomSeries_functional_eq (a : R⟦X⟧) {q z : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    (1 - z) * qBinomSeries a q z = (1 - a * z) * qBinomSeries a q (q * z) := by
  have hqz : (q * z).constantCoeff = 0 := by simp [hq]
  have hf1 : ∀ n d, d < n → (qBinomTerm a q z n).coeff d = 0 :=
    coeff_qBinomTerm_eq_zero_of_lt a q hz
  have hf2 : ∀ n d, d < n → (qBinomTerm a q (q * z) n).coeff d = 0 :=
    coeff_qBinomTerm_eq_zero_of_lt a q hqz
  have hsub : qBinomSeries a q z - qBinomSeries a q (q * z) =
      z * (qBinomSeries a q z - a * qBinomSeries a q (q * z)) := by
    rw [qBinomSeries, qBinomSeries]
    conv_lhs => rw [psSum_succ hf1, psSum_succ hf2]
    have h0 : qBinomTerm a q z 0 = 1 := by simp [qBinomTerm, invOfUnit_one_eq_one]
    have h0' : qBinomTerm a q (q * z) 0 = 1 := by simp [qBinomTerm, invOfUnit_one_eq_one]
    rw [h0, h0', add_sub_add_left_eq_sub, ← psSum_sub, ← psSum_mul_left a hf2,
      ← psSum_sub, ← psSum_mul_left z]
    · refine psSum_congr fun m ↦ ?_
      unfold qBinomTerm
      have hu : IsUnit (qPochhammer q q (m + 1)) :=
        isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hq (m + 1))
      apply hu.mul_right_cancel
      have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (m + 1))
      have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq m)
      have hpoch_q : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have hpoch_a : qPochhammer a q (m + 1) = qPochhammer a q m * (1 - a * q ^ m) :=
        qPochhammer_succ a q m
      calc (qPochhammer a q (m + 1) * PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * z ^ (m + 1) -
            qPochhammer a q (m + 1) * PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * (q * z) ^ (m + 1)) *
            qPochhammer q q (m + 1)
          = qPochhammer a q (m + 1) * (z ^ (m + 1) - (q * z) ^ (m + 1)) *
              (PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * qPochhammer q q (m + 1)) := by ring
        _ = qPochhammer a q m * (1 - a * q ^ m) * (z ^ (m + 1) * (1 - q ^ (m + 1))) := by
              rw [hinv1, mul_one, hpoch_a, mul_pow]; ring
        _ = z * (qPochhammer a q m * z ^ m - a * (qPochhammer a q m * (q * z) ^ m)) *
              (PowerSeries.invOfUnit (qPochhammer q q m) 1 * qPochhammer q q m) *
              (1 - q ^ (m + 1)) := by
              rw [hinv0, mul_one, pow_succ', mul_pow]; ring
        _ = z * (qPochhammer a q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * z ^ m -
              a * (qPochhammer a q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * (q * z) ^ m)) *
              qPochhammer q q (m + 1) := by
              rw [hpoch_q]; ring
    · intro n d hd
      rw [map_sub, hf1 n d hd, zero_sub, neg_eq_zero]
      exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ hf2 n j (by omega)
  calc (1 - z) * qBinomSeries a q z
      = qBinomSeries a q z - z * qBinomSeries a q z := by ring
    _ = qBinomSeries a q (q * z) - z * (a * qBinomSeries a q (q * z)) := by
          linear_combination hsub
    _ = (1 - a * z) * qBinomSeries a q (q * z) := by ring

/-- **Formal q-Binomial Theorem** (denominator-free form over any `CommRing R`):
`(z; q)_∞ * ∑_{n ≥ 0} (a; q)_n / (q; q)_n * z^n = (a z; q)_∞`. -/
theorem qBinom_mul_qPochhammerInf (a : R⟦X⟧) {q z : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qPochhammerInf z q * qBinomSeries a q z = qPochhammerInf (a * z) q := by
  have hiter : ∀ N : ℕ,
      qPochhammer z q N * qBinomSeries a q z =
        qPochhammer (a * z) q N * qBinomSeries a q (q ^ N * z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hqNz : (q ^ N * z).constantCoeff = 0 := by simp [hz]
      have hfe := qBinomSeries_functional_eq a hq hqNz
      calc qPochhammer z q (N + 1) * qBinomSeries a q z
          = (1 - z * q ^ N) * (qPochhammer z q N * qBinomSeries a q z) := by
              rw [qPochhammer_succ]; ring
        _ = qPochhammer (a * z) q N * ((1 - q ^ N * z) * qBinomSeries a q (q ^ N * z)) := by
              rw [ih]; ring
        _ = qPochhammer (a * z) q N *
              ((1 - a * (q ^ N * z)) * qBinomSeries a q (q * (q ^ N * z))) := by
              rw [hfe]
        _ = qPochhammer (a * z) q (N + 1) * qBinomSeries a q (q ^ (N + 1) * z) := by
              have h1 : a * (q ^ N * z) = a * z * q ^ N := by ring
              have h2 : q * (q ^ N * z) = q ^ (N + 1) * z := by rw [pow_succ']; ring
              rw [h1, h2, qPochhammer_succ]; ring
  ext d
  set N := d + 1
  have hNd : d < N := by omega
  have h1 : (qPochhammerInf z q * qBinomSeries a q z).coeff d =
      (qPochhammer z q N * qBinomSeries a q z).coeff d :=
    coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
      (fun _ _ ↦ rfl)
  rw [h1, hiter N]
  have htail : ∀ j ≤ d, (qBinomSeries a q (q ^ N * z)).coeff j = (1 : R⟦X⟧).coeff j := by
    intro j hj
    have hqNz : (q ^ N * z).constantCoeff = 0 := by simp [hz]
    rw [qBinomSeries, psSum_succ (coeff_qBinomTerm_eq_zero_of_lt a q hqNz)]
    have h0 : qBinomTerm a q (q ^ N * z) 0 = 1 := by simp [qBinomTerm, invOfUnit_one_eq_one]
    rw [h0, map_add, coeff_psSum, map_sum]
    have hzero : ∑ n ∈ Finset.range (j + 1), (qBinomTerm a q (q ^ N * z) (n + 1)).coeff j = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      unfold qBinomTerm
      rw [mul_pow, ← pow_mul]
      have hfactor : qPochhammer a q (n + 1) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 *
            (q ^ (N * (n + 1)) * z ^ (n + 1)) =
          (qPochhammer a q (n + 1) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 *
            z ^ (n + 1)) * q ^ (N * (n + 1)) := by ring
      rw [hfactor]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    rw [hzero, add_zero]
  have h2 : (qPochhammer (a * z) q N * qBinomSeries a q (q ^ N * z)).coeff d =
      (qPochhammerInf (a * z) q * 1).coeff d :=
    coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))
      htail
  simpa using h2

/-- Unit-inverse form of the **q-Binomial Theorem**:
`∑_{n ≥ 0} (a; q)_n / (q; q)_n * z^n = (a z; q)_∞ * invOfUnit (z; q)_∞ 1`. -/
theorem qBinom_eq (a : R⟦X⟧) {q z : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qBinomSeries a q z =
      qPochhammerInf (a * z) q * PowerSeries.invOfUnit (qPochhammerInf z q) 1 := by
  have hu : IsUnit (qPochhammerInf z q) := isUnit_qPochhammerInf hz
  apply hu.mul_left_cancel
  rw [qBinom_mul_qPochhammerInf a hq hz]
  calc qPochhammerInf (a * z) q
      = qPochhammerInf (a * z) q * (qPochhammerInf z q * PowerSeries.invOfUnit (qPochhammerInf z q) 1) := by
          rw [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hz), mul_one]
    _ = qPochhammerInf z q * (qPochhammerInf (a * z) q * PowerSeries.invOfUnit (qPochhammerInf z q) 1) := by
          ring

/-- **Euler's 1st q-Exponential Identity**:
`(z; q)_∞ * ∑_{n ≥ 0} z^n / (q; q)_n = 1`. -/
theorem euler_qBinom_zero {q z : R⟦X⟧} (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qPochhammerInf z q *
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n) = 1 := by
  have h := qBinom_mul_qPochhammerInf (0 : R⟦X⟧) hq hz
  have hfun : qBinomSeries (0 : R⟦X⟧) q z =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n) :=
    psSum_congr fun n ↦ by simp [qBinomTerm]
  simpa [hfun] using h

/-- **Euler's 2nd q-Exponential Identity**:
`∑_{n ≥ 0} (-1)^n q^{n(n-1)/2} z^n / (q; q)_n = (z; q)_∞`. -/
theorem euler_qBinom_alt {q z : R⟦X⟧} (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n) =
      qPochhammerInf z q := by
  let E : R⟦X⟧ → R⟦X⟧ := fun w ↦
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer q q n) 1 * w ^ n)
  have hord : ∀ w : R⟦X⟧, w.constantCoeff = 0 →
      ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q n) 1 * w ^ n).coeff d = 0 :=
    fun w hw n d hd ↦ coeff_mul_pow_eq_zero_of_lt hw hd
  have hfe : ∀ w : R⟦X⟧, w.constantCoeff = 0 → E w = (1 - w) * E (q * w) := by
    intro w hw
    have hqw : (q * w).constantCoeff = 0 := by simp [hq]
    have hstep : E w - E (q * w) = -w * E (q * w) := by
      dsimp only [E]
      conv_lhs => rw [psSum_succ (hord w hw), psSum_succ (hord (q * w) hqw)]
      have h0 : (-1 : R⟦X⟧) ^ 0 * q ^ (0 * (0 - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q 0) 1 * w ^ 0 = 1 := by
        simp [invOfUnit_one_eq_one]
      have h0' : (-1 : R⟦X⟧) ^ 0 * q ^ (0 * (0 - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q 0) 1 * (q * w) ^ 0 = 1 := by
        simp [invOfUnit_one_eq_one]
      rw [h0, h0', add_sub_add_left_eq_sub, ← psSum_sub, ← psSum_mul_left (-w) (hord (q * w) hqw)]
      refine psSum_congr fun m ↦ ?_
      have hu : IsUnit (qPochhammer q q (m + 1)) :=
        isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hq (m + 1))
      apply hu.mul_right_cancel
      have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (m + 1))
      have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq m)
      have hpoch_q : qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have hexp : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
        cases m with
        | zero => rfl
        | succ k =>
          simp only [Nat.add_sub_cancel]
          have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          have h2 : 2 ∣ (k + 1) * k := by
            simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
          omega
      calc ((-1 : R⟦X⟧) ^ (m + 1) * q ^ ((m + 1) * (m + 1 - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * w ^ (m + 1) -
            (-1 : R⟦X⟧) ^ (m + 1) * q ^ ((m + 1) * (m + 1 - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * (q * w) ^ (m + 1)) *
            qPochhammer q q (m + 1)
          = (-1 : R⟦X⟧) ^ (m + 1) * q ^ ((m + 1) * (m + 1 - 1) / 2) *
              (w ^ (m + 1) - (q * w) ^ (m + 1)) *
              (PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * qPochhammer q q (m + 1)) := by ring
        _ = (-1 : R⟦X⟧) ^ (m + 1) * q ^ (m * (m - 1) / 2 + m) * w ^ (m + 1) * (1 - q ^ (m + 1)) := by
              rw [hinv1, mul_one, hexp, mul_pow]; ring
        _ = (-w) * ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * (q * w) ^ m) *
              (PowerSeries.invOfUnit (qPochhammer q q m) 1 * qPochhammer q q m) *
              (1 - q ^ (m + 1)) := by
              rw [hinv0, mul_one, pow_add, pow_succ, pow_succ, mul_pow]; ring
        _ = (-w) * ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer q q m) 1 * (q * w) ^ m) *
              qPochhammer q q (m + 1) := by
              rw [hpoch_q]; ring
    linear_combination hstep
  have hiter : ∀ N : ℕ, E z = qPochhammer z q N * E (q ^ N * z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hqNz : (q ^ N * z).constantCoeff = 0 := by simp [hz]
      rw [ih, hfe (q ^ N * z) hqNz, qPochhammer_succ]
      have h1 : q ^ N * z = z * q ^ N := mul_comm _ _
      have h2 : q * (q ^ N * z) = q ^ (N + 1) * z := by rw [pow_succ']; ring
      rw [h1, ← mul_assoc]
      congr 2
      rw [← h1, h2]
  change E z = qPochhammerInf z q
  ext d
  set N := d + 1
  have hNd : d < N := by omega
  rw [hiter N]
  have htail : ∀ j ≤ d, (E (q ^ N * z)).coeff j = (1 : R⟦X⟧).coeff j := by
    intro j hj
    have hqNz : (q ^ N * z).constantCoeff = 0 := by simp [hz]
    dsimp only [E]
    rw [psSum_succ (hord (q ^ N * z) hqNz)]
    have h0 : (-1 : R⟦X⟧) ^ 0 * q ^ (0 * (0 - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer q q 0) 1 * (q ^ N * z) ^ 0 = 1 := by
      simp [invOfUnit_one_eq_one]
    rw [h0, map_add, coeff_psSum, map_sum]
    have hzero : ∑ n ∈ Finset.range (j + 1),
        ((-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * (n + 1 - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * (q ^ N * z) ^ (n + 1)).coeff j = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [mul_pow, ← pow_mul]
      have hfac : (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * (n + 1 - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 *
            (q ^ (N * (n + 1)) * z ^ (n + 1)) =
          ((-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * (n + 1 - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * z ^ (n + 1)) *
            q ^ (N * (n + 1)) := by ring
      rw [hfac]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    rw [hzero, add_zero]
  have h2 : (qPochhammer z q N * E (q ^ N * z)).coeff d = (qPochhammerInf z q * 1).coeff d :=
    coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))
      htail
  simpa using h2

end QBinomial

/-! ### Basic Hypergeometric Series (`basicHypergeom`, `qHypergeom₂₁`) and Heine's Transformations -/

section HeineTransformations

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `n`-th term of the general basic hypergeometric series `ᵣφₛ(upper; lower; q, z)`. -/
noncomputable def basicHypergeomTerm (upper lower : List R⟦X⟧) (q z : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  (upper.map (fun a ↦ qPochhammer a q n)).prod *
    PowerSeries.invOfUnit (qPochhammer q q n * (lower.map (fun b ↦ qPochhammer b q n)).prod) 1 *
    ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2)) ^ (1 + lower.length - upper.length) *
    z ^ n

/-- General formal basic hypergeometric series `ᵣφₛ(upper; lower; q, z)` in `R⟦X⟧`. -/
noncomputable def basicHypergeom (upper lower : List R⟦X⟧) (q z : R⟦X⟧) : R⟦X⟧ :=
  psSum (basicHypergeomTerm upper lower q z)

/-- The `n`-th term `(a; q)_n (b; q)_n / ((q; q)_n (c; q)_n) * z^n` of `₂φ₁(a, b; c; q, z)`. -/
noncomputable def qHypergeom₂₁Term (a b c q z : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer a q n * qPochhammer b q n *
    PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1 * z ^ n

/-- Heine's formal basic hypergeometric series `₂φ₁(a, b; c; q, z)` in `R⟦X⟧`. -/
noncomputable def qHypergeom₂₁ (a b c q z : R⟦X⟧) : R⟦X⟧ :=
  psSum (qHypergeom₂₁Term a b c q z)

lemma basicHypergeom_two_one (a b c q z : R⟦X⟧) :
    basicHypergeom [a, b] [c] q z = qHypergeom₂₁ a b c q z := by
  unfold basicHypergeom qHypergeom₂₁
  refine psSum_congr fun n ↦ ?_
  simp [basicHypergeomTerm, qHypergeom₂₁Term]

lemma coeff_qHypergeom₂₁Term_eq_zero_of_lt (a b c q : R⟦X⟧) {z : R⟦X⟧}
    (hz : z.constantCoeff = 0) (n d : ℕ) (hd : d < n) :
    (qHypergeom₂₁Term a b c q z n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt hz hd

lemma qHypergeom₂₁_comm (a b c q z : R⟦X⟧) :
    qHypergeom₂₁ a b c q z = qHypergeom₂₁ b a c q z := by
  unfold qHypergeom₂₁
  refine psSum_congr fun n ↦ ?_
  unfold qHypergeom₂₁Term
  ring

lemma qHypergeom₂₁_eq_qBinom (a : R⟦X⟧) {c q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hq : q.constantCoeff = 0) (z : R⟦X⟧) :
    qHypergeom₂₁ a c c q z = qBinomSeries a q z := by
  unfold qHypergeom₂₁ qBinomSeries
  refine psSum_congr fun n ↦ ?_
  unfold qHypergeom₂₁Term qBinomTerm
  rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq n)
    (constantCoeff_qPochhammer_eq_one hc n)]
  have h1 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hc n)
  calc qPochhammer a q n * qPochhammer c q n *
        (PowerSeries.invOfUnit (qPochhammer q q n) 1 *
          PowerSeries.invOfUnit (qPochhammer c q n) 1) * z ^ n
      = qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 *
          (qPochhammer c q n * PowerSeries.invOfUnit (qPochhammer c q n) 1) * z ^ n := by ring
    _ = qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n := by
          rw [h1, mul_one]

lemma map_qHypergeom₂₁ (φ : R →+* S) (a b : R⟦X⟧) {c q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hq : q.constantCoeff = 0) (z : R⟦X⟧) :
    PowerSeries.map φ (qHypergeom₂₁ a b c q z) =
      qHypergeom₂₁ (PowerSeries.map φ a) (PowerSeries.map φ b) (PowerSeries.map φ c)
        (PowerSeries.map φ q) (PowerSeries.map φ z) := by
  unfold qHypergeom₂₁
  rw [map_psSum]
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer q q n * qPochhammer c q n).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq n, constantCoeff_qPochhammer_eq_one hc n]
  simp only [qHypergeom₂₁Term, map_mul, map_pow, map_qPochhammer, map_invOfUnit_of_eq_one φ hcc]

/-- **Heine's First Transformation** (division-free over any `CommRing R`, parameterizing `c = b * d`):
`(b d; q)_∞ (z; q)_∞ * ₂φ₁(a, b; b d; q, z) = (b; q)_∞ (a z; q)_∞ * ₂φ₁(d, z; a z; q, b)`. -/
theorem heine_transform₁ (a d : R⟦X⟧) {b q z : R⟦X⟧}
    (hb : b.constantCoeff = 0) (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qPochhammerInf (b * d) q * qPochhammerInf z q * qHypergeom₂₁ a b (b * d) q z =
      qPochhammerInf b q * qPochhammerInf (a * z) q * qHypergeom₂₁ d z (a * z) q b := by
  have hbd : (b * d).constantCoeff = 0 := by simp [hb]
  have haz : (a * z).constantCoeff = 0 := by simp [hz]
  let F : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 *
      qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
      (z ^ n * b ^ m * q ^ (n * m))
  have hF_ord : ∀ n m k, k < n + m → (F n m).coeff k = 0 := by
    intro n m k hk
    dsimp only [F]
    have hre : qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 *
          qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
          (z ^ n * b ^ m * q ^ (n * m)) =
        (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 *
          qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (n * m)) *
          (z ^ n * b ^ m) := by ring
    rw [hre]
    exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
      coeff_pow_mul_pow_eq_zero_of_lt hz hb (by omega)
  have hLHS : qPochhammerInf (b * d) q * qHypergeom₂₁ a b (b * d) q z =
      qPochhammerInf b q * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
    rw [qHypergeom₂₁, ← psSum_mul_left (qPochhammerInf (b * d) q)
      (coeff_qHypergeom₂₁Term_eq_zero_of_lt a b (b * d) q hz)]
    rw [← psSum_mul_left (qPochhammerInf b q)]
    · refine psSum_congr fun n ↦ ?_
      have hbn : (b * q ^ n).constantCoeff = 0 := by simp [hb]
      have hqbin := qBinom_eq d hq hbn
      have hshift_b := qPochhammerInf_eq_qPochhammer_mul_shift (a := b) hq n
      have hshift_bd := qPochhammerInf_eq_qPochhammer_mul_shift (a := b * d) hq n
      have hdbq : d * (b * q ^ n) = b * d * q ^ n := by ring
      rw [hdbq] at hqbin
      have hterm_inner : psSum (fun m ↦ F n m) =
          qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n *
            qBinomSeries d q (b * q ^ n) := by
        rw [qBinomSeries, ← psSum_mul_left _ (coeff_qBinomTerm_eq_zero_of_lt d q hbn)]
        refine psSum_congr fun m ↦ ?_
        dsimp only [F, qBinomTerm]
        rw [mul_pow, ← pow_mul]
        ring
      rw [hterm_inner, hqbin, qHypergeom₂₁Term]
      rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq n)
        (constantCoeff_qPochhammer_eq_one hbd n)]
      have hinv_bd := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hbd n)
      have hinv_bqn := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one (q := q) hbn)
      calc qPochhammerInf (b * d) q *
            (qPochhammer a q n * qPochhammer b q n *
              (PowerSeries.invOfUnit (qPochhammer q q n) 1 *
                PowerSeries.invOfUnit (qPochhammer (b * d) q n) 1) * z ^ n)
          = (qPochhammer (b * d) q n * PowerSeries.invOfUnit (qPochhammer (b * d) q n) 1) *
              qPochhammerInf (b * d * q ^ n) q * qPochhammer b q n *
              (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n) := by
                rw [hshift_bd]; ring
        _ = qPochhammerInf (b * d * q ^ n) q * qPochhammer b q n *
              (qPochhammerInf (b * q ^ n) q * PowerSeries.invOfUnit (qPochhammerInf (b * q ^ n) q) 1) *
              (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n) := by
                rw [hinv_bd, one_mul, hinv_bqn, mul_one]
        _ = (qPochhammer b q n * qPochhammerInf (b * q ^ n) q) *
              (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n *
                (qPochhammerInf (b * d * q ^ n) q *
                  PowerSeries.invOfUnit (qPochhammerInf (b * q ^ n) q) 1)) := by ring
        _ = qPochhammerInf b q *
              (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n *
                (qPochhammerInf (b * d * q ^ n) q *
                  PowerSeries.invOfUnit (qPochhammerInf (b * q ^ n) q) 1)) := by
                rw [← hshift_b]
    · intro n k hk
      rw [coeff_psSum, map_sum]
      exact Finset.sum_eq_zero fun m _ ↦ hF_ord n m k (by omega)
  have hRHS : qPochhammerInf z q * psSum (fun m ↦ psSum (fun n ↦ F n m)) =
      qPochhammerInf (a * z) q * qHypergeom₂₁ d z (a * z) q b := by
    rw [qHypergeom₂₁, ← psSum_mul_left (qPochhammerInf (a * z) q)
      (coeff_qHypergeom₂₁Term_eq_zero_of_lt d z (a * z) q hb)]
    rw [← psSum_mul_left (qPochhammerInf z q)]
    · refine psSum_congr fun m ↦ ?_
      have hzm : (z * q ^ m).constantCoeff = 0 := by simp [hz]
      have hqbin := qBinom_eq a hq hzm
      have hshift_z := qPochhammerInf_eq_qPochhammer_mul_shift (a := z) hq m
      have hshift_az := qPochhammerInf_eq_qPochhammer_mul_shift (a := a * z) hq m
      have hazm : a * (z * q ^ m) = a * z * q ^ m := by ring
      rw [hazm] at hqbin
      have hterm_inner : psSum (fun n ↦ F n m) =
          qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * b ^ m *
            qBinomSeries a q (z * q ^ m) := by
        rw [qBinomSeries, ← psSum_mul_left _ (coeff_qBinomTerm_eq_zero_of_lt a q hzm)]
        refine psSum_congr fun n ↦ ?_
        dsimp only [F, qBinomTerm]
        rw [mul_pow, ← pow_mul, mul_comm m n]
        ring
      rw [hterm_inner, hqbin, qHypergeom₂₁Term]
      rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq m)
        (constantCoeff_qPochhammer_eq_one haz m)]
      have hinv_az := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) haz m)
      have hinv_zqm := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one (q := q) hzm)
      calc qPochhammerInf z q *
            (qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * b ^ m *
              (qPochhammerInf (a * z * q ^ m) q * PowerSeries.invOfUnit (qPochhammerInf (z * q ^ m) q) 1))
          = qPochhammer z q m * (qPochhammerInf (z * q ^ m) q *
              PowerSeries.invOfUnit (qPochhammerInf (z * q ^ m) q) 1) *
              qPochhammerInf (a * z * q ^ m) q *
              (qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * b ^ m) := by
                rw [hshift_z]; ring
        _ = qPochhammer z q m *
              (qPochhammer (a * z) q m * PowerSeries.invOfUnit (qPochhammer (a * z) q m) 1) *
              qPochhammerInf (a * z * q ^ m) q *
              (qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * b ^ m) := by
                rw [hinv_zqm, mul_one, hinv_az, mul_one]
        _ = (qPochhammer (a * z) q m * qPochhammerInf (a * z * q ^ m) q) *
              (qPochhammer d q m * qPochhammer z q m *
                (PowerSeries.invOfUnit (qPochhammer q q m) 1 *
                  PowerSeries.invOfUnit (qPochhammer (a * z) q m) 1) * b ^ m) := by ring
        _ = qPochhammerInf (a * z) q *
              (qPochhammer d q m * qPochhammer z q m *
                (PowerSeries.invOfUnit (qPochhammer q q m) 1 *
                  PowerSeries.invOfUnit (qPochhammer (a * z) q m) 1) * b ^ m) := by
                rw [← hshift_az]
    · intro m k hk
      rw [coeff_psSum, map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_ord n m k (by omega)
  calc qPochhammerInf (b * d) q * qPochhammerInf z q * qHypergeom₂₁ a b (b * d) q z
      = qPochhammerInf z q * (qPochhammerInf (b * d) q * qHypergeom₂₁ a b (b * d) q z) := by ring
    _ = qPochhammerInf b q * (qPochhammerInf z q * psSum (fun n ↦ psSum (fun m ↦ F n m))) := by
          rw [hLHS]; ring
    _ = qPochhammerInf b q * (qPochhammerInf z q * psSum (fun m ↦ psSum (fun n ↦ F n m))) := by
          rw [psSum_swap]
    _ = qPochhammerInf b q * qPochhammerInf (a * z) q * qHypergeom₂₁ d z (a * z) q b := by
          rw [hRHS]; ring

/-- Unit-inverse form of **Heine's First Transformation**. -/
theorem heine_transform₁_eq (a d : R⟦X⟧) {b q z : R⟦X⟧}
    (hb : b.constantCoeff = 0) (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qHypergeom₂₁ a b (b * d) q z =
      qPochhammerInf b q * qPochhammerInf (a * z) q *
        PowerSeries.invOfUnit (qPochhammerInf (b * d) q * qPochhammerInf z q) 1 *
        qHypergeom₂₁ d z (a * z) q b := by
  have hbd : (b * d).constantCoeff = 0 := by simp [hb]
  have hcc : (qPochhammerInf (b * d) q * qPochhammerInf z q).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammerInf_eq_one hbd, constantCoeff_qPochhammerInf_eq_one hz]
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [heine_transform₁ a d hb hq hz]
  calc qPochhammerInf b q * qPochhammerInf (a * z) q * qHypergeom₂₁ d z (a * z) q b
      = (qPochhammerInf (b * d) q * qPochhammerInf z q *
          PowerSeries.invOfUnit (qPochhammerInf (b * d) q * qPochhammerInf z q) 1) *
          (qPochhammerInf b q * qPochhammerInf (a * z) q * qHypergeom₂₁ d z (a * z) q b) := by
            rw [mul_invOfUnit_of_eq_one hcc, one_mul]
    _ = _ := by ring

/-- **Heine's Second Transformation** (obtained by chaining Heine's 1st transformation twice):
`(b d; q)_∞ (z; q)_∞ * ₂φ₁(d u, b; b d; q, z) = (d; q)_∞ (b z; q)_∞ * ₂φ₁(u z, b; b z; q, d)`. -/
theorem heine_transform₂ (u : R⟦X⟧) {b d q z : R⟦X⟧}
    (hb : b.constantCoeff = 0) (hd : d.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qPochhammerInf (b * d) q * qPochhammerInf z q * qHypergeom₂₁ (d * u) b (b * d) q z =
      qPochhammerInf d q * qPochhammerInf (b * z) q * qHypergeom₂₁ (u * z) b (b * z) q d := by
  have h1 := heine_transform₁ (d * u) d hb hq hz
  have h2 := heine_transform₁ z (u * z) hd hq hb
  have hmul1 : d * u * z = d * (u * z) := by ring
  have hmul2 : z * b = b * z := mul_comm z b
  rw [hmul1] at h1
  rw [hmul2] at h2
  calc qPochhammerInf (b * d) q * qPochhammerInf z q * qHypergeom₂₁ (d * u) b (b * d) q z
      = qPochhammerInf b q * qPochhammerInf (d * (u * z)) q *
          qHypergeom₂₁ d z (d * (u * z)) q b := h1
    _ = qPochhammerInf (d * (u * z)) q * qPochhammerInf b q *
          qHypergeom₂₁ z d (d * (u * z)) q b := by rw [qHypergeom₂₁_comm]; ring
    _ = qPochhammerInf d q * qPochhammerInf (b * z) q * qHypergeom₂₁ (u * z) b (b * z) q d := h2

/-- **Heine's Third Transformation** (Euler's q-transformation, chained from Heine's 2nd):
`(z; q)_∞ * ₂φ₁(d u, u v; u v d; q, z) = (u z; q)_∞ * ₂φ₁(v, d; u v d; q, u z)`. -/
theorem heine_transform₃ {u v d q z : R⟦X⟧}
    (huv : (u * v).constantCoeff = 0) (hd : d.constantCoeff = 0)
    (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qPochhammerInf z q * qHypergeom₂₁ (d * u) (u * v) (u * v * d) q z =
      qPochhammerInf (u * z) q * qHypergeom₂₁ v d (u * v * d) q (u * z) := by
  have huz : (u * z).constantCoeff = 0 := by simp [hz]
  have huvd : (u * v * d).constantCoeff = 0 := by simp [hd]
  have h2 := heine_transform₂ u huv hd hq hz
  have h3 := heine_transform₁ (u * v) v huz hq hd
  have hmul1 : u * v * z = u * z * v := by ring
  have hmul2 : u * v * d = u * v * d := rfl
  rw [hmul1] at h2
  have hchain : qPochhammerInf (u * v * d) q *
      (qPochhammerInf z q * qHypergeom₂₁ (d * u) (u * v) (u * v * d) q z) =
      qPochhammerInf (u * v * d) q *
      (qPochhammerInf (u * z) q * qHypergeom₂₁ v d (u * v * d) q (u * z)) := by
    calc qPochhammerInf (u * v * d) q *
          (qPochhammerInf z q * qHypergeom₂₁ (d * u) (u * v) (u * v * d) q z)
        = qPochhammerInf (u * v * d) q * qPochhammerInf z q *
            qHypergeom₂₁ (d * u) (u * v) (u * v * d) q z := by ring
      _ = qPochhammerInf d q * qPochhammerInf (u * z * v) q *
            qHypergeom₂₁ (u * z) (u * v) (u * z * v) q d := h2
      _ = qPochhammerInf (u * z * v) q * qPochhammerInf d q *
            qHypergeom₂₁ (u * v) (u * z) (u * z * v) q d := by rw [qHypergeom₂₁_comm]; ring
      _ = qPochhammerInf (u * z) q * qPochhammerInf (u * v * d) q *
            qHypergeom₂₁ v d (u * v * d) q (u * z) := h3
      _ = qPochhammerInf (u * v * d) q *
            (qPochhammerInf (u * z) q * qHypergeom₂₁ v d (u * v * d) q (u * z)) := by ring
  exact (isUnit_qPochhammerInf huvd).mul_left_cancel hchain

end HeineTransformations

/-! ### Formal Rogers–Fine Identity -/

section RogersFine

variable {R : Type*} [CommRing R]

/-- Homogeneous finite q-Pochhammer symbol `∏_{k < n} (x - y q^k)`.
Avoids division by `x` when writing `x^n (y/x; q)_n`. -/
def qPochhammerHom (x y q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (x - y * q ^ k)

@[simp] theorem qPochhammerHom_zero (x y q : R) : qPochhammerHom x y q 0 = 1 := by
  simp [qPochhammerHom]

theorem qPochhammerHom_succ (x y q : R) (n : ℕ) :
    qPochhammerHom x y q (n + 1) = qPochhammerHom x y q n * (x - y * q ^ n) := by
  simp [qPochhammerHom, Finset.prod_range_succ]

theorem qPochhammerHom_succ' (x y q : R) (n : ℕ) :
    qPochhammerHom x y q (n + 1) = (x - y) * qPochhammerHom x (y * q) q n := by
  rw [qPochhammerHom, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ', mul_assoc]

theorem qPochhammerHom_scale (c x y q : R) (n : ℕ) :
    qPochhammerHom (c * x) (c * y) q n = c ^ n * qPochhammerHom x y q n := by
  unfold qPochhammerHom
  have h : ∀ k ∈ Finset.range n, c * x - c * y * q ^ k = c * (x - y * q ^ k) := fun k _ ↦ by ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

theorem qPochhammerHom_mul_eq (x c q : R) (n : ℕ) :
    qPochhammerHom x (x * c) q n = x ^ n * qPochhammer c q n := by
  simpa [qPochhammerHom, qPochhammer] using qPochhammerHom_scale x 1 c q n

/-- The `n`-th term of the LHS of the Rogers–Fine identity: `(a q; q)_n / (b q; q)_n * t^n`. -/
noncomputable def rogersFineLHSTerm (a b q t : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (a * q) q n * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 * t ^ n

/-- Fine's basic hypergeometric series `F(a, b; t; q) = ∑_{n ≥ 0} (a q; q)_n / (b q; q)_n * t^n`. -/
noncomputable def rogersFineLHS (a b q t : R⟦X⟧) : R⟦X⟧ :=
  psSum (rogersFineLHSTerm a b q t)

/-- The `n`-th term of the RHS of the Rogers–Fine identity (division-free in `b`):
`(a q; q)_n (∏_{k<n} (b - a t q^{k+1})) t^n q^{n²} (1 - a t q^{2n+1}) / ((b q; q)_n (t; q)_{n+1})`. -/
noncomputable def rogersFineRHSTerm (a b q t : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (a * q) q n * qPochhammerHom b (a * t * q) q n *
    t ^ n * q ^ (n * n) * (1 - a * t * q ^ (2 * n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer t q (n + 1)) 1

/-- RHS of the Rogers–Fine identity. -/
noncomputable def rogersFineRHS (a b q t : R⟦X⟧) : R⟦X⟧ :=
  psSum (rogersFineRHSTerm a b q t)

lemma coeff_rogersFineLHSTerm_eq_zero_of_lt (a b q : R⟦X⟧) {t : R⟦X⟧}
    (ht : t.constantCoeff = 0) (n d : ℕ) (hd : d < n) :
    (rogersFineLHSTerm a b q t n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt ht hd

lemma coeff_rogersFineRHSTerm_eq_zero_of_lt (a b q : R⟦X⟧) {t : R⟦X⟧}
    (ht : t.constantCoeff = 0) (n d : ℕ) (hd : d < n) :
    (rogersFineRHSTerm a b q t n).coeff d = 0 := by
  unfold rogersFineRHSTerm
  have hre : qPochhammer (a * q) q n * qPochhammerHom b (a * t * q) q n *
        t ^ n * q ^ (n * n) * (1 - a * t * q ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer t q (n + 1)) 1 =
      (qPochhammer (a * q) q n * qPochhammerHom b (a * t * q) q n *
        q ^ (n * n) * (1 - a * t * q ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer t q (n + 1)) 1) * t ^ n := by
    ring
  rw [hre]
  exact coeff_mul_pow_eq_zero_of_lt ht hd

/-- Fine's fundamental 1-step functional equation for `F(a, b; t; q)`:
`(1 - t) * F(a, b; t; q) = (1 - a t q) + (1 - a q)(b - a t q) t q / (1 - b q) * F(a q, b q; t q; q)`. -/
theorem rogersFineLHS_functional_eq (a b : R⟦X⟧) {q t : R⟦X⟧}
    (hq : q.constantCoeff = 0) (ht : t.constantCoeff = 0) :
    (1 - t) * rogersFineLHS a b q t =
      (1 - a * t * q) +
        (1 - a * q) * (b - a * t * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
          rogersFineLHS (a * q) (b * q) q (t * q) := by
  have htq : (t * q).constantCoeff = 0 := by simp [ht]
  have hbq : (b * q).constantCoeff = 0 := by simp [hq]
  have h1bq : (1 - b * q).constantCoeff = 1 := by simp [hq]
  have hf := coeff_rogersFineLHSTerm_eq_zero_of_lt a b q ht
  have hfq := coeff_rogersFineLHSTerm_eq_zero_of_lt (a * q) (b * q) q htq
  have hshift_term : ∀ m : ℕ,
      (1 - a * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
        rogersFineLHSTerm (a * q) (b * q) q (t * q) m =
      rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1) := by
    intro m
    unfold rogersFineLHSTerm
    have hinv_split : PowerSeries.invOfUnit (1 - b * q) 1 *
        PowerSeries.invOfUnit (qPochhammer (b * q * q) q m) 1 =
        PowerSeries.invOfUnit (qPochhammer (b * q) q (m + 1)) 1 := by
      rw [invOfUnit_mul_invOfUnit h1bq (constantCoeff_qPochhammer_mul_eq_one hq m),
        ← qPochhammer_succ']
    calc (1 - a * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
          (qPochhammer (a * q * q) q m *
            PowerSeries.invOfUnit (qPochhammer (b * q * q) q m) 1 * (t * q) ^ m)
        = ((1 - a * q) * qPochhammer (a * q * q) q m) *
            (PowerSeries.invOfUnit (1 - b * q) 1 *
              PowerSeries.invOfUnit (qPochhammer (b * q * q) q m) 1) *
            (t * q * (t * q) ^ m) := by ring
      _ = qPochhammer (a * q) q (m + 1) *
            PowerSeries.invOfUnit (qPochhammer (b * q) q (m + 1)) 1 *
            t ^ (m + 1) * q ^ (m + 1) := by
            rw [← qPochhammer_succ', hinv_split, ← pow_succ', mul_pow]; ring
  have hLHS_exp : (1 - t) * rogersFineLHS a b q t =
      1 + psSum (fun m ↦ rogersFineLHSTerm a b q t (m + 1) - t * rogersFineLHSTerm a b q t m) := by
    rw [sub_mul, one_mul, rogersFineLHS]
    conv_lhs =>
      arg 1
      rw [psSum_succ hf]
    rw [← psSum_mul_left t hf,
      show rogersFineLHSTerm a b q t 0 = 1 by simp [rogersFineLHSTerm, invOfUnit_one_eq_one],
      add_sub_assoc, ← psSum_sub]
  have hRHS_exp : (1 - a * t * q) +
      (1 - a * q) * (b - a * t * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
        rogersFineLHS (a * q) (b * q) q (t * q) =
      1 + psSum (fun m ↦ b * (rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1)) -
        a * (rogersFineLHSTerm a b q t m * t * q ^ (m + 1))) := by
    have hmul_sum : (1 - a * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
        rogersFineLHS (a * q) (b * q) q (t * q) =
        psSum (fun m ↦ rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1)) := by
      rw [rogersFineLHS, ← psSum_mul_left _ hfq]
      exact psSum_congr hshift_term
    have hord_shifted : ∀ m d, d < m → (rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1)).coeff d = 0 := by
      intro m d hd
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hord_a : ∀ m d, d < m → (rogersFineLHSTerm a b q t m * t * q ^ (m + 1)).coeff d = 0 := by
      intro m d hd
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    have hA : a * t * q + a * t * q *
        psSum (fun m ↦ rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1)) =
        a * psSum (fun m ↦ rogersFineLHSTerm a b q t m * t * q ^ (m + 1)) := by
      rw [psSum_succ hord_a,
        show rogersFineLHSTerm a b q t 0 = 1 by simp [rogersFineLHSTerm, invOfUnit_one_eq_one],
        one_mul, pow_one, mul_add, ← psSum_mul_left (a * t * q) hord_shifted,
        ← psSum_mul_left a (fun m d hd ↦ hord_a (m + 1) d (by omega))]
      congr 1
      · ring
      · refine psSum_congr fun m ↦ ?_
        rw [pow_succ]
        ring
    calc (1 - a * t * q) +
          (1 - a * q) * (b - a * t * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
            rogersFineLHS (a * q) (b * q) q (t * q)
        = (1 - a * t * q) + (b - a * t * q) *
            ((1 - a * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
              rogersFineLHS (a * q) (b * q) q (t * q)) := by ring
      _ = 1 + b * psSum (fun m ↦ rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1)) -
            (a * t * q + a * t * q *
              psSum (fun m ↦ rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1))) := by
            rw [hmul_sum]; ring
      _ = 1 + (b * psSum (fun m ↦ rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1)) -
            a * psSum (fun m ↦ rogersFineLHSTerm a b q t m * t * q ^ (m + 1))) := by
            rw [hA]; ring
      _ = 1 + psSum (fun m ↦ b * (rogersFineLHSTerm a b q t (m + 1) * q ^ (m + 1)) -
            a * (rogersFineLHSTerm a b q t m * t * q ^ (m + 1))) := by
            rw [← psSum_mul_left b hord_shifted, ← psSum_mul_left a hord_a, ← psSum_sub]
  rw [hLHS_exp, hRHS_exp]
  congr 1
  refine psSum_congr fun m ↦ ?_
  unfold rogersFineLHSTerm
  have hu : IsUnit (qPochhammer (b * q) q (m + 1)) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_mul_eq_one hq (m + 1))
  apply hu.mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_mul_eq_one (a := b) hq (m + 1))
  have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_mul_eq_one (a := b) hq m)
  have hpa : qPochhammer (a * q) q (m + 1) = qPochhammer (a * q) q m * (1 - a * q ^ (m + 1)) := by
    rw [qPochhammer_succ, mul_assoc, ← pow_succ']
  have hpb : qPochhammer (b * q) q (m + 1) = qPochhammer (b * q) q m * (1 - b * q ^ (m + 1)) := by
    rw [qPochhammer_succ, mul_assoc, ← pow_succ']
  calc (qPochhammer (a * q) q (m + 1) * PowerSeries.invOfUnit (qPochhammer (b * q) q (m + 1)) 1 * t ^ (m + 1) -
        t * (qPochhammer (a * q) q m * PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 * t ^ m)) *
        qPochhammer (b * q) q (m + 1)
      = qPochhammer (a * q) q (m + 1) * t ^ (m + 1) *
          (PowerSeries.invOfUnit (qPochhammer (b * q) q (m + 1)) 1 * qPochhammer (b * q) q (m + 1)) -
        qPochhammer (a * q) q m * t ^ (m + 1) *
          (PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 * qPochhammer (b * q) q m) *
          (1 - b * q ^ (m + 1)) := by
          conv_lhs => rw [sub_mul]
          congr 1
          · ring
          · rw [hpb, pow_succ']; ring
    _ = qPochhammer (a * q) q m * t ^ (m + 1) * q ^ (m + 1) * (b - a) := by
          rw [hinv1, hinv0, mul_one, mul_one, hpa]; ring
    _ = b * (qPochhammer (a * q) q (m + 1) * t ^ (m + 1) * q ^ (m + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (b * q) q (m + 1)) 1 * qPochhammer (b * q) q (m + 1)) -
        a * (qPochhammer (a * q) q m * t ^ (m + 1) * q ^ (m + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 * qPochhammer (b * q) q m) *
          (1 - b * q ^ (m + 1)) := by
          rw [hinv1, hinv0, mul_one, mul_one, hpa]; ring
    _ = (b * (qPochhammer (a * q) q (m + 1) * PowerSeries.invOfUnit (qPochhammer (b * q) q (m + 1)) 1 *
            t ^ (m + 1) * q ^ (m + 1)) -
          a * (qPochhammer (a * q) q m * PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 *
            t ^ m * t * q ^ (m + 1))) *
          qPochhammer (b * q) q (m + 1) := by
          conv_rhs => rw [sub_mul]
          congr 1
          · ring
          · rw [hpb, pow_succ']; ring

/-- **Formal Rogers–Fine Identity** (over any `CommRing R`, division-free in `b`):
$$\sum_{n=0}^{\infty} \frac{(a q; q)_n}{(b q; q)_n} t^n
  = \sum_{n=0}^{\infty} \frac{(a q; q)_n \left(\prod_{k < n} (b - a t q^{k+1})\right) t^n q^{n^2} (1 - a t q^{2n+1})}{(b q; q)_n (t; q)_{n+1}}.$$ -/
theorem rogers_fine_identity (a b : R⟦X⟧) {q t : R⟦X⟧}
    (hq : q.constantCoeff = 0) (ht : t.constantCoeff = 0) :
    rogersFineLHS a b q t = rogersFineRHS a b q t := by
  have hiter : ∀ N : ℕ, ∀ (a b t : R⟦X⟧), t.constantCoeff = 0 →
      rogersFineLHS a b q t =
        (∑ n ∈ Finset.range N, rogersFineRHSTerm a b q t n) +
          qPochhammer (a * q) q N * qPochhammerHom b (a * t * q) q N *
            t ^ N * q ^ (N * N) *
            PowerSeries.invOfUnit (qPochhammer (b * q) q N * qPochhammer t q N) 1 *
            rogersFineLHS (a * q ^ N) (b * q ^ N) q (t * q ^ N) := by
    intro N
    induction N with
    | zero =>
      intro a b t _
      simp [invOfUnit_one_eq_one]
    | succ N ih =>
      intro a b t ht'
      have htq' : (t * q).constantCoeff = 0 := by simp [ht']
      have hfe := rogersFineLHS_functional_eq a b hq ht'
      have h1t : (1 - t).constantCoeff = 1 := by simp [ht']
      have h1bq : (1 - b * q).constantCoeff = 1 := by simp [hq]
      have hfe_div : rogersFineLHS a b q t =
          rogersFineRHSTerm a b q t 0 +
            (1 - a * q) * (b - a * t * q) * t * q *
              PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
              rogersFineLHS (a * q) (b * q) q (t * q) := by
        apply (isUnit_of_constantCoeff_eq_one h1t).mul_left_cancel
        rw [hfe, mul_add]
        congr 1
        · unfold rogersFineRHSTerm
          simp only [qPochhammer_zero, qPochhammerHom_zero, pow_zero, Nat.mul_zero, zero_add,
            qPochhammer_one, one_mul, pow_one]
          rw [mul_comm (1 - t), mul_assoc, mul_assoc, invOfUnit_mul_of_eq_one h1t, mul_one]
        · rw [← invOfUnit_mul_invOfUnit h1bq h1t]
          have hinv := mul_invOfUnit_of_eq_one h1t
          calc (1 - a * q) * (b - a * t * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
                rogersFineLHS (a * q) (b * q) q (t * q)
              = (1 - t) * PowerSeries.invOfUnit (1 - t) 1 *
                  ((1 - a * q) * (b - a * t * q) * t * q * PowerSeries.invOfUnit (1 - b * q) 1 *
                    rogersFineLHS (a * q) (b * q) q (t * q)) := by rw [hinv, one_mul]
            _ = _ := by ring

      rw [hfe_div, ih (a * q) (b * q) (t * q) htq', mul_add, Finset.sum_range_succ']
      have hsum_shift :
          (1 - a * q) * (b - a * t * q) * t * q *
            PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
            ∑ n ∈ Finset.range N, rogersFineRHSTerm (a * q) (b * q) q (t * q) n =
          ∑ n ∈ Finset.range N, rogersFineRHSTerm a b q t (n + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        unfold rogersFineRHSTerm
        have hinv_comb : PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
            PowerSeries.invOfUnit (qPochhammer (b * q * q) q n * qPochhammer (t * q) q (n + 1)) 1 =
            PowerSeries.invOfUnit (qPochhammer (b * q) q (n + 1) * qPochhammer t q (n + 2)) 1 := by
          rw [invOfUnit_mul_invOfUnit (by simp [hq, ht'])
            (by simp [constantCoeff_qPochhammer_mul_eq_one hq n,
              constantCoeff_qPochhammer_eq_one htq' (n + 1)])]
          congr 1
          rw [qPochhammer_succ' (b * q) q n, qPochhammer_succ' t q (n + 1)]
          ring
        have hhom_shift : qPochhammerHom (b * q) (a * q * (t * q) * q) q n =
            q ^ n * qPochhammerHom b (a * t * q * q) q n := by
          have h1 : a * q * (t * q) * q = q * (a * t * q * q) := by ring
          rw [mul_comm b q, h1, qPochhammerHom_scale]
        have hhom_full : (b - a * t * q) * qPochhammerHom b (a * t * q * q) q n =
            qPochhammerHom b (a * t * q) q (n + 1) :=
          (qPochhammerHom_succ' b (a * t * q) q n).symm
        have hqpow : q * q ^ n * q ^ n * q ^ (n * n) = q ^ ((n + 1) * (n + 1)) := by
          rw [← pow_succ', ← pow_add, ← pow_add]
          congr 1; ring
        have h2n : a * q * (t * q) * q ^ (2 * n + 1) = a * t * q ^ (2 * (n + 1) + 1) := by
          have : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
          rw [this, pow_add]; ring
        calc (1 - a * q) * (b - a * t * q) * t * q *
              PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
              (qPochhammer (a * q * q) q n * qPochhammerHom (b * q) (a * q * (t * q) * q) q n *
                (t * q) ^ n * q ^ (n * n) * (1 - a * q * (t * q) * q ^ (2 * n + 1)) *
                PowerSeries.invOfUnit (qPochhammer (b * q * q) q n * qPochhammer (t * q) q (n + 1)) 1)
            = ((1 - a * q) * qPochhammer (a * q * q) q n) *
                ((b - a * t * q) * qPochhammerHom b (a * t * q * q) q n) *
                (t * t ^ n) * (q * q ^ n * q ^ n * q ^ (n * n)) *
                (1 - a * t * q ^ (2 * (n + 1) + 1)) *
                (PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
                  PowerSeries.invOfUnit (qPochhammer (b * q * q) q n * qPochhammer (t * q) q (n + 1)) 1) := by
                  rw [hhom_shift, mul_pow, h2n]; ring
          _ = _ := by
                rw [← qPochhammer_succ', hhom_full, ← pow_succ', hqpow, hinv_comb]
      have hrem_shift :
          (1 - a * q) * (b - a * t * q) * t * q *
            PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
            (qPochhammer (a * q * q) q N * qPochhammerHom (b * q) (a * q * (t * q) * q) q N *
              (t * q) ^ N * q ^ (N * N) *
              PowerSeries.invOfUnit (qPochhammer (b * q * q) q N * qPochhammer (t * q) q N) 1 *
              rogersFineLHS (a * q * q ^ N) (b * q * q ^ N) q (t * q * q ^ N)) =
          qPochhammer (a * q) q (N + 1) * qPochhammerHom b (a * t * q) q (N + 1) *
            t ^ (N + 1) * q ^ ((N + 1) * (N + 1)) *
            PowerSeries.invOfUnit (qPochhammer (b * q) q (N + 1) * qPochhammer t q (N + 1)) 1 *
            rogersFineLHS (a * q ^ (N + 1)) (b * q ^ (N + 1)) q (t * q ^ (N + 1)) := by
        have hinv_comb : PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
            PowerSeries.invOfUnit (qPochhammer (b * q * q) q N * qPochhammer (t * q) q N) 1 =
            PowerSeries.invOfUnit (qPochhammer (b * q) q (N + 1) * qPochhammer t q (N + 1)) 1 := by
          rw [invOfUnit_mul_invOfUnit (by simp [hq, ht'])
            (by simp [constantCoeff_qPochhammer_mul_eq_one hq N])]
          congr 1
          rw [qPochhammer_succ' (b * q) q N, qPochhammer_succ' t q N]
          ring
        have hhom_shift : qPochhammerHom (b * q) (a * q * (t * q) * q) q N =
            q ^ N * qPochhammerHom b (a * t * q * q) q N := by
          have h1 : a * q * (t * q) * q = q * (a * t * q * q) := by ring
          rw [mul_comm b q, h1, qPochhammerHom_scale]
        have hhom_full : (b - a * t * q) * qPochhammerHom b (a * t * q * q) q N =
            qPochhammerHom b (a * t * q) q (N + 1) :=
          (qPochhammerHom_succ' b (a * t * q) q N).symm
        have hqpow : q * q ^ N * q ^ N * q ^ (N * N) = q ^ ((N + 1) * (N + 1)) := by
          rw [← pow_succ', ← pow_add, ← pow_add]
          congr 1; ring
        have haN : a * q * q ^ N = a * q ^ (N + 1) := by rw [pow_succ']; ring
        have hbN : b * q * q ^ N = b * q ^ (N + 1) := by rw [pow_succ']; ring
        have htN : t * q * q ^ N = t * q ^ (N + 1) := by rw [pow_succ']; ring
        rw [haN, hbN, htN]
        calc (1 - a * q) * (b - a * t * q) * t * q *
              PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
              (qPochhammer (a * q * q) q N * qPochhammerHom (b * q) (a * q * (t * q) * q) q N *
                (t * q) ^ N * q ^ (N * N) *
                PowerSeries.invOfUnit (qPochhammer (b * q * q) q N * qPochhammer (t * q) q N) 1 *
                rogersFineLHS (a * q ^ (N + 1)) (b * q ^ (N + 1)) q (t * q ^ (N + 1)))
            = ((1 - a * q) * qPochhammer (a * q * q) q N) *
                ((b - a * t * q) * qPochhammerHom b (a * t * q * q) q N) *
                (t * t ^ N) * (q * q ^ N * q ^ N * q ^ (N * N)) *
                (PowerSeries.invOfUnit ((1 - b * q) * (1 - t)) 1 *
                  PowerSeries.invOfUnit (qPochhammer (b * q * q) q N * qPochhammer (t * q) q N) 1) *
                rogersFineLHS (a * q ^ (N + 1)) (b * q ^ (N + 1)) q (t * q ^ (N + 1)) := by
                  rw [hhom_shift, mul_pow]; ring
          _ = _ := by
                rw [← qPochhammer_succ', hhom_full, ← pow_succ', hqpow, hinv_comb]
      rw [hsum_shift, hrem_shift]
      ring
  ext d
  rw [hiter (d + 1) a b t ht, map_add, rogersFineRHS, coeff_psSum]
  have hrem0 : (qPochhammer (a * q) q (d + 1) * qPochhammerHom b (a * t * q) q (d + 1) *
      t ^ (d + 1) * q ^ ((d + 1) * (d + 1)) *
      PowerSeries.invOfUnit (qPochhammer (b * q) q (d + 1) * qPochhammer t q (d + 1)) 1 *
      rogersFineLHS (a * q ^ (d + 1)) (b * q ^ (d + 1)) q (t * q ^ (d + 1))).coeff d = 0 := by
    have hre : qPochhammer (a * q) q (d + 1) * qPochhammerHom b (a * t * q) q (d + 1) *
          t ^ (d + 1) * q ^ ((d + 1) * (d + 1)) *
          PowerSeries.invOfUnit (qPochhammer (b * q) q (d + 1) * qPochhammer t q (d + 1)) 1 *
          rogersFineLHS (a * q ^ (d + 1)) (b * q ^ (d + 1)) q (t * q ^ (d + 1)) =
        (qPochhammer (a * q) q (d + 1) * qPochhammerHom b (a * t * q) q (d + 1) *
          q ^ ((d + 1) * (d + 1)) *
          PowerSeries.invOfUnit (qPochhammer (b * q) q (d + 1) * qPochhammer t q (d + 1)) 1 *
          rogersFineLHS (a * q ^ (d + 1)) (b * q ^ (d + 1)) q (t * q ^ (d + 1))) *
          t ^ (d + 1) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt ht (by omega)
  rw [hrem0, add_zero]

/-- Factored form of the **Rogers–Fine Identity** when `a = b * c` (so `a t q / b = c t q`):
$$\sum_{n=0}^{\infty} \frac{(b c q; q)_n}{(b q; q)_n} t^n
  = \sum_{n=0}^{\infty} \frac{(b c q; q)_n (c t q; q)_n b^n t^n q^{n^2} (1 - b c t q^{2n+1})}{(b q; q)_n (t; q)_{n+1}}.$$ -/
theorem rogers_fine_identity_factored (b c : R⟦X⟧) {q t : R⟦X⟧}
    (hq : q.constantCoeff = 0) (ht : t.constantCoeff = 0) :
    rogersFineLHS (b * c) b q t =
      psSum fun n ↦ qPochhammer (b * c * q) q n * qPochhammer (c * t * q) q n *
        b ^ n * t ^ n * q ^ (n * n) * (1 - b * c * t * q ^ (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer t q (n + 1)) 1 := by
  rw [rogers_fine_identity (b * c) b hq ht, rogersFineRHS]
  refine psSum_congr fun n ↦ ?_
  unfold rogersFineRHSTerm
  have hhom : qPochhammerHom b (b * c * t * q) q n = b ^ n * qPochhammer (c * t * q) q n := by
    have h1 : b * c * t * q = b * (c * t * q) := by ring
    rw [h1, qPochhammerHom_mul_eq]
  rw [hhom]
  ring

end RogersFine

/-! ### Finite q-Hypergeometric Summations, Bailey's Transform, and Bailey's Lemma -/

section BaileyChain

variable {R : Type*} [CommRing R]

/-- **q-Chu–Vandermonde Summation** (division-free in `R⟦X⟧`):
`∑_{j=0}^N (a; q)_j (b; q)_{N-j} a^{N-j} / ((q; q)_j (q; q)_{N-j}) = (a b; q)_N / (q; q)_N`. -/
theorem qChuVandermonde (a b : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        qPochhammer a q j * qPochhammer b q (N - j) * a ^ (N - j) *
          PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1 =
      qPochhammer (a * b) q N * PowerSeries.invOfUnit (qPochhammer q q N) 1 := by
  induction N with
  | zero => simp [invOfUnit_one_eq_one]
  | succ N ih =>
    have h1q : (1 - q ^ (N + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero N), hq]
    apply (isUnit_of_constantCoeff_eq_one h1q).mul_left_cancel
    rw [Finset.mul_sum]
    have hsplit : ∀ j ∈ Finset.range (N + 2),
        (1 - q ^ (N + 1)) * (qPochhammer a q j * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) *
          PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) 1) =
        (if j ≤ N then
            q ^ j * (1 - b * q ^ (N - j)) * a *
              (qPochhammer a q j * qPochhammer b q (N - j) * a ^ (N - j) *
                PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1)
          else 0) +
        (if 1 ≤ j then
            (1 - a * q ^ (j - 1)) *
              (qPochhammer a q (j - 1) * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) *
                PowerSeries.invOfUnit (qPochhammer q q (j - 1) * qPochhammer q q (N + 1 - j)) 1)
          else 0) := by
      intro j hj
      have hjle : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hu : IsUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) :=
        isUnit_of_constantCoeff_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq])
      apply hu.mul_right_cancel
      have hinv := invOfUnit_mul_of_eq_one (u := qPochhammer q q j * qPochhammer q q (N + 1 - j))
        (by simp [constantCoeff_qPochhammer_eq_one hq])
      have hLHS_mul : (1 - q ^ (N + 1)) * (qPochhammer a q j * qPochhammer b q (N + 1 - j) *
            a ^ (N + 1 - j) * PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) 1) *
            (qPochhammer q q j * qPochhammer q q (N + 1 - j)) =
          (1 - q ^ (N + 1)) * qPochhammer a q j * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) := by
        calc _ = (1 - q ^ (N + 1)) * qPochhammer a q j * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) *
              (PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N + 1 - j)) 1 *
                (qPochhammer q q j * qPochhammer q q (N + 1 - j))) := by ring
          _ = _ := by rw [hinv, mul_one]
      rw [hLHS_mul, add_mul]
      have hA : (if j ≤ N then
            q ^ j * (1 - b * q ^ (N - j)) * a *
              (qPochhammer a q j * qPochhammer b q (N - j) * a ^ (N - j) *
                PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1)
          else 0) * (qPochhammer q q j * qPochhammer q q (N + 1 - j)) =
          q ^ j * (1 - q ^ (N + 1 - j)) * qPochhammer a q j * qPochhammer b q (N + 1 - j) *
            a ^ (N + 1 - j) := by
        by_cases hle : j ≤ N
        · rw [ite_eq_left hle]
          have hsub : N + 1 - j = (N - j) + 1 := by omega
          rw [hsub]
          have hinv' := invOfUnit_mul_of_eq_one (u := qPochhammer q q j * qPochhammer q q (N - j))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          have hpb : qPochhammer b q (N - j + 1) = qPochhammer b q (N - j) * (1 - b * q ^ (N - j)) :=
            qPochhammer_succ b q (N - j)
          have hpq : qPochhammer q q (N - j + 1) = qPochhammer q q (N - j) * (1 - q ^ (N - j + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          calc q ^ j * (1 - b * q ^ (N - j)) * a *
                (qPochhammer a q j * qPochhammer b q (N - j) * a ^ (N - j) *
                  PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1) *
                (qPochhammer q q j * qPochhammer q q (N - j + 1))
              = q ^ j * (1 - q ^ (N - j + 1)) * qPochhammer a q j *
                  (qPochhammer b q (N - j) * (1 - b * q ^ (N - j))) * (a * a ^ (N - j)) *
                  (PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1 *
                    (qPochhammer q q j * qPochhammer q q (N - j))) := by
                  rw [hpq]; ring
            _ = _ := by rw [hinv', mul_one, ← hpb, ← pow_succ']
        · rw [ite_eq_right hle, zero_mul]
          have hjeq : j = N + 1 := by omega
          rw [hjeq, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, zero_mul]
      have hB : (if 1 ≤ j then
            (1 - a * q ^ (j - 1)) *
              (qPochhammer a q (j - 1) * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) *
                PowerSeries.invOfUnit (qPochhammer q q (j - 1) * qPochhammer q q (N + 1 - j)) 1)
          else 0) * (qPochhammer q q j * qPochhammer q q (N + 1 - j)) =
          (1 - q ^ j) * qPochhammer a q j * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) := by
        by_cases h1 : 1 ≤ j
        · rw [ite_eq_left h1]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hinv' := invOfUnit_mul_of_eq_one (u := qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1)))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          have hpa : qPochhammer a q (k + 1) = qPochhammer a q k * (1 - a * q ^ k) :=
            qPochhammer_succ a q k
          have hpq : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          calc (1 - a * q ^ k) *
                (qPochhammer a q k * qPochhammer b q (N + 1 - (k + 1)) * a ^ (N + 1 - (k + 1)) *
                  PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1))) 1) *
                (qPochhammer q q (k + 1) * qPochhammer q q (N + 1 - (k + 1)))
              = (1 - q ^ (k + 1)) * (qPochhammer a q k * (1 - a * q ^ k)) *
                  qPochhammer b q (N + 1 - (k + 1)) * a ^ (N + 1 - (k + 1)) *
                  (PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1))) 1 *
                    (qPochhammer q q k * qPochhammer q q (N + 1 - (k + 1)))) := by
                  rw [hpq]; ring
            _ = _ := by rw [hinv', mul_one, ← hpa]
        · rw [ite_eq_right h1, zero_mul]
          have hj0 : j = 0 := by omega
          rw [hj0, pow_zero, sub_self, zero_mul, zero_mul, zero_mul]
      rw [hA, hB]
      have hqadd : q ^ j * q ^ (N + 1 - j) = q ^ (N + 1) := by
        rw [← pow_add, Nat.add_sub_cancel' hjle]
      calc (1 - q ^ (N + 1)) * qPochhammer a q j * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j)
          = (q ^ j * (1 - q ^ (N + 1 - j)) + (1 - q ^ j)) *
              qPochhammer a q j * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) := by
                rw [← hqadd]; ring
        _ = _ := by ring

    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ j ∈ Finset.range (N + 2),
        (if j ≤ N then
            q ^ j * (1 - b * q ^ (N - j)) * a *
              (qPochhammer a q j * qPochhammer b q (N - j) * a ^ (N - j) *
                PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (N - j)) 1)
          else 0) =
        ∑ k ∈ Finset.range (N + 1),
          q ^ k * (1 - b * q ^ (N - k)) * a *
            (qPochhammer a q k * qPochhammer b q (N - k) * a ^ (N - k) *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N - k)) 1) := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hsum2 : ∑ j ∈ Finset.range (N + 2),
        (if 1 ≤ j then
            (1 - a * q ^ (j - 1)) *
              (qPochhammer a q (j - 1) * qPochhammer b q (N + 1 - j) * a ^ (N + 1 - j) *
                PowerSeries.invOfUnit (qPochhammer q q (j - 1) * qPochhammer q q (N + 1 - j)) 1)
          else 0) =
        ∑ k ∈ Finset.range (N + 1),
          (1 - a * q ^ k) *
            (qPochhammer a q k * qPochhammer b q (N - k) * a ^ (N - k) *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N - k)) 1) := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (N + 1),
        (q ^ k * (1 - b * q ^ (N - k)) * a *
            (qPochhammer a q k * qPochhammer b q (N - k) * a ^ (N - k) *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N - k)) 1) +
          (1 - a * q ^ k) *
            (qPochhammer a q k * qPochhammer b q (N - k) * a ^ (N - k) *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N - k)) 1)) =
        (1 - a * b * q ^ N) *
          ∑ k ∈ Finset.range (N + 1),
            qPochhammer a q k * qPochhammer b q (N - k) * a ^ (N - k) *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N - k)) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hqadd : q ^ k * q ^ (N - k) = q ^ N := by rw [← pow_add, Nat.add_sub_cancel' hkle]
      have hfac : q ^ k * (1 - b * q ^ (N - k)) * a + (1 - a * q ^ k) = 1 - a * b * q ^ N := by
        linear_combination -a * b * hqadd
      calc _ = (q ^ k * (1 - b * q ^ (N - k)) * a + (1 - a * q ^ k)) *
            (qPochhammer a q k * qPochhammer b q (N - k) * a ^ (N - k) *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (N - k)) 1) := by ring
        _ = _ := by rw [hfac]
    rw [hcomb, ih]
    have huN : IsUnit (qPochhammer q q (N + 1)) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hq (N + 1))
    apply huN.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (N + 1))
    have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq N)
    have hpq : qPochhammer q q (N + 1) = qPochhammer q q N * (1 - q ^ (N + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    calc (1 - a * b * q ^ N) * (qPochhammer (a * b) q N * PowerSeries.invOfUnit (qPochhammer q q N) 1) *
          qPochhammer q q (N + 1)
        = (1 - q ^ (N + 1)) * (qPochhammer (a * b) q N * (1 - a * b * q ^ N)) *
            (PowerSeries.invOfUnit (qPochhammer q q N) 1 * qPochhammer q q N) := by
              rw [hpq]; ring
      _ = (1 - q ^ (N + 1)) * qPochhammer (a * b) q (N + 1) := by
            rw [hinv0, mul_one, ← qPochhammer_succ]
      _ = (1 - q ^ (N + 1)) * qPochhammer (a * b) q (N + 1) *
            (PowerSeries.invOfUnit (qPochhammer q q (N + 1)) 1 * qPochhammer q q (N + 1)) := by
            rw [hinv1, mul_one]
      _ = (1 - q ^ (N + 1)) * (qPochhammer (a * b) q (N + 1) *
            PowerSeries.invOfUnit (qPochhammer q q (N + 1)) 1) * qPochhammer q q (N + 1) := by
            ring

/-- **q-Pfaff–Saalschütz Summation** (derived from Heine's 3rd transformation by extracting
the `Y^N` coefficient in `(Polynomial R)⟦X⟧`):
`∑_{m=0}^N (v; q)_m (d; q)_m (u; q)_{N-m} u^m / ((q; q)_m (q; q)_{N-m} (u v d; q)_m)
  = (d u; q)_N (u v; q)_N / ((q; q)_N (u v d; q)_N)`. -/
theorem qPfaffSaalschutz {u v d q : R⟦X⟧}
    (huv : (u * v).constantCoeff = 0) (hd : d.constantCoeff = 0) (hq : q.constantCoeff = 0)
    (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        qPochhammer v q m * qPochhammer d q m * qPochhammer u q (N - m) * u ^ m *
          PowerSeries.invOfUnit
            (qPochhammer q q m * qPochhammer q q (N - m) * qPochhammer (u * v * d) q m) 1 =
      qPochhammer (d * u) q N * qPochhammer (u * v) q N *
        PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (u * v * d) q N) 1 := by
  let Cmap : R⟦X⟧ →+* (Polynomial R)⟦X⟧ := PowerSeries.map Polynomial.C
  let U := Cmap u
  let V := Cmap v
  let D := Cmap d
  let Q := Cmap q
  let Z : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X * X
  have hQ : Q.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hq, map_zero]
  have hD : D.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hd, map_zero]
  have hUV : (U * V).constantCoeff = 0 := by
    rw [← map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, huv, map_zero]
  have hZ : Z.constantCoeff = 0 := by simp [Z]
  have hUZ : (U * Z).constantCoeff = 0 := by simp [hZ]
  have h3 := heine_transform₃ hUV hD hQ hZ
  have hbin := qBinom_eq U hQ hZ
  have hId : qHypergeom₂₁ (D * U) (U * V) (U * V * D) Q Z =
      qBinomSeries U Q Z * qHypergeom₂₁ V D (U * V * D) Q (U * Z) := by
    apply (isUnit_qPochhammerInf hZ).mul_left_cancel
    rw [h3]
    have hmul : qPochhammerInf Z Q * qBinomSeries U Q Z = qPochhammerInf (U * Z) Q :=
      qBinom_mul_qPochhammerInf U hQ hZ
    rw [← mul_assoc (qPochhammerInf Z Q), hmul]
  have hcoeff_Cmap_Zpow : ∀ (f : R⟦X⟧) (n k : ℕ),
      ((Cmap f * Z ^ n).coeff k).coeff N = if n = N then (f * X ^ N).coeff k else 0 := by
    intro f n k
    have hZn : Z ^ n = PowerSeries.C (Polynomial.X ^ n) * (X : (Polynomial R)⟦X⟧) ^ n := by
      simp [Z, mul_pow]
    rw [hZn, show Cmap f * (PowerSeries.C (Polynomial.X ^ n) * X ^ n) =
        PowerSeries.C (Polynomial.X ^ n) * (Cmap f * X ^ n) by ring,
      PowerSeries.coeff_C_mul]
    have hCmapX : Cmap f * (X : (Polynomial R)⟦X⟧) ^ n = Cmap (f * X ^ n) := by
      simp [Cmap, map_mul, map_pow]
    rw [hCmapX, PowerSeries.coeff_map, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : n = N
    · subst h; simp
    · have h' : N ≠ n := Ne.symm h
      simp [h, h']
  ext k
  have hk_eq : ((qHypergeom₂₁ (D * U) (U * V) (U * V * D) Q Z).coeff (k + N)).coeff N =
      ((qBinomSeries U Q Z * qHypergeom₂₁ V D (U * V * D) Q (U * Z)).coeff (k + N)).coeff N := by
    rw [hId]
  have hUVD : (u * v * d).constantCoeff = 0 := by simp [hd]
  have hLHS_k : ((qHypergeom₂₁ (D * U) (U * V) (U * V * D) Q Z).coeff (k + N)).coeff N =
      (qPochhammer (d * u) q N * qPochhammer (u * v) q N *
        PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (u * v * d) q N) 1).coeff k := by
    rw [qHypergeom₂₁, coeff_psSum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ n ∈ Finset.range (k + N + 1),
        ((qHypergeom₂₁Term (D * U) (U * V) (U * V * D) Q Z n).coeff (k + N)).coeff N =
        if n = N then
          (qPochhammer (d * u) q N * qPochhammer (u * v) q N *
            PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (u * v * d) q N) 1 *
            X ^ N).coeff (k + N)
        else 0 := by
      intro n _
      unfold qHypergeom₂₁Term
      have hcc : (qPochhammer q q n * qPochhammer (u * v * d) q n).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq n, constantCoeff_qPochhammer_eq_one hUVD n]
      have hmap : qPochhammer (D * U) Q n * qPochhammer (U * V) Q n *
          PowerSeries.invOfUnit (qPochhammer Q Q n * qPochhammer (U * V * D) Q n) 1 =
          Cmap (qPochhammer (d * u) q n * qPochhammer (u * v) q n *
            PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer (u * v * d) q n) 1) := by
        simp only [Cmap, U, V, D, Q, map_mul, map_qPochhammer, map_invOfUnit_of_eq_one _ hcc]
      rw [hmap, hcoeff_Cmap_Zpow]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
      mul_comm, PowerSeries.coeff_X_pow_mul']
    simp
  have hRHS_k : ((qBinomSeries U Q Z * qHypergeom₂₁ V D (U * V * D) Q (U * Z)).coeff (k + N)).coeff N =
      (∑ m ∈ Finset.range (N + 1),
        qPochhammer v q m * qPochhammer d q m * qPochhammer u q (N - m) * u ^ m *
          PowerSeries.invOfUnit
            (qPochhammer q q m * qPochhammer q q (N - m) * qPochhammer (u * v * d) q m) 1).coeff k := by
    have hprod_trunc : (qBinomSeries U Q Z * qHypergeom₂₁ V D (U * V * D) Q (U * Z)).coeff (k + N) =
        ((∑ j ∈ Finset.range (k + N + 1), qBinomTerm U Q Z j) *
          (∑ m ∈ Finset.range (k + N + 1), qHypergeom₂₁Term V D (U * V * D) Q (U * Z) m)).coeff (k + N) :=
      coeff_mul_eq_of_forall_coeff_eq
        (fun r hr ↦ coeff_psSum_eq_sum (coeff_qBinomTerm_eq_zero_of_lt U Q hZ) (by omega))
        (fun r hr ↦ coeff_psSum_eq_sum (coeff_qHypergeom₂₁Term_eq_zero_of_lt V D (U * V * D) Q hUZ) (by omega))
    rw [hprod_trunc, Finset.sum_mul_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hinner : ∀ j ∈ Finset.range (k + N + 1),
        ((∑ m ∈ Finset.range (k + N + 1),
          qBinomTerm U Q Z j * qHypergeom₂₁Term V D (U * V * D) Q (U * Z) m).coeff (k + N)).coeff N =
        ∑ m ∈ Finset.range (k + N + 1),
          if j + m = N then
            (qPochhammer v q m * qPochhammer d q m * qPochhammer u q j * u ^ m *
              PowerSeries.invOfUnit
                (qPochhammer q q m * qPochhammer q q j * qPochhammer (u * v * d) q m) 1 *
              X ^ N).coeff (k + N)
          else 0 := by
      intro j _
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      unfold qBinomTerm qHypergeom₂₁Term
      have hcc_j : (qPochhammer q q j).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq j
      have hcc_m : (qPochhammer q q m * qPochhammer (u * v * d) q m).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq m, constantCoeff_qPochhammer_eq_one hUVD m]
      have hcc_jm : (qPochhammer q q m * qPochhammer q q j * qPochhammer (u * v * d) q m).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq m, constantCoeff_qPochhammer_eq_one hq j,
          constantCoeff_qPochhammer_eq_one hUVD m]
      have hinv_eq : PowerSeries.invOfUnit (qPochhammer q q j) 1 *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer (u * v * d) q m) 1 =
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q j * qPochhammer (u * v * d) q m) 1 := by
        rw [invOfUnit_mul_invOfUnit hcc_j hcc_m]
        congr 1; ring
      have hterm_eq : (qPochhammer U Q j * PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j) *
            (qPochhammer V Q m * qPochhammer D Q m *
              PowerSeries.invOfUnit (qPochhammer Q Q m * qPochhammer (U * V * D) Q m) 1 * (U * Z) ^ m) =
          Cmap (qPochhammer v q m * qPochhammer d q m * qPochhammer u q j * u ^ m *
              PowerSeries.invOfUnit
                (qPochhammer q q m * qPochhammer q q j * qPochhammer (u * v * d) q m) 1) *
            Z ^ (j + m) := by
        rw [mul_pow, pow_add, ← hinv_eq]
        simp only [Cmap, U, V, D, Q, map_mul, map_pow, map_qPochhammer,
          map_invOfUnit_of_eq_one _ hcc_j, map_invOfUnit_of_eq_one _ hcc_m]
        ring
      rw [hterm_eq, hcoeff_Cmap_Zpow]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hcollapse : ∀ m ∈ Finset.range (k + N + 1),
        (∑ j ∈ Finset.range (k + N + 1),
          if j + m = N then
            (qPochhammer v q m * qPochhammer d q m * qPochhammer u q j * u ^ m *
              PowerSeries.invOfUnit
                (qPochhammer q q m * qPochhammer q q j * qPochhammer (u * v * d) q m) 1 *
              X ^ N).coeff (k + N)
          else 0) =
        if m ≤ N then
          (qPochhammer v q m * qPochhammer d q m * qPochhammer u q (N - m) * u ^ m *
            PowerSeries.invOfUnit
              (qPochhammer q q m * qPochhammer q q (N - m) * qPochhammer (u * v * d) q m) 1).coeff k
        else 0 := by
      intro m _
      by_cases hm : m ≤ N
      · rw [ite_eq_left hm, Finset.sum_eq_single (N - m)]
        · rw [ite_eq_left (Nat.sub_add_cancel hm), mul_comm, PowerSeries.coeff_X_pow_mul']
          simp
        · intro j _ hne
          rw [ite_eq_right (by omega)]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hcollapse, map_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ k + N + 1))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    · intro m _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [← hLHS_k, hk_eq, hRHS_k]

/-- A pair `(α, β)` of sequences in `R⟦X⟧` is a **Bailey pair** relative to `(a, q)` if
`β_n = ∑_{r=0}^n α_r / ((q; q)_{n-r} * (a q; q)_{n+r})` for all `n : ℕ`. -/
def IsBaileyPair (a q : R⟦X⟧) (α β : ℕ → R⟦X⟧) : Prop :=
  ∀ n : ℕ, β n = ∑ r ∈ Finset.range (n + 1),
    α r * PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1

/-- **Bailey's Transform**:
If `β_n = ∑_{r=0}^n u_{n-r} v_{n+r} α_r` and `γ_r = ∑_{m ≥ 0} u_m v_{m+2r} δ_{m+r}` where
`(δ n).coeff d = 0` for `d < n`, then `∑_{n ≥ 0} β_n δ_n = ∑_{r ≥ 0} α_r γ_r`. -/
theorem bailey_transform {u v α β δ : ℕ → R⟦X⟧}
    (hβ : ∀ n, β n = ∑ r ∈ Finset.range (n + 1), u (n - r) * v (n + r) * α r)
    (hδ : ∀ n d, d < n → (δ n).coeff d = 0) :
    psSum (fun n ↦ β n * δ n) =
      psSum (fun r ↦ α r * psSum (fun m ↦ u m * v (m + 2 * r) * δ (m + r))) := by
  ext d
  simp only [coeff_psSum, map_sum]
  have hLHS : ∑ n ∈ Finset.range (d + 1), (β n * δ n).coeff d =
      ∑ n ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
        if r ≤ n then (α r * (u (n - r) * v (n + r) * δ n)).coeff d else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnle : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [hβ n, Finset.sum_mul, map_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ d + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      congr 1; ring
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hord_inner : ∀ m k, k < m → (u m * v (m + 2 * r) * δ (m + r)).coeff k = 0 := by
    intro m k hk
    exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ hδ (m + r) j (by omega)
  have hRHS_r : (α r * psSum (fun m ↦ u m * v (m + 2 * r) * δ (m + r))).coeff d =
      ∑ m ∈ Finset.range (d + 1 - r), (α r * (u m * v (m + 2 * r) * δ (m + r))).coeff d := by
    have htrunc : (α r * psSum (fun m ↦ u m * v (m + 2 * r) * δ (m + r))).coeff d =
        (α r * ∑ m ∈ Finset.range (d + 1), u m * v (m + 2 * r) * δ (m + r)).coeff d :=
      coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_inner (by omega)
    rw [htrunc, Finset.mul_sum, map_sum]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 - r ≤ d + 1)) fun m _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    have hre : α r * (u m * v (m + 2 * r) * δ (m + r)) =
        (α r * u m * v (m + 2 * r)) * δ (m + r) := by ring
    rw [hre]
    exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ hδ (m + r) j (by omega)
  rw [hRHS_r]
  have hfilter : ∑ n ∈ Finset.range (d + 1),
      (if r ≤ n then (α r * (u (n - r) * v (n + r) * δ n)).coeff d else 0) =
      ∑ n ∈ Finset.Ico r (d + 1), (α r * (u (n - r) * v (n + r) * δ n)).coeff d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : r + m - r = m := by omega
  have h2 : r + m + r = m + 2 * r := by omega
  have h3 : r + m = m + r := by omega
  rw [h1, h2, h3]

/-- Finite kernel identity for the **Limiting (Weak) Bailey Lemma**:
`∑_{m=0}^N A^m q^{m²} / ((q; q)_{N-m} (q; q)_m (A q; q)_m) = 1 / ((q; q)_N (A q; q)_N)`. -/
theorem bailey_weak_kernel (A : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        A ^ m * q ^ (m * m) *
          PowerSeries.invOfUnit
            (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q) q m) 1 =
      PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (A * q) q N) 1 := by
  induction N generalizing A with
  | zero => simp [invOfUnit_one_eq_one]
  | succ N ih =>
    have hfac_cc : ((1 - q ^ (N + 1)) * (1 - A * q)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero N), hq]
    apply (isUnit_of_constantCoeff_eq_one hfac_cc).mul_left_cancel
    rw [Finset.mul_sum]
    have hsplit : ∀ m ∈ Finset.range (N + 2),
        ((1 - q ^ (N + 1)) * (1 - A * q)) *
          (A ^ m * q ^ (m * m) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m) 1) =
        (if m ≤ N then
            q ^ m * (1 - A * q ^ (m + 1)) * A ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m) 1
          else 0) +
        (if 1 ≤ m then
            A ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q (m - 1) *
                  qPochhammer (A * q * q) q (m - 1)) 1
          else 0) := by
      intro m hm
      have hmle : m ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hu : IsUnit (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m) :=
        isUnit_of_constantCoeff_eq_one
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
      apply hu.mul_right_cancel
      have hinv := invOfUnit_mul_of_eq_one
        (u := qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
      have hLHS_mul : ((1 - q ^ (N + 1)) * (1 - A * q)) *
            (A ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m) 1) *
            (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m) =
          (1 - q ^ (N + 1)) * (1 - A * q) * A ^ m * q ^ (m * m) := by
        calc _ = (1 - q ^ (N + 1)) * (1 - A * q) * A ^ m * q ^ (m * m) *
              (PowerSeries.invOfUnit
                  (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m) 1 *
                (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m)) := by
                ring
          _ = _ := by rw [hinv, mul_one]
      rw [hLHS_mul, add_mul]
      have hA : (if m ≤ N then
            q ^ m * (1 - A * q ^ (m + 1)) * A ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m) 1
          else 0) * (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m) =
          q ^ m * (1 - q ^ (N + 1 - m)) * (1 - A * q) * A ^ m * q ^ (m * m) := by
        by_cases hle : m ≤ N
        · rw [ite_eq_left hle]
          have hsub : N + 1 - m = (N - m) + 1 := by omega
          rw [hsub]
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m)
            (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
          have hpq : qPochhammer q q (N - m + 1) = qPochhammer q q (N - m) * (1 - q ^ (N - m + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hAq : (1 - A * q ^ (m + 1)) * qPochhammer (A * q) q m =
              (1 - A * q) * qPochhammer (A * q * q) q m := by
            have h1 : qPochhammer (A * q) q (m + 1) =
                qPochhammer (A * q) q m * (1 - A * q ^ (m + 1)) := by
              rw [qPochhammer_succ, mul_assoc, ← pow_succ']
            rw [mul_comm, ← h1, qPochhammer_succ']
          calc q ^ m * (1 - A * q ^ (m + 1)) * A ^ m * q ^ (m * m) *
                PowerSeries.invOfUnit
                  (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m) 1 *
                (qPochhammer q q (N - m + 1) * qPochhammer q q m * qPochhammer (A * q) q m)
              = q ^ m * (1 - q ^ (N - m + 1)) * A ^ m * q ^ (m * m) *
                  ((1 - A * q ^ (m + 1)) * qPochhammer (A * q) q m) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m) 1 *
                    (qPochhammer q q (N - m) * qPochhammer q q m)) := by
                  rw [hpq]; ring
            _ = q ^ m * (1 - q ^ (N - m + 1)) * (1 - A * q) * A ^ m * q ^ (m * m) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m) 1 *
                    (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m)) := by
                  rw [hAq]; ring
            _ = _ := by rw [hinv', mul_one]
        · rw [ite_eq_right hle, zero_mul]
          have hmeq : m = N + 1 := by omega
          rw [hmeq, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, zero_mul]
      have hB : (if 1 ≤ m then
            A ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q (m - 1) *
                  qPochhammer (A * q * q) q (m - 1)) 1
          else 0) * (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (A * q) q m) =
          (1 - q ^ m) * (1 - A * q) * A ^ m * q ^ (m * m) := by
        by_cases h1 : 1 ≤ m
        · rw [ite_eq_left h1]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (A * q * q) q k)
            (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
          have hpq : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hAq : qPochhammer (A * q) q (k + 1) = (1 - A * q) * qPochhammer (A * q * q) q k :=
            qPochhammer_succ' (A * q) q k
          calc A ^ (k + 1) * q ^ ((k + 1) * (k + 1)) *
                PowerSeries.invOfUnit
                  (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1 *
                (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q (k + 1) * qPochhammer (A * q) q (k + 1))
              = (1 - q ^ (k + 1)) * (1 - A * q) * A ^ (k + 1) * q ^ ((k + 1) * (k + 1)) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1 *
                    (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (A * q * q) q k)) := by
                  rw [hpq, hAq]; ring
            _ = _ := by rw [hinv', mul_one]
        · rw [ite_eq_right h1, zero_mul]
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero, sub_self, zero_mul, zero_mul, zero_mul]
      rw [hA, hB]
      have hqadd : q ^ m * q ^ (N + 1 - m) = q ^ (N + 1) := by
        rw [← pow_add, Nat.add_sub_cancel' hmle]
      calc (1 - q ^ (N + 1)) * (1 - A * q) * A ^ m * q ^ (m * m)
          = (q ^ m * (1 - q ^ (N + 1 - m)) + (1 - q ^ m)) *
              (1 - A * q) * A ^ m * q ^ (m * m) := by
                rw [← hqadd]; ring
        _ = _ := by ring

    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ m ∈ Finset.range (N + 2),
        (if m ≤ N then
            q ^ m * (1 - A * q ^ (m + 1)) * A ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (A * q * q) q m) 1
          else 0) =
        ∑ k ∈ Finset.range (N + 1),
          q ^ k * (1 - A * q ^ (k + 1)) * A ^ k * q ^ (k * k) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1 := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hsum2 : ∑ m ∈ Finset.range (N + 2),
        (if 1 ≤ m then
            A ^ m * q ^ (m * m) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q (m - 1) *
                  qPochhammer (A * q * q) q (m - 1)) 1
          else 0) =
        ∑ k ∈ Finset.range (N + 1),
          A ^ (k + 1) * q ^ ((k + 1) * (k + 1)) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1 := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (N + 1),
        (q ^ k * (1 - A * q ^ (k + 1)) * A ^ k * q ^ (k * k) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1 +
          A ^ (k + 1) * q ^ ((k + 1) * (k + 1)) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1) =
        ∑ k ∈ Finset.range (N + 1),
          (A * q) ^ k * q ^ (k * k) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : (k + 1) * (k + 1) = k * k + (k + (k + 1)) := by ring
      have hnum : q ^ k * (1 - A * q ^ (k + 1)) * A ^ k * q ^ (k * k) +
          A ^ (k + 1) * q ^ ((k + 1) * (k + 1)) = (A * q) ^ k * q ^ (k * k) := by
        rw [hexp, pow_add, pow_add, pow_succ, mul_pow]
        ring
      linear_combination hnum *
        PowerSeries.invOfUnit
          (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (A * q * q) q k) 1
    rw [hcomb, ih (A * q)]
    have hu : IsUnit (qPochhammer q q (N + 1) * qPochhammer (A * q) q (N + 1)) :=
      isUnit_of_constantCoeff_eq_one
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one
      (u := qPochhammer q q (N + 1) * qPochhammer (A * q) q (N + 1))
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
    have hinv0 := invOfUnit_mul_of_eq_one
      (u := qPochhammer q q N * qPochhammer (A * q * q) q N)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
    have hpq : qPochhammer q q (N + 1) = qPochhammer q q N * (1 - q ^ (N + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hAq : qPochhammer (A * q) q (N + 1) = (1 - A * q) * qPochhammer (A * q * q) q N :=
      qPochhammer_succ' (A * q) q N
    calc PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (A * q * q) q N) 1 *
          (qPochhammer q q (N + 1) * qPochhammer (A * q) q (N + 1))
        = (1 - q ^ (N + 1)) * (1 - A * q) *
            (PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (A * q * q) q N) 1 *
              (qPochhammer q q N * qPochhammer (A * q * q) q N)) := by
              rw [hpq, hAq]; ring
      _ = (1 - q ^ (N + 1)) * (1 - A * q) := by rw [hinv0, mul_one]
      _ = (1 - q ^ (N + 1)) * (1 - A * q) *
            (PowerSeries.invOfUnit (qPochhammer q q (N + 1) * qPochhammer (A * q) q (N + 1)) 1 *
              (qPochhammer q q (N + 1) * qPochhammer (A * q) q (N + 1))) := by
              rw [hinv1, mul_one]
      _ = _ := by ring


/-- **Limiting Bailey's Lemma** (generates a new Bailey pair `(α', β')` from `(α, β)`):
If `(α, β)` is a Bailey pair relative to `(a, q)`, then
`α'_n = a^n q^{n²} α_n`, `β'_n = ∑_{k=0}^n a^k q^{k²} / (q; q)_{n-k} * β_k`
is also a Bailey pair relative to `(a, q)`. -/
theorem bailey_lemma_weak {a q : R⟦X⟧} (hq : q.constantCoeff = 0) {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair a q α β) :
    IsBaileyPair a q
      (fun n ↦ a ^ n * q ^ (n * n) * α n)
      (fun n ↦ ∑ k ∈ Finset.range (n + 1),
        a ^ k * q ^ (k * k) * PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k) := by
  intro n
  dsimp only
  have hsub : ∑ k ∈ Finset.range (n + 1),
      a ^ k * q ^ (k * k) * PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * (a ^ k * q ^ (k * k) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
        congr 1; ring
      rw [← hinv]; ring
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hreindex : ∑ k ∈ Finset.range (n + 1),
      (if r ≤ k then
        α r * (a ^ k * q ^ (k * k) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
      else 0) =
      (a ^ r * q ^ (r * r) * α r * PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          (a * q ^ (2 * r)) ^ m * q ^ (m * m) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r - m) * qPochhammer q q m *
                qPochhammer (a * q ^ (2 * r) * q) q m) 1 := by
    have hfilter : ∑ k ∈ Finset.range (n + 1),
        (if r ≤ k then
          α r * (a ^ k * q ^ (k * k) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
        else 0) =
        ∑ k ∈ Finset.Ico r (n + 1),
          α r * (a ^ k * q ^ (k * k) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilter, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hlen : n + 1 - r = n - r + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : n - (r + m) = n - r - m := by omega
    have h2 : r + m - r = m := by omega
    have h3 : r + m + r = 2 * r + m := by omega
    have hpoch : qPochhammer (a * q) q (2 * r + m) =
        qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r) * q) q m := by
      rw [qPochhammer_add]
      congr 2; ring
    have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q ^ (2 * r) * q) q m) 1 =
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
      congr 1; rw [hpoch]; ring
    have hexp : (r + m) * (r + m) = r * r + 2 * r * m + m * m := by ring
    rw [h1, h2, h3, hexp, pow_add, pow_add, pow_add, mul_pow, ← pow_mul]
    calc α r * (a ^ r * a ^ m * (q ^ (r * r) * q ^ (2 * r * m) * q ^ (m * m)) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1)
        = (a ^ r * q ^ (r * r) * α r) * (a ^ m * q ^ (2 * r * m) * q ^ (m * m)) *
            (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer q q (n - r - m) * qPochhammer q q m *
                  qPochhammer (a * q ^ (2 * r) * q) q m) 1) := by
            rw [hinv]; ring
      _ = _ := by ring
  rw [hreindex, bailey_weak_kernel (a * q ^ (2 * r)) hq (n - r)]
  have hpoch : qPochhammer (a * q) q (n + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r) := by
    have hadd : n + r = 2 * r + (n - r) := by omega
    rw [hadd, qPochhammer_add]
    congr 2; ring
  have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
    congr 1; rw [hpoch]; ring
  calc a ^ r * q ^ (r * r) * α r * PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r)) 1
      = a ^ r * q ^ (r * r) * α r *
          (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
            PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q ^ (2 * r) * q) q (n - r)) 1) := by
          ring
    _ = a ^ r * q ^ (r * r) * α r *
          PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
          rw [hinv]

/-- Finite kernel identity for the **1-Parameter Bailey Lemma** (arbitrary `ρ`, `c` with
`c.constantCoeff = 0`):
`∑_{m=0}^N (ρ; q)_m (-c)^m q^{m(m-1)/2} / ((q; q)_{N-m} (q; q)_m (ρ c; q)_m)
  = (c; q)_N / ((q; q)_N (ρ c; q)_N)`. -/
theorem bailey_one_param_kernel (ρ : R⟦X⟧) {c q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hq : q.constantCoeff = 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
          PowerSeries.invOfUnit
            (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) 1 =
      qPochhammer c q N *
        PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (ρ * c) q N) 1 := by
  induction N generalizing c with
  | zero => simp [invOfUnit_one_eq_one]
  | succ N ih =>
    have hρc : (ρ * c).constantCoeff = 0 := by simp [hc]
    have hfac_cc : ((1 - q ^ (N + 1)) * (1 - ρ * c)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero N), hq, hc]
    apply (isUnit_of_constantCoeff_eq_one hfac_cc).mul_left_cancel
    rw [Finset.mul_sum]
    have hsplit : ∀ m ∈ Finset.range (N + 2),
        ((1 - q ^ (N + 1)) * (1 - ρ * c)) *
          (qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) 1) =
        (if m ≤ N then
            q ^ m * (1 - ρ * c * q ^ m) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m) 1
          else 0) +
        (if 1 ≤ m then
            qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q (m - 1) *
                  qPochhammer (ρ * c * q) q (m - 1)) 1
          else 0) := by
      intro m hm
      have hmle : m ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hu : IsUnit (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) :=
        isUnit_of_constantCoeff_eq_one
          (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hρc])
      apply hu.mul_right_cancel
      have hinv := invOfUnit_mul_of_eq_one
        (u := qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hρc])
      have hLHS_mul : ((1 - q ^ (N + 1)) * (1 - ρ * c)) *
            (qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) 1) *
            (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) =
          (1 - q ^ (N + 1)) * (1 - ρ * c) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) := by
        calc _ = (1 - q ^ (N + 1)) * (1 - ρ * c) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              (PowerSeries.invOfUnit
                  (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) 1 *
                (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m)) := by
                ring
          _ = _ := by rw [hinv, mul_one]
      rw [hLHS_mul, add_mul]
      have hA : (if m ≤ N then
            q ^ m * (1 - ρ * c * q ^ m) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m) 1
          else 0) * (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) =
          q ^ m * (1 - q ^ (N + 1 - m)) * (1 - ρ * c) * qPochhammer ρ q m * (-c) ^ m *
            q ^ (m * (m - 1) / 2) := by
        by_cases hle : m ≤ N
        · rw [ite_eq_left hle]
          have hsub : N + 1 - m = (N - m) + 1 := by omega
          rw [hsub]
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m)
            (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
          have hpq : qPochhammer q q (N - m + 1) = qPochhammer q q (N - m) * (1 - q ^ (N - m + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hρcq : (1 - ρ * c * q ^ m) * qPochhammer (ρ * c) q m =
              (1 - ρ * c) * qPochhammer (ρ * c * q) q m := by
            rw [mul_comm, ← qPochhammer_succ, qPochhammer_succ']
          calc q ^ m * (1 - ρ * c * q ^ m) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
                PowerSeries.invOfUnit
                  (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m) 1 *
                (qPochhammer q q (N - m + 1) * qPochhammer q q m * qPochhammer (ρ * c) q m)
              = q ^ m * (1 - q ^ (N - m + 1)) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
                  ((1 - ρ * c * q ^ m) * qPochhammer (ρ * c) q m) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m) 1 *
                    (qPochhammer q q (N - m) * qPochhammer q q m)) := by
                  rw [hpq]; ring
            _ = q ^ m * (1 - q ^ (N - m + 1)) * (1 - ρ * c) * qPochhammer ρ q m * (-c) ^ m *
                  q ^ (m * (m - 1) / 2) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m) 1 *
                    (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m)) := by
                  rw [hρcq]; ring
            _ = _ := by rw [hinv', mul_one]
        · rw [ite_eq_right hle, zero_mul]
          have hmeq : m = N + 1 := by omega
          rw [hmeq, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      have hB : (if 1 ≤ m then
            qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q (m - 1) *
                  qPochhammer (ρ * c * q) q (m - 1)) 1
          else 0) * (qPochhammer q q (N + 1 - m) * qPochhammer q q m * qPochhammer (ρ * c) q m) =
          (1 - q ^ m) * (1 - ρ * c) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) := by
        by_cases h1 : 1 ≤ m
        · rw [ite_eq_left h1]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (ρ * c * q) q k)
            (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])
          have hpq : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hρcq : qPochhammer (ρ * c) q (k + 1) = (1 - ρ * c) * qPochhammer (ρ * c * q) q k :=
            qPochhammer_succ' (ρ * c) q k
          calc qPochhammer ρ q (k + 1) * (-c) ^ (k + 1) * q ^ ((k + 1) * k / 2) *
                PowerSeries.invOfUnit
                  (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (ρ * c * q) q k) 1 *
                (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q (k + 1) * qPochhammer (ρ * c) q (k + 1))
              = (1 - q ^ (k + 1)) * (1 - ρ * c) * qPochhammer ρ q (k + 1) * (-c) ^ (k + 1) *
                  q ^ ((k + 1) * k / 2) *
                  (PowerSeries.invOfUnit
                      (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (ρ * c * q) q k) 1 *
                    (qPochhammer q q (N + 1 - (k + 1)) * qPochhammer q q k * qPochhammer (ρ * c * q) q k)) := by
                  rw [hpq, hρcq]; ring
            _ = _ := by rw [hinv', mul_one]
        · rw [ite_eq_right h1, zero_mul]
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero, sub_self, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [hA, hB]
      have hqadd : q ^ m * q ^ (N + 1 - m) = q ^ (N + 1) := by
        rw [← pow_add, Nat.add_sub_cancel' hmle]
      calc (1 - q ^ (N + 1)) * (1 - ρ * c) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2)
          = (q ^ m * (1 - q ^ (N + 1 - m)) + (1 - q ^ m)) *
              (1 - ρ * c) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) := by
                rw [← hqadd]; ring
        _ = _ := by ring

    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ m ∈ Finset.range (N + 2),
        (if m ≤ N then
            q ^ m * (1 - ρ * c * q ^ m) * qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N - m) * qPochhammer q q m * qPochhammer (ρ * c * q) q m) 1
          else 0) =
        ∑ k ∈ Finset.range (N + 1),
          q ^ k * (1 - ρ * c * q ^ k) * qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (ρ * c * q) q k) 1 := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hsum2 : ∑ m ∈ Finset.range (N + 2),
        (if 1 ≤ m then
            qPochhammer ρ q m * (-c) ^ m * q ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit
                (qPochhammer q q (N + 1 - m) * qPochhammer q q (m - 1) *
                  qPochhammer (ρ * c * q) q (m - 1)) 1
          else 0) =
        ∑ k ∈ Finset.range (N + 1),
          qPochhammer ρ q (k + 1) * (-c) ^ (k + 1) * q ^ ((k + 1) * k / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (ρ * c * q) q k) 1 := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (N + 1),
        (q ^ k * (1 - ρ * c * q ^ k) * qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (ρ * c * q) q k) 1 +
          qPochhammer ρ q (k + 1) * (-c) ^ (k + 1) * q ^ ((k + 1) * k / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (ρ * c * q) q k) 1) =
        (1 - c) * ∑ k ∈ Finset.range (N + 1),
          qPochhammer ρ q k * (-(c * q)) ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (ρ * (c * q)) q k) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
          have h2 : 2 ∣ (t + 1) * t := by
            simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
          omega
      have hnum : q ^ k * (1 - ρ * c * q ^ k) * qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) +
          qPochhammer ρ q (k + 1) * (-c) ^ (k + 1) * q ^ ((k + 1) * k / 2) =
          (1 - c) * (qPochhammer ρ q k * (-(c * q)) ^ k * q ^ (k * (k - 1) / 2)) := by
        rw [qPochhammer_succ, pow_succ, hexp, pow_add, show -(c * q) = (-c) * q by ring, mul_pow]
        ring
      have hassoc : ρ * c * q = ρ * (c * q) := mul_assoc ρ c q
      rw [hassoc]
      linear_combination hnum *
        PowerSeries.invOfUnit
          (qPochhammer q q (N - k) * qPochhammer q q k * qPochhammer (ρ * (c * q)) q k) 1
    rw [hcomb, ih (c := c * q) (by simp [hq])]
    have hu : IsUnit (qPochhammer q q (N + 1) * qPochhammer (ρ * c) q (N + 1)) :=
      isUnit_of_constantCoeff_eq_one
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hρc])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one
      (u := qPochhammer q q (N + 1) * qPochhammer (ρ * c) q (N + 1))
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hρc])
    have hinv0 := invOfUnit_mul_of_eq_one
      (u := qPochhammer q q N * qPochhammer (ρ * (c * q)) q N)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one (by simp [hq] : (ρ * (c * q)).constantCoeff = 0)])
    have hpq : qPochhammer q q (N + 1) = qPochhammer q q N * (1 - q ^ (N + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hρcq : qPochhammer (ρ * c) q (N + 1) = (1 - ρ * c) * qPochhammer (ρ * (c * q)) q N := by
      rw [qPochhammer_succ', mul_assoc]
    have hcq : qPochhammer c q (N + 1) = (1 - c) * qPochhammer (c * q) q N :=
      qPochhammer_succ' c q N
    calc (1 - c) * (qPochhammer (c * q) q N *
            PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (ρ * (c * q)) q N) 1) *
          (qPochhammer q q (N + 1) * qPochhammer (ρ * c) q (N + 1))
        = (1 - q ^ (N + 1)) * (1 - ρ * c) * ((1 - c) * qPochhammer (c * q) q N) *
            (PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer (ρ * (c * q)) q N) 1 *
              (qPochhammer q q N * qPochhammer (ρ * (c * q)) q N)) := by
              rw [hpq, hρcq]; ring
      _ = (1 - q ^ (N + 1)) * (1 - ρ * c) * qPochhammer c q (N + 1) := by
            rw [hinv0, mul_one, ← hcq]
      _ = (1 - q ^ (N + 1)) * (1 - ρ * c) * qPochhammer c q (N + 1) *
            (PowerSeries.invOfUnit (qPochhammer q q (N + 1) * qPochhammer (ρ * c) q (N + 1)) 1 *
              (qPochhammer q q (N + 1) * qPochhammer (ρ * c) q (N + 1))) := by
              rw [hinv1, mul_one]
      _ = _ := by ring

/-- **1-Parameter Bailey's Lemma** (arbitrary `ρ`, `c` with `c.constantCoeff = 0` and `a * q = ρ * c`):
If `(α, β)` is a Bailey pair relative to `(a, q)`, then `(α', β')` defined by
* `α'_n = (ρ; q)_n (-c)^n q^{n(n-1)/2} / (c; q)_n * α_n`,
* `β'_n = (1 / (c; q)_n) * ∑_{k=0}^n (ρ; q)_k (-c)^k q^{k(k-1)/2} / (q; q)_{n-k} * β_k`
is also a Bailey pair relative to `(a, q)`. -/
theorem bailey_lemma_one_param {a ρ c q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hq : q.constantCoeff = 0) (haq : a * q = ρ * c)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair a q α β) :
    IsBaileyPair a q
      (fun n ↦ qPochhammer ρ q n * (-c) ^ n * q ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer c q n) 1 * α n)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer c q n) 1 *
        ∑ k ∈ Finset.range (n + 1),
          qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k) := by
  intro n
  dsimp only
  have hsub : ∑ k ∈ Finset.range (n + 1),
      qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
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
        α r * (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
      else 0) =
      ∑ k ∈ Finset.Ico r (n + 1),
        α r * (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hreindex : ∑ m ∈ Finset.range (n - r + 1),
      α r * (qPochhammer ρ q (r + m) * (-c) ^ (r + m) * q ^ ((r + m) * (r + m - 1) / 2) *
        PowerSeries.invOfUnit
          (qPochhammer q q (n - (r + m)) * qPochhammer q q (r + m - r) *
            qPochhammer (a * q) q (r + m + r)) 1) =
      (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) * α r *
        PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          qPochhammer (ρ * q ^ r) q m * (-(c * q ^ r)) ^ m * q ^ (m * (m - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r - m) * qPochhammer q q m *
                qPochhammer (ρ * q ^ r * (c * q ^ r)) q m) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : n - (r + m) = n - r - m := by omega
    have h2 : r + m - r = m := by omega
    have h3 : r + m + r = 2 * r + m := by omega
    have hpoch_aq : qPochhammer (a * q) q (2 * r + m) =
        qPochhammer (a * q) q (2 * r) * qPochhammer (ρ * q ^ r * (c * q ^ r)) q m := by
      rw [qPochhammer_add, haq]
      congr 2
      have hq2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [two_mul, pow_add]
      rw [hq2]; ring
    have hρc_cc : (ρ * q ^ r * (c * q ^ r)).constantCoeff = 0 := by simp [hc]
    have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m *
            qPochhammer (ρ * q ^ r * (c * q ^ r)) q m) 1 =
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hρc_cc])]
      congr 1; rw [hpoch_aq]; ring
    have hexp : (r + m) * (r + m - 1) / 2 = r * (r - 1) / 2 + m * (m - 1) / 2 + r * m := by
      have h2r : 2 ∣ r * (r - 1) := by
        cases r with
        | zero => simp
        | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
      have h2m : 2 ∣ m * (m - 1) := by
        cases m with
        | zero => simp
        | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
      have h2rm : 2 ∣ (r + m) * (r + m - 1) := by
        cases hrm : r + m with
        | zero => simp
        | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
      have hmul : (r + m) * (r + m - 1) = r * (r - 1) + m * (m - 1) + 2 * (r * m) := by
        cases r with
        | zero => simp
        | succ r => cases m <;> simp; ring
      omega
    rw [h1, h2, h3, qPochhammer_add ρ q r m, pow_add, hexp, pow_add, pow_add,
      show -(c * q ^ r) = (-c) * q ^ r by ring, mul_pow, ← pow_mul]
    calc α r * (qPochhammer ρ q r * qPochhammer (ρ * q ^ r) q m * ((-c) ^ r * (-c) ^ m) *
          (q ^ (r * (r - 1) / 2) * q ^ (m * (m - 1) / 2) * q ^ (r * m)) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1)
        = (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) * α r) *
            (qPochhammer (ρ * q ^ r) q m * ((-c) ^ m * q ^ (r * m)) * q ^ (m * (m - 1) / 2)) *
            (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer q q (n - r - m) * qPochhammer q q m *
                  qPochhammer (ρ * q ^ r * (c * q ^ r)) q m) 1) := by
            rw [hinv]; ring
      _ = _ := by ring
  rw [hreindex, bailey_one_param_kernel (ρ * q ^ r) (by simp [hc] : (c * q ^ r).constantCoeff = 0) hq (n - r)]
  have hpoch_c : qPochhammer c q n = qPochhammer c q r * qPochhammer (c * q ^ r) q (n - r) := by
    have hadd : n = r + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
  have hpoch_aq : qPochhammer (a * q) q (n + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (ρ * q ^ r * (c * q ^ r)) q (n - r) := by
    have hadd : n + r = 2 * r + (n - r) := by omega
    rw [hadd, qPochhammer_add, haq]
    congr 2
    have hq2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [two_mul, pow_add]
    rw [hq2]; ring
  have hρc_cc : (ρ * q ^ r * (c * q ^ r)).constantCoeff = 0 := by simp [hc]
  have hinv_aq : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
      PowerSeries.invOfUnit
        (qPochhammer q q (n - r) * qPochhammer (ρ * q ^ r * (c * q ^ r)) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hρc_cc])]
    congr 1; rw [hpoch_aq]; ring
  have hinv_c : PowerSeries.invOfUnit (qPochhammer c q n) 1 * qPochhammer (c * q ^ r) q (n - r) =
      PowerSeries.invOfUnit (qPochhammer c q r) 1 := by
    rw [hpoch_c, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hc r)
      (constantCoeff_qPochhammer_eq_one (by simp [hc]) (n - r)), mul_assoc,
      invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (by simp [hc]) (n - r)), mul_one]
  calc PowerSeries.invOfUnit (qPochhammer c q n) 1 *
        (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) * α r *
          PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          (qPochhammer (c * q ^ r) q (n - r) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r) * qPochhammer (ρ * q ^ r * (c * q ^ r)) q (n - r)) 1))
      = qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
          (PowerSeries.invOfUnit (qPochhammer c q n) 1 * qPochhammer (c * q ^ r) q (n - r)) * α r *
          (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r) * qPochhammer (ρ * q ^ r * (c * q ^ r)) q (n - r)) 1) := by
          ring
    _ = _ := by rw [hinv_c, hinv_aq]

/-- **2-Parameter Bailey's Lemma** (when `a * q = ρ₁ * ρ₂ * w` with `ρ₁, ρ₂, w` having zero
constant term, proved via `qPfaffSaalschutz`):
If `(α, β)` is a Bailey pair relative to `(a, q)`, then `(α', β')` with
* `α'_n = (ρ₁; q)_n (ρ₂; q)_n w^n / ((ρ₂ w; q)_n (ρ₁ w; q)_n) * α_n`,
* `β'_n = (1 / ((ρ₂ w; q)_n (ρ₁ w; q)_n)) * ∑_{k=0}^n (ρ₁; q)_k (ρ₂; q)_k (w; q)_{n-k} w^k / (q; q)_{n-k} * β_k`
is also a Bailey pair relative to `(a, q)`. -/
theorem bailey_lemma_two_param {a ρ₁ ρ₂ w q : R⟦X⟧}
    (hρ₁ : ρ₁.constantCoeff = 0) (hρ₂ : ρ₂.constantCoeff = 0)
    (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) (haq : a * q = ρ₁ * ρ₂ * w)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair a q α β) :
    IsBaileyPair a q
      (fun n ↦ qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 * α n)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
        ∑ k ∈ Finset.range (n + 1),
          qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k) := by
  intro n
  dsimp only
  have hρ₂w : (ρ₂ * w).constantCoeff = 0 := by simp [hw]
  have hρ₁w : (ρ₁ * w).constantCoeff = 0 := by simp [hw]
  have hsub : ∑ k ∈ Finset.range (n + 1),
      qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
        PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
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
        α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1)
      else 0) =
      ∑ k ∈ Finset.Ico r (n + 1),
        α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * qPochhammer w q (n - k) * w ^ k *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer (a * q) q (k + r)) 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hprod_cc : (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)).constantCoeff = 0 := by simp [hw]
  have hreindex : ∑ m ∈ Finset.range (n - r + 1),
      α r * (qPochhammer ρ₁ q (r + m) * qPochhammer ρ₂ q (r + m) * qPochhammer w q (n - (r + m)) *
        w ^ (r + m) *
        PowerSeries.invOfUnit
          (qPochhammer q q (n - (r + m)) * qPochhammer q q (r + m - r) *
            qPochhammer (a * q) q (r + m + r)) 1) =
      (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r *
        PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1) *
        ∑ m ∈ Finset.range (n - r + 1),
          qPochhammer (ρ₁ * q ^ r) q m * qPochhammer (ρ₂ * q ^ r) q m *
            qPochhammer w q (n - r - m) * w ^ m *
            PowerSeries.invOfUnit
              (qPochhammer q q m * qPochhammer q q (n - r - m) *
                qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : n - (r + m) = n - r - m := by omega
    have h2 : r + m - r = m := by omega
    have h3 : r + m + r = 2 * r + m := by omega
    have hpoch_aq : qPochhammer (a * q) q (2 * r + m) =
        qPochhammer (a * q) q (2 * r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m := by
      rw [qPochhammer_add, haq]
      congr 2
      have hq2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [two_mul, pow_add]
      rw [hq2]; ring
    have hinv : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer q q m * qPochhammer q q (n - r - m) *
            qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1 =
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
      congr 1; rw [hpoch_aq]; ring
    rw [h1, h2, h3, qPochhammer_add ρ₁ q r m, qPochhammer_add ρ₂ q r m, pow_add]
    calc α r * (qPochhammer ρ₁ q r * qPochhammer (ρ₁ * q ^ r) q m *
          (qPochhammer ρ₂ q r * qPochhammer (ρ₂ * q ^ r) q m) *
          qPochhammer w q (n - r - m) * (w ^ r * w ^ m) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer (a * q) q (2 * r + m)) 1)
        = (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r) *
            (qPochhammer (ρ₁ * q ^ r) q m * qPochhammer (ρ₂ * q ^ r) q m *
              qPochhammer w q (n - r - m) * w ^ m) *
            (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
              PowerSeries.invOfUnit
                (qPochhammer q q m * qPochhammer q q (n - r - m) *
                  qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q m) 1) := by
            rw [hinv]; ring
      _ = _ := by ring
  rw [hreindex, qPfaffSaalschutz (by simp [hw, hρ₁]) (by simp [hρ₂]) hq (n - r)]
  have hpoch_1 : qPochhammer (ρ₂ * w) q n =
      qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₂ * q ^ r * w) q (n - r) := by
    have hadd : n = r + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
    congr 2; ring
  have hpoch_2 : qPochhammer (ρ₁ * w) q n =
      qPochhammer (ρ₁ * w) q r * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r) := by
    have hadd : n = r + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
    congr 2; ring
  have hpoch_aq : qPochhammer (a * q) q (n + r) =
      qPochhammer (a * q) q (2 * r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r) := by
    have hadd : n + r = 2 * r + (n - r) := by omega
    rw [hadd, qPochhammer_add, haq]
    congr 2
    have hq2 : q ^ (2 * r) = q ^ r * q ^ r := by rw [two_mul, pow_add]
    rw [hq2]; ring
  have hinv_aq : PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
      PowerSeries.invOfUnit
        (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)) 1 := by
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_mul_eq_one hq _)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hprod_cc])]
    congr 1; rw [hpoch_aq]; ring
  have hinv_den : PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
      (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) =
      PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) 1 := by
    have hsplit : qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n =
        (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r) *
        (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)) := by
      rw [hpoch_1, hpoch_2]; ring
    have hcc1 : (qPochhammer (ρ₂ * w) q r * qPochhammer (ρ₁ * w) q r).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hρ₂w, constantCoeff_qPochhammer_eq_one hρ₁w]
    have hcc2 : (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one (by simp [hw] : (ρ₂ * q ^ r * w).constantCoeff = 0),
        constantCoeff_qPochhammer_eq_one (by simp [hw] : (w * (ρ₁ * q ^ r)).constantCoeff = 0)]
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2, mul_assoc, invOfUnit_mul_of_eq_one hcc2, mul_one]
  calc PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
        (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r * α r *
          PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
          (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1))
      = qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * w ^ r *
          (PowerSeries.invOfUnit (qPochhammer (ρ₂ * w) q n * qPochhammer (ρ₁ * w) q n) 1 *
            (qPochhammer (ρ₂ * q ^ r * w) q (n - r) * qPochhammer (w * (ρ₁ * q ^ r)) q (n - r))) *
          α r *
          (PowerSeries.invOfUnit (qPochhammer (a * q) q (2 * r)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - r) * qPochhammer (w * (ρ₁ * q ^ r) * (ρ₂ * q ^ r)) q (n - r)) 1) := by
          ring
    _ = _ := by rw [hinv_den, hinv_aq]

end BaileyChain

end LostNotebook
