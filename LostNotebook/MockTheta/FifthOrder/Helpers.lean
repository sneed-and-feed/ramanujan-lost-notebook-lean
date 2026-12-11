/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.FortyIdentities.Basic

/-!
# Fifth-Order Mock Theta Helpers, Hypergeometric Quotients, and `ψ` Dissections

Shared power-series helpers plus formal proofs of `LN_p130_mt5_chi0_alt`, `LN_p025_mt5_02`,
`LN_p021_mt5_01`, `LN_p022_mt5_06`, and `LN_p131_mt5_05`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.MockTheta

/-! ### Part 1: Shared Formal Power-Series, `qPochhammer`, `psSum`, `negSubst`, and `expand` Helpers -/

section Helpers

variable {R S : Type*} [CommRing R] [CommRing S]

lemma X_pow_mul_left_cancel {k : ℕ} {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ k * f = (X : R⟦X⟧) ^ k * g) : f = g := by
  ext d
  have hd := congrArg (PowerSeries.coeff (d + k)) h
  simp only [PowerSeries.coeff_X_pow_mul', Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hd
  exact hd

lemma neg_one_pow_mul_self (k : ℕ) : (-1 : R⟦X⟧) ^ (k * k) = (-1 : R⟦X⟧) ^ k := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h2 : t + t = 2 * t := by ring
    simp [h2, pow_mul]
  · have h1 : (2 * t + 1) * (2 * t + 1) = 2 * (2 * t * t + 2 * t) + 1 := by ring
    simp [h1, pow_succ, pow_mul]

lemma expand_qPochhammerInf_gen {k : ℕ} (hk : k ≠ 0) {a q : R⟦X⟧}
    (_ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    (qPochhammerInf a q).expand k hk = qPochhammerInf (a.expand k hk) (q.expand k hk) :=
  expand_qPochhammerInf hk hq

lemma negSubst_invOfUnit_of_eq_one {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    negSubst R (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (negSubst R u) 1 := by
  have hnu : (negSubst R u).constantCoeff = 1 := by simp [hu]
  apply (isUnit_of_constantCoeff_eq_one hnu).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hnu]

lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk =
      PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have heu : (u.expand k hk).constantCoeff = 1 := by simp [hu]
  apply (isUnit_of_constantCoeff_eq_one heu).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one heu]

lemma negSubst_qPochhammer (a q : R⟦X⟧) (n : ℕ) :
    negSubst R (qPochhammer a q n) = qPochhammer (negSubst R a) (negSubst R q) n :=
  map_qPochhammer (negSubst R) a q n

lemma expand_qPochhammer {k : ℕ} (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    simp only [qPochhammer_succ, map_mul, map_sub, map_one, map_pow, ih]

lemma negSubst_psSum (f : ℕ → R⟦X⟧) :
    negSubst R (psSum f) = psSum (fun n ↦ negSubst R (f n)) := by
  ext d
  simp only [coeff_negSubst, coeff_psSum, map_sum, Finset.mul_sum]

lemma expand_psSum {k : ℕ} (hk : k ≠ 0) {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    (psSum f).expand k hk = psSum (fun n ↦ (f n).expand k hk) := by
  ext d
  by_cases hdiv : k ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, coeff_psSum_eq_sum hf (N := k * m + 1) (by
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      nlinarith), coeff_psSum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, coeff_psSum, map_sum]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv

/-- Product of opposite-sign finite q-Pochhammer symbols:
`(a; q)_n * (-a; q)_n = (a²; q²)_n`. -/
lemma qPochhammer_mul_neg (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q n * qPochhammer (-a) q n = qPochhammer (a ^ 2) (q ^ 2) n := by
  unfold qPochhammer
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [sq, sq, mul_pow]
  ring

/-- Even-length split of a finite q-Pochhammer symbol:
`(a; q)_{2n} = (a; q²)_n * (a q; q²)_n`. -/
lemma qPochhammer_two_mul (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (2 * n) = qPochhammer a (q ^ 2) n * qPochhammer (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, qPochhammer_succ, qPochhammer_succ, ih,
      qPochhammer_succ, qPochhammer_succ]
    have h1 : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
    have h2 : a * q * q ^ (2 * n) = a * q ^ (2 * n + 1) := by rw [pow_succ, mul_assoc, mul_comm q]
    rw [h1, h2]
    ring

/-- Odd-length split of a finite q-Pochhammer symbol:
`(a; q)_{2n+1} = (a; q²)_{n+1} * (a q; q²)_n`. -/
lemma qPochhammer_two_mul_succ (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (2 * n + 1) = qPochhammer a (q ^ 2) (n + 1) * qPochhammer (a * q) (q ^ 2) n := by
  rw [qPochhammer_succ, qPochhammer_two_mul, qPochhammer_succ, ← pow_mul]
  ring

lemma qPochhammer_shift_denom (n : ℕ) :
    qPochhammer (X : R⟦X⟧) X (2 * n) =
      qPochhammer (X : R⟦X⟧) X n * qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n := by
  have h := qPochhammer_add (X : R⟦X⟧) X n n
  rw [← two_mul, ← pow_succ'] at h
  exact h

lemma qPochhammer_shift_denom_succ (n : ℕ) :
    qPochhammer (X : R⟦X⟧) X (2 * n + 1) =
      qPochhammer (X : R⟦X⟧) X n * qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1) := by
  have h := qPochhammer_add (X : R⟦X⟧) X n (n + 1)
  rw [show n + (n + 1) = 2 * n + 1 by ring, ← pow_succ'] at h
  exact h

/-- `(X^{n+1}; X)_n = (X; X²)_n * (-X; X)_n`. -/
lemma qPochhammer_chi0_denom (n : ℕ) :
    qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n =
      qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer (-X : R⟦X⟧) X n := by
  have h1 := qPochhammer_shift_denom (R := R) n
  have h2 := qPochhammer_two_mul (X : R⟦X⟧) X n
  have h3 := qPochhammer_mul_neg (X : R⟦X⟧) X n
  have hmul : qPochhammer (X : R⟦X⟧) X n * qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n =
      qPochhammer (X : R⟦X⟧) X n *
        (qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer (-X : R⟦X⟧) X n) := by
    rw [← h1, h2]
    have hsq : qPochhammer ((X : R⟦X⟧) * X) (X ^ 2) n =
        qPochhammer (X : R⟦X⟧) X n * qPochhammer (-X : R⟦X⟧) X n := by
      rw [← sq]; exact h3.symm
    rw [hsq]
    ring
  exact (isUnit_of_constantCoeff_eq_one
    (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n)).mul_left_cancel hmul

/-- `(X^{n+1}; X)_{n+1} = (X; X²)_{n+1} * (-X; X)_n`. -/
lemma qPochhammer_chi1_denom (n : ℕ) :
    qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1) =
      qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer (-X : R⟦X⟧) X n := by
  have h1 := qPochhammer_shift_denom_succ (R := R) n
  have h2 := qPochhammer_two_mul_succ (X : R⟦X⟧) X n
  have h3 := qPochhammer_mul_neg (X : R⟦X⟧) X n
  have hmul : qPochhammer (X : R⟦X⟧) X n * qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1) =
      qPochhammer (X : R⟦X⟧) X n *
        (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer (-X : R⟦X⟧) X n) := by
    rw [← h1, h2]
    have hsq : qPochhammer ((X : R⟦X⟧) * X) (X ^ 2) n =
        qPochhammer (X : R⟦X⟧) X n * qPochhammer (-X : R⟦X⟧) X n := by
      rw [← sq]; exact h3.symm
    rw [hsq]
    ring
  exact (isUnit_of_constantCoeff_eq_one
    (constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n)).mul_left_cancel hmul

lemma qPochhammerInf_mul_invOfUnit_qPochhammer {a q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammerInf a q * PowerSeries.invOfUnit (qPochhammer a q n) 1 =
      qPochhammerInf (a * q ^ n) q := by
  rw [qPochhammerInf_eq_qPochhammer_mul_shift hq n]
  calc qPochhammer a q n * qPochhammerInf (a * q ^ n) q *
        PowerSeries.invOfUnit (qPochhammer a q n) 1
      = (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer a q n) 1) *
          qPochhammerInf (a * q ^ n) q := by ring
    _ = qPochhammerInf (a * q ^ n) q := by
          rw [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one ha n), one_mul]

lemma euler_qBinom_zero_inv {q z : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n) =
      PowerSeries.invOfUnit (qPochhammerInf z q) 1 := by
  apply (isUnit_qPochhammerInf hz).mul_left_cancel
  rw [euler_qBinom_zero hq hz, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hz)]

lemma qPochhammerInf_mul_invOfUnit_shift {a q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammerInf a q * PowerSeries.invOfUnit (qPochhammerInf (a * q ^ n) q) 1 =
      qPochhammer a q n := by
  have han : (a * q ^ n).constantCoeff = 0 := by simp [ha]
  rw [qPochhammerInf_eq_qPochhammer_mul_shift hq n, mul_assoc,
    mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one han), mul_one]

lemma ramanujanPsi_eq_eulerProdPow_two_mul_neg (R : Type*) [CommRing R] :
    ramanujanPsi R = eulerProdPow R 2 * qPochhammerInf (-X : R⟦X⟧) X := by
  apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) PowerSeries.constantCoeff_X).mul_left_cancel
  calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R
      = eulerProdPow R 2 := ramanujanPsi_mul_qPochhammerInf R
    _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) * eulerProdPow R 2 := by
          rw [euler_odd_distinct R, one_mul]
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (eulerProdPow R 2 * qPochhammerInf (-X : R⟦X⟧) X) := by
          ring

lemma ramanujanPsi_eq_chi_mul_eulerProdPow_four (R : Type*) [CommRing R] :
    ramanujanPsi R = qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 := by
  rw [ramanujanPsi_eq_eulerProdPow_two_mul_neg R]
  have hsplit := qPochhammerInf_multisection (a := (-X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 2) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
    pow_one] at hsplit
  have hneg2 : (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) := by rw [sq]; ring
  rw [hneg2] at hsplit
  have h4 : eulerProdPow R 2 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow R 4 := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2) (by simp)
    rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
    exact h
  rw [hsplit]
  calc eulerProdPow R 2 * (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2))
      = qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          (eulerProdPow R 2 * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2)) := by ring
    _ = qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4 := by rw [h4]

/-- Even/odd splitting of a formal infinite sum `psSum f`. -/
lemma psSum_even_odd {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = psSum (fun m ↦ f (2 * m)) + psSum (fun m ↦ f (2 * m + 1)) := by
  have hf_even : ∀ m d, d < m → (f (2 * m)).coeff d = 0 := fun m d hd ↦ hf (2 * m) d (by omega)
  have hf_odd : ∀ m d, d < m → (f (2 * m + 1)).coeff d = 0 := fun m d hd ↦ hf (2 * m + 1) d (by omega)
  ext d
  rw [map_add, coeff_psSum_eq_sum hf (N := 2 * (d + 1)) (by omega),
    coeff_psSum_eq_sum hf_even (N := d + 1) (by omega),
    coeff_psSum_eq_sum hf_odd (N := d + 1) (by omega),
    map_sum, map_sum, map_sum]
  set M := d + 1
  have hsplit : Finset.range (2 * M) =
      (Finset.range M).image (fun m ↦ 2 * m) ∪ (Finset.range M).image (fun m ↦ 2 * m + 1) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hn
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; exact ⟨m, by omega, by ring⟩
      · right; exact ⟨m, by omega, by ring⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range M).image (fun m ↦ 2 * m))
      ((Finset.range M).image (fun m ↦ 2 * m + 1)) := by
    rw [Finset.disjoint_left]
    rintro z hz1 hz2
    simp only [Finset.mem_image] at hz1 hz2
    rcases hz1 with ⟨a, _, rfl⟩
    rcases hz2 with ⟨b, _, hb⟩
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]

/-- Diagonal Cauchy re-indexing of a double formal sum:
`∑_{r ≥ 0} ∑_{k ≥ 0} F r k = ∑_{m ≥ 0} ∑_{k=0}^m F (m - k) k` whenever `(F r k).coeff d = 0` for `d < r + k`. -/
lemma psSum_diagonal {F : ℕ → ℕ → R⟦X⟧}
    (hF : ∀ r k d, d < r + k → (F r k).coeff d = 0) :
    psSum (fun r ↦ psSum (fun k ↦ F r k)) =
      psSum (fun m ↦ ∑ k ∈ Finset.range (m + 1), F (m - k) k) := by
  ext d
  simp only [coeff_psSum, map_sum]
  have hL : ∑ r ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1), (F r k).coeff d =
      ∑ r ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
        if r + k ≤ d then (F r k).coeff d else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · exact hF r k d (by omega)
  have hR : ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (m + 1), (F (m - k) k).coeff d =
      ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
        if k ≤ m then (F (m - k) k).coeff d else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ d + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [hL, hR]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ∑ r ∈ Finset.range (d + 1), (if r + k ≤ d then (F r k).coeff d else 0) =
      ∑ r ∈ Finset.range (d - k + 1), (F r k).coeff d := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d - k + 1 ≤ d + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (by have := Finset.mem_range.mp hr; omega)]
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  have h2 : ∑ m ∈ Finset.range (d + 1), (if k ≤ m then (F (m - k) k).coeff d else 0) =
      ∑ m ∈ Finset.Ico k (d + 1), (F (m - k) k).coeff d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range, show d + 1 - k = d - k + 1 by omega]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

lemma coeff_X_pow_mul_eq_zero_of_lt (f : R⟦X⟧) {m d : ℕ} (h : d < m) :
    ((X : R⟦X⟧) ^ m * f).coeff d = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

lemma rogersGSum_eq_psSum (R : Type*) [CommRing R] :
    rogersGSum R = psSum (fun n ↦ (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) := by
  ext d; rfl

lemma rogersHSum_eq_psSum (R : Type*) [CommRing R] :
    rogersHSum R = psSum (fun n ↦ (X : R⟦X⟧) ^ (n * (n + 1)) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) := by
  ext d; rfl

end Helpers

/-! ### Part 2: Alternative Series for `χ₀(q)` and Hypergeometric Quotients
    (`LN_p130_mt5_chi0_alt`, `LN_p025_mt5_02`, `LN_p021_mt5_01`) -/

section QuotientsAndChi0Alt

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p130_mt5_chi0_alt
Alternative Eulerian series for 5th-order `χ₀(q)` (Last Letter p. 130 bottom; LN p. 25 line 4):
`χ₀(q) = 1 + ∑_{n ≥ 1} q^{2n-1} / (q^n; q)_n`. -/
theorem LN_p130_mt5_chi0_alt :
    chi0_5 R = 1 + psSum fun m ↦ (X : R⟦X⟧) ^ (2 * m + 1) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (m + 1)) X (m + 1)) 1 := by
  have h1 : ∀ n : ℕ,
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1 -
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1 =
      (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1 := by
    intro n
    have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp [map_pow]) (n + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp [map_pow]) (n + 1)
    have hcc3 : (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 2)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp [map_pow]) (n + 2)
    apply (isUnit_of_constantCoeff_eq_one hcc3).mul_left_cancel
    have hL1 : qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 2) =
        qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1) * (1 - (X : R⟦X⟧) ^ (2 * n + 2)) := by
      rw [qPochhammer_succ, ← pow_add, show (n + 1) + (n + 1) = 2 * n + 2 by ring]
    have hL2 : qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 2) =
        (1 - (X : R⟦X⟧) ^ (n + 1)) * qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1) := by
      rw [qPochhammer_succ', ← pow_succ]
    rw [mul_sub]
    have hA : qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1 =
        1 - (X : R⟦X⟧) ^ (2 * n + 2) := by
      rw [hL1, mul_right_comm, mul_invOfUnit_of_eq_one hcc1, one_mul]
    have hB : qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1 =
        1 - (X : R⟦X⟧) ^ (n + 1) := by
      rw [hL2, mul_assoc, mul_invOfUnit_of_eq_one hcc2, mul_one]
    have hC : qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 2) *
        ((X : R⟦X⟧) ^ (n + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1) =
        (1 - (X : R⟦X⟧) ^ (n + 1)) * (X : R⟦X⟧) ^ (n + 1) := by
      rw [← mul_assoc, mul_comm (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 2)), mul_assoc, hB]
      ring
    rw [hA, hB, hC]
    have hpow : (X : R⟦X⟧) ^ (2 * n + 2) = (X : R⟦X⟧) ^ (n + 1) * (X : R⟦X⟧) ^ (n + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]; ring
  have h2 : ∀ n : ℕ,
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1 -
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1 =
      (X : R⟦X⟧) ^ (2 * n + 3) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1 := by
    intro n
    have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp [map_pow]) (n + 2)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp [map_pow]) (n + 1)
    apply (isUnit_of_constantCoeff_eq_one hcc1).mul_left_cancel
    have hL : qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2) =
        qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1) * (1 - (X : R⟦X⟧) ^ (2 * n + 3)) := by
      rw [qPochhammer_succ, ← pow_add, show (n + 2) + (n + 1) = 2 * n + 3 by ring]
    rw [mul_sub, mul_invOfUnit_of_eq_one hcc1]
    have hB : qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1 =
        1 - (X : R⟦X⟧) ^ (2 * n + 3) := by
      rw [hL, mul_right_comm, mul_invOfUnit_of_eq_one hcc2, one_mul]
    have hC : qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2) *
        ((X : R⟦X⟧) ^ (2 * n + 3) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1) =
        (X : R⟦X⟧) ^ (2 * n + 3) := by
      rw [mul_left_comm, mul_invOfUnit_of_eq_one hcc1, mul_one]
    rw [hB, hC]; ring
  have htele : ∀ n : ℕ,
      (X : R⟦X⟧) ^ (n + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1 -
        (X : R⟦X⟧) ^ (2 * n + 3) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1 =
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1 -
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1 := by
    intro n
    rw [← h1 n, ← h2 n]; ring
  have hbase : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X 1) 1 - 1 =
      (X : R⟦X⟧) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X 1) 1 := by
    have hcc : (qPochhammer (X : R⟦X⟧) X 1).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X 1
    apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
    rw [mul_sub, mul_invOfUnit_of_eq_one hcc, mul_one, mul_left_comm, mul_invOfUnit_of_eq_one hcc,
      mul_one, qPochhammer_one]
    ring
  have hchi0_succ : chi0_5 R = 1 + psSum fun n ↦ (X : R⟦X⟧) ^ (n + 1) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1 := by
    unfold chi0_5
    rw [psSum_succ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ hd)]
    simp [invOfUnit_one_eq_one]
  have hrhs_succ : psSum (fun m ↦ (X : R⟦X⟧) ^ (2 * m + 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (m + 1)) X (m + 1)) 1) =
      (X : R⟦X⟧) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X 1) 1 +
        psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n + 3) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1 := by
    rw [psSum_succ (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by omega))]
    simp only [Nat.mul_zero, zero_add, pow_one]
    congr 1
  rw [hchi0_succ, hrhs_succ]
  suffices hdiff : psSum (fun n ↦ (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 1)) 1) -
      psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n + 3) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1) =
      (X : R⟦X⟧) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X 1) 1 by
    linear_combination hdiff
  rw [← psSum_sub, psSum_congr htele]
  ext d
  rw [coeff_psSum, ← hbase]
  let g : ℕ → R⟦X⟧ := fun k ↦ PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (k + 1)) X (k + 1)) 1
  have hsum_tele : ∑ n ∈ Finset.range (d + 1), (g n - g (n + 1)) = g 0 - g (d + 1) := by
    clear h1 h2 htele hchi0_succ hrhs_succ hbase
    induction (d + 1) with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_eq : (∑ n ∈ Finset.range (d + 1),
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1 -
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 2)) X (n + 2)) 1)) =
      g 0 - g (d + 1) := by
    exact hsum_tele
  have hg0 : g 0 = PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X 1) 1 := by
    simp [g]
  rw [hsum_eq, hg0, map_sub, map_sub]
  congr 1
  -- Show `(g (d + 1) - 1).coeff d = 0` since `qPochhammer (X^(d+2)) X (d+2) ≡ 1 (mod X^(d+2))`
  have hpoch_mod : ∀ j ≤ d, (qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X (d + 2) - 1).coeff j = 0 := by
    have hgen : ∀ m : ℕ, ∀ j ≤ d, (qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X m - 1).coeff j = 0 := by
      intro m
      induction m with
      | zero => intro j _; simp
      | succ m ih =>
        intro j hj
        rw [qPochhammer_succ]
        have hre : qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X m * (1 - (X : R⟦X⟧) ^ (d + 2) * X ^ m) - 1 =
            (qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X m - 1) -
              (X : R⟦X⟧) ^ (d + 2) * (qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X m * X ^ m) := by ring
        rw [hre, map_sub, ih j hj, coeff_X_pow_mul_eq_zero_of_lt _ (by omega), sub_self]
    exact hgen (d + 2)
  have hcc : (qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X (d + 2)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [map_pow]) (d + 2)
  have hdiff_g : g (d + 1) - 1 = -g (d + 1) * (qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X (d + 2) - 1) := by
    have hg : g (d + 1) = PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (d + 2)) X (d + 2)) 1 := rfl
    rw [hg]
    have hinv := invOfUnit_mul_of_eq_one hcc
    linear_combination hinv
  have h0 : (g (d + 1) - 1).coeff d = 0 := by
    rw [hdiff_g]
    exact coeff_mul_eq_zero_of_right_forall_le hpoch_mod
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- Catalog ID: LN_p025_mt5_02
Lost Notebook Book p. 25, lines 10–11 (cleared-denominator form over any `CommRing R`):
`φ(-q) * ∑_{n ≥ 0} q^n / ((q; q)_n (q; q²)_n) = φ₀(-q)`. -/
theorem LN_p025_mt5_02_cleared :
    negSubst R (ramanujanPhi R) *
        psSum (fun n ↦ (X : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n * qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1) =
      negSubst R (phi0_5 R) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [negSubst_ramanujanPhi_eq_prod R]
  have hord1 : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n * qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ hd
  rw [mul_assoc, ← psSum_mul_left (qPochhammerInf (X : R⟦X⟧) (X ^ 2)) hord1]
  have hstep1 : psSum (fun n ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n * qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1)) =
      psSum (fun n ↦ psSum (fun k ↦
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * ((X : R⟦X⟧) ^ (2 * k + 1)) ^ n))) := by
    refine psSum_congr fun n ↦ ?_
    have hcc1 : (qPochhammer (X : R⟦X⟧) X n).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hX n
    have hcc2 : (qPochhammer (X : R⟦X⟧) (X ^ 2) n).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hX n
    rw [← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 n
      rw [← pow_mul, ← pow_succ'] at h
      exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ n *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1)) =
        ((X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    rw [hre, ← euler_qBinom_alt hX2 (by simp [map_pow] : ((X : R⟦X⟧) ^ (2 * n + 1)).constantCoeff = 0)]
    rw [← psSum_mul_left _ (fun k d hd ↦
      coeff_mul_pow_eq_zero_of_lt (by simp [map_pow] : ((X : R⟦X⟧) ^ (2 * n + 1)).constantCoeff = 0) hd)]
    refine psSum_congr fun k ↦ ?_
    have hexp : (X : R⟦X⟧) ^ n * (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k) =
        (X : R⟦X⟧) ^ (k * k) * ((X : R⟦X⟧) ^ (2 * k + 1)) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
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
      nlinarith
    calc (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ n * (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 := by ring
      _ = _ := by rw [hexp]; ring
  rw [hstep1, psSum_swap]
  have hstep2 : psSum (fun k ↦ psSum (fun n ↦
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * ((X : R⟦X⟧) ^ (2 * k + 1)) ^ n))) =
      psSum (fun k ↦ (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 1)) X) 1) := by
    refine psSum_congr fun k ↦ ?_
    have hz : ((X : R⟦X⟧) ^ (2 * k + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [psSum_mul_left _ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd),
      euler_qBinom_zero_inv hX hz]
  rw [hstep2]
  have hord2 : ∀ k d, d < k →
      ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 1)) X) 1).coeff d = 0 := by
    intro k d hd
    have hre : (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 1)) X) 1 =
        (X : R⟦X⟧) ^ (k * k) * ((-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 1)) X) 1) := by ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  rw [← psSum_mul_left (eulerProd R) hord2, phi0_5, negSubst_psSum]
  refine psSum_congr fun k ↦ ?_
  have hcancel : eulerProd R * PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 1)) X) 1 =
      qPochhammer (X : R⟦X⟧) X (2 * k) := by
    have h := qPochhammerInf_mul_invOfUnit_shift (a := (X : R⟦X⟧)) (q := X) hX hX (2 * k)
    rw [← pow_succ'] at h
    exact h
  have hsplit : qPochhammer (X : R⟦X⟧) X (2 * k) =
      qPochhammer (X : R⟦X⟧) (X ^ 2) k * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k := by
    have h := qPochhammer_two_mul (X : R⟦X⟧) X k
    rw [← sq] at h
    exact h
  have hinv2 := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k)
  have hneg : negSubst R ((X : R⟦X⟧) ^ (k * k) * qPochhammer (-X : R⟦X⟧) (X ^ 2) k) =
      (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer (X : R⟦X⟧) (X ^ 2) k := by
    rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
      map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
    rw [neg_one_pow_mul_self]
  rw [hneg]
  calc eulerProd R *
        ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 1)) X) 1)
      = (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          (eulerProd R * PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 1)) X) 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
    _ = (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer (X : R⟦X⟧) (X ^ 2) k *
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
          rw [hcancel, hsplit]; ring
    _ = _ := by rw [hinv2, mul_one]

/-- Catalog ID: LN_p025_mt5_02
Field-inverse form over any `[Field K]`:
`∑_{n ≥ 0} q^n / ((q; q)_n (q; q²)_n) = φ₀(-q) / φ(-q)`. -/
theorem LN_p025_mt5_02 {K : Type*} [Field K] :
    psSum (fun n ↦ (X : K⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer (X : K⟦X⟧) X n * qPochhammer (X : K⟦X⟧) (X ^ 2) n) 1) =
      negSubst K (phi0_5 K) * (negSubst K (ramanujanPhi K))⁻¹ :=
  eq_mul_inv_of_mul_eq ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K)) (by
    rw [mul_comm]; exact LN_p025_mt5_02_cleared K)

/-- Catalog ID: LN_p021_mt5_01
Lost Notebook Book p. 21, middle (cleared-denominator form over any `CommRing R`):
`ψ₁(q) = ψ(q) * ∑_{n ≥ 0} q^{2n} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
theorem LN_p021_mt5_01_cleared :
    psi1_5 R = ramanujanPsi R *
      psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  symm
  rw [ramanujanPsi_eq_eulerProdPow_two_mul_neg R]
  have hdenom : ∀ n : ℕ,
      qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n =
        qPochhammer (-X : R⟦X⟧) X (2 * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n := by
    intro n
    have h4 : qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n := by
      have h := (qPochhammer_mul_neg ((X : R⟦X⟧) ^ 2) (X ^ 2) n).symm
      rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      exact h
    have h2n : qPochhammer (-X : R⟦X⟧) X (2 * n) =
        qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n := by
      have h := qPochhammer_two_mul (-X : R⟦X⟧) X n
      rw [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by rw [sq]; ring] at h
      exact h
    rw [h4, h2n]; ring
  simp_rw [hdenom]
  have hord1 : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) X (2 * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by omega)
  rw [mul_assoc, ← psSum_mul_left (qPochhammerInf (-X : R⟦X⟧) X) hord1]
  have hstep1 : psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) X *
        ((X : R⟦X⟧) ^ (2 * n) *
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) X (2 * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)) =
      psSum (fun n ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ triNat k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) := by
    refine psSum_congr fun n ↦ ?_
    have hcc1 : (qPochhammer (-X : R⟦X⟧) X (2 * n)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX (2 * n)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 n
    rw [← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (-X : R⟦X⟧) X *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1 =
        qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 1))) X := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X) hnegX hX (2 * n)
      rw [neg_mul, ← pow_succ'] at h
      exact h
    have hre : qPochhammerInf (-X : R⟦X⟧) X *
          ((X : R⟦X⟧) ^ (2 * n) *
            (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)) =
        ((X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) *
          qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 1))) X := by
      rw [← hshift]; ring
    have hz : (-((X : R⟦X⟧) ^ (2 * n + 1))).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 1))) ^ k =
        ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k := by
      rw [show -((X : R⟦X⟧) ^ (2 * n + 1)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (2 * n + 1) by ring,
        mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hexp : (X : R⟦X⟧) ^ (2 * n) * ((X : R⟦X⟧) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k) =
        (X : R⟦X⟧) ^ triNat k * ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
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
      nlinarith
    calc (X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
          ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            (-((X : R⟦X⟧) ^ (2 * n + 1))) ^ k)
        = ((X : R⟦X⟧) ^ (2 * n) * ((X : R⟦X⟧) ^ (k * (k - 1) / 2) *
            ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 1))) ^ k))) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 := by ring
      _ = _ := by rw [hsign, hexp]; ring
  rw [hstep1, psSum_swap]
  have hstep2 : psSum (fun k ↦ psSum (fun n ↦
        (X : R⟦X⟧) ^ triNat k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ triNat k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1) := by
    refine psSum_congr fun k ↦ ?_
    have hz : ((X : R⟦X⟧) ^ (2 * k + 2)).constantCoeff = 0 := by simp [map_pow]
    rw [psSum_mul_left _ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd),
      euler_qBinom_zero_inv hX2 hz]
  rw [hstep2]
  have hord2 : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ triNat k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1).coeff d = 0 := by
    intro k d hd
    have htri := two_mul_triNat k
    have hre : (X : R⟦X⟧) ^ triNat k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1 =
        (X : R⟦X⟧) ^ triNat k * (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1) := by ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  rw [← psSum_mul_left (eulerProdPow R 2) hord2, psi1_5]
  refine psSum_congr fun k ↦ ?_
  have hcancel : eulerProdPow R 2 *
      PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1 =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k := by
    have h := qPochhammerInf_mul_invOfUnit_shift (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2) hX2 hX2 k
    rw [← pow_mul, ← pow_add, show 2 + 2 * k = 2 * k + 2 by ring] at h
    exact h
  have hsplit : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k =
      qPochhammer (X : R⟦X⟧) X k * qPochhammer (-X : R⟦X⟧) X k :=
    (qPochhammer_mul_neg (X : R⟦X⟧) X k).symm
  have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hX k)
  calc eulerProdPow R 2 *
        ((X : R⟦X⟧) ^ triNat k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1)
      = (X : R⟦X⟧) ^ triNat k *
          (eulerProdPow R 2 *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by ring
    _ = (X : R⟦X⟧) ^ triNat k * qPochhammer (-X : R⟦X⟧) X k *
          (qPochhammer (X : R⟦X⟧) X k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) := by
          rw [hcancel, hsplit]; ring
    _ = _ := by rw [hinv, mul_one]

/-- Catalog ID: LN_p021_mt5_01
Field-inverse form over any `[Field K]`:
`ψ₁(q) / ψ(q) = ∑_{n ≥ 0} q^{2n} / ((-q; q²)_n (q⁴; q⁴)_n)`. -/
theorem LN_p021_mt5_01 {K : Type*} [Field K] :
    psi1_5 K * (ramanujanPsi K)⁻¹ =
      psSum fun n ↦ (X : K⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : K⟦X⟧) (X ^ 2) n * qPochhammer ((X : K⟦X⟧) ^ 4) (X ^ 4) n) 1 :=
  (eq_mul_inv_of_mul_eq (isUnit_ramanujanPsi K) (by
    rw [mul_comm]; exact (LN_p021_mt5_01_cleared K).symm)).symm

end QuotientsAndChi0Alt

/-! ### Part 3: Even/Odd Dissections of `ψ₁(q)` and `ψ₀(q)` (`LN_p022_mt5_06`, `LN_p131_mt5_05`) -/

section PsiDissections

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p022_mt5_06
Lost Notebook Book p. 22, lines 6–7 (over any `CommRing R`):
`ψ₁(q) - q F₁(q²) = ψ(q²) G(q⁴)`. -/
theorem LN_p022_mt5_06 :
    psi1_5 R - X * (F1_5 R).expand 2 (by decide) =
      (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  suffices hsum : psi1_5 R =
      (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) +
        X * (F1_5 R).expand 2 (by decide) by
    linear_combination hsum
  conv_lhs => rw [LN_p021_mt5_01_cleared R, ramanujanPsi_eq_chi_mul_eulerProdPow_four R]
  have hord1 : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by omega)
  rw [mul_comm (qPochhammerInf (-X : R⟦X⟧) (X ^ 2)), mul_assoc,
    ← psSum_mul_left (qPochhammerInf (-X : R⟦X⟧) (X ^ 2)) hord1]
  have hstep1 : psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (2 * n) *
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1)) =
      psSum (fun n ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ (k * k) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) := by
    refine psSum_congr fun n ↦ ?_
    have hcc1 : (qPochhammer (-X : R⟦X⟧) (X ^ 2) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX n
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX4 n
    rw [← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) n) 1 =
        qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 1))) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X ^ 2) hnegX hX2 n
      rw [neg_mul, ← pow_mul, ← pow_succ'] at h
      exact h
    have hre : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (2 * n) *
            (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) n) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1)) =
        ((X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) *
          qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 1))) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : (-((X : R⟦X⟧) ^ (2 * n + 1))).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 1))) ^ k =
        ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k := by
      rw [show -((X : R⟦X⟧) ^ (2 * n + 1)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (2 * n + 1) by ring,
        mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hexp : (X : R⟦X⟧) ^ (2 * n) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k) =
        (X : R⟦X⟧) ^ (k * k) * ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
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
      nlinarith
    calc (X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            (-((X : R⟦X⟧) ^ (2 * n + 1))) ^ k)
        = ((X : R⟦X⟧) ^ (2 * n) * (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 1))) ^ k))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by ring
      _ = _ := by rw [hsign, hexp]; ring
  rw [hstep1, psSum_swap]
  have hstep2 : psSum (fun k ↦ psSum (fun n ↦
        (X : R⟦X⟧) ^ (k * k) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (k * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1) := by
    refine psSum_congr fun k ↦ ?_
    have hz : ((X : R⟦X⟧) ^ (2 * k + 2)).constantCoeff = 0 := by simp [map_pow]
    rw [psSum_mul_left _ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd),
      euler_qBinom_zero_inv hX4 hz]
  rw [hstep2]
  have hord2 : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ (k * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1).coeff d = 0 := by
    intro k d hd
    have hre : (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1 =
        (X : R⟦X⟧) ^ (k * k) * (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1) := by ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  rw [psSum_even_odd hord2, mul_add]
  congr 1
  · -- Even part: `eulerProdPow R 4 * ∑_m X^{4m^2} / ((X^2; X^2)_{2m} (X^{4m+2}; X^4)_∞) = ψ(q^2) G(q^4)`
    have hpsi2 : (ramanujanPsi R).expand 2 (by decide) =
        eulerProdPow R 4 * PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
      rw [map_mul, expand_eulerProdPow R (by decide) (by decide),
        expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      apply (isUnit_qPochhammerInf hX2).mul_left_cancel
      rw [h, mul_left_comm, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hX2), mul_one]
    have hG4 : (rogersG R).expand 4 (by decide) =
        psSum fun m ↦ (X : R⟦X⟧) ^ (4 * m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1 := by
      rw [← rogersGSum_eq_rogersG R, rogersGSum_eq_psSum R,
        expand_psSum (by decide) (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun m ↦ ?_
      rw [map_mul, map_pow, PowerSeries.expand_X,
        expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX m),
        expand_qPochhammer, PowerSeries.expand_X, ← pow_mul]
      congr 2; ring
    rw [hpsi2, hG4, mul_assoc]
    congr 1
    rw [← psSum_mul_left (PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1)
      (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    refine psSum_congr fun m ↦ ?_
    have hsplit : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) m * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m := by
      have h := qPochhammer_two_mul ((X : R⟦X⟧) ^ 2) (X ^ 2) m
      rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
        show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by rw [← pow_add]] at h
      exact h
    have hshift : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) m *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m) + 2)) (X ^ 4) := by
      have h := qPochhammerInf_eq_qPochhammer_mul_shift (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 4) hX4 m
      rw [← pow_mul, ← pow_add, show 2 + 4 * m = 2 * (2 * m) + 2 by ring] at h
      exact h
    have hinv_eq : PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m)) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m) + 2)) (X ^ 4)) 1 =
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1 *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1 := by
      have hccA : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hX2 (2 * m)
      have hccB : (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m) + 2)) (X ^ 4)).constantCoeff = 1 :=
        constantCoeff_qPochhammerInf_eq_one (by simp [map_pow])
      have hccC : (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)).constantCoeff = 1 :=
        constantCoeff_qPochhammerInf_eq_one hX2
      have hccD : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hX4 m
      rw [invOfUnit_mul_invOfUnit hccA hccB, invOfUnit_mul_invOfUnit hccC hccD]
      congr 1
      rw [hsplit, hshift]; ring
    rw [show 2 * m * (2 * m) = 4 * m * m by ring, mul_assoc, hinv_eq]; ring
  · -- Odd part: `eulerProdPow R 4 * ∑_m X^{(2m+1)^2} / ((X^2; X^2)_{2m+1} (X^{4m+4}; X^4)_∞) = X * F₁(q²)`
    have hF1 : X * (F1_5 R).expand 2 (by decide) =
        psSum fun m ↦ (X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1)) 1 := by
      rw [F1_5, expand_psSum (by decide) (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
        ← psSum_mul_left X (fun m d hd ↦ by
          by_cases h2 : 2 ∣ d
          · obtain ⟨t, rfl⟩ := h2
            rw [PowerSeries.coeff_expand_mul]
            exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
          · exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2)]
      refine psSum_congr fun m ↦ ?_
      rw [map_mul, map_pow, PowerSeries.expand_X,
        expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (m + 1)),
        expand_qPochhammer, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul], ← pow_mul, ← mul_assoc, ← pow_succ']
      congr 2; ring
    rw [hF1, ← psSum_mul_left (eulerProdPow R 4) (fun m d hd ↦ hord2 (2 * m + 1) d (by omega))]
    refine psSum_congr fun m ↦ ?_
    have hcancel : eulerProdPow R 4 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m + 1) + 2)) (X ^ 4)) 1 =
        qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m := by
      have h := qPochhammerInf_mul_invOfUnit_shift (a := ((X : R⟦X⟧) ^ 4)) (q := X ^ 4) hX4 hX4 m
      rw [← pow_mul, ← pow_add, show 4 + 4 * m = 2 * (2 * m + 1) + 2 by ring] at h
      exact h
    have hsplit : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m + 1) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m := by
      have h := qPochhammer_two_mul_succ ((X : R⟦X⟧) ^ 2) (X ^ 2) m
      rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
        show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by rw [← pow_add]] at h
      exact h
    have hccA : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 (m + 1)
    have hccB : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX4 m
    have hinv := mul_invOfUnit_of_eq_one hccB
    calc eulerProdPow R 4 *
          ((X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m + 1)) 1 *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m + 1) + 2)) (X ^ 4)) 1)
        = (X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1)) *
            (eulerProdPow R 4 *
              PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m + 1) + 2)) (X ^ 4)) 1) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m + 1)) 1 := by ring
      _ = (X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1)) *
            (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1)) 1 := by
            rw [hcancel, hsplit, ← invOfUnit_mul_invOfUnit hccA hccB]; ring
      _ = _ := by rw [hinv, mul_one]

/-- Companion hypergeometric quotient for `ψ₀(q)` (LN p. 21):
`ψ₀(q) = q * ψ(q) * ∑_{n ≥ 0} q^{2n} / ((-q; q²)_{n+1} (q⁴; q⁴)_n)`. -/
lemma psi0_5_eq_X_mul_psi_mul_sum :
    psi0_5 R = X * ramanujanPsi R *
      psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  symm
  rw [ramanujanPsi_eq_eulerProdPow_two_mul_neg R]
  have hdenom : ∀ n : ℕ,
      qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n =
        qPochhammer (-X : R⟦X⟧) X (2 * n + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n := by
    intro n
    have h4 : qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n := by
      have h := (qPochhammer_mul_neg ((X : R⟦X⟧) ^ 2) (X ^ 2) n).symm
      rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      exact h
    have h2n1 : qPochhammer (-X : R⟦X⟧) X (2 * n + 1) =
        qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n := by
      have h := qPochhammer_two_mul_succ (-X : R⟦X⟧) X n
      rw [show (-X : R⟦X⟧) * X = -((X : R⟦X⟧) ^ 2) by rw [sq]; ring] at h
      exact h
    rw [h4, h2n1]; ring
  simp_rw [hdenom]
  have hord1 : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) X (2 * n + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by omega)
  rw [mul_assoc, mul_assoc, ← psSum_mul_left (qPochhammerInf (-X : R⟦X⟧) X) hord1]
  have hstep1 : psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) X *
        ((X : R⟦X⟧) ^ (2 * n) *
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) X (2 * n + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)) =
      psSum (fun n ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ (triNat (k + 1) - 1) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) := by
    refine psSum_congr fun n ↦ ?_
    have hcc1 : (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX (2 * n + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 n
    rw [← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (-X : R⟦X⟧) X *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1 =
        qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 2))) X := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X) hnegX hX (2 * n + 1)
      rw [neg_mul, ← pow_succ'] at h
      exact h
    have hre : qPochhammerInf (-X : R⟦X⟧) X *
          ((X : R⟦X⟧) ^ (2 * n) *
            (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1)) =
        ((X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) *
          qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 2))) X := by
      rw [← hshift]; ring
    have hz : (-((X : R⟦X⟧) ^ (2 * n + 2))).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 2))) ^ k =
        ((X : R⟦X⟧) ^ (2 * n + 2)) ^ k := by
      rw [show -((X : R⟦X⟧) ^ (2 * n + 2)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (2 * n + 2) by ring,
        mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hexp : (X : R⟦X⟧) ^ (2 * n) * ((X : R⟦X⟧) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 2)) ^ k) =
        (X : R⟦X⟧) ^ (triNat (k + 1) - 1) * ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have htri := two_mul_triNat (k + 1)
      have htri1 : 1 ≤ triNat (k + 1) := by nlinarith
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hk1 : k * (k - 1) + 4 * k + 2 = (k + 1) * (k + 2) := by
        cases k with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      have hnk1 : (2 * n + 2) * k = 2 * (k * n) + 2 * k := by ring
      have hnk2 : (2 * k + 2) * n = 2 * (k * n) + 2 * n := by ring
      zify [htri1] at htri h2k hk1 hnk1 hnk2 ⊢; nlinarith
    calc (X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
          ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            (-((X : R⟦X⟧) ^ (2 * n + 2))) ^ k)
        = ((X : R⟦X⟧) ^ (2 * n) * ((X : R⟦X⟧) ^ (k * (k - 1) / 2) *
            ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 2))) ^ k))) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 := by ring
      _ = _ := by rw [hsign, hexp]; ring
  rw [hstep1, psSum_swap]
  have hstep2 : psSum (fun k ↦ psSum (fun n ↦
        (X : R⟦X⟧) ^ (triNat (k + 1) - 1) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (triNat (k + 1) - 1) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1) := by
    refine psSum_congr fun k ↦ ?_
    have hz : ((X : R⟦X⟧) ^ (2 * k + 2)).constantCoeff = 0 := by simp [map_pow]
    rw [psSum_mul_left _ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd),
      euler_qBinom_zero_inv hX2 hz]
  rw [hstep2]
  have hord2 : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ (triNat (k + 1) - 1) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1).coeff d = 0 := by
    intro k d hd
    have htri := two_mul_triNat (k + 1)
    have hre : (X : R⟦X⟧) ^ (triNat (k + 1) - 1) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1 =
        (X : R⟦X⟧) ^ (triNat (k + 1) - 1) * (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1) := by ring
    rw [hre]
    have hlt : d < triNat (k + 1) - 1 := by
      have h1 : 2 * k + 2 ≤ 2 * triNat (k + 1) := by nlinarith
      omega
    exact coeff_X_pow_mul_eq_zero_of_lt _ hlt
  rw [← mul_assoc, ← psSum_mul_left (X * eulerProdPow R 2) hord2, psi0_5]
  refine psSum_congr fun k ↦ ?_
  have hcancel : eulerProdPow R 2 *
      PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1 =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k := by
    have h := qPochhammerInf_mul_invOfUnit_shift (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2) hX2 hX2 k
    rw [← pow_mul, ← pow_add, show 2 + 2 * k = 2 * k + 2 by ring] at h
    exact h
  have hsplit : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k =
      qPochhammer (X : R⟦X⟧) X k * qPochhammer (-X : R⟦X⟧) X k :=
    (qPochhammer_mul_neg (X : R⟦X⟧) X k).symm
  have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hX k)
  have htri1 : 1 ≤ triNat (k + 1) := by have := two_mul_triNat (k + 1); nlinarith
  have hxpow : (X : R⟦X⟧) * (X : R⟦X⟧) ^ (triNat (k + 1) - 1) = (X : R⟦X⟧) ^ triNat (k + 1) := by
    rw [← pow_succ', Nat.sub_add_cancel htri1]
  calc X * eulerProdPow R 2 *
        ((X : R⟦X⟧) ^ (triNat (k + 1) - 1) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1)
      = ((X : R⟦X⟧) * (X : R⟦X⟧) ^ (triNat (k + 1) - 1)) *
          (eulerProdPow R 2 *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 2)) 1) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by ring
    _ = (X : R⟦X⟧) ^ triNat (k + 1) * qPochhammer (-X : R⟦X⟧) X k *
          (qPochhammer (X : R⟦X⟧) X k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) := by
          rw [hxpow, hcancel, hsplit]; ring
    _ = _ := by rw [hinv, mul_one]

/-- Catalog ID: LN_p131_mt5_05
Last Letter Book p. 131, line 5; Lost Notebook Book p. 22, lines 13–14 (over any `CommRing R`):
`ψ₀(q) - F₀(q²) + 1 = q ψ(q²) H(q⁴)`. -/
theorem LN_p131_mt5_05 :
    psi0_5 R - (F0_5 R).expand 2 (by decide) + 1 =
      X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  suffices hsum : psi0_5 R =
      X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) +
        ((F0_5 R).expand 2 (by decide) - 1) by
    linear_combination hsum
  conv_lhs => rw [psi0_5_eq_X_mul_psi_mul_sum R, ramanujanPsi_eq_chi_mul_eulerProdPow_four R]
  have hord1 : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by omega)
  have hre0 : X * (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * eulerProdPow R 4) *
      psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n) *
        PowerSeries.invOfUnit
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) =
      X * eulerProdPow R 4 *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n) *
            PowerSeries.invOfUnit
              (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) := by
    ring
  rw [hre0, ← psSum_mul_left (qPochhammerInf (-X : R⟦X⟧) (X ^ 2)) hord1]
  have hstep1 : psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (2 * n) *
          PowerSeries.invOfUnit
            (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1)) =
      psSum (fun n ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ (k * (k + 2)) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) := by
    refine psSum_congr fun n ↦ ?_
    have hcc1 : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX (n + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX4 n
    rw [← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
        qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 3))) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X ^ 2) hnegX hX2 (n + 1)
      rw [neg_mul, ← pow_mul, ← pow_succ', show 2 * (n + 1) + 1 = 2 * n + 3 by ring] at h
      exact h
    have hre : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (2 * n) *
            (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1)) =
        ((X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) *
          qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 3))) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : (-((X : R⟦X⟧) ^ (2 * n + 3))).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 3))) ^ k =
        ((X : R⟦X⟧) ^ (2 * n + 3)) ^ k := by
      rw [show -((X : R⟦X⟧) ^ (2 * n + 3)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (2 * n + 3) by ring,
        mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hexp : (X : R⟦X⟧) ^ (2 * n) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 3)) ^ k) =
        (X : R⟦X⟧) ^ (k * (k + 2)) * ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hk1 : k * (k - 1) + 3 * k = k * (k + 2) := by
        cases k with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    calc (X : R⟦X⟧) ^ (2 * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            (-((X : R⟦X⟧) ^ (2 * n + 3))) ^ k)
        = ((X : R⟦X⟧) ^ (2 * n) * (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (2 * n + 3))) ^ k))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 := by ring
      _ = _ := by rw [hsign, hexp]; ring
  rw [hstep1, psSum_swap]
  have hstep2 : psSum (fun k ↦ psSum (fun n ↦
        (X : R⟦X⟧) ^ (k * (k + 2)) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
            ((X : R⟦X⟧) ^ (2 * k + 2)) ^ n))) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (k * (k + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1) := by
    refine psSum_congr fun k ↦ ?_
    have hz : ((X : R⟦X⟧) ^ (2 * k + 2)).constantCoeff = 0 := by simp [map_pow]
    rw [psSum_mul_left _ (fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd),
      euler_qBinom_zero_inv hX4 hz]
  rw [hstep2]
  have hord2 : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ (k * (k + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1).coeff d = 0 := by
    intro k d hd
    have hre : (X : R⟦X⟧) ^ (k * (k + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1 =
        (X : R⟦X⟧) ^ (k * (k + 2)) * (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * k + 2)) (X ^ 4)) 1) := by ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  rw [psSum_even_odd hord2, mul_add]
  congr 1
  · -- Even part: `X * ψ(q^2) * H(q^4)`
    have hpsi2 : (ramanujanPsi R).expand 2 (by decide) =
        eulerProdPow R 4 * PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
      rw [map_mul, expand_eulerProdPow R (by decide) (by decide),
        expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      apply (isUnit_qPochhammerInf hX2).mul_left_cancel
      rw [h, mul_left_comm, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hX2), mul_one]
    have hH4 : (rogersH R).expand 4 (by decide) =
        psSum fun m ↦ (X : R⟦X⟧) ^ (4 * m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1 := by
      rw [← rogersHSum_eq_rogersH R, rogersHSum_eq_psSum R,
        expand_psSum (by decide) (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun m ↦ ?_
      rw [map_mul, map_pow, PowerSeries.expand_X,
        expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX m),
        expand_qPochhammer, PowerSeries.expand_X, ← pow_mul]
      congr 2; ring
    rw [hpsi2, hH4]
    have hre1 : X * (eulerProdPow R 4 *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1) *
        psSum (fun m ↦ (X : R⟦X⟧) ^ (4 * m * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1) =
        X * eulerProdPow R 4 *
          (PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1 *
            psSum fun m ↦ (X : R⟦X⟧) ^ (4 * m * (m + 1)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1) := by ring
    rw [hre1]
    congr 1
    rw [← psSum_mul_left (PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1)
      (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    refine psSum_congr fun m ↦ ?_
    have hsplit : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) m * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m := by
      have h := qPochhammer_two_mul ((X : R⟦X⟧) ^ 2) (X ^ 2) m
      rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
        show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by rw [← pow_add]] at h
      exact h
    have hshift : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) m *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m) + 2)) (X ^ 4) := by
      have h := qPochhammerInf_eq_qPochhammer_mul_shift (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 4) hX4 m
      rw [← pow_mul, ← pow_add, show 2 + 4 * m = 2 * (2 * m) + 2 by ring] at h
      exact h
    have hinv_eq : PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m)) 1 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m) + 2)) (X ^ 4)) 1 =
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) 1 *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1 := by
      have hccA : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hX2 (2 * m)
      have hccB : (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m) + 2)) (X ^ 4)).constantCoeff = 1 :=
        constantCoeff_qPochhammerInf_eq_one (by simp [map_pow])
      have hccC : (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)).constantCoeff = 1 :=
        constantCoeff_qPochhammerInf_eq_one hX2
      have hccD : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hX4 m
      rw [invOfUnit_mul_invOfUnit hccA hccB, invOfUnit_mul_invOfUnit hccC hccD]
      congr 1; rw [hsplit, hshift]; ring
    rw [show 2 * m * (2 * m + 2) = 4 * m * (m + 1) by ring, mul_assoc, hinv_eq]; ring
  · -- Odd part: `F₀(q²) - 1`
    have hF0 : (F0_5 R).expand 2 (by decide) - 1 =
        psSum fun m ↦ (X : R⟦X⟧) ^ (4 * (m + 1) * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1)) 1 := by
      have hsucc : F0_5 R = 1 + psSum fun m ↦ (X : R⟦X⟧) ^ (2 * (m + 1) * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1 := by
        unfold F0_5
        rw [psSum_succ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
        simp [invOfUnit_one_eq_one]
      have hexp := congrArg (PowerSeries.expand 2 (by decide)) hsucc
      rw [map_add, map_one, expand_psSum (by decide)
        (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at hexp
      have hsub : (F0_5 R).expand 2 (by decide) - 1 =
          psSum fun m ↦ ((X : R⟦X⟧) ^ (2 * (m + 1) * (m + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1).expand 2 (by decide) := by
        linear_combination hexp
      rw [hsub]
      refine psSum_congr fun m ↦ ?_
      rw [map_mul, map_pow, PowerSeries.expand_X,
        expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (m + 1)),
        expand_qPochhammer, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul], ← pow_mul]
      congr 2; ring
    rw [hF0, ← psSum_mul_left (X * eulerProdPow R 4) (fun m d hd ↦ hord2 (2 * m + 1) d (by omega))]
    refine psSum_congr fun m ↦ ?_
    have hcancel : eulerProdPow R 4 *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m + 1) + 2)) (X ^ 4)) 1 =
        qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m := by
      have h := qPochhammerInf_mul_invOfUnit_shift (a := ((X : R⟦X⟧) ^ 4)) (q := X ^ 4) hX4 hX4 m
      rw [← pow_mul, ← pow_add, show 4 + 4 * m = 2 * (2 * m + 1) + 2 by ring] at h
      exact h
    have hsplit : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m + 1) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m := by
      have h := qPochhammer_two_mul_succ ((X : R⟦X⟧) ^ 2) (X ^ 2) m
      rw [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
        show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by rw [← pow_add]] at h
      exact h
    have hccA : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 (m + 1)
    have hccB : (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX4 m
    have hinv := mul_invOfUnit_of_eq_one hccB
    have hxpow : (X : R⟦X⟧) * (X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1 + 2)) =
        (X : R⟦X⟧) ^ (4 * (m + 1) * (m + 1)) := by
      rw [← pow_succ']; congr 1; ring
    calc X * eulerProdPow R 4 *
          ((X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1 + 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m + 1)) 1 *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m + 1) + 2)) (X ^ 4)) 1)
        = ((X : R⟦X⟧) * (X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1 + 2))) *
            (eulerProdPow R 4 *
              PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * m + 1) + 2)) (X ^ 4)) 1) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * m + 1)) 1 := by ring
      _ = (X : R⟦X⟧) ^ (4 * (m + 1) * (m + 1)) *
            (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) m) 1) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (m + 1)) 1 := by
            rw [hxpow, hcancel, hsplit, ← invOfUnit_mul_invOfUnit hccA hccB]; ring
      _ = _ := by rw [hinv, mul_one]

end PsiDissections


end LostNotebook.MockTheta
