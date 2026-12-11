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
# Fifth-Order Mock Theta Functions and Last Letter p. 131 Slips

This module formally proves all elementary and quotient identities for Ramanujan's ten
**5th-order mock theta functions** (`f₀, φ₀, ψ₀, F₀, χ₀` and `f₁, φ₁, ψ₁, F₁, χ₁`) from the
*Last Letter to Hardy* (Book pp. 130–131) and *Lost Notebook* (Book pp. 21, 22, 25), and
formally **disproves** both famous Last Letter p. 131 sign slips while proving their exact
corrected forms.

All theorems are proved over an arbitrary commutative ring `R` (with field-inverse corollaries
over `[Field K]`), using purely formal power-series algebra (`euler_qBinom_zero`,
`euler_qBinom_alt`, `rogersGSum_eq_rogersG`, `rogersHSum_eq_rogersH`, and the Wave 1 Rogers–
Ramanujan identities in `LostNotebook.FortyIdentities.Basic`) with zero `sorry`, zero
`native_decide`, and zero custom axioms.

## Catalog Coverage (`catalog/pages/mock_theta.json`)
* `LN_p130_mt5_chi0_alt`: `χ₀(q) = 1 + ∑_{n ≥ 1} q^{2n-1} / (q^n; q)_n`
* `LN_p131_mt5_01`: `φ₀(-q) + χ₀(q) = 2 F₀(q)`
* `LN_p131_mt5_02_slip`: formal disproof (`coeff 1 = 2 ≠ 0`) + corrected form
  `f₀(-q) + 2 F₀(q²) - 2 = φ(-q) G(q)`
* `LN_p131_mt5_03_slip`: formal disproof (`coeff 1 = 2 ≠ 0`) + corrected form
  `φ₀(-q²) + ψ₀(-q) = φ(-q) G(q)` (plus LN p. 22 form `φ₀(-q²) + ψ₀(q) = φ(q) G(-q)`)
* `LN_p131_mt5_04`: `2 φ₀(-q²) - f₀(q) = φ(-q) G(q)`
* `LN_p131_mt5_05`: `ψ₀(q) - F₀(q²) + 1 = q ψ(q²) H(q⁴)`
* `LN_p022_mt5_01`: `f₀(q) + 2 (F₀(q²) - 1) = φ(q) G(-q)`
* `LN_p022_mt5_03`: `q ψ₁(q) - φ₁(-q²) = q φ(q) H(-q)`
* `LN_p022_mt5_04`: `f₁(q) + 2 q F₁(q²) = φ(q) H(-q)`
* `LN_p022_mt5_05`: `q f₁(q) + 2 φ₁(-q²) = q φ(-q) H(q)`
* `LN_p022_mt5_06`: `ψ₁(q) - q F₁(q²) = ψ(q²) G(q⁴)`
* `LN_p025_mt5_01`: `q χ₁(q) - φ₁(-q) = 2 q F₁(q)`
* `LN_p021_mt5_01`: `ψ₁(q) / ψ(q) = ∑_{n ≥ 0} q^{2n} / ((-q; q²)_n (q⁴; q⁴)_n)`
* `LN_p025_mt5_02`: `∑_{n ≥ 0} q^n / ((q; q)_n (q; q²)_n) = φ₀(-q) / φ(-q)`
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

/-! ### Part 4: Slater's Four Series `S₁, S₂, S₃, S₄` and Pure Theta/RR Dissections -/

section SlaterAndTheta

variable (R : Type*) [CommRing R]

/-- Master Cauchy-product extraction lemma for `euler_qBinom_zero`:
if `(a Z; q)_∞ * (b Z; q)_∞ = (c Z; r)_∞` (all in `(Polynomial R)⟦X⟧` at `Z = C Polynomial.X * X`),
then for every `m : ℕ`:
`∑_{k=0}^m a^{m-k} b^k / ((q; q)_{m-k} (q; q)_k) = c^m / (r; r)_m`. -/
private lemma qEuler_cauchy_prod {R : Type*} [CommRing R] {a b c q r : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hr : r.constantCoeff = 0)
    (hprod : ∀ Z : (Polynomial R)⟦X⟧, Z.constantCoeff = 0 →
      qPochhammerInf (PowerSeries.map Polynomial.C a * Z) (PowerSeries.map Polynomial.C q) *
        qPochhammerInf (PowerSeries.map Polynomial.C b * Z) (PowerSeries.map Polynomial.C q) =
      qPochhammerInf (PowerSeries.map Polynomial.C c * Z) (PowerSeries.map Polynomial.C r))
    (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        a ^ (m - k) * b ^ k *
          PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer q q k) 1 =
      c ^ m * PowerSeries.invOfUnit (qPochhammer r r m) 1 := by
  let Cmap : R⟦X⟧ →+* (Polynomial R)⟦X⟧ := PowerSeries.map Polynomial.C
  let Z : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X * X
  have hZ : Z.constantCoeff = 0 := by simp [Z]
  have hQ : (Cmap q).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hq, map_zero]
  have hR : (Cmap r).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hr, map_zero]
  have haZ : (Cmap a * Z).constantCoeff = 0 := by simp [hZ]
  have hbZ : (Cmap b * Z).constantCoeff = 0 := by simp [hZ]
  have hcZ : (Cmap c * Z).constantCoeff = 0 := by simp [hZ]
  have hE : psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k) =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n) := by
    rw [euler_qBinom_zero_inv hQ haZ, euler_qBinom_zero_inv hQ hbZ, euler_qBinom_zero_inv hR hcZ,
      invOfUnit_mul_invOfUnit (constantCoeff_qPochhammerInf_eq_one haZ)
        (constantCoeff_qPochhammerInf_eq_one hbZ), hprod Z hZ]
  have hcoeff_Cmap_Zpow : ∀ (f : R⟦X⟧) (s d : ℕ),
      ((Cmap f * Z ^ s).coeff d).coeff m = if s = m then (f * X ^ m).coeff d else 0 := by
    intro f s d
    have hZs : Z ^ s = PowerSeries.C (Polynomial.X ^ s) * (X : (Polynomial R)⟦X⟧) ^ s := by
      simp [Z, mul_pow]
    rw [hZs, show Cmap f * (PowerSeries.C (Polynomial.X ^ s) * X ^ s) =
        PowerSeries.C (Polynomial.X ^ s) * (Cmap f * X ^ s) by ring, PowerSeries.coeff_C_mul]
    have hCmapX : Cmap f * (X : (Polynomial R)⟦X⟧) ^ s = Cmap (f * X ^ s) := by
      simp [Cmap, map_mul, map_pow]
    rw [hCmapX, PowerSeries.coeff_map, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : s = m
    · subst h; simp
    · simp [h, Ne.symm h]
  ext d
  set D := d + m
  have hEq : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D).coeff m =
      ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n)).coeff D).coeff m := by
    rw [hE]
  have hRHS : ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n)).coeff D).coeff m =
      (c ^ m * PowerSeries.invOfUnit (qPochhammer r r m) 1).coeff d := by
    rw [coeff_psSum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ n ∈ Finset.range (D + 1),
        ((PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n).coeff D).coeff m =
        if n = m then (c ^ m * PowerSeries.invOfUnit (qPochhammer r r m) 1 * X ^ m).coeff D else 0 := by
      intro n _
      have hcc := constantCoeff_qPochhammer_eq_one (q := r) hr n
      have hre : PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n =
          Cmap (c ^ n * PowerSeries.invOfUnit (qPochhammer r r n) 1) * Z ^ n := by
        rw [mul_pow]
        simp only [Cmap, map_mul, map_pow, map_qPochhammer, map_invOfUnit_of_eq_one _ hcc]
        ring
      rw [hre, hcoeff_Cmap_Zpow]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
      mul_comm, PowerSeries.coeff_X_pow_mul']
    simp [D]
  have hLHS : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D).coeff m =
      (∑ k ∈ Finset.range (m + 1),
        a ^ (m - k) * b ^ k *
          PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer q q k) 1).coeff d := by
    have htrunc : (psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
        psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D =
        ((∑ j ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
          (∑ k ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D :=
      coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ coeff_psSum_eq_sum (fun j s hs ↦ coeff_mul_pow_eq_zero_of_lt haZ hs) (by omega))
        (fun t ht ↦ coeff_psSum_eq_sum (fun k s hs ↦ coeff_mul_pow_eq_zero_of_lt hbZ hs) (by omega))
    rw [htrunc, Finset.sum_mul_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hinner : ∀ j ∈ Finset.range (D + 1),
        ((∑ k ∈ Finset.range (D + 1),
          (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
          (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D).coeff m =
        ∑ k ∈ Finset.range (D + 1),
          if j + k = m then
            (a ^ j * b ^ k * PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q k) 1 * X ^ m).coeff D
          else 0 := by
      intro j _
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hccj := constantCoeff_qPochhammer_eq_one (q := q) hq j
      have hcck := constantCoeff_qPochhammer_eq_one (q := q) hq k
      have hre : (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
            (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k) =
          Cmap (a ^ j * b ^ k *
            PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q k) 1) * Z ^ (j + k) := by
        rw [mul_pow, mul_pow, pow_add, ← invOfUnit_mul_invOfUnit hccj hcck]
        simp only [Cmap, map_mul, map_pow, map_qPochhammer, map_invOfUnit_of_eq_one _ hccj,
          map_invOfUnit_of_eq_one _ hcck]
        ring
      rw [hre, hcoeff_Cmap_Zpow]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hcollapse : ∀ k ∈ Finset.range (D + 1),
        (∑ j ∈ Finset.range (D + 1),
          if j + k = m then
            (a ^ j * b ^ k * PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q k) 1 * X ^ m).coeff D
          else 0) =
        if k ≤ m then
          (a ^ (m - k) * b ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer q q k) 1).coeff d
        else 0 := by
      intro k _
      by_cases hk : k ≤ m
      · rw [ite_eq_left hk, Finset.sum_eq_single (m - k)]
        · rw [ite_eq_left (Nat.sub_add_cancel hk), mul_comm, PowerSeries.coeff_X_pow_mul']
          simp [D]
        · intro j _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hcollapse, map_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ D + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [← hLHS, hEq, hRHS]

/-- Cauchy product for `E(1, Z) * E(-1, Z) = 1 / (Z²; q⁴)_∞`:
`∑_{k=0}^m (-1)^k / ((q²; q²)_{m-k} (q²; q²)_k) = if 2 ∣ m then 1/(q⁴; q⁴)_{m/2} else 0`. -/
private lemma qEuler_cauchy_alt {R : Type*} [CommRing R] (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      if 2 ∣ m then PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0 := by
  let Cmap : R⟦X⟧ →+* (Polynomial R)⟦X⟧ := PowerSeries.map Polynomial.C
  let Z : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X * X
  let Q2 : (Polynomial R)⟦X⟧ := Cmap ((X : R⟦X⟧) ^ 2)
  let Q4 : (Polynomial R)⟦X⟧ := Cmap ((X : R⟦X⟧) ^ 4)
  have hZ : Z.constantCoeff = 0 := by simp [Z]
  have hnegZ : (-Z).constantCoeff = 0 := by simp [hZ]
  have hZ2 : (Z ^ 2).constantCoeff = 0 := by simp [hZ]
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hQ2 : Q2.constantCoeff = 0 := by simp [Q2, Cmap]
  have hQ4 : Q4.constantCoeff = 0 := by simp [Q4, Cmap]
  have hQ2sq : Q2 ^ 2 = Q4 := by
    simp only [Q2, Q4, Cmap, ← map_pow, ← pow_mul]
  have hprod : qPochhammerInf Z Q2 * qPochhammerInf (-Z) Q2 = qPochhammerInf (Z ^ 2) Q4 := by
    rw [← hQ2sq]; exact qPochhammerInf_neg_mul hQ2
  have hE : psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k) =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n) := by
    rw [euler_qBinom_zero_inv hQ2 hZ, euler_qBinom_zero_inv hQ2 hnegZ, euler_qBinom_zero_inv hQ4 hZ2,
      invOfUnit_mul_invOfUnit (constantCoeff_qPochhammerInf_eq_one hZ)
        (constantCoeff_qPochhammerInf_eq_one hnegZ), hprod]
  have hcoeff_Cmap_Zpow : ∀ (f : R⟦X⟧) (s d : ℕ),
      ((Cmap f * Z ^ s).coeff d).coeff m = if s = m then (f * X ^ m).coeff d else 0 := by
    intro f s d
    have hZs : Z ^ s = PowerSeries.C (Polynomial.X ^ s) * (X : (Polynomial R)⟦X⟧) ^ s := by
      simp [Z, mul_pow]
    rw [hZs, show Cmap f * (PowerSeries.C (Polynomial.X ^ s) * X ^ s) =
        PowerSeries.C (Polynomial.X ^ s) * (Cmap f * X ^ s) by ring, PowerSeries.coeff_C_mul]
    have hCmapX : Cmap f * (X : (Polynomial R)⟦X⟧) ^ s = Cmap (f * X ^ s) := by
      simp [Cmap, map_mul, map_pow]
    rw [hCmapX, PowerSeries.coeff_map, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : s = m
    · subst h; simp
    · simp [h, Ne.symm h]
  ext d
  set D := d + m
  have hEq : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D).coeff m =
      ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n)).coeff D).coeff m := by
    rw [hE]
  have hRHS : ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n)).coeff D).coeff m =
      (if 2 ∣ m then PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0).coeff d := by
    rw [coeff_psSum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ n ∈ Finset.range (D + 1),
        ((PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n).coeff D).coeff m =
        if 2 * n = m then
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 * X ^ m).coeff D
        else 0 := by
      intro n _
      have hcc := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 4) hX4 n
      have hre : PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n =
          Cmap (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) * Z ^ (2 * n) := by
        rw [← pow_mul]
        simp only [Q4, Cmap, map_qPochhammer, map_invOfUnit_of_eq_one _ hcc]
      rw [hre, hcoeff_Cmap_Zpow]
    rw [Finset.sum_congr rfl hterm]
    by_cases h2 : 2 ∣ m
    · rw [ite_eq_left h2, Finset.sum_eq_single (m / 2)]
      · rw [ite_eq_left (Nat.mul_div_cancel' h2), mul_comm, PowerSeries.coeff_X_pow_mul']
        simp [D]
      · intro n _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right h2, map_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [ite_eq_right (fun h ↦ h2 ⟨n, h.symm⟩)]
  have hLHS : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D).coeff m =
      (∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff d := by
    have htrunc : (psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
        psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D =
        ((∑ j ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
          (∑ k ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D :=
      coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ coeff_psSum_eq_sum (fun j s hs ↦ coeff_mul_pow_eq_zero_of_lt hZ hs) (by omega))
        (fun t ht ↦ coeff_psSum_eq_sum (fun k s hs ↦ coeff_mul_pow_eq_zero_of_lt hnegZ hs) (by omega))
    rw [htrunc, Finset.sum_mul_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hinner : ∀ j ∈ Finset.range (D + 1),
        ((∑ k ∈ Finset.range (D + 1),
          (PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
          (PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D).coeff m =
        ∑ k ∈ Finset.range (D + 1),
          if j + k = m then
            ((-1 : R⟦X⟧) ^ k *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
              X ^ m).coeff D
          else 0 := by
      intro j _
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hccj := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 j
      have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
      have hre : (PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
            (PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k) =
          Cmap ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) * Z ^ (j + k) := by
        rw [show -Z = (-1 : (Polynomial R)⟦X⟧) * Z by ring, mul_pow, pow_add,
          ← invOfUnit_mul_invOfUnit hccj hcck]
        simp only [Q2, Cmap, map_mul, map_pow, map_neg, map_one, map_qPochhammer,
          map_invOfUnit_of_eq_one _ hccj, map_invOfUnit_of_eq_one _ hcck]
        ring
      rw [hre, hcoeff_Cmap_Zpow]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hcollapse : ∀ k ∈ Finset.range (D + 1),
        (∑ j ∈ Finset.range (D + 1),
          if j + k = m then
            ((-1 : R⟦X⟧) ^ k *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
              X ^ m).coeff D
          else 0) =
        if k ≤ m then
          ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff d
        else 0 := by
      intro k _
      by_cases hk : k ≤ m
      · rw [ite_eq_left hk, Finset.sum_eq_single (m - k)]
        · rw [ite_eq_left (Nat.sub_add_cancel hk), mul_comm, PowerSeries.coeff_X_pow_mul']
          simp [D]
        · intro j _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hcollapse, map_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ D + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [← hLHS, hEq, hRHS]

/-- Slater's series `S₃`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{r²} / (q; q)_{2r} = G(q⁴)`. -/
lemma slater_S3 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
      (rogersG R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k) * (r + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX r
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 r
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (r * r) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ (r * r) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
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
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck]
    calc (X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ (r * r) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ by
    have hre : (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k) * (r + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) * ((-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
      ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hdiag : psSum (fun m ↦ ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      psSum (fun m ↦ if 2 ∣ m then
        (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0) := by
    refine psSum_congr fun m ↦ ?_
    have hpull : ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ (m * m) * ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    rw [hpull, qEuler_cauchy_alt]
    split_ifs <;> simp
  rw [hdiag, psSum_even_odd (fun m d hd ↦ by
    split_ifs
    · exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
    · simp)]
  have hodd0 : psSum (fun n ↦ if 2 ∣ (2 * n + 1) then
      (X : R⟦X⟧) ^ ((2 * n + 1) * (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) ((2 * n + 1) / 2)) 1 else (0 : R⟦X⟧)) = 0 := by
    ext d; simp [coeff_psSum, show ∀ n : ℕ, ¬ 2 ∣ (2 * n + 1) by intro n; omega]
  rw [hodd0, add_zero, ← rogersGSum_eq_rogersG R, rogersGSum_eq_psSum R,
    expand_psSum (by decide) (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  refine psSum_congr fun n ↦ ?_
  rw [ite_eq_left ⟨n, rfl⟩, Nat.mul_div_right n (by decide), map_mul, map_pow,
    PowerSeries.expand_X, expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX n),
    expand_qPochhammer, PowerSeries.expand_X, ← pow_mul]
  congr 2; ring

/-- Slater's series `S₂`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{(r+1)²} / (q; q)_{2r+1} = q H(q⁴)`. -/
lemma slater_S2 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
      X * (rogersH R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r + 1) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul_succ (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX (r + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (r + 1)
      rw [← pow_mul, ← pow_succ', show 2 * (r + 1) + 1 = 2 * r + 3 by ring] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 3)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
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
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck]
    calc (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ by
    have hre : (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) * ((-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
      ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hdiag : psSum (fun m ↦ ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k + 1) * (m - k + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      psSum (fun m ↦ if 2 ∣ m then
        (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0) := by
    refine psSum_congr fun m ↦ ?_
    have hpull : ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k + 1) * (m - k + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    rw [hpull, qEuler_cauchy_alt]
    split_ifs <;> simp
  rw [hdiag, psSum_even_odd (fun m d hd ↦ by
    split_ifs
    · exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
    · simp)]
  have hodd0 : psSum (fun n ↦ if 2 ∣ (2 * n + 1) then
      (X : R⟦X⟧) ^ ((2 * n + 1 + 1) * (2 * n + 1 + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) ((2 * n + 1) / 2)) 1 else (0 : R⟦X⟧)) = 0 := by
    ext d; simp [coeff_psSum, show ∀ n : ℕ, ¬ 2 ∣ (2 * n + 1) by intro n; omega]
  rw [hodd0, add_zero, ← rogersHSum_eq_rogersH R, rogersHSum_eq_psSum R,
    expand_psSum (by decide) (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
    ← psSum_mul_left X (fun n d hd ↦ by
      by_cases h4 : 4 ∣ d
      · obtain ⟨t, rfl⟩ := h4
        rw [PowerSeries.coeff_expand_mul]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
      · exact PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4)]
  refine psSum_congr fun n ↦ ?_
  rw [ite_eq_left ⟨n, rfl⟩, Nat.mul_div_right n (by decide), map_mul, map_pow,
    PowerSeries.expand_X, expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX n),
    expand_qPochhammer, PowerSeries.expand_X, ← pow_mul, ← mul_assoc, ← pow_succ']
  congr 2; ring

/-- Slater's series `S₁`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{r(r+1)} / (q; q)_{2r} = G(-q)`. -/
lemma slater_S1 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
      negSubst R (rogersG R) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (r * (r + 1)) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) * ((X : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1))) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX r
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 r
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (r * (r + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ (r * (r + 1)) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) * (X : R⟦X⟧) ^ r := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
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
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck]
    calc (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ (r * (r + 1)) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]; ring
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  rw [← rogersGSum_eq_rogersG R, rogersGSum_eq_psSum R, negSubst_psSum]
  refine psSum_congr fun m ↦ ?_
  have hpull : ∑ k ∈ Finset.range (m + 1),
      (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k)) * ((X : R⟦X⟧) ^ (m - k) * (-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      (X : R⟦X⟧) ^ (m * m) * ∑ k ∈ Finset.range (m + 1),
        (X : R⟦X⟧) ^ (m - k) * (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hcauchy := qEuler_cauchy_prod (R := R) (a := (X : R⟦X⟧)) (b := (-1 : R⟦X⟧))
    (c := (-1 : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (r := (-X : R⟦X⟧)) hX2 hnegX (fun Z hZ ↦ by
      have h2 := qPochhammerInf_multisection (a := -Z) (q := -PowerSeries.map Polynomial.C (X : R⟦X⟧))
        (by simp) (m := 2) (by decide)
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
        pow_one, neg_sq, map_neg, map_one, neg_one_mul, map_pow] at h2 ⊢
      rw [show -Z * -PowerSeries.map Polynomial.C (X : R⟦X⟧) =
        PowerSeries.map Polynomial.C (X : R⟦X⟧) * Z by ring] at h2
      rw [mul_comm, ← h2]) m
  rw [hpull, hcauchy, map_mul, map_pow, negSubst_X,
    negSubst_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX m),
    negSubst_qPochhammer, negSubst_X, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
  rw [neg_one_pow_mul_self]; ring

/-- Slater's series `S₄`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{r(r+1)} / (q; q)_{2r+1} = H(-q)`. -/
lemma slater_S4 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
      negSubst R (rogersH R) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ ((r + k) * (r + k + 1)) * ((1 : R⟦X⟧) ^ r * (-X : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1))) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r + 1) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul_succ (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX (r + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (r + 1)
      rw [← pow_mul, ← pow_succ', show 2 * (r + 1) + 1 = 2 * r + 3 by ring] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (r * (r + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 3)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ (r * (r + 1)) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k) * (r + k + 1)) * (X : R⟦X⟧) ^ k := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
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
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, one_pow, one_mul]
    calc (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ (r * (r + 1)) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]; ring
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  rw [← rogersHSum_eq_rogersH R, rogersHSum_eq_psSum R, negSubst_psSum]
  refine psSum_congr fun m ↦ ?_
  have hpull : ∑ k ∈ Finset.range (m + 1),
      (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k + 1)) * ((1 : R⟦X⟧) ^ (m - k) * (-X : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      (X : R⟦X⟧) ^ (m * (m + 1)) * ∑ k ∈ Finset.range (m + 1),
        (1 : R⟦X⟧) ^ (m - k) * (-X : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hcauchy := qEuler_cauchy_prod (R := R) (a := (1 : R⟦X⟧)) (b := (-X : R⟦X⟧))
    (c := (1 : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (r := (-X : R⟦X⟧)) hX2 hnegX (fun Z hZ ↦ by
      have h2 := qPochhammerInf_multisection (a := Z) (q := -PowerSeries.map Polynomial.C (X : R⟦X⟧))
        (by simp) (m := 2) (by decide)
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
        pow_one, neg_sq, map_neg, map_one, map_pow] at h2 ⊢
      rw [show Z * -PowerSeries.map Polynomial.C (X : R⟦X⟧) =
        -PowerSeries.map Polynomial.C (X : R⟦X⟧) * Z by ring] at h2
      exact h2.symm) m
  rw [hpull, hcauchy, one_pow, one_mul, map_mul, map_pow, negSubst_X,
    negSubst_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX m),
    negSubst_qPochhammer, negSubst_X, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
  have heven : (-1 : R⟦X⟧) ^ (m * (m + 1)) = 1 := by
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
    rw [ht, pow_mul, neg_one_sq, one_pow]
  rw [heven, one_mul]

/-- Pure Rogers–Ramanujan / theta identity (T0):
`φ(q) G(-q) - φ(-q) G(q) = 2 q ψ(q²) H(q⁴)`. -/
lemma theta_T0 :
    ramanujanPhi R * negSubst R (rogersG R) - negSubst R (ramanujanPhi R) * rogersG R =
      2 * X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) := by
  suffices hZ : ramanujanPhi ℤ * negSubst ℤ (rogersG ℤ) - negSubst ℤ (ramanujanPhi ℤ) * rogersG ℤ =
      2 * X * (ramanujanPsi ℤ).expand 2 (by decide) * (rogersH ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
      map_ramanujanPhi, map_ramanujanPsi, map_rogersG, map_rogersH] using h
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have h2 : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) -
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      negSubst ℤ (ramanujanPhi ℤ) := by
    have h := congrArg (negSubst ℤ) h1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩] at h
    linear_combination h
  have hdet : eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
      negSubst ℤ (rogersG ℤ) * rogersH ℤ) = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := LN_p237_id01_cleared ℤ
    have hB := LN_p237_id02_cleared ℤ
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
            negSubst ℤ (rogersG ℤ) * rogersH ℤ))
        = eulerProdPow ℤ 2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) := by ring
      _ = 2 * eulerProdPow ℤ 2 := by rw [hA]; ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
      _ = _ := by ring
  linear_combination -negSubst ℤ (rogersG ℤ) * h1 + rogersG ℤ * h2 +
    X * (rogersH ℤ).expand 4 (by decide) * hdet

/-- Pure Rogers–Ramanujan / theta identity (T1):
`φ(q) H(-q) + φ(-q) H(q) = 2 ψ(q²) G(q⁴)`. -/
lemma theta_T1 :
    ramanujanPhi R * negSubst R (rogersH R) + negSubst R (ramanujanPhi R) * rogersH R =
      2 * (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) := by
  suffices hZ : ramanujanPhi ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (ramanujanPhi ℤ) * rogersH ℤ =
      2 * (ramanujanPsi ℤ).expand 2 (by decide) * (rogersG ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_ofNat, map_expand, map_negSubst,
      map_ramanujanPhi, map_ramanujanPsi, map_rogersG, map_rogersH] using h
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have h2 : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) -
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      negSubst ℤ (ramanujanPhi ℤ) := by
    have h := congrArg (negSubst ℤ) h1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩] at h
    linear_combination h
  have hdet : eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
      negSubst ℤ (rogersG ℤ) * rogersH ℤ) = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := LN_p237_id01_cleared ℤ
    have hB := LN_p237_id02_cleared ℤ
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
            negSubst ℤ (rogersG ℤ) * rogersH ℤ))
        = eulerProdPow ℤ 2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) := by ring
      _ = 2 * eulerProdPow ℤ 2 := by rw [hA]; ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
      _ = _ := by ring
  linear_combination -negSubst ℤ (rogersH ℤ) * h1 - rogersH ℤ * h2 +
    (rogersG ℤ).expand 4 (by decide) * hdet

/-- Exact 2-dissection of `G(q)` and `H(q)` (via Wave 1 `LN_p236_id02`, `LN_p236_id04`, `LN_p237_id04`):
1. `f(-q²) (G(q) - G(-q)) = 2 q f(-q⁸) H(-q⁴)`
2. `f(-q²) (H(q) + H(-q)) = 2 f(-q⁸) G(-q⁴)`
3. `f(-q²) (G(q) + G(-q)) = 2 f(-q⁸) G(q¹⁶)`
4. `f(-q²) (H(q) - H(-q)) = 2 q³ f(-q⁸) H(q¹⁶)`. -/
lemma rogersG_H_dissect_two :
    eulerProdPow R 2 * (rogersG R - negSubst R (rogersG R)) =
      2 * X * eulerProdPow R 8 * (negSubst R (rogersH R)).expand 4 (by decide) ∧
    eulerProdPow R 2 * (rogersH R + negSubst R (rogersH R)) =
      2 * eulerProdPow R 8 * (negSubst R (rogersG R)).expand 4 (by decide) ∧
    eulerProdPow R 2 * (rogersG R + negSubst R (rogersG R)) =
      2 * eulerProdPow R 8 * (rogersG R).expand 16 (by decide) ∧
    eulerProdPow R 2 * (rogersH R - negSubst R (rogersH R)) =
      2 * X ^ 3 * eulerProdPow R 8 * (rogersH R).expand 16 (by decide) := by
  suffices hZ :
      eulerProdPow ℤ 2 * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) =
        2 * X * eulerProdPow ℤ 8 * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide) ∧
      eulerProdPow ℤ 2 * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) =
        2 * eulerProdPow ℤ 8 * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) ∧
      eulerProdPow ℤ 2 * (rogersG ℤ + negSubst ℤ (rogersG ℤ)) =
        2 * eulerProdPow ℤ 8 * (rogersG ℤ).expand 16 (by decide) ∧
      eulerProdPow ℤ 2 * (rogersH ℤ - negSubst ℤ (rogersH ℤ)) =
        2 * X ^ 3 * eulerProdPow ℤ 8 * (rogersH ℤ).expand 16 (by decide) by
    rcases hZ with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h1
      simpa [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersG, map_rogersH] using h
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h2
      simpa [map_add, map_mul, map_ofNat, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersG, map_rogersH] using h
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h3
      simpa [map_add, map_mul, map_ofNat, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersG] using h
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h4
      simpa [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersH] using h
  have hdet : eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
      negSubst ℤ (rogersG ℤ) * rogersH ℤ) = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := LN_p237_id01_cleared ℤ
    have hB := LN_p237_id02_cleared ℤ
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
            negSubst ℤ (rogersG ℤ) * rogersH ℤ))
        = eulerProdPow ℤ 2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) := by ring
      _ = 2 * eulerProdPow ℤ 2 := by rw [hA]; ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
      _ = _ := by ring
  have hchi_psi : (ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 8 =
      (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := congrArg (PowerSeries.expand 2 (by decide))
      (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ)
    rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide)] at hA
    have hB := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide)] at hB
    apply (isUnit_eulerProdPow ℤ (by decide : (2 : ℕ) ≠ 0)).mul_left_cancel
    calc eulerProdPow ℤ 2 * ((ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 8)
        = (ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 8 := by ring
      _ = (eulerProdPow ℤ 4) ^ 2 := hA
      _ = eulerProdPow ℤ 2 * (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
  have hid04 := LN_p237_id04 ℤ
  have hid04_neg : rogersG ℤ * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) -
      X * (rogersH ℤ * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide)) =
      (ramanujanChi ℤ).expand 2 (by decide) := by
    have h := congrArg (negSubst ℤ) hid04
    rw [map_add, map_mul, map_mul, map_mul, negSubst_negSubst, negSubst_negSubst, negSubst_X,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩, negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩] at h
    linear_combination h
  have hu_psi2 : IsUnit ((ramanujanPsi ℤ).expand 2 (by decide)) :=
    (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_ramanujanPsi ℤ)
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) =
      2 * X * eulerProdPow ℤ 8 * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide) := by
    apply hu_psi2.mul_left_cancel
    have hlin : (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) *
        (X * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide)) =
        (ramanujanChi ℤ).expand 2 (by decide) * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) := by
      linear_combination rogersG ℤ * hid04 - negSubst ℤ (rogersG ℤ) * hid04_neg
    linear_combination -eulerProdPow ℤ 2 * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) * hchi_psi -
      eulerProdPow ℤ 2 * eulerProdPow ℤ 8 * hlin +
      X * eulerProdPow ℤ 8 * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide) * hdet
  have h2 : eulerProdPow ℤ 2 * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) =
      2 * eulerProdPow ℤ 8 * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) := by
    apply hu_psi2.mul_left_cancel
    have hlin : (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) *
        (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) =
        (ramanujanChi ℤ).expand 2 (by decide) * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) := by
      linear_combination rogersH ℤ * hid04 + negSubst ℤ (rogersH ℤ) * hid04_neg
    linear_combination -eulerProdPow ℤ 2 * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) * hchi_psi -
      eulerProdPow ℤ 2 * eulerProdPow ℤ 8 * hlin +
      eulerProdPow ℤ 8 * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) * hdet
  -- Now prove h3 and h4 simultaneously using `LN_p236_id02` and `LN_p236_id04`!
  have hphi_even : ramanujanPhi ℤ + negSubst ℤ (ramanujanPhi ℤ) =
      2 * (ramanujanPhi ℤ).expand 4 (by decide) := by
    have h := ramanujanPhi_dissect_two ℤ
    have h1' : ramanujanPhi ℤ = (ramanujanPhi ℤ).expand 4 (by decide) +
        2 * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
      ext d
      have hd := congrArg (PowerSeries.coeff d) h
      simpa [two_mul, two_smul] using hd
    have h2' : negSubst ℤ (ramanujanPhi ℤ) = (ramanujanPhi ℤ).expand 4 (by decide) -
        2 * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
      have hneg := congrArg (negSubst ℤ) h1'
      rw [map_add, map_mul, map_ofNat, map_mul, negSubst_X,
        negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
        negSubst_expand_even ℤ (by decide) ⟨4, rfl⟩] at hneg
      linear_combination hneg
    linear_combination h1' + h2'
  have hA1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have hA1_neg : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) -
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      negSubst ℤ (ramanujanPhi ℤ) := by
    have h := congrArg (negSubst ℤ) hA1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩] at h
    linear_combination h
  have hA1_4 : eulerProdPow ℤ 8 * ((rogersG ℤ).expand 4 (by decide) * (rogersG ℤ).expand 16 (by decide) +
      X ^ 4 * ((rogersH ℤ).expand 4 (by decide) * (rogersH ℤ).expand 16 (by decide))) =
      (ramanujanPhi ℤ).expand 4 (by decide) := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) hA1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (by decide) (by decide),
      expand_expand_eq, expand_expand_eq] at h
    exact h
  have hA2 := LN_p236_id04_cleared ℤ
  have hA2_neg : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) +
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) := by
    have h := congrArg (negSubst ℤ) hA2
    have hodd5 : negSubst ℤ ((ramanujanPhi ℤ).expand 5 (by decide)) =
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) :=
      negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ (ramanujanPhi ℤ)
    rw [map_mul, map_sub, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      hodd5] at h
    linear_combination h
  have hA2_4 : eulerProdPow ℤ 8 * ((rogersG ℤ).expand 4 (by decide) * (rogersG ℤ).expand 16 (by decide) -
      X ^ 4 * ((rogersH ℤ).expand 4 (by decide) * (rogersH ℤ).expand 16 (by decide))) =
      (ramanujanPhi ℤ).expand 20 (by decide) := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) hA2
    rw [map_mul, map_sub, map_mul, map_mul, map_mul, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (by decide) (by decide),
      expand_expand_eq, expand_expand_eq, expand_expand_eq] at h
    exact h
  have hphi5_even : (ramanujanPhi ℤ).expand 5 (by decide) +
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) =
      2 * (ramanujanPhi ℤ).expand 20 (by decide) := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hphi_even
    rw [map_add, map_mul, map_ofNat, expand_expand_eq] at h
    exact h
  set U := eulerProdPow ℤ 2 * (rogersG ℤ + negSubst ℤ (rogersG ℤ)) -
    2 * eulerProdPow ℤ 8 * (rogersG ℤ).expand 16 (by decide)
  set V := eulerProdPow ℤ 2 * (rogersH ℤ - negSubst ℤ (rogersH ℤ)) -
    2 * X ^ 3 * eulerProdPow ℤ 8 * (rogersH ℤ).expand 16 (by decide)
  have hUV1 : U * (rogersG ℤ).expand 4 (by decide) + X * V * (rogersH ℤ).expand 4 (by decide) = 0 := by
    dsimp only [U, V]
    linear_combination hA1 + hA1_neg + hphi_even - 2 * hA1_4
  have hUV2 : U * (rogersG ℤ).expand 4 (by decide) - X * V * (rogersH ℤ).expand 4 (by decide) = 0 := by
    dsimp only [U, V]
    linear_combination hA2 + hA2_neg + hphi5_even - 2 * hA2_4
  have hU0 : U = 0 := by
    have h2U : 2 * (U * (rogersG ℤ).expand 4 (by decide)) = 0 := by linear_combination hUV1 + hUV2
    have hU' : U * (rogersG ℤ).expand 4 (by decide) = 0 := by
      ext d
      have hd := congrArg (PowerSeries.coeff d) h2U
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_zero] at hd
      rw [map_zero]; omega
    have huG : IsUnit ((rogersG ℤ).expand 4 (by decide)) :=
      (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersG ℤ)
    exact huG.mul_right_cancel (by simpa using hU')
  have hV0 : V = 0 := by
    have h2V : 2 * (X * (V * (rogersH ℤ).expand 4 (by decide))) = 0 := by
      linear_combination hUV1 - hUV2
    have hXV : X * (V * (rogersH ℤ).expand 4 (by decide)) = 0 := by
      ext d
      have hd := congrArg (PowerSeries.coeff d) h2V
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_zero] at hd
      rw [map_zero]; omega
    have hV' : V * (rogersH ℤ).expand 4 (by decide) = 0 :=
      X_pow_mul_left_cancel (k := 1) (by simpa [pow_one] using hXV)
    have huH : IsUnit ((rogersH ℤ).expand 4 (by decide)) :=
      (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersH ℤ)
    exact huH.mul_right_cancel (by simpa using hV')
  exact ⟨h1, h2, sub_eq_zero.mp hU0, sub_eq_zero.mp hV0⟩

/-- Pure Rogers–Ramanujan / theta identity (T0_even):
`f(-q²) (φ(q) G(-q) + φ(-q) G(q)) = 2 f(-q⁸) (φ(q⁴) G(q¹⁶) - 2 q² ψ(q⁸) H(-q⁴))`. -/
lemma theta_T0_even :
    eulerProdPow R 2 *
        (ramanujanPhi R * negSubst R (rogersG R) + negSubst R (ramanujanPhi R) * rogersG R) =
      2 * eulerProdPow R 8 *
        ((ramanujanPhi R).expand 4 (by decide) * (rogersG R).expand 16 (by decide) -
          2 * X ^ 2 * (ramanujanPsi R).expand 8 (by decide) *
            (negSubst R (rogersH R)).expand 4 (by decide)) := by
  have hphi := ramanujanPhi_dissect_two R
  have hphi1 : ramanujanPhi R = (ramanujanPhi R).expand 4 (by decide) +
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    conv_lhs => rw [hphi]
    rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]; ring
  have hphi2 : negSubst R (ramanujanPhi R) = (ramanujanPhi R).expand 4 (by decide) -
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    have h := congrArg (negSubst R) hphi1
    rw [map_add, map_mul, map_mul, map_ofNat, negSubst_X,
      negSubst_expand_even R (by decide) ⟨2, rfl⟩,
      negSubst_expand_even R (by decide) ⟨4, rfl⟩] at h
    linear_combination h
  rcases rogersG_H_dissect_two R with ⟨h1, _, h3, _⟩
  linear_combination negSubst R (rogersG R) * eulerProdPow R 2 * hphi1 +
    rogersG R * eulerProdPow R 2 * hphi2 +
    (ramanujanPhi R).expand 4 (by decide) * h3 -
    2 * X * (ramanujanPsi R).expand 8 (by decide) * h1

/-- Pure Rogers–Ramanujan / theta identity (T1_odd):
`f(-q²) (φ(q) H(-q) - φ(-q) H(q)) = 2 q f(-q⁸) (2 ψ(q⁸) G(-q⁴) - q² φ(q⁴) H(q¹⁶))`. -/
lemma theta_T1_odd :
    eulerProdPow R 2 *
        (ramanujanPhi R * negSubst R (rogersH R) - negSubst R (ramanujanPhi R) * rogersH R) =
      2 * X * eulerProdPow R 8 *
        (2 * (ramanujanPsi R).expand 8 (by decide) * (negSubst R (rogersG R)).expand 4 (by decide) -
          X ^ 2 * (ramanujanPhi R).expand 4 (by decide) * (rogersH R).expand 16 (by decide)) := by
  have hphi := ramanujanPhi_dissect_two R
  have hphi1 : ramanujanPhi R = (ramanujanPhi R).expand 4 (by decide) +
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    conv_lhs => rw [hphi]
    rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]; ring
  have hphi2 : negSubst R (ramanujanPhi R) = (ramanujanPhi R).expand 4 (by decide) -
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    have h := congrArg (negSubst R) hphi1
    rw [map_add, map_mul, map_mul, map_ofNat, negSubst_X,
      negSubst_expand_even R (by decide) ⟨2, rfl⟩,
      negSubst_expand_even R (by decide) ⟨4, rfl⟩] at h
    linear_combination h
  rcases rogersG_H_dissect_two R with ⟨_, h2, _, h4⟩
  linear_combination negSubst R (rogersH R) * eulerProdPow R 2 * hphi1 -
    rogersH R * eulerProdPow R 2 * hphi2 -
    (ramanujanPhi R).expand 4 (by decide) * h4 +
    2 * X * (ramanujanPsi R).expand 8 (by decide) * h2

end SlaterAndTheta

/-! ### Part 5: Bilateral Euler Swaps and Group 0 / Group 1 Linear Identities
    (`LN_p022_mt5_01`, `LN_p131_mt5_04`, `LN_p022_mt5_03`, `LN_p022_mt5_04`, `LN_p022_mt5_05`) -/

section BilateralGroupIdentities

variable (R : Type*) [CommRing R]

private lemma psBilateralSum_swap {F : ℤ → ℕ → R⟦X⟧} :
    psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := by
  unfold psBilateralSum
  rw [psSum_swap (F := fun n k ↦ F (n : ℤ) k),
    psSum_swap (F := fun n k ↦ F (-(n + 1 : ℤ)) k), ← psSum_add]

private lemma ramanujanPhi_expand_two_bilat :
    (ramanujanPhi R).expand 2 (by decide) =
      psBilateralSum fun m ↦ (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs)) := by
  rw [ramanujanPhi_eq_psBilateralSum R, psBilateralSum, psBilateralSum, map_add,
    expand_psSum (by decide) (fun n d hd ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        simp only [Int.natAbs_natCast] at h; nlinarith)]),
    expand_psSum (by decide) (fun m d hd ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        have : (-(m + 1 : ℤ)).natAbs = m + 1 := by omega
        nlinarith)])]
  congr 1 <;> refine psSum_congr fun n ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul]

private lemma ramanujanPsi_eq_psSum_triNat :
    ramanujanPsi R = psSum fun n ↦ (X : R⟦X⟧) ^ triNat n := by
  classical
  ext d
  rw [coeff_ramanujanPsi, coeff_psSum, map_sum]
  simp_rw [PowerSeries.coeff_X_pow]
  by_cases hex : ∃ k : ℕ, triNat k = d
  · rw [ite_eq_left hex]
    obtain ⟨k, rfl⟩ := hex
    have hkle : k ≤ triNat k := by have := two_mul_triNat k; nlinarith
    rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hne; rw [ite_eq_right (fun h ↦ hne (triNat_injective h.symm))]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hex]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hex ⟨n, h.symm⟩)]

private lemma two_mul_X_mul_ramanujanPsi_expand_two_bilat :
    2 * X * (ramanujanPsi R).expand 2 (by decide) =
      psBilateralSum fun m ↦ (X : R⟦X⟧) ^ (2 * triInt m + 1) := by
  rw [ramanujanPsi_eq_psSum_triNat R, expand_psSum (by decide) (fun n d hd ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)]),
    mul_assoc, ← psSum_mul_left X (fun n d hd ↦ by
      rw [map_pow, PowerSeries.expand_X, ← pow_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)])]
  unfold psBilateralSum
  have h1 : psSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (2 * triInt (n : ℤ) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 2 (by decide)) :=
    psSum_congr fun n ↦ by
      rw [triInt_ofNat, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  have h2 : psSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ (2 * triInt (-(m + 1 : ℤ)) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 2 (by decide)) :=
    psSum_congr fun m ↦ by
      rw [triInt_neg_succ, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  rw [h1, h2, two_mul]

private lemma two_mul_X_mul_ramanujanPsi_expand_four_bilat :
    2 * X * (ramanujanPsi R).expand 4 (by decide) =
      psBilateralSum fun m ↦ (X : R⟦X⟧) ^ (4 * triInt m + 1) := by
  rw [ramanujanPsi_eq_psSum_triNat R, expand_psSum (by decide) (fun n d hd ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)]),
    mul_assoc, ← psSum_mul_left X (fun n d hd ↦ by
      rw [map_pow, PowerSeries.expand_X, ← pow_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (fun h ↦ by have := two_mul_triNat n; nlinarith)])]
  unfold psBilateralSum
  have h1 : psSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (4 * triInt (n : ℤ) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 4 (by decide)) :=
    psSum_congr fun n ↦ by
      rw [triInt_ofNat, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  have h2 : psSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ (4 * triInt (-(m + 1 : ℤ)) + 1)) =
      psSum (fun n : ℕ ↦ X * ((X : R⟦X⟧) ^ triNat n).expand 4 (by decide)) :=
    psSum_congr fun m ↦ by
      rw [triInt_neg_succ, map_pow, PowerSeries.expand_X, ← pow_mul, pow_succ, mul_comm]
  rw [h1, h2, two_mul]

private lemma natAbs_le_two_triInt_add_one (m : ℤ) : m.natAbs ≤ 2 * triInt m + 1 := by
  have h := two_mul_triInt m
  zify
  rcases abs_cases m with ⟨hm, _⟩ | ⟨hm, _⟩ <;> nlinarith

/-- Nonnegative quadratic exponent `n² + n*k + k(k+1)/2 ∈ ℕ` for `n : ℤ, k : ℕ`. -/
private def bilatExp1 (n : ℤ) (k : ℕ) : ℕ :=
  (n * n + n * (k : ℤ) + (triNat k : ℤ)).toNat

private lemma bilatExp1_cast (n : ℤ) (k : ℕ) :
    (bilatExp1 n k : ℤ) = n * n + n * (k : ℤ) + (triNat k : ℤ) := by
  apply Int.toNat_of_nonneg
  have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_triNat k
  have hnn : 0 ≤ (2 * n + (k : ℤ)) ^ 2 + (k : ℤ) ^ 2 + 2 * (k : ℤ) := by positivity
  nlinarith

private lemma bilatExp1_ge (n : ℤ) (k : ℕ) :
    n.natAbs ≤ bilatExp1 n k ∧ k ≤ bilatExp1 n k := by
  have hc := bilatExp1_cast n k
  have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_triNat k
  constructor
  · have hquad : (2 : ℤ) * (bilatExp1 n k : ℤ) =
        n * n + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) := by nlinarith
    have hnn : 0 ≤ (n + (k : ℤ)) * (n + (k : ℤ)) := mul_self_nonneg _
    have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
      rcases Int.natAbs_eq n with h | h <;> nlinarith
    have hbound : 2 * (n.natAbs : ℤ) ≤ n * n + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) := by
      rcases le_or_gt (n.natAbs : ℤ) 1 with hle | hgt
      · have h01 : n = 0 ∨ n = 1 ∨ n = -1 := by omega
        rcases h01 with rfl | rfl | rfl <;> nlinarith
      · nlinarith
    omega
  · have h4 : (4 : ℤ) * ((bilatExp1 n k : ℤ) - (k : ℤ)) =
        (2 * n + (k : ℤ)) * (2 * n + (k : ℤ)) + (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) := by nlinarith
    have hnn : 0 ≤ (2 * n + (k : ℤ)) * (2 * n + (k : ℤ)) + (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) := by
      cases k with
      | zero => simp; exact mul_self_nonneg (2 * n)
      | succ k' =>
        cases k' with
        | zero =>
          have hne : 2 * n + 1 ≠ 0 := by omega
          have hge1 : 1 ≤ (2 * n + 1) * (2 * n + 1) := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          push_cast
          nlinarith
        | succ k'' =>
          have hsq := mul_self_nonneg (2 * n + ((k'' + 2 : ℕ) : ℤ))
          have hkk : 0 ≤ ((k'' + 2 : ℕ) : ℤ) * ((k'' + 2 : ℕ) : ℤ) - 2 * ((k'' + 2 : ℕ) : ℤ) := by
            push_cast; nlinarith
          nlinarith
    omega

/-- Negative-half induction for `f₀ + 2 ψ₀`:
`∑_{k ≥ 0} X^{m² - m k + k(k+1)/2} / (X; X)_k = 2 X^{m(m+1)/2} (-X; X)_{m-1} (-X; X)_∞` (`m ≥ 1`). -/
private lemma bilat1_neg_half (m : ℕ) :
    psSum (fun k ↦ (X : R⟦X⟧) ^ bilatExp1 (-(m + 1 : ℤ)) k *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) =
      2 * (X : R⟦X⟧) ^ triNat (m + 1) * qPochhammer (-X : R⟦X⟧) X m *
        qPochhammerInf (-X : R⟦X⟧) X := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  let L : ℕ → R⟦X⟧ := fun r ↦
    psSum fun k ↦ (X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) k *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
  have hL0 : L 0 = qPochhammerInf (-X : R⟦X⟧) X := by
    dsimp only [L]
    rw [← euler_qBinom_alt hX hnegX]
    refine psSum_congr fun k ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ k * (-X : R⟦X⟧) ^ k = (X : R⟦X⟧) ^ k := by
      rw [show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul]
    have hexp : bilatExp1 0 k = triNat k := by
      have hc := bilatExp1_cast 0 k; omega
    have htri : k * (k - 1) / 2 + k = triNat k := by
      have h1 := two_mul_triNat k
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      cases k with
      | zero => rfl
      | succ t => simp only [Nat.add_sub_cancel] at h2k ⊢; nlinarith
    rw [show -((0 : ℕ) : ℤ) = 0 by simp, hexp]
    calc (X : R⟦X⟧) ^ triNat k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
        = ((X : R⟦X⟧) ^ (k * (k - 1) / 2) * (X : R⟦X⟧) ^ k) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by rw [← pow_add, htri]
      _ = _ := by rw [← hsign]; ring
  have hstep : ∀ r : ℕ, L (r + 1) = (X : R⟦X⟧) ^ (r + 1) * (1 + (X : R⟦X⟧) ^ r) * L r := by
    intro r
    have hord_r : ∀ k d, d < k →
        ((X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1).coeff d = 0 :=
      fun k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge (-(r : ℤ)) k).2)
    have hord_1 : ∀ k d, d < k →
        ((1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)).coeff d = 0 := by
      intro k d hd
      have hre : (1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) =
          (X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
            ((1 - (X : R⟦X⟧) ^ k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) := by ring
      rw [hre]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge (-((r + 1 : ℕ) : ℤ)) k).2)
    have hsplit : L (r + 1) =
        psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) +
        psSum (fun k ↦ (X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) := by
      dsimp only [L]; rw [← psSum_add]
      refine psSum_congr fun k ↦ by ring
    have hpart1 : psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ k) * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) = (X : R⟦X⟧) ^ (r + 1) * L r := by
      rw [psSum_succ hord_1, pow_zero, sub_self, zero_mul, zero_add]
      dsimp only [L]
      rw [← psSum_mul_left ((X : R⟦X⟧) ^ (r + 1)) hord_r]
      refine psSum_congr fun j ↦ ?_
      have hinv_cancel : (1 - (X : R⟦X⟧) ^ (j + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (j + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X j) 1 := by
        have hcc1 : (qPochhammer (X : R⟦X⟧) X (j + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX (j + 1)
        have hcc0 : (qPochhammer (X : R⟦X⟧) X j).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX j
        apply (isUnit_of_constantCoeff_eq_one hcc0).mul_left_cancel
        have hsucc : qPochhammer (X : R⟦X⟧) X (j + 1) =
            qPochhammer (X : R⟦X⟧) X j * (1 - (X : R⟦X⟧) ^ (j + 1)) := by
          rw [qPochhammer_succ, ← pow_succ']
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc1, mul_invOfUnit_of_eq_one hcc0]
      have hexp : bilatExp1 (-((r + 1 : ℕ) : ℤ)) (j + 1) = (r + 1) + bilatExp1 (-(r : ℤ)) j := by
        have hc1 := bilatExp1_cast (-((r + 1 : ℕ) : ℤ)) (j + 1)
        have hc2 := bilatExp1_cast (-(r : ℤ)) j
        have htri : (triNat (j + 1) : ℤ) = (triNat j : ℤ) + (j : ℤ) + 1 := by
          have h1 := two_mul_triNat (j + 1); have h2 := two_mul_triNat j
          zify at h1 h2; nlinarith
        push_cast at hc1
        nlinarith
      rw [hexp, pow_add (X : R⟦X⟧) (r + 1)]
      calc (1 - (X : R⟦X⟧) ^ (j + 1)) *
            ((X : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) j *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (j + 1)) 1)
          = (X : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ bilatExp1 (-(r : ℤ)) j *
              ((1 - (X : R⟦X⟧) ^ (j + 1)) *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (j + 1)) 1) := by ring
        _ = _ := by rw [hinv_cancel]; ring
    have hpart2 : psSum (fun k ↦ (X : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ bilatExp1 (-((r + 1 : ℕ) : ℤ)) k *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1)) = (X : R⟦X⟧) ^ (2 * r + 1) * L r := by
      dsimp only [L]
      rw [← psSum_mul_left ((X : R⟦X⟧) ^ (2 * r + 1)) hord_r]
      refine psSum_congr fun k ↦ ?_
      have hexp : k + bilatExp1 (-((r + 1 : ℕ) : ℤ)) k = (2 * r + 1) + bilatExp1 (-(r : ℤ)) k := by
        have hc1 := bilatExp1_cast (-((r + 1 : ℕ) : ℤ)) k
        have hc2 := bilatExp1_cast (-(r : ℤ)) k
        push_cast at hc1; nlinarith
      rw [← mul_assoc, ← pow_add, hexp, pow_add]; ring
    rw [hsplit, hpart1, hpart2, mul_add, mul_one, ← pow_add, show (r + 1) + r = 2 * r + 1 by ring]
    ring
  have hmain : ∀ m : ℕ, L (m + 1) =
      2 * (X : R⟦X⟧) ^ triNat (m + 1) * qPochhammer (-X : R⟦X⟧) X m *
        qPochhammerInf (-X : R⟦X⟧) X := by
    intro m
    induction m with
    | zero =>
      rw [hstep 0, hL0, pow_one, pow_zero, qPochhammer_zero, show triNat 1 = 1 by rfl, pow_one]
      ring
    | succ m ih =>
      rw [hstep (m + 1), ih, qPochhammer_succ]
      have htri : triNat (m + 2) = triNat (m + 1) + (m + 2) := by
        have h1 := two_mul_triNat (m + 2); have h2 := two_mul_triNat (m + 1); nlinarith
      have hneg : 1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ m = 1 + (X : R⟦X⟧) ^ (m + 1) := by
        rw [neg_mul, sub_neg_eq_add, pow_succ']
      rw [htri, pow_add, hneg]; ring
  simpa [L] using hmain m

/-- Bilateral sum `∑_{n ∈ ℤ} q^{n²}/(-q; q)_n = f₀(q) + 2 ψ₀(q) = φ(q) G(-q) + 2 q ψ(q²) H(q⁴)`. -/
lemma bilateral_f0_add_two_psi0 :
    f0_5 R + 2 * psi0_5 R =
      ramanujanPhi R * negSubst R (rogersG R) +
        2 * X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  apply (isUnit_qPochhammerInf (a := (-X : R⟦X⟧)) (q := X) hnegX).mul_left_cancel
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (X : R⟦X⟧) ^ bilatExp1 n k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (bilatExp1_ge n k).2)
  have hLHS : qPochhammerInf (-X : R⟦X⟧) X * (f0_5 R + 2 * psi0_5 R) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    rw [mul_add, psBilateralSum]
    congr 1
    · rw [f0_5, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (-X : R⟦X⟧) X *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 =
          qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X) hnegX hX n
        rw [neg_mul, ← pow_succ'] at h; exact h
      have hre : qPochhammerInf (-X : R⟦X⟧) X *
            ((X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) =
          (X : R⟦X⟧) ^ (n * n) * qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        rw [← hshift]; ring
      have hz : (-((X : R⟦X⟧) ^ (n + 1))).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k = ((X : R⟦X⟧) ^ (n + 1)) ^ k := by
        rw [show -((X : R⟦X⟧) ^ (n + 1)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) by ring,
          mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      have hexp : n * n + k * (k - 1) / 2 + (n + 1) * k = bilatExp1 (n : ℤ) k := by
        have hc := bilatExp1_cast (n : ℤ) k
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
        zify at htri h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (n * n) * ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            (-((X : R⟦X⟧) ^ (n + 1))) ^ k)
          = ((X : R⟦X⟧) ^ (n * n) * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by ring
        _ = _ := by rw [hsign, ← pow_mul, ← pow_add, ← pow_add, hexp]
    · rw [psi0_5, show qPochhammerInf (-X : R⟦X⟧) X * (2 * psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) *
            qPochhammer (-X : R⟦X⟧) X n) =
          (2 * qPochhammerInf (-X : R⟦X⟧) X) *
            psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) * qPochhammer (-X : R⟦X⟧) X n by ring,
        ← psSum_mul_left (2 * qPochhammerInf (-X : R⟦X⟧) X)
          (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by have := two_mul_triNat (m + 1); nlinarith))]
      refine psSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [bilat1_neg_half R m]; ring
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hRHS : psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) =
      qPochhammerInf (-X : R⟦X⟧) X *
        (ramanujanPhi R * negSubst R (rogersG R) +
          2 * X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide)) := by
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have hphi_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        ramanujanPhi R * ((X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, m.natAbs * m.natAbs + r * (r + 1) = bilatExp1 (m + -(r : ℤ)) (2 * r) := by
        intro m
        have hc := bilatExp1_cast (m + -(r : ℤ)) (2 * r)
        have htri : triNat (2 * r) = r * (2 * r + 1) := by
          have h := two_mul_triNat (2 * r); nlinarith
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify at htri ⊢; push_cast at hc; nlinarith
      conv_rhs => rw [ramanujanPhi_eq_psBilateralSum R, mul_comm,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add]; ring
    have hpsi_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        2 * (ramanujanPsi R).expand 2 (by decide) * ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (2 * triInt m + 1) + r * (r + 2) = bilatExp1 (m + -(r : ℤ)) (2 * r + 1) := by
        intro m
        have hc := bilatExp1_cast (m + -(r : ℤ)) (2 * r + 1)
        have htri1 : triNat (2 * r + 1) = (2 * r + 1) * (r + 1) := by
          have h := two_mul_triNat (2 * r + 1); nlinarith
        have htri2 := two_mul_triInt m
        zify at htri1 ⊢; push_cast at hc; nlinarith
      have hrhs_re : 2 * (ramanujanPsi R).expand 2 (by decide) * ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
          ((X : R⟦X⟧) ^ (r * (r + 2)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) *
          (2 * X * (ramanujanPsi R).expand 2 (by decide)) := by
        rw [show (r + 1) * (r + 1) = r * (r + 2) + 1 by ring, pow_succ]; ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_two_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add]; ring
    simp_rw [hphi_eq, hpsi_eq]
    rw [psSum_mul_left (ramanujanPhi R) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (2 * (ramanujanPsi R).expand 2 (by decide))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    have hS1 : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * negSubst R (rogersG R) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S1 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    have hS2 : psSum (fun r ↦ (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * (X * (rogersH R).expand 4 (by decide)) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S2 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    rw [hS1, hS2]; ring
  rw [hLHS, hswap, hRHS]

/-- Catalog ID: LN_p022_mt5_01
Lost Notebook Book p. 22, lines 8–10 (over any `CommRing R`):
`f₀(q) + 2 (F₀(q²) - 1) = φ(q) G(-q)`. -/
theorem LN_p022_mt5_01 :
    f0_5 R + 2 * ((F0_5 R).expand 2 (by decide) - 1) =
      ramanujanPhi R * negSubst R (rogersG R) := by
  have h1 := bilateral_f0_add_two_psi0 R
  have h2 := LN_p131_mt5_05 R
  linear_combination h1 - 2 * h2

/-- Bilateral sum `∑_{n ∈ ℤ} q^{n(n+1)}/(-q; q)_n = f₁(q) + 2 ψ₁(q) = 2 ψ(q²) G(q⁴) + φ(q) H(-q)`. -/
lemma bilateral_f1_add_two_psi1 :
    f1_5 R + 2 * psi1_5 R =
      2 * (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) +
        ramanujanPhi R * negSubst R (rogersH R) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  apply (isUnit_qPochhammerInf (a := (-X : R⟦X⟧)) (q := X) hnegX).mul_left_cancel
  apply X_pow_mul_left_cancel (k := 1)
  rw [pow_one]
  -- Exponent `1 + n(n+1) + n*k + k(k+1)/2 = bilatExp1 n (k + 1)`!
  -- Wait: check `1 + n(n+1) + n*k + k(k+1)/2`:
  -- `bilatExp1 n (k+1) = n^2 + n(k+1) + (k+1)(k+2)/2 = n^2 + n + n*k + k(k+1)/2 + k + 1` (extra `+k`).
  -- Define `bilatExp2 n k = 1 + n*(n+1) + n*k + triNat k` directly!
  let E2 : ℤ → ℕ → ℕ := fun n k ↦ (1 + n * (n + 1) + n * (k : ℤ) + (triNat k : ℤ)).toNat
  have hE2_cast : ∀ n k, (E2 n k : ℤ) = 1 + n * (n + 1) + n * (k : ℤ) + (triNat k : ℤ) := by
    intro n k
    apply Int.toNat_of_nonneg
    have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast two_mul_triNat k
    have hsq := sq_nonneg (2 * n + (k : ℤ) + 1)
    have hsq2 := sq_nonneg ((k : ℤ) - 1)
    nlinarith
  have hE2_ge : ∀ n k, n.natAbs ≤ E2 n k ∧ k ≤ E2 n k := by
    intro n k
    have hc := hE2_cast n k
    have h2 : (2 : ℤ) * (triNat k : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast two_mul_triNat k
    constructor
    · have hquad : (2 : ℤ) * (E2 n k : ℤ) =
          (n + 1) * (n + 1) + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) + 1 := by nlinarith
      have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
        rcases Int.natAbs_eq n with h | h <;> nlinarith
      have hnn := mul_self_nonneg (n + (k : ℤ))
      have hbound : 2 * (n.natAbs : ℤ) ≤
          (n + 1) * (n + 1) + (n + (k : ℤ)) * (n + (k : ℤ)) + (k : ℤ) + 1 := by
        rcases le_or_gt (n.natAbs : ℤ) 3 with hle | hgt
        · have hcases : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hsq3 : 0 ≤ (-3 + (k : ℤ)) * (-3 + (k : ℤ)) := mul_self_nonneg _
            have hcasesk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
            rcases hcasesk with rfl | rfl | rfl | hk3
            · norm_num
            · norm_num
            · norm_num
            · norm_num; nlinarith
          all_goals (norm_num; nlinarith)
        · have hnp1 : 2 * (n.natAbs : ℤ) ≤ (n + 1) * (n + 1) + 1 := by
            rcases Int.natAbs_eq n with h | h <;> nlinarith
          nlinarith
      omega
    · have h4 : (4 : ℤ) * ((E2 n k : ℤ) - (k : ℤ)) =
          (2 * n + (k : ℤ) + 1) ^ 2 + ((k : ℤ) - 2) ^ 2 - 1 := by nlinarith
      have hnn : 0 ≤ (2 * n + (k : ℤ) + 1) ^ 2 + ((k : ℤ) - 2) ^ 2 - 1 := by
        cases k with
        | zero =>
          have hsq := sq_nonneg (2 * n + 1)
          norm_num; nlinarith
        | succ k' =>
          cases k' with
          | zero =>
            have hsq := sq_nonneg (2 * n + 2)
            push_cast; nlinarith
          | succ k'' =>
            cases k'' with
            | zero =>
              have hne : 2 * n + 3 ≠ 0 := by omega
              have hsq : 1 ≤ (2 * n + 3) ^ 2 := by
                rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
              push_cast; nlinarith
            | succ k''' =>
              have hsq := sq_nonneg (2 * n + ((k''' + 3 : ℕ) : ℤ) + 1)
              have hk3 : (1 : ℤ) ≤ (((k''' + 3 : ℕ) : ℤ) - 2) ^ 2 := by
                push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k''']
              nlinarith
      omega
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (X : R⟦X⟧) ^ E2 n k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE2_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 :=
    fun n k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE2_ge n k).2)
  have hLHS : X * (qPochhammerInf (-X : R⟦X⟧) X * (f1_5 R + 2 * psi1_5 R)) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    rw [mul_add, mul_add, psBilateralSum]
    congr 1
    · rw [f1_5, ← mul_assoc, ← psSum_mul_left (X * qPochhammerInf (-X : R⟦X⟧) X)
        (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (-X : R⟦X⟧) X *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 =
          qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (-X : R⟦X⟧)) (q := X) hnegX hX n
        rw [neg_mul, ← pow_succ'] at h; exact h
      have hre : X * qPochhammerInf (-X : R⟦X⟧) X *
            ((X : R⟦X⟧) ^ (n * (n + 1)) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) =
          (X : R⟦X⟧) ^ (1 + n * (n + 1)) * qPochhammerInf (-((X : R⟦X⟧) ^ (n + 1))) X := by
        rw [← hshift, pow_add, pow_one]; ring
      have hz : (-((X : R⟦X⟧) ^ (n + 1))).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hsign : (-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k = ((X : R⟦X⟧) ^ (n + 1)) ^ k := by
        rw [show -((X : R⟦X⟧) ^ (n + 1)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) by ring,
          mul_pow, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      have hexp : 1 + n * (n + 1) + k * (k - 1) / 2 + (n + 1) * k = E2 (n : ℤ) k := by
        have hc := hE2_cast (n : ℤ) k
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
        zify at htri h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (1 + n * (n + 1)) *
            ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
              (-((X : R⟦X⟧) ^ (n + 1))) ^ k)
          = ((X : R⟦X⟧) ^ (1 + n * (n + 1)) * (X : R⟦X⟧) ^ (k * (k - 1) / 2) *
              ((-1 : R⟦X⟧) ^ k * (-((X : R⟦X⟧) ^ (n + 1))) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 := by ring
        _ = _ := by rw [hsign, ← pow_mul, ← pow_add, ← pow_add, hexp]
    · rw [psi1_5, show X * (qPochhammerInf (-X : R⟦X⟧) X * (2 * psSum fun n ↦ (X : R⟦X⟧) ^ triNat n *
          qPochhammer (-X : R⟦X⟧) X n)) =
          (2 * X * qPochhammerInf (-X : R⟦X⟧) X) *
            psSum (fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n) by ring,
        ← psSum_mul_left _ (fun m d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by
          have := two_mul_triNat m; nlinarith))]
      refine psSum_congr fun m ↦ ?_
      apply X_pow_mul_left_cancel (k := m)
      have hmul_sum : (X : R⟦X⟧) ^ m * psSum (fun k ↦ F (-(m + 1 : ℤ)) k) =
          psSum (fun k ↦ (X : R⟦X⟧) ^ bilatExp1 (-(m + 1 : ℤ)) k *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) := by
        rw [← psSum_mul_left ((X : R⟦X⟧) ^ m) (fun k d hd ↦ hF_k (-(m + 1 : ℤ)) k d hd)]
        refine psSum_congr fun k ↦ ?_
        have hexp : m + E2 (-(m + 1 : ℤ)) k = bilatExp1 (-(m + 1 : ℤ)) k := by
          have hc1 := hE2_cast (-(m + 1 : ℤ)) k
          have hc2 := bilatExp1_cast (-(m + 1 : ℤ)) k
          zify; nlinarith
        dsimp only [F]
        rw [← mul_assoc, ← pow_add, hexp]
      rw [hmul_sum, bilat1_neg_half R m]
      have hxpow : (X : R⟦X⟧) ^ m * (X : R⟦X⟧) * (X : R⟦X⟧) ^ triNat m =
          (X : R⟦X⟧) ^ triNat (m + 1) := by
        have h1 := two_mul_triNat m; have h2 := two_mul_triNat (m + 1)
        rw [← pow_succ, ← pow_add]
        congr 1; nlinarith
      calc (X : R⟦X⟧) ^ m * (2 * X * qPochhammerInf (-X : R⟦X⟧) X *
            ((X : R⟦X⟧) ^ triNat m * qPochhammer (-X : R⟦X⟧) X m))
          = 2 * ((X : R⟦X⟧) ^ m * X * (X : R⟦X⟧) ^ triNat m) *
              qPochhammer (-X : R⟦X⟧) X m * qPochhammerInf (-X : R⟦X⟧) X := by ring
        _ = _ := by rw [hxpow]
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hRHS : psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) =
      X * (qPochhammerInf (-X : R⟦X⟧) X *
        (2 * (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) +
          ramanujanPhi R * negSubst R (rogersH R))) := by
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have heven_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        X * (2 * (ramanujanPsi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (r * r) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (2 * triInt m + 1) + r * r = E2 (m + -(r : ℤ)) (2 * r) := by
        intro m
        have hc := hE2_cast (m + -(r : ℤ)) (2 * r)
        have htri1 : triNat (2 * r) = r * (2 * r + 1) := by
          have h := two_mul_triNat (2 * r); nlinarith
        have htri2 := two_mul_triInt m
        zify at htri1 ⊢; push_cast at hc; nlinarith
      have hrhs_re : X * (2 * (ramanujanPsi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (r * r) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
          ((X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) *
          (2 * X * (ramanujanPsi R).expand 2 (by decide)) := by ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_two_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add]; ring
    have hodd_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        X * ramanujanPhi R * ((X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, m.natAbs * m.natAbs + r * (r + 1) + 1 = E2 (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1) := by
        intro m
        have hc := hE2_cast (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1)
        have htri1 : triNat (2 * r + 1) = (2 * r + 1) * (r + 1) := by
          have h := two_mul_triNat (2 * r + 1); nlinarith
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify at htri1 ⊢; push_cast at hc; nlinarith
      have hrhs_re : X * ramanujanPhi R * ((X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
          (X * (X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) *
          ramanujanPhi R := by ring
      rw [hrhs_re, ramanujanPhi_eq_psBilateralSum R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -((r + 1 : ℕ) : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_add, pow_add, pow_one]; ring
    simp_rw [heven_eq, hodd_eq]
    rw [psSum_mul_left (X * (2 * (ramanujanPsi R).expand 2 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (X * ramanujanPhi R)
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    have hS3 : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * (rogersG R).expand 4 (by decide) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S3 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    have hS4 : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
        qPochhammerInf (-X : R⟦X⟧) X * negSubst R (rogersH R) := by
      apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
      rw [slater_S4 R, ← mul_assoc, euler_odd_distinct R, one_mul]
    rw [hS3, hS4]; ring
  rw [hLHS, hswap, hRHS]

/-- Catalog ID: LN_p022_mt5_04
Lost Notebook Book p. 22, lines 1–3 (over any `CommRing R`):
`f₁(q) + 2 q F₁(q²) = φ(q) H(-q)`. -/
theorem LN_p022_mt5_04 :
    f1_5 R + 2 * X * (F1_5 R).expand 2 (by decide) =
      ramanujanPhi R * negSubst R (rogersH R) := by
  have h1 := bilateral_f1_add_two_psi1 R
  have h2 := LN_p022_mt5_06 R
  linear_combination h1 - 2 * h2

/-- Negative-half induction for `F₀(q) + φ₀(-q) - 1`:
`∑_{k ≥ 0} (-1)^k X^{2m² - 2mk + k²} / (X²; X²)_k = (-1)^m X^{m²} (X; X²)_m (X; X²)_∞`. -/
private lemma bilat3_neg_half (m : ℕ) :
    psSum (fun k ↦ (-1 : R⟦X⟧) ^ k *
        (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m *
        qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hge_k : ∀ r k : ℕ, 2 * r * k ≤ 2 * r * r + k * k ∧ k ≤ 2 * r * r + k * k - 2 * r * k := by
    intro r k
    have h1 : 2 * r * k ≤ 2 * r * r + k * k := by
      have : (0 : ℤ) ≤ ((r : ℤ) - (k : ℤ)) ^ 2 + (r : ℤ) ^ 2 := by positivity
      zify; nlinarith
    have h2 : k + 2 * r * k ≤ 2 * r * r + k * k := by
      zify
      have h4 : (2 * ((r : ℤ) - (k : ℤ)) ^ 2 + 2 * (r : ℤ) ^ 2) =
          2 * (2 * (r : ℤ) * (r : ℤ) + (k : ℤ) * (k : ℤ) - 2 * (r : ℤ) * (k : ℤ)) := by ring
      cases k with
      | zero => simp; nlinarith [mul_self_nonneg (r : ℤ)]
      | succ k' =>
        cases k' with
        | zero =>
          have hne : (2 * (r : ℤ) - 1) ≠ 0 := by omega
          have hsq : 1 ≤ (2 * (r : ℤ) - 1) * (2 * (r : ℤ) - 1) := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          push_cast; nlinarith
        | succ k'' =>
          have hsq := sq_nonneg (2 * (r : ℤ) - ((k'' + 2 : ℕ) : ℤ))
          push_cast at hsq ⊢; nlinarith
    exact ⟨h1, by omega⟩
  let M : ℕ → R⟦X⟧ := fun r ↦
    psSum fun k ↦ (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hM0 : M 0 = qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    dsimp only [M]
    rw [← euler_qBinom_alt hX2 hX]
    refine psSum_congr fun k ↦ ?_
    have hexp : 2 * (k * (k - 1) / 2) + k = k * k := by
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      cases k with
      | zero => rfl
      | succ t => simp only [Nat.add_sub_cancel] at h2k ⊢; nlinarith
    simp only [Nat.mul_zero, Nat.zero_mul, zero_add, Nat.sub_zero]
    calc (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
        = (-1 : R⟦X⟧) ^ k * (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * (X : R⟦X⟧) ^ k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
          rw [← pow_mul, ← pow_add, hexp]
      _ = _ := by ring
  have hstep : ∀ r : ℕ, M (r + 1) = -((X : R⟦X⟧) ^ (2 * r + 1)) * (1 - (X : R⟦X⟧) ^ (2 * r + 1)) * M r := by
    intro r
    have hord_r : ∀ k d, d < k →
        ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff d = 0 := by
      intro k d hd
      have hre : (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
          (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k) * ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      rw [hre]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hge_k r k).2)
    have hord_1 : ∀ k d, d < k →
        ((1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)).coeff d = 0 := by
      intro k d hd
      have hre : (1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
            (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
            ((1 - (X : R⟦X⟧) ^ (2 * k)) * (-1 : R⟦X⟧) ^ k *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      rw [hre]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hge_k (r + 1) k).2)
    have hsplit : M (r + 1) =
        psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) +
        psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) := by
      dsimp only [M]; rw [← psSum_add]
      refine psSum_congr fun k ↦ by ring
    have hpart1 : psSum (fun k ↦ (1 - (X : R⟦X⟧) ^ (2 * k)) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) =
        -((X : R⟦X⟧) ^ (2 * r + 1)) * M r := by
      rw [psSum_succ hord_1, Nat.mul_zero, pow_zero, sub_self, zero_mul, zero_add]
      dsimp only [M]
      rw [← psSum_mul_left (-((X : R⟦X⟧) ^ (2 * r + 1))) hord_r]
      refine psSum_congr fun j ↦ ?_
      have hinv_cancel : (1 - (X : R⟦X⟧) ^ (2 * (j + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1 := by
        have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX2 (j + 1)
        have hcc0 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hX2 j
        apply (isUnit_of_constantCoeff_eq_one hcc0).mul_left_cancel
        have hsucc : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1) =
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j * (1 - (X : R⟦X⟧) ^ (2 * (j + 1))) := by
          rw [qPochhammer_succ, ← pow_succ', ← pow_mul]
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc1, mul_invOfUnit_of_eq_one hcc0]
      have hexp : 2 * (r + 1) * (r + 1) + (j + 1) * (j + 1) - 2 * (r + 1) * (j + 1) =
          (2 * r + 1) + (2 * r * r + j * j - 2 * r * j) := by
        have h1 := (hge_k (r + 1) (j + 1)).1
        have h2 := (hge_k r j).1
        zify [h1, h2]; ring
      rw [hexp, pow_add (X : R⟦X⟧) (2 * r + 1), pow_succ (-1 : R⟦X⟧) j]
      calc (1 - (X : R⟦X⟧) ^ (2 * (j + 1))) *
            ((-1 : R⟦X⟧) ^ j * -1 *
              ((X : R⟦X⟧) ^ (2 * r + 1) * (X : R⟦X⟧) ^ (2 * r * r + j * j - 2 * r * j)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)) 1)
          = -((X : R⟦X⟧) ^ (2 * r + 1)) * ((-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * r * r + j * j - 2 * r * j)) *
              ((1 - (X : R⟦X⟧) ^ (2 * (j + 1))) *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (j + 1)) 1) := by ring
        _ = _ := by rw [hinv_cancel]; ring
    have hpart2 : psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k) * ((-1 : R⟦X⟧) ^ k *
          (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) =
        (X : R⟦X⟧) ^ (4 * r + 2) * M r := by
      dsimp only [M]
      rw [← psSum_mul_left ((X : R⟦X⟧) ^ (4 * r + 2)) hord_r]
      refine psSum_congr fun k ↦ ?_
      have hexp : 2 * k + (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) =
          (4 * r + 2) + (2 * r * r + k * k - 2 * r * k) := by
        have h1 := (hge_k (r + 1) k).1
        have h2 := (hge_k r k).1
        zify [h1, h2]; ring
      calc (X : R⟦X⟧) ^ (2 * k) * ((-1 : R⟦X⟧) ^ k *
            (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * k) *
              (X : R⟦X⟧) ^ (2 * (r + 1) * (r + 1) + k * k - 2 * (r + 1) * k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (4 * r + 2) *
              (X : R⟦X⟧) ^ (2 * r * r + k * k - 2 * r * k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
              rw [← pow_add, hexp, pow_add]
        _ = _ := by ring
    rw [hsplit, hpart1, hpart2]
    have hpow : (X : R⟦X⟧) ^ (4 * r + 2) = (X : R⟦X⟧) ^ (2 * r + 1) * (X : R⟦X⟧) ^ (2 * r + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]; ring
  induction m with
  | zero => simpa [M] using hM0
  | succ m ih =>
    change M (m + 1) = _
    change M m = _ at ih
    rw [hstep m, ih, qPochhammer_succ, ← pow_mul, ← pow_succ', pow_succ (-1 : R⟦X⟧) m]
    have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
    rw [hsq, pow_add]; ring

/-- Bilateral sum `F₀(q) + φ₀(-q) - 1`:
`f(-q) (F₀(q) + φ₀(-q) - 1) = f(-q⁴) (φ(q²) G(q⁸) - 2 q ψ(q⁴) H(-q²))`. -/
lemma bilateral_F0_add_phi0 :
    eulerProd R * (F0_5 R + negSubst R (phi0_5 R) - 1) =
      eulerProdPow R 4 *
        ((ramanujanPhi R).expand 2 (by decide) * (rogersG R).expand 8 (by decide) -
          2 * X * (ramanujanPsi R).expand 4 (by decide) *
            (negSubst R (rogersH R)).expand 2 (by decide)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  -- Multiply by `qPochhammerInf X (X^2)` and cancel `eulerProdPow R 4` later:
  -- First prove `(X; X²)_∞ * (F₀(q) + φ₀(-q) - 1) = φ(q²) S₃(q²) - 2 q ψ(q⁴) S₄(q²)`.
  let E3 : ℤ → ℕ → ℕ := fun n k ↦ (2 * n * n + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ)).toNat
  have hE3_cast : ∀ n k, (E3 n k : ℤ) = 2 * n * n + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) := by
    intro n k
    apply Int.toNat_of_nonneg
    have : 2 * n * n + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) = n * n + (n + (k : ℤ)) ^ 2 := by ring
    rw [this]; exact add_nonneg (mul_self_nonneg n) (sq_nonneg _)
  have hE3_ge : ∀ n k, n.natAbs ≤ E3 n k ∧ k ≤ E3 n k := by
    intro n k
    have hc := hE3_cast n k
    have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
      rcases Int.natAbs_eq n with h | h <;> nlinarith
    have hnn := sq_nonneg (n + (k : ℤ))
    constructor
    · have hle : (n.natAbs : ℤ) ≤ n * n := by
        rcases eq_or_ne n.natAbs 0 with h0 | hne
        · simp [h0] at hna ⊢; nlinarith
        · have : (1 : ℤ) ≤ n.natAbs := by omega
          nlinarith
      have hgeZ : (n.natAbs : ℤ) ≤ (E3 n k : ℤ) := by nlinarith
      omega
    · cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          have hne : 2 * n + 1 ≠ 0 := by omega
          have hsq : 1 ≤ (2 * n + 1) * (2 * n + 1) := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          have : 2 * (E3 n 1 : ℤ) = (2 * n + 1) ^ 2 + 1 := by simp at hc; nlinarith
          have hgeZ : (1 : ℤ) ≤ (E3 n 1 : ℤ) := by nlinarith
          exact_mod_cast hgeZ
        | succ k'' =>
          have hsq := sq_nonneg (2 * n + ((k'' + 2 : ℕ) : ℤ))
          have h2 : 2 * (E3 n (k'' + 2) : ℤ) =
              (2 * n + ((k'' + 2 : ℕ) : ℤ)) ^ 2 + ((k'' + 2 : ℕ) : ℤ) ^ 2 := by nlinarith
          have hkge : 2 * ((k'' + 2 : ℕ) : ℤ) ≤ ((k'' + 2 : ℕ) : ℤ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k'']
          have hgeZ : ((k'' + 2 : ℕ) : ℤ) ≤ (E3 n (k'' + 2) : ℤ) := by nlinarith
          exact_mod_cast hgeZ
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ E3 n k *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ E3 n k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ E3 n k * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE3_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ E3 n k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ E3 n k * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE3_ge n k).2)
  have hLHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (F0_5 R + negSubst R (phi0_5 R) - 1) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    have hphi0_sub : negSubst R (phi0_5 R) - 1 =
        psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
          qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) := by
      have hneg : negSubst R (phi0_5 R) =
          psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer (X : R⟦X⟧) (X ^ 2) n := by
        rw [phi0_5, negSubst_psSum]
        refine psSum_congr fun n ↦ ?_
        rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
          map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
        rw [neg_one_pow_mul_self]
      rw [hneg, psSum_succ (fun n d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer (X : R⟦X⟧) (X ^ 2) n =
          (X : R⟦X⟧) ^ (n * n) * ((-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      simp
    rw [add_sub_assoc, mul_add, psBilateralSum]
    congr 1
    · rw [F0_5, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1 =
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 1)) (X ^ 2) := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 n
        rw [← pow_mul, ← pow_succ'] at h; exact h
      have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            ((X : R⟦X⟧) ^ (2 * n * n) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1) =
          (X : R⟦X⟧) ^ (2 * n * n) * qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 1)) (X ^ 2) := by
        rw [← hshift]; ring
      have hz : ((X : R⟦X⟧) ^ (2 * n + 1)).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX2 hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hexp : 2 * n * n + 2 * (k * (k - 1) / 2) + (2 * n + 1) * k = E3 (n : ℤ) k := by
        have hc := hE3_cast (n : ℤ) k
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
        zify at h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (2 * n * n) * ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * n * n) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 1)) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc, hexp]
    · rw [hphi0_sub, ← psSum_mul_left _ (fun m d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) =
          (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * ((-1 : R⟦X⟧) ^ (m + 1) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun m ↦ ?_
      have hmul : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            ((-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
              qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) =
          (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by ring
      rw [hmul, ← bilat3_neg_half R (m + 1)]
      refine psSum_congr fun k ↦ ?_
      dsimp only [F]
      have hexp : 2 * (m + 1) * (m + 1) + k * k - 2 * (m + 1) * k = E3 (-(m + 1 : ℤ)) k := by
        have hc := hE3_cast (-(m + 1 : ℤ)) k
        have hle : 2 * (m + 1) * k ≤ 2 * (m + 1) * (m + 1) + k * k := by
          have hpos : (0 : ℤ) ≤ (((m + 1 : ℕ) : ℤ) - (k : ℤ)) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 := by positivity
          zify; push_cast at hpos; nlinarith
        zify [hle]; nlinarith
      rw [hexp]
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hmid : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (F0_5 R + negSubst R (phi0_5 R) - 1) =
      (ramanujanPhi R).expand 2 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * r)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) -
      2 * X * (ramanujanPsi R).expand 4 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
    rw [hLHS, hswap]
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have heven_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        (ramanujanPhi R).expand 2 (by decide) * ((X : R⟦X⟧) ^ (2 * (r * r)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, 2 * (m.natAbs * m.natAbs) + 2 * (r * r) = E3 (m + -(r : ℤ)) (2 * r) := by
        intro m
        have hc := hE3_cast (m + -(r : ℤ)) (2 * r)
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify; push_cast at hc; nlinarith
      conv_rhs => rw [ramanujanPhi_expand_two_bilat R, mul_comm,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r) * (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * (r * r)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1 =
            (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * (r * r)) * ((-1 : R⟦X⟧) ^ (2 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) by ring]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    have hodd_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        -(2 * X * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (4 * triInt m + 1) + 2 * (r * (r + 1)) = E3 (m + -(r : ℤ)) (2 * r + 1) := by
        intro m
        have hc := hE3_cast (m + -(r : ℤ)) (2 * r + 1)
        have htri := two_mul_triInt m
        zify; push_cast at hc; nlinarith
      have hrhs_re : -(2 * X * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
          (-((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1)) *
          (2 * X * (ramanujanPsi R).expand 4 (by decide)) := by ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_four_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r + 1) * (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1 =
            (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) * ((-1 : R⟦X⟧) ^ (2 * r + 1) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) by ring]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    simp_rw [heven_eq, hodd_eq]
    rw [psSum_mul_left ((ramanujanPhi R).expand 2 (by decide))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (-(2 * X * (ramanujanPsi R).expand 4 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    ring
  -- Now multiply `hmid` by `(X²; X⁴)_∞ * f(-q⁴) = f(-q²)`!
  have hS3_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * r)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) =
      (rogersG R).expand 8 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S3 R)
    rw [map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_expand_eq,
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hS4_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
      (negSubst R (rogersH R)).expand 2 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S4 R)
    rw [map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r + 1)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hprod_eul : eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) = eulerProd R := by
    have h2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 = eulerProdPow R 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_split_even_odd R).symm
      rw [map_mul, ← eulerProdPow_eq_expand R (by decide), expand_eulerProdPow R (by decide) (by decide),
        expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      exact h
    calc eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (X : R⟦X⟧) (X ^ 2)
        = qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4) := by ring
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by rw [h2]
      _ = eulerProd R := (eulerProd_split_even_odd R).symm
  calc eulerProd R * (F0_5 R + negSubst R (phi0_5 R) - 1)
      = eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (F0_5 R + negSubst R (phi0_5 R) - 1)) := by
            rw [← hprod_eul]; ring
    _ = eulerProdPow R 4 *
          ((ramanujanPhi R).expand 2 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * r)) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1)) -
            2 * X * (ramanujanPsi R).expand 4 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1))) := by
            rw [hmid]; ring
    _ = _ := by rw [hS3_2, hS4_2]

/-- Catalog ID: LN_p131_mt5_04
Last Letter Book p. 131, line 4; Lost Notebook Book p. 22, lines 11–12 (over any `CommRing R`):
`2 φ₀(-q²) - f₀(q) = φ(-q) G(q)`. -/
theorem LN_p131_mt5_04 :
    2 * (negSubst R (phi0_5 R)).expand 2 (by decide) - f0_5 R =
      negSubst R (ramanujanPhi R) * rogersG R := by
  have h1 := congrArg (PowerSeries.expand 2 (by decide)) (bilateral_F0_add_phi0 R)
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat,
    PowerSeries.expand_X, expand_expand_eq] at h1
  rw [← eulerProdPow_eq_expand R (by decide : (2 : ℕ) ≠ 0),
    expand_eulerProdPow R (by decide : (4 : ℕ) ≠ 0) (by decide : (2 : ℕ) ≠ 0)] at h1
  have h2 := theta_T0_even R
  have hsum : 2 * ((F0_5 R).expand 2 (by decide) + (negSubst R (phi0_5 R)).expand 2 (by decide) - 1) =
      ramanujanPhi R * negSubst R (rogersG R) + negSubst R (ramanujanPhi R) * rogersG R := by
    apply (isUnit_eulerProdPow R (by decide : (2 : ℕ) ≠ 0)).mul_left_cancel
    linear_combination 2 * h1 - h2
  have h3 := LN_p022_mt5_01 R
  linear_combination hsum - h3

/-- Lost Notebook Book p. 22, lines 8–10 companion identity (over any `CommRing R`):
`φ₀(-q²) + ψ₀(q) = φ(q) G(-q)`. -/
theorem LN_p022_mt5_01_psi0 :
    (negSubst R (phi0_5 R)).expand 2 (by decide) + psi0_5 R =
      ramanujanPhi R * negSubst R (rogersG R) := by
  suffices hZ : (negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) + psi0_5 ℤ =
      ramanujanPhi ℤ * negSubst ℤ (rogersG ℤ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_expand, map_negSubst, map_phi0_5, map_psi0_5,
      map_ramanujanPhi, map_rogersG] using h
  have h2 : 2 * ((negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) + psi0_5 ℤ) =
      2 * (ramanujanPhi ℤ * negSubst ℤ (rogersG ℤ)) := by
    linear_combination LN_p131_mt5_04 ℤ + LN_p022_mt5_01 ℤ + 2 * LN_p131_mt5_05 ℤ - theta_T0 ℤ
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Bilateral sum `q F₁(q) - φ₁(-q)`:
`f(-q) (q F₁(q) - φ₁(-q)) = q f(-q⁴) (2 ψ(q⁴) G(-q²) - q φ(q²) H(q⁸))`. -/
lemma bilateral_F1_sub_phi1 :
    eulerProd R * (X * F1_5 R - negSubst R (phi1_5 R)) =
      X * eulerProdPow R 4 *
        (2 * (ramanujanPsi R).expand 4 (by decide) * (negSubst R (rogersG R)).expand 2 (by decide) -
          X * (ramanujanPhi R).expand 2 (by decide) * (rogersH R).expand 8 (by decide)) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  let E4 : ℤ → ℕ → ℕ := fun n k ↦
    (2 * n * (n + 1) + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) + 2 * (k : ℤ)).toNat
  have hE4_cast : ∀ n k, (E4 n k : ℤ) =
      2 * n * (n + 1) + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) := by
    intro n k
    apply Int.toNat_of_nonneg
    have h2 : 2 * (2 * n * (n + 1) + 2 * n * (k : ℤ) + (k : ℤ) * (k : ℤ) + 2 * (k : ℤ)) =
        (2 * n + (k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 + 2 * (k : ℤ) - 1 := by ring
    cases k with
    | zero =>
      have hne : 2 * n + 1 ≠ 0 := by omega
      have hsq : 1 ≤ (2 * n + 1) ^ 2 := by
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      simp at h2; nlinarith
    | succ k' =>
      have hsq := sq_nonneg (2 * n + ((k' + 1 : ℕ) : ℤ) + 1)
      push_cast at h2 hsq ⊢; nlinarith
  have hE4_ge : ∀ n k, n.natAbs ≤ E4 n k + 1 ∧ k ≤ E4 n k := by
    intro n k
    have hc := hE4_cast n k
    constructor
    · have hquad : (2 : ℤ) * (E4 n k : ℤ) + 2 =
          (2 * n + (k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 + 2 * (k : ℤ) + 1 := by nlinarith
      have hna : (n.natAbs : ℤ) * (n.natAbs : ℤ) = n * n := by
        rcases Int.natAbs_eq n with h | h <;> nlinarith
      have hnn := sq_nonneg (n + (k : ℤ) + 1)
      have halt : (E4 n k : ℤ) + 1 = n * n + (n + (k : ℤ) + 1) ^ 2 := by nlinarith
      have hle : (n.natAbs : ℤ) ≤ n * n := by
        rcases eq_or_ne n.natAbs 0 with h0 | hne
        · simp [h0] at hna ⊢; nlinarith
        · have : (1 : ℤ) ≤ n.natAbs := by omega
          nlinarith
      have hgeZ : (n.natAbs : ℤ) ≤ (E4 n k : ℤ) + 1 := by nlinarith
      omega
    · have h2 : (2 : ℤ) * ((E4 n k : ℤ) - (k : ℤ)) =
          (2 * n + (k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 - 1 := by nlinarith
      cases k with
      | zero => omega
      | succ k' =>
        have hsq := sq_nonneg (2 * n + ((k' + 1 : ℕ) : ℤ) + 1)
        have hkk : (1 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k']
        have hgeZ : ((k' + 1 : ℕ) : ℤ) ≤ (E4 n (k' + 1) : ℤ) := by nlinarith
        exact_mod_cast hgeZ
  let F : ℤ → ℕ → R⟦X⟧ := fun n k ↦
    (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (E4 n k + 1) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1
  have hF_n : ∀ (n : ℤ) (k d : ℕ), d < n.natAbs → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (E4 n k + 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ (E4 n k + 1) * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd (hE4_ge n k).1)
  have hF_k : ∀ (n : ℤ) (k d : ℕ), d < k → (F n k).coeff d = 0 := by
    intro n k d hd
    dsimp only [F]
    rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (E4 n k + 1) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      (X : R⟦X⟧) ^ (E4 n k + 1) * ((-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by have := (hE4_ge n k).2; omega)
  have hLHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (X * F1_5 R - negSubst R (phi1_5 R)) =
      psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) := by
    have hphi1_neg : -negSubst R (phi1_5 R) =
        psSum fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
          qPochhammer (X : R⟦X⟧) (X ^ 2) m := by
      rw [phi1_5, negSubst_psSum, ← psSum_neg]
      refine psSum_congr fun m ↦ ?_
      rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
        map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
      have hpar : -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1))) = (-1 : R⟦X⟧) ^ m := by
        rw [neg_one_pow_mul_self, pow_succ]; ring
      calc -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1)) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) m)
          = -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1))) * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
              qPochhammer (X : R⟦X⟧) (X ^ 2) m := by ring
        _ = _ := by rw [hpar]
    rw [sub_eq_add_neg, mul_add, psBilateralSum]
    congr 1
    · rw [F1_5, ← mul_assoc, ← psSum_mul_left (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * X)
        (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun n ↦ ?_
      have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 3)) (X ^ 2) := by
        have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (n + 1)
        rw [← pow_mul, ← pow_succ', show 2 * (n + 1) + 1 = 2 * n + 3 by ring] at h; exact h
      have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * X *
            ((X : R⟦X⟧) ^ (2 * n * (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) =
          (X : R⟦X⟧) ^ (2 * n * (n + 1) + 1) * qPochhammerInf ((X : R⟦X⟧) ^ (2 * n + 3)) (X ^ 2) := by
        rw [← hshift, pow_succ]; ring
      have hz : ((X : R⟦X⟧) ^ (2 * n + 3)).constantCoeff = 0 := by simp [map_pow]
      rw [hre, ← euler_qBinom_alt hX2 hz,
        ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      refine psSum_congr fun k ↦ ?_
      have hexp : 2 * n * (n + 1) + 1 + 2 * (k * (k - 1) / 2) + (2 * n + 3) * k = E4 (n : ℤ) k + 1 := by
        have hc := hE4_cast (n : ℤ) k
        have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          cases k with
          | zero => rfl
          | succ t =>
            simp only [Nat.add_sub_cancel]
            exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
        have hk1 : k * (k - 1) + 3 * k = k * k + 2 * k := by
          cases k with
          | zero => rfl
          | succ t => simp only [Nat.add_sub_cancel]; ring
        zify at h2k hk1 ⊢; nlinarith
      dsimp only [F]
      calc (X : R⟦X⟧) ^ (2 * n * (n + 1) + 1) * ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * n + 3)) ^ k)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * n * (n + 1) + 1) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * n + 3)) ^ k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc, hexp]
    · rw [hphi1_neg, ← psSum_mul_left _ (fun m d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) m =
          (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * ((-1 : R⟦X⟧) ^ m * qPochhammer (X : R⟦X⟧) (X ^ 2) m) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
      refine psSum_congr fun m ↦ ?_
      have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) m) =
          (X : R⟦X⟧) ^ (2 * m + 1) *
            ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m *
              qPochhammerInf (X : R⟦X⟧) (X ^ 2)) := by
        rw [show (m + 1) * (m + 1) = (2 * m + 1) + m * m by ring, pow_add]; ring
      rw [hre, ← bilat3_neg_half R m, ← psSum_mul_left ((X : R⟦X⟧) ^ (2 * m + 1)) (fun k d hd ↦ by
        have hle : 2 * m * k ≤ 2 * m * m + k * k := by
          have hpos : (0 : ℤ) ≤ ((m : ℤ) - (k : ℤ)) ^ 2 + (m : ℤ) ^ 2 := by positivity
          zify; nlinarith
        have hge : k ≤ 2 * m * m + k * k - 2 * m * k := by
          zify [hle]
          cases k with
          | zero => nlinarith
          | succ k' =>
            cases k' with
            | zero =>
              have hne : (2 * (m : ℤ) - 1) ≠ 0 := by omega
              have hsq : 1 ≤ (2 * (m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
                rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
              push_cast; nlinarith
            | succ k'' =>
              have hsq := sq_nonneg (2 * (m : ℤ) - ((k'' + 2 : ℕ) : ℤ))
              push_cast at hsq ⊢; nlinarith
        rw [show (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
          (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) * ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (lt_of_lt_of_le hd hge))]
      refine psSum_congr fun k ↦ ?_
      dsimp only [F]
      have hexp : (2 * m + 1) + (2 * m * m + k * k - 2 * m * k) = E4 (-(m + 1 : ℤ)) k + 1 := by
        have hc := hE4_cast (-(m + 1 : ℤ)) k
        have hle : 2 * m * k ≤ 2 * m * m + k * k := by
          have hpos : (0 : ℤ) ≤ ((m : ℤ) - (k : ℤ)) ^ 2 + (m : ℤ) ^ 2 := by positivity
          zify; nlinarith
        zify [hle]; nlinarith
      calc (X : R⟦X⟧) ^ (2 * m + 1) * ((-1 : R⟦X⟧) ^ k *
            (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)
          = (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * m + 1) *
              (X : R⟦X⟧) ^ (2 * m * m + k * k - 2 * m * k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by ring
        _ = _ := by rw [← pow_add, hexp]
  have hswap : psBilateralSum (fun n ↦ psSum (fun k ↦ F n k)) =
      psSum (fun k ↦ psBilateralSum (fun n ↦ F n k)) := psBilateralSum_swap R
  have hmid : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (X * F1_5 R - negSubst R (phi1_5 R)) =
      X * (2 * (ramanujanPsi R).expand 4 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1)) -
      (ramanujanPhi R).expand 2 (by decide) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
    rw [hLHS, hswap]
    have hord_k : ∀ k d, d < k → (psBilateralSum (fun n ↦ F n k)).coeff d = 0 := by
      intro k d hd
      rw [coeff_psBilateralSum_eq_Icc (fun n s hs ↦ hF_n n k s hs) (N := d + 1) (by omega), map_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hF_k n k d hd
    rw [psSum_even_odd hord_k]
    have heven_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r)) =
        X * (2 * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, (4 * triInt m + 1) + 2 * (r * (r + 1)) = E4 (m + -(r : ℤ)) (2 * r) + 1 := by
        intro m
        have hc := hE4_cast (m + -(r : ℤ)) (2 * r)
        have htri := two_mul_triInt m
        zify; push_cast at hc; nlinarith
      have hrhs_re : X * (2 * (ramanujanPsi R).expand 4 (by decide)) * ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) =
          ((X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) *
          (2 * X * (ramanujanPsi R).expand 4 (by decide)) := by ring
      rw [hrhs_re, two_mul_X_mul_ramanujanPsi_expand_four_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
            have := natAbs_le_two_triInt_add_one m; omega)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r)) (k := -(r : ℤ))
        (fun m d hd ↦ hF_n m (2 * r) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r) * (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1 =
            (X : R⟦X⟧) ^ ((4 * triInt m + 1) + 2 * (r * (r + 1))) * ((-1 : R⟦X⟧) ^ (2 * r) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) by ring]
          have := natAbs_le_two_triInt_add_one m
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by omega))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    have hodd_eq : ∀ r : ℕ, psBilateralSum (fun n ↦ F n (2 * r + 1)) =
        -((ramanujanPhi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) := by
      intro r
      have hexp_all : ∀ m : ℤ, 2 * (m.natAbs * m.natAbs) + 2 * ((r + 1) * (r + 1)) =
          E4 (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1) + 1 := by
        intro m
        have hc := hE4_cast (m + -((r + 1 : ℕ) : ℤ)) (2 * r + 1)
        have habs : |m| * |m| = m * m := abs_mul_abs_self m
        zify; push_cast at hc; nlinarith
      have hrhs_re : -((ramanujanPhi R).expand 2 (by decide)) * ((X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
          (-((X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1)) *
          (ramanujanPhi R).expand 2 (by decide) := by ring
      rw [hrhs_re, ramanujanPhi_expand_two_bilat R,
        ← psBilateralSum_mul_left _ (fun m d hd ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith)])]
      have hshift := psBilateralSum_shift (f := fun n ↦ F n (2 * r + 1)) (k := -((r + 1 : ℕ) : ℤ))
        (fun m d hd ↦ hF_n m (2 * r + 1) d hd)
        (fun m d hd ↦ by
          dsimp only [F]
          rw [← hexp_all m, show (-1 : R⟦X⟧) ^ (2 * r + 1) *
              (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * ((r + 1) * (r + 1))) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1 =
            (X : R⟦X⟧) ^ (2 * (m.natAbs * m.natAbs) + 2 * ((r + 1) * (r + 1))) *
              ((-1 : R⟦X⟧) ^ (2 * r + 1) *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) by ring]
          exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))
      rw [← hshift]
      refine psBilateralSum_congr fun m ↦ ?_
      dsimp only [F]
      rw [← hexp_all m, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]; ring
    simp_rw [heven_eq, hodd_eq]
    rw [psSum_mul_left (X * (2 * (ramanujanPsi R).expand 4 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      psSum_mul_left (-((ramanujanPhi R).expand 2 (by decide)))
        (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    ring
  have hS1_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1) =
      (negSubst R (rogersG R)).expand 2 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S1 R)
    rw [map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hS2_2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1) =
      X ^ 2 * (rogersH R).expand 8 (by decide) := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (slater_S2 R)
    rw [map_mul, map_mul, expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul],
      expand_expand_eq,
      expand_psSum (by decide) (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))] at h
    convert h using 2
    refine psSum_congr fun r ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX (2 * r + 1)),
      expand_qPochhammer, PowerSeries.expand_X]
  have hprod_eul : eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) = eulerProd R := by
    have h2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 = eulerProdPow R 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_split_even_odd R).symm
      rw [map_mul, ← eulerProdPow_eq_expand R (by decide), expand_eulerProdPow R (by decide) (by decide),
        expand_qPochhammerInf_gen (by decide) hX hX2, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
        show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by rw [← pow_mul]] at h
      exact h
    calc eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * qPochhammerInf (X : R⟦X⟧) (X ^ 2)
        = qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4) := by ring
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by rw [h2]
      _ = eulerProd R := (eulerProd_split_even_odd R).symm
  calc eulerProd R * (X * F1_5 R - negSubst R (phi1_5 R))
      = eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (X * F1_5 R - negSubst R (phi1_5 R))) := by
            rw [← hprod_eul]; ring
    _ = eulerProdPow R 4 *
          (X * (2 * (ramanujanPsi R).expand 4 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * (r * (r + 1))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r)) 1))) -
            (ramanujanPhi R).expand 2 (by decide) *
              (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
                psSum (fun r ↦ (X : R⟦X⟧) ^ (2 * ((r + 1) * (r + 1))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * r + 1)) 1))) := by
            rw [hmid]; ring
    _ = _ := by rw [hS1_2, hS2_2]; ring

/-- Catalog ID: LN_p022_mt5_05
Lost Notebook Book p. 22, lines 4–5 (division-free over any `CommRing R`):
`q f₁(q) + 2 φ₁(-q²) = q φ(-q) H(q)`. -/
theorem LN_p022_mt5_05 :
    X * f1_5 R + 2 * (negSubst R (phi1_5 R)).expand 2 (by decide) =
      X * (negSubst R (ramanujanPhi R) * rogersH R) := by
  have h1 := congrArg (PowerSeries.expand 2 (by decide)) (bilateral_F1_sub_phi1 R)
  simp only [map_mul, map_sub, map_ofNat, PowerSeries.expand_X, expand_expand_eq] at h1
  rw [← eulerProdPow_eq_expand R (by decide : (2 : ℕ) ≠ 0),
    expand_eulerProdPow R (by decide : (4 : ℕ) ≠ 0) (by decide : (2 : ℕ) ≠ 0)] at h1
  have h2 := theta_T1_odd R
  have hdiff : 2 * (X ^ 2 * (F1_5 R).expand 2 (by decide) - (negSubst R (phi1_5 R)).expand 2 (by decide)) =
      X * (ramanujanPhi R * negSubst R (rogersH R) - negSubst R (ramanujanPhi R) * rogersH R) := by
    apply (isUnit_eulerProdPow R (by decide : (2 : ℕ) ≠ 0)).mul_left_cancel
    linear_combination 2 * h1 - X * h2
  have h3 := LN_p022_mt5_04 R
  linear_combination X * h3 - hdiff

/-- Catalog ID: LN_p022_mt5_03
Lost Notebook Book p. 22, lines 1–3 (division-free over any `CommRing R`):
`q ψ₁(q) - φ₁(-q²) = q φ(q) H(-q)`. -/
theorem LN_p022_mt5_03 :
    X * psi1_5 R - (negSubst R (phi1_5 R)).expand 2 (by decide) =
      X * (ramanujanPhi R * negSubst R (rogersH R)) := by
  suffices hZ : X * psi1_5 ℤ - (negSubst ℤ (phi1_5 ℤ)).expand 2 (by decide) =
      X * (ramanujanPhi ℤ * negSubst ℤ (rogersH ℤ)) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_expand, map_negSubst, map_psi1_5, map_phi1_5,
      map_ramanujanPhi, map_rogersH] using h
  have h2 : 2 * (X * psi1_5 ℤ - (negSubst ℤ (phi1_5 ℤ)).expand 2 (by decide)) =
      2 * (X * (ramanujanPhi ℤ * negSubst ℤ (rogersH ℤ))) := by
    linear_combination X * LN_p022_mt5_04 ℤ - LN_p022_mt5_05 ℤ + 2 * X * LN_p022_mt5_06 ℤ -
      X * theta_T1 ℤ
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

end BilateralGroupIdentities

/-! ### Part 6: Unified Telescoping Proof of `LN_p131_mt5_01` and `LN_p025_mt5_01` -/

section ChiIdentities

variable (R : Type*) [CommRing R]

/-- Auxiliary series `K r = ∑_{n ≥ 0} X^{r*n} / (-X; X)_n` (exact for `r ≥ 1`). -/
private noncomputable def chiAuxK (r : ℕ) : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (r * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- Auxiliary finite sum `S m = ∑_{n=0}^m (-1)^n X^{n²} (X²; X²)_m / (X²; X²)_{m-n}`. -/
private noncomputable def chiAuxS (m : ℕ) : R⟦X⟧ :=
  ∑ n ∈ Finset.range (m + 1),
    (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1

private lemma chiAuxK_step_tele (n : ℕ) :
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1 =
    (X : R⟦X⟧) ^ (n + 1) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1 := by
  have hcc1 : (qPochhammer (-X : R⟦X⟧) X (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (n + 1)
  have hcc0 : (qPochhammer (-X : R⟦X⟧) X n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  apply (isUnit_of_constantCoeff_eq_one hcc1).mul_left_cancel
  have hsucc : qPochhammer (-X : R⟦X⟧) X (n + 1) =
      qPochhammer (-X : R⟦X⟧) X n * (1 + (X : R⟦X⟧) ^ (n + 1)) := by
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, pow_succ']
  rw [mul_sub, mul_invOfUnit_of_eq_one hcc1, mul_left_comm, mul_invOfUnit_of_eq_one hcc1, mul_one]
  calc qPochhammer (-X : R⟦X⟧) X (n + 1) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 - 1
      = (qPochhammer (-X : R⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) *
          (1 + (X : R⟦X⟧) ^ (n + 1)) - 1 := by rw [hsucc]; ring
    _ = (X : R⟦X⟧) ^ (n + 1) := by rw [mul_invOfUnit_of_eq_one hcc0]; ring

private lemma chiAuxK_one :
    chiAuxK R 1 = 2 - qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  rw [chiAuxK, psSum_succ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by simp; omega))]
  simp only [pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, one_mul]
  suffices htail : psSum (fun n ↦ (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) =
      1 - qPochhammerInf (X : R⟦X⟧) (X ^ 2) by
    linear_combination htail
  have hcongr : psSum (fun n ↦ (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) :=
    psSum_congr fun n ↦ (chiAuxK_step_tele R n).symm
  rw [hcongr]
  ext d
  rw [coeff_psSum]
  let g : ℕ → R⟦X⟧ := fun k ↦ PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X k) 1
  have htele : ∑ n ∈ Finset.range (d + 1), (g n - g (n + 1)) = g 0 - g (d + 1) := by
    induction (d + 1) with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  change (∑ n ∈ Finset.range (d + 1), (g n - g (n + 1))).coeff d =
    (1 - qPochhammerInf (X : R⟦X⟧) (X ^ 2)).coeff d
  rw [htele, map_sub, map_sub]
  have hg0 : g 0 = 1 := by simp [g, invOfUnit_one_eq_one]
  rw [hg0]
  congr 1
  -- Show `(g (d + 1)).coeff d = (qPochhammerInf X (X^2)).coeff d`
  have hmul : (qPochhammerInf (-X : R⟦X⟧) X * (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2))).coeff d = 0 := by
    have h1 : ∀ j ≤ d, (qPochhammerInf (-X : R⟦X⟧) X * g (d + 1)).coeff j = (1 : R⟦X⟧).coeff j := by
      intro j hj
      have hpeq : ∀ s ≤ j, (qPochhammerInf (-X : R⟦X⟧) X).coeff s =
          (qPochhammer (-X : R⟦X⟧) X (d + 1)).coeff s :=
        fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm
      rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
        mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnegX (d + 1))]
    rw [mul_sub, map_sub, h1 d le_rfl, mul_comm (qPochhammerInf (-X : R⟦X⟧) X),
      euler_odd_distinct R, sub_self]
  have hdiff_zero : ∀ j ≤ d, (qPochhammerInf (-X : R⟦X⟧) X * (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2))).coeff j = 0 := by
    intro j hj
    have h1 : ∀ s ≤ j, (qPochhammerInf (-X : R⟦X⟧) X * g (d + 1)).coeff s = (1 : R⟦X⟧).coeff s := by
      intro s hs
      have hpeq : ∀ t ≤ s, (qPochhammerInf (-X : R⟦X⟧) X).coeff t =
          (qPochhammer (-X : R⟦X⟧) X (d + 1)).coeff t :=
        fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm
      rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
        mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnegX (d + 1))]
    rw [mul_sub, map_sub, h1 j le_rfl, mul_comm (qPochhammerInf (-X : R⟦X⟧) X),
      euler_odd_distinct R, sub_self]
  have h0 : (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2)).coeff d = 0 := by
    have hre : g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          (qPochhammerInf (-X : R⟦X⟧) X * (g (d + 1) - qPochhammerInf (X : R⟦X⟧) (X ^ 2))) := by
      rw [← mul_assoc, euler_odd_distinct R, one_mul]
    rw [hre]
    exact coeff_mul_eq_zero_of_right_forall_le hdiff_zero
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

private lemma chiAuxK_succ {r : ℕ} (hr : 1 ≤ r) :
    chiAuxK R (r + 1) = 2 - (1 - (X : R⟦X⟧) ^ r) * chiAuxK R r := by
  have hord_r : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ (r * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  have hord_r1 : ∀ n d, d < n →
      ((X : R⟦X⟧) ^ ((r + 1) * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1).coeff d = 0 :=
    fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
  have hK_r1 : chiAuxK R (r + 1) = 1 + psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
      (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1)) := by
    rw [chiAuxK, psSum_succ hord_r1]
    simp only [Nat.mul_zero, pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, one_mul]
    congr 1
    refine psSum_congr fun n ↦ ?_
    rw [chiAuxK_step_tele R n, ← mul_assoc, ← pow_add, show r * (n + 1) + (n + 1) = (r + 1) * (n + 1) by ring]
  have hK_r : chiAuxK R r = 1 + psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) := by
    rw [chiAuxK, psSum_succ hord_r]
    simp only [Nat.mul_zero, pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, one_mul]
  have hpart1 : psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) =
      (X : R⟦X⟧) ^ r * chiAuxK R r := by
    rw [chiAuxK, ← psSum_mul_left ((X : R⟦X⟧) ^ r) hord_r]
    refine psSum_congr fun n ↦ ?_
    rw [← mul_assoc, ← pow_add, show r + r * n = r * (n + 1) by ring]
  have hsplit : psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
        (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1)) =
      (X : R⟦X⟧) ^ r * chiAuxK R r - (chiAuxK R r - 1) := by
    have hsub : psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
          (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 -
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1)) =
        psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) -
          psSum (fun n ↦ (X : R⟦X⟧) ^ (r * (n + 1)) *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1) := by
      rw [← psSum_sub]; refine psSum_congr fun n ↦ by ring
    rw [hsub, hpart1]
    linear_combination hK_r
  rw [hK_r1, hsplit]; ring

private lemma chiAuxS_succ (m : ℕ) :
    chiAuxS R (m + 1) =
      (X : R⟦X⟧) ^ (2 * m + 2) +
        (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * chiAuxS R m := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hpoch_succ : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) := by
    rw [qPochhammer_succ, ← pow_succ', ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
  have hS1 : chiAuxS R (m + 1) =
      1 - (1 - (X : R⟦X⟧) ^ (2 * m + 2)) *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 := by
    unfold chiAuxS
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, Nat.mul_zero, one_mul,
      mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX2 (m + 1))]
    rw [Finset.mul_sum, add_comm]
    suffices hsum : ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ (k + 1) * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1 - (k + 1))) 1 =
        -(∑ k ∈ Finset.range (m + 1),
          (1 - (X : R⟦X⟧) ^ (2 * m + 2)) *
            ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1)) by
      linear_combination hsum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, hpoch_succ, pow_succ]; ring
  -- Telescoping sum: `∑_{k=0}^m (-1)^k X^{k^2} (1 - X^{2m+1} + X^{2k+1}) (X^2;X^2)_m / (X^2;X^2)_{m-k} = 1`
  have htele_sum :
      (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * chiAuxS R m +
        ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 = 1 := by
    unfold chiAuxS
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    let T : ℕ → R⟦X⟧ := fun k ↦
      (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1
    have hsplit : ∑ k ∈ Finset.range (m + 1),
        ((1 - (X : R⟦X⟧) ^ (2 * m + 1)) * T k +
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1) =
        ∑ k ∈ Finset.range (m + 1), (T k - if k < m then T (k + 1) else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfactor : (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * T k +
          (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 =
          T k + (X : R⟦X⟧) ^ (2 * k + 1) * (1 - (X : R⟦X⟧) ^ (2 * (m - k))) * T k := by
        dsimp only [T]
        have h1 : (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) = (X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (k * k) := by
          rw [← pow_add]; congr 1; ring
        have h2 : (X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (2 * (m - k)) = (X : R⟦X⟧) ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1]; linear_combination h2 * ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1)
      rw [hfactor]
      by_cases hlt : k < m
      · rw [ite_eq_left hlt]
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        have hinv_cancel : (1 - (X : R⟦X⟧) ^ (2 * (m - k))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 =
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - (k + 1))) 1 := by
          rw [hsub]
          have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) ((m - (k + 1)) + 1)).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one hX2 _
          have hcc0 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - (k + 1))).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one hX2 _
          apply (isUnit_of_constantCoeff_eq_one hcc0).mul_left_cancel
          have hsucc : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) ((m - (k + 1)) + 1) =
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - (k + 1)) *
                (1 - (X : R⟦X⟧) ^ (2 * ((m - (k + 1)) + 1))) := by
            rw [qPochhammer_succ, ← pow_succ', ← pow_mul]
          rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc1, mul_invOfUnit_of_eq_one hcc0]
        dsimp only [T]
        have h1 : (X : R⟦X⟧) ^ ((k + 1) * (k + 1)) = (X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (k * k) := by
          rw [← pow_add]; congr 1; ring
        rw [h1, pow_succ]
        calc (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 +
            (X : R⟦X⟧) ^ (2 * k + 1) * (1 - (X : R⟦X⟧) ^ (2 * (m - k))) *
              ((-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1)
            = (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (k * k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1 +
              (-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ (2 * k + 1) * (X : R⟦X⟧) ^ (k * k)) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                ((1 - (X : R⟦X⟧) ^ (2 * (m - k))) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k)) 1) := by ring
          _ = _ := by rw [hinv_cancel]; ring
      · rw [ite_eq_right hlt, sub_zero]
        have hkm : m - k = 0 := by omega
        rw [hkm, Nat.mul_zero, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
    change ∑ k ∈ Finset.range (m + 1), _ = 1
    rw [hsplit, Finset.sum_sub_distrib,
      Finset.sum_range_succ (fun x ↦ if x < m then T (x + 1) else 0),
      ite_eq_right (lt_irrefl m), add_zero, Finset.sum_range_succ']
    have hshift : ∑ x ∈ Finset.range m, (if x < m then T (x + 1) else 0) =
        ∑ x ∈ Finset.range m, T (x + 1) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx)
    rw [hshift]
    have hT0 : T 0 = 1 := by
      simp [T, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX2 m)]
    rw [hT0]; ring
  rw [hS1]
  linear_combination -(1 - (X : R⟦X⟧) ^ (2 * m + 2)) * htele_sum

/-- Core inductive identity for `χ₀` and `χ₁`:
`2 * S m - K (2m + 1) = (X; X)_{2m} * (X; X²)_∞`. -/
private lemma two_mul_chiAuxS_sub_chiAuxK (m : ℕ) :
    2 * chiAuxS R m - chiAuxK R (2 * m + 1) =
      qPochhammer (X : R⟦X⟧) X (2 * m) * qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
  induction m with
  | zero =>
    have hS0 : chiAuxS R 0 = 1 := by simp [chiAuxS, invOfUnit_one_eq_one]
    rw [hS0, Nat.mul_zero, zero_add, qPochhammer_zero, one_mul, chiAuxK_one R]
    ring
  | succ m ih =>
    have hK2 : chiAuxK R (2 * m + 2) = 2 - (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * chiAuxK R (2 * m + 1) :=
      chiAuxK_succ R (by omega)
    have hK3 : chiAuxK R (2 * m + 3) = 2 - (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * chiAuxK R (2 * m + 2) :=
      chiAuxK_succ R (by omega)
    have hpoch : qPochhammer (X : R⟦X⟧) X (2 * (m + 1)) =
        (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) *
          qPochhammer (X : R⟦X⟧) X (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, qPochhammer_succ, qPochhammer_succ,
        ← pow_succ', ← pow_succ']
      ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, hK3, hK2, chiAuxS_succ R m, hpoch]
    linear_combination (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * (1 - (X : R⟦X⟧) ^ (2 * m + 2)) * ih

/-- Unified master theorem for both `LN_p131_mt5_01` (`s = 0`) and `LN_p025_mt5_01` (`s = 1`):
for any `s : ℕ`,
`2 * ∑_{n ≥ 0} X^{2n² + 2sn} / (X; X²)_{n+s} - ∑_{n ≥ 0} X^n / ((X; X²)_{n+s} (-X; X)_n)
  = ∑_{m ≥ 0} (-1)^m X^{m² + 2sm} (X; X²)_m`. -/
private lemma chi_master_identity (s : ℕ) :
    2 * psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1) -
      psSum (fun n ↦ (X : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s) *
            qPochhammer (-X : R⟦X⟧) X n) 1) =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) m := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  apply (isUnit_qPochhammerInf (a := (X : R⟦X⟧)) (q := X ^ 2) hX).mul_left_cancel
  -- Express RHS as `psSum` of `(-1)^m X^{m^2 + 2sm} / (X^2; X^2)_m * (2 S_m - K_{2m+1})`!
  have hRHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) m) =
      2 * psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) -
        psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxK R (2 * m + 1)) := by
    rw [← psSum_mul_left _ (fun m d hd ↦ by
      rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m =
        (X : R⟦X⟧) ^ (m * m + 2 * s * m) * ((-1 : R⟦X⟧) ^ m * qPochhammer (X : R⟦X⟧) (X ^ 2) m) by ring]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      ← psSum_mul_left 2 (fun m d hd ↦ by
        rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m =
          (X : R⟦X⟧) ^ (m * m + 2 * s * m) * ((-1 : R⟦X⟧) ^ m *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) by ring]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
      ← psSum_sub]
    refine psSum_congr fun m ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * m) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) m * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m := by
      have h := qPochhammer_two_mul (X : R⟦X⟧) X m; rw [← sq] at h; exact h
    have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 m)
    have hid := two_mul_chiAuxS_sub_chiAuxK R m
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m)
        = (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            (qPochhammer (X : R⟦X⟧) (X ^ 2) m *
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1)) *
            qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by rw [hinv, mul_one]; ring
      _ = (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            (qPochhammer (X : R⟦X⟧) X (2 * m) * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) := by
            rw [hsplit]; ring
      _ = _ := by rw [← hid]; ring
  -- Part 1: evaluate the `chiAuxS` sum via `psSum_diagonal` + `euler_qBinom_alt`
  have hPart1 : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1) := by
    have hdiag_lhs : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxS R m) =
        psSum (fun m ↦ ∑ n ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ (m - n) * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + (m - n) * (m - n) +
              2 * (n + s) * (m - n)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1) := by
      refine psSum_congr fun m ↦ ?_
      unfold chiAuxS
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnle : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 m)
      have hsign : (-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ n = (-1 : R⟦X⟧) ^ (m - n) := by
        have hadd : m = (m - n) + n := (Nat.sub_add_cancel hnle).symm
        conv_lhs => rw [hadd]
        rw [pow_add, mul_assoc, ← pow_add, show n + n = 2 * n by ring, pow_mul, neg_one_sq,
          one_pow, mul_one]
      have hexp : m * m + 2 * s * m + n * n =
          2 * n * n + 2 * s * n + (m - n) * (m - n) + 2 * (n + s) * (m - n) := by
        zify [hnle]; ring
      calc (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1)
          = ((-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ n) *
              ((X : R⟦X⟧) ^ (m * m + 2 * s * m) * (X : R⟦X⟧) ^ (n * n)) *
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - n)) 1 := by ring
        _ = _ := by rw [hsign, ← pow_add, hexp, hinv, mul_one]
    rw [hdiag_lhs, ← psSum_diagonal (F := fun j n ↦
        (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1) (fun j n d hd ↦ by
      rw [show (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1 =
        (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) * ((-1 : R⟦X⟧) ^ j *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1) by ring]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)), psSum_swap,
      ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    refine psSum_congr fun n ↦ ?_
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (n + s)
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1) =
        (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * (n + s) + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun j d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun j ↦ ?_
    have hexp : 2 * n * n + 2 * s * n + 2 * (j * (j - 1) / 2) + (2 * (n + s) + 1) * j =
        2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j := by
      have h2j : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
        cases j with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hj1 : j * (j - 1) + j = j * j := by
        cases j with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    calc (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (2 * n * n + 2 * s * n + j * j + 2 * (n + s) * j) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1
        = (-1 : R⟦X⟧) ^ j * ((X : R⟦X⟧) ^ (2 * n * n + 2 * s * n) *
            (((X : R⟦X⟧) ^ 2) ^ (j * (j - 1) / 2) * ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) ^ j)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j) 1 := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc, hexp]
      _ = _ := by ring
  -- Part 2: evaluate the `chiAuxK` sum via `psSum_swap` + `euler_qBinom_alt`
  have hPart2 : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxK R (2 * m + 1)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun n ↦ (X : R⟦X⟧) ^ n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s) *
            qPochhammer (-X : R⟦X⟧) X n) 1) := by
    have hopen : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * chiAuxK R (2 * m + 1)) =
        psSum (fun m ↦ psSum (fun n ↦
          (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            ((X : R⟦X⟧) ^ ((2 * m + 1) * n) *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1))) := by
      refine psSum_congr fun m ↦ ?_
      rw [chiAuxK, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    rw [hopen, psSum_swap, ← psSum_mul_left _ (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ hd)]
    refine psSum_congr fun n ↦ ?_
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX (n + s)
    have hcc2 : (qPochhammer (-X : R⟦X⟧) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX n
    rw [← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (n + s)
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ n *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + s)) 1 *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1)) =
        ((X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * (n + s) + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun m ↦ ?_
    have hexp : m * m + 2 * s * m + (2 * m + 1) * n =
        n + 2 * (m * (m - 1) / 2) + (2 * (n + s) + 1) * m := by
      have h2m : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
        cases m with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hm1 : m * (m - 1) + m = m * m := by
        cases m with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    calc (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * s * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          ((X : R⟦X⟧) ^ ((2 * m + 1) * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1)
        = (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ (m * m + 2 * s * m) * (X : R⟦X⟧) ^ ((2 * m + 1) * n)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 := by ring
      _ = (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ n *
            (((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * ((X : R⟦X⟧) ^ (2 * (n + s) + 1)) ^ m)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 := by
          rw [← pow_add, hexp, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc]
      _ = _ := by ring
  rw [hRHS, hPart1, hPart2]; ring

/-- Catalog ID: LN_p131_mt5_01
Last Letter Book p. 131, line 2; Lost Notebook Book p. 25, lines 1–3 (over any `CommRing R`):
`φ₀(-q) + χ₀(q) = 2 F₀(q)`. -/
theorem LN_p131_mt5_01 :
    negSubst R (phi0_5 R) + chi0_5 R = 2 * F0_5 R := by
  have h := chi_master_identity R 0
  have hF0 : psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * 0 * n) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 0)) 1) = F0_5 R := by
    unfold F0_5; refine psSum_congr fun n ↦ by simp
  have hchi0 : psSum (fun n ↦ (X : R⟦X⟧) ^ n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 0) *
        qPochhammer (-X : R⟦X⟧) X n) 1) = chi0_5 R := by
    unfold chi0_5
    refine psSum_congr fun n ↦ by rw [Nat.add_zero, ← qPochhammer_chi0_denom]
  have hphi0 : psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 0 * m) *
      qPochhammer (X : R⟦X⟧) (X ^ 2) m) = negSubst R (phi0_5 R) := by
    rw [phi0_5, negSubst_psSum]
    refine psSum_congr fun m ↦ ?_
    rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
      map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
    simp [neg_one_pow_mul_self]
  rw [hF0, hchi0, hphi0] at h
  linear_combination -h

/-- Catalog ID: LN_p025_mt5_01
Lost Notebook Book p. 25, lines 4–6 (division-free over any `CommRing R`):
`q χ₁(q) - φ₁(-q) = 2 q F₁(q)`. -/
theorem LN_p025_mt5_01 :
    X * chi1_5 R - negSubst R (phi1_5 R) = 2 * X * F1_5 R := by
  have h := congrArg (X * ·) (chi_master_identity R 1)
  have hF1 : psSum (fun n ↦ (X : R⟦X⟧) ^ (2 * n * n + 2 * 1 * n) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) = F1_5 R := by
    unfold F1_5; refine psSum_congr fun n ↦ by congr 2
  have hchi1 : psSum (fun n ↦ (X : R⟦X⟧) ^ n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) *
        qPochhammer (-X : R⟦X⟧) X n) 1) = chi1_5 R := by
    unfold chi1_5
    refine psSum_congr fun n ↦ by rw [← qPochhammer_chi1_denom]
  have hphi1 : X * psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) *
      qPochhammer (X : R⟦X⟧) (X ^ 2) m) = -negSubst R (phi1_5 R) := by
    rw [phi1_5, negSubst_psSum, ← psSum_neg, ← psSum_mul_left X (fun m d hd ↦ by
      rw [show (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m =
        (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) * ((-1 : R⟦X⟧) ^ m * qPochhammer (X : R⟦X⟧) (X ^ 2) m) by ring]
      exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
    refine psSum_congr fun m ↦ ?_
    rw [map_mul, map_pow, negSubst_X, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg,
      map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
    have hpar : -((-1 : R⟦X⟧) ^ ((m + 1) * (m + 1))) = (-1 : R⟦X⟧) ^ m := by
      rw [neg_one_pow_mul_self, pow_succ]; ring
    have hexp : (X : R⟦X⟧) * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) = (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) := by
      rw [← pow_succ']; congr 1; ring
    calc X * ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m) * qPochhammer (X : R⟦X⟧) (X ^ 2) m)
        = (-1 : R⟦X⟧) ^ m * (X * (X : R⟦X⟧) ^ (m * m + 2 * 1 * m)) *
            qPochhammer (X : R⟦X⟧) (X ^ 2) m := by ring
      _ = _ := by rw [hexp, ← hpar]; ring
  rw [hF1, hchi1, hphi1] at h
  linear_combination -h

end ChiIdentities

/-! ### Part 7: Formal Disproofs and Corrected Forms of Both Last Letter p. 131 Slips
    (`LN_p131_mt5_02_slip`, `LN_p131_mt5_03_slip`) -/

section LastLetterSlips

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p131_mt5_02_slip
Exact degree-1 discrepancy of Ramanujan's Last Letter p. 131, lines 3–4 sign slip:
`(f₀(q) + 2 F₀(q²) - 2) - φ(-q) G(q)` has `q¹`-coefficient identically equal to `2` over any
commutative ring `R`. -/
theorem LN_p131_mt5_02_slip_coeff_one :
    ((f0_5 R + 2 * (F0_5 R).expand 2 (by decide) - 2) -
      negSubst R (ramanujanPhi R) * rogersG R).coeff 1 = 2 := by
  have hdiff : (f0_5 R + 2 * (F0_5 R).expand 2 (by decide) - 2) -
      negSubst R (ramanujanPhi R) * rogersG R =
      2 * (X * ((ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide))) := by
    have h1 := LN_p022_mt5_01 R
    have h2 := theta_T0 R
    linear_combination h1 + h2
  rw [hdiff, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    constantCoeff_ramanujanPsi, constantCoeff_rogersH, mul_one, mul_one]

/-- Catalog ID: LN_p131_mt5_02_slip
Formal disproof of Ramanujan's Last Letter p. 131, lines 3–4 sign slip over `ℤ`:
`f₀(q) + 2 F₀(q²) - 2 ≠ φ(-q) G(q)`. -/
theorem LN_p131_mt5_02_slip_disproof :
    f0_5 ℤ + 2 * (F0_5 ℤ).expand 2 (by decide) - 2 ≠
      negSubst ℤ (ramanujanPhi ℤ) * rogersG ℤ := by
  intro h
  have h1 := LN_p131_mt5_02_slip_coeff_one ℤ
  rw [h, sub_self, map_zero] at h1
  norm_num at h1

/-- Catalog ID: LN_p131_mt5_02_slip
Exact corrected form of Last Letter p. 131, lines 3–4 (replacing `q ↦ -q` in `LN_p022_mt5_01`):
`f₀(-q) + 2 F₀(q²) - 2 = φ(-q) G(q)` over any commutative ring `R`. -/
theorem LN_p131_mt5_02_corrected :
    negSubst R (f0_5 R) + 2 * (F0_5 R).expand 2 (by decide) - 2 =
      negSubst R (ramanujanPhi R) * rogersG R := by
  have h := congrArg (negSubst R) (LN_p022_mt5_01 R)
  rw [map_add, map_mul, map_sub, map_one, map_ofNat, map_mul, negSubst_negSubst,
    negSubst_expand_even R (by decide) ⟨1, rfl⟩] at h
  linear_combination h

/-- Catalog ID: LN_p131_mt5_03_slip
Exact degree-1 discrepancy of Ramanujan's companion Last Letter p. 131, lines 3–4 sign slip:
`(φ₀(-q²) + ψ₀(q)) - φ(-q) G(q)` has `q¹`-coefficient identically equal to `2` over any
commutative ring `R`. -/
theorem LN_p131_mt5_03_slip_coeff_one :
    (((negSubst R (phi0_5 R)).expand 2 (by decide) + psi0_5 R) -
      negSubst R (ramanujanPhi R) * rogersG R).coeff 1 = 2 := by
  have hdiff : ((negSubst R (phi0_5 R)).expand 2 (by decide) + psi0_5 R) -
      negSubst R (ramanujanPhi R) * rogersG R =
      2 * (X * ((ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide))) := by
    have h1 := LN_p022_mt5_01_psi0 R
    have h2 := theta_T0 R
    linear_combination h1 + h2
  rw [hdiff, show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_expand,
    constantCoeff_ramanujanPsi, constantCoeff_rogersH, mul_one, mul_one]

/-- Catalog ID: LN_p131_mt5_03_slip
Formal disproof of Ramanujan's companion Last Letter p. 131, lines 3–4 sign slip over `ℤ`:
`φ₀(-q²) + ψ₀(q) ≠ φ(-q) G(q)`. -/
theorem LN_p131_mt5_03_slip_disproof :
    (negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) + psi0_5 ℤ ≠
      negSubst ℤ (ramanujanPhi ℤ) * rogersG ℤ := by
  intro h
  have h1 := LN_p131_mt5_03_slip_coeff_one ℤ
  rw [h, sub_self, map_zero] at h1
  norm_num at h1

/-- Catalog ID: LN_p131_mt5_03_slip
Exact corrected form of Last Letter p. 131, lines 3–4 (replacing `q ↦ -q` in `LN_p022_mt5_01_psi0`):
`φ₀(-q²) + ψ₀(-q) = φ(-q) G(q)` over any commutative ring `R`. -/
theorem LN_p131_mt5_03_corrected :
    (negSubst R (phi0_5 R)).expand 2 (by decide) + negSubst R (psi0_5 R) =
      negSubst R (ramanujanPhi R) * rogersG R := by
  have h := congrArg (negSubst R) (LN_p022_mt5_01_psi0 R)
  rw [map_add, map_mul, negSubst_negSubst, negSubst_expand_even R (by decide) ⟨1, rfl⟩] at h
  exact h

end LastLetterSlips

end LostNotebook.MockTheta
