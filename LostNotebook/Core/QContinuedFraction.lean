/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core

/-!
# Formal Power Series Continued Fractions and Canonical q-Continued Fractions

This module develops a reusable formal power-series continued fraction engine over any commutative
ring `R`, together with canonical definitions of Ramanujan's flagship q-continued fractions and a
complete formal proof of the Rogers–Ramanujan continued fraction theorem
`rogersCF R * rogersG R = rogersH R`.

A 0-indexed formal continued fraction with partial numerators `a : ℕ → R⟦X⟧` and partial
denominators `b : ℕ → R⟦X⟧` represents:
$$\cfrac{a_0}{b_0 + \cfrac{a_1}{b_1 + \cfrac{a_2}{b_2 + \cdots}}}.$$

## Main definitions
* `LostNotebook.cfNum a b n`, `LostNotebook.cfDen a b n`: continuant recurrences `P_n`, `Q_n`.
* `LostNotebook.cfEquivA c a`, `LostNotebook.cfEquivB c b`: equivalence transformation scaling.
* `LostNotebook.cfConv a b n`: `n`-th convergent `P_n * invOfUnit Q_n 1` in `R⟦X⟧`.
* `LostNotebook.cfLimit a b`: formal power series limit defined by coefficient stabilization
  whenever `(b k).constantCoeff = 1` and `(a (k + 1)).constantCoeff = 0`.
* `LostNotebook.rogersCF R`: Rogers–Ramanujan continued fraction `1 / (1 + q / (1 + q² / ...))`.
* `LostNotebook.cubicCF R`: Ramanujan's cubic continued fraction
  `1 / (1 + (q + q²) / (1 + (q² + q⁴) / ...))`.
* `LostNotebook.gollitzGordonCF R`: Ramanujan–Göllnitz–Gordon continued fraction
  `1 / (1 + q + q² / (1 + q³ + q⁴ / ...))`.

## Main results
* `LostNotebook.cf_det`: `P_{n+1} Q_n - P_n Q_{n+1} = (-1)^n ∏_{k=0}^n a_k`.
* `LostNotebook.coeff_cfConv_eq_coeff_cfLimit`: coefficient stabilization for `N > d`.
* `LostNotebook.tendsto_cfConv_cfLimit`: topological convergence in `PowerSeries.WithPiTopology`.
* `LostNotebook.cfLimit_step`: `(b 0 + cfLimit (shift a) (shift b)) * cfLimit a b = a 0`.
* `LostNotebook.cfLimit_equiv`: invariance under equivalence transformations.
* `LostNotebook.cfLimit_of_recurrence`: master recurrence theorem: if
  `G k = b k * G (k + 1) + a (k + 1) * G (k + 2)` for all `k`, then `G 0 * cfLimit a b = a 0 * G 1`.
* `LostNotebook.rogersCF_eq_rogersH_div_rogersG`: `rogersCF R * rogersG R = rogersH R`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Continuant Recurrences and Algebraic Identities -/

section Continuants

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `n`-th continuant numerator `P_n` of `a_0 / (b_0 + a_1 / (b_1 + ...))`. -/
def cfNum (a b : ℕ → R) : ℕ → R
  | 0 => 0
  | 1 => a 0
  | n + 2 => b (n + 1) * cfNum a b (n + 1) + a (n + 1) * cfNum a b n

/-- The `n`-th continuant denominator `Q_n` of `a_0 / (b_0 + a_1 / (b_1 + ...))`. -/
def cfDen (a b : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => b 0
  | n + 2 => b (n + 1) * cfDen a b (n + 1) + a (n + 1) * cfDen a b n

@[simp] theorem cfNum_zero (a b : ℕ → R) : cfNum a b 0 = 0 := rfl
@[simp] theorem cfNum_one (a b : ℕ → R) : cfNum a b 1 = a 0 := rfl
@[simp] theorem cfNum_succ_succ (a b : ℕ → R) (n : ℕ) :
    cfNum a b (n + 2) = b (n + 1) * cfNum a b (n + 1) + a (n + 1) * cfNum a b n := rfl

@[simp] theorem cfDen_zero (a b : ℕ → R) : cfDen a b 0 = 1 := rfl
@[simp] theorem cfDen_one (a b : ℕ → R) : cfDen a b 1 = b 0 := rfl
@[simp] theorem cfDen_succ_succ (a b : ℕ → R) (n : ℕ) :
    cfDen a b (n + 2) = b (n + 1) * cfDen a b (n + 1) + a (n + 1) * cfDen a b n := rfl

/-- **Euler–Wallis Determinant Identity**:
`P_{n+1} Q_n - P_n Q_{n+1} = (-1)^n ∏_{k=0}^n a_k`. -/
theorem cf_det (a b : ℕ → R) (n : ℕ) :
    cfNum a b (n + 1) * cfDen a b n - cfNum a b n * cfDen a b (n + 1) =
      (-1 : R) ^ n * ∏ k ∈ Finset.range (n + 1), a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cfNum_succ_succ, cfDen_succ_succ, Finset.prod_range_succ]
    calc (b (n + 1) * cfNum a b (n + 1) + a (n + 1) * cfNum a b n) * cfDen a b (n + 1) -
          cfNum a b (n + 1) * (b (n + 1) * cfDen a b (n + 1) + a (n + 1) * cfDen a b n)
        = -(a (n + 1) * (cfNum a b (n + 1) * cfDen a b n - cfNum a b n * cfDen a b (n + 1))) := by
          ring
      _ = -(a (n + 1) * ((-1 : R) ^ n * ∏ k ∈ Finset.range (n + 1), a k)) := by rw [ih]
      _ = (-1 : R) ^ (n + 1) * ((∏ k ∈ Finset.range (n + 1), a k) * a (n + 1)) := by
          rw [pow_succ]; ring

/-- Shift identity for continuant numerators: `P_{n+1}(a, b) = a_0 * Q_n(shift a, shift b)`. -/
theorem cfNum_shift (a b : ℕ → R) (n : ℕ) :
    cfNum a b (n + 1) = a 0 * cfDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp; ring
    | k + 2 =>
      rw [cfNum_succ_succ, cfDen_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Shift identity for continuant denominators:
`Q_{n+1}(a, b) = b_0 * Q_n(shift a, shift b) + P_n(shift a, shift b)`. -/
theorem cfDen_shift (a b : ℕ → R) (n : ℕ) :
    cfDen a b (n + 1) =
      b 0 * cfDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n +
        cfNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp; ring
    | k + 2 =>
      conv_lhs => rw [cfDen_succ_succ]
      conv_rhs => rw [cfDen_succ_succ, cfNum_succ_succ]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Equivalence transformation of partial numerators by scaling sequence `c`. -/
def cfEquivA (c a : ℕ → R) : ℕ → R
  | 0 => c 0 * a 0
  | k + 1 => c (k + 1) * c k * a (k + 1)

/-- Equivalence transformation of partial denominators by scaling sequence `c`. -/
def cfEquivB (c b : ℕ → R) : ℕ → R :=
  fun k ↦ c k * b k

theorem cfNum_equiv (c a b : ℕ → R) (n : ℕ) :
    cfNum (cfEquivA c a) (cfEquivB c b) n = (∏ k ∈ Finset.range n, c k) * cfNum a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [cfEquivA]
    | k + 2 =>
      rw [cfNum_succ_succ, ih (k + 1) (by omega), ih k (by omega), cfNum_succ_succ,
        Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
      simp only [cfEquivA, cfEquivB]
      ring

theorem cfDen_equiv (c a b : ℕ → R) (n : ℕ) :
    cfDen (cfEquivA c a) (cfEquivB c b) n = (∏ k ∈ Finset.range n, c k) * cfDen a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [cfEquivB]
    | k + 2 =>
      rw [cfDen_succ_succ, ih (k + 1) (by omega), ih k (by omega), cfDen_succ_succ,
        Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
      simp only [cfEquivA, cfEquivB]
      ring

theorem map_cfNum (φ : R →+* S) (a b : ℕ → R) (n : ℕ) :
    φ (cfNum a b n) = cfNum (fun k ↦ φ (a k)) (fun k ↦ φ (b k)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      simp only [cfNum_succ_succ, map_add, map_mul, ih (k + 1) (by omega), ih k (by omega)]

theorem map_cfDen (φ : R →+* S) (a b : ℕ → R) (n : ℕ) :
    φ (cfDen a b n) = cfDen (fun k ↦ φ (a k)) (fun k ↦ φ (b k)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      simp only [cfDen_succ_succ, map_add, map_mul, ih (k + 1) (by omega), ih k (by omega)]

/-- Unrolling a 3-term recurrence `G k = b k * G (k + 1) + a (k + 1) * G (k + 2)` via `cfDen`. -/
theorem cf_recurrence_den {a b G : ℕ → R}
    (hG : ∀ k, G k = b k * G (k + 1) + a (k + 1) * G (k + 2)) (n : ℕ) :
    G 0 = cfDen a b (n + 1) * G (n + 1) + a (n + 1) * cfDen a b n * G (n + 2) := by
  induction n with
  | zero =>
    simpa using hG 0
  | succ n ih =>
    rw [ih, hG (n + 1), cfDen_succ_succ]
    ring

/-- Unrolling a 3-term recurrence `G k = b k * G (k + 1) + a (k + 1) * G (k + 2)` via `cfNum`. -/
theorem cf_recurrence_num {a b G : ℕ → R}
    (hG : ∀ k, G k = b k * G (k + 1) + a (k + 1) * G (k + 2)) (n : ℕ) :
    a 0 * G 1 = cfNum a b (n + 1) * G (n + 1) + a (n + 1) * cfNum a b n * G (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hG (n + 1), cfNum_succ_succ]
    ring

/-- Elimination identity for any solution `G` of the 3-term recurrence:
`a_0 G_1 Q_{n+1} - G_0 P_{n+1} = (-1)^{n+1} (∏_{k=0}^{n+1} a_k) G_{n+2}`. -/
theorem cf_recurrence_elim {a b G : ℕ → R}
    (hG : ∀ k, G k = b k * G (k + 1) + a (k + 1) * G (k + 2)) (n : ℕ) :
    a 0 * G 1 * cfDen a b (n + 1) - G 0 * cfNum a b (n + 1) =
      (-1 : R) ^ (n + 1) * (∏ k ∈ Finset.range (n + 2), a k) * G (n + 2) := by
  have hden := cf_recurrence_den hG n
  have hnum := cf_recurrence_num hG n
  have hdet := cf_det a b n
  calc a 0 * G 1 * cfDen a b (n + 1) - G 0 * cfNum a b (n + 1)
      = (cfNum a b (n + 1) * G (n + 1) + a (n + 1) * cfNum a b n * G (n + 2)) * cfDen a b (n + 1) -
        (cfDen a b (n + 1) * G (n + 1) + a (n + 1) * cfDen a b n * G (n + 2)) * cfNum a b (n + 1) := by
          rw [← hnum, ← hden]
    _ = -(a (n + 1) * (cfNum a b (n + 1) * cfDen a b n - cfNum a b n * cfDen a b (n + 1))) *
          G (n + 2) := by ring
    _ = -(a (n + 1) * ((-1 : R) ^ n * ∏ k ∈ Finset.range (n + 1), a k)) * G (n + 2) := by
          rw [hdet]
    _ = (-1 : R) ^ (n + 1) * (∏ k ∈ Finset.range (n + 2), a k) * G (n + 2) := by
          rw [Finset.prod_range_succ _ (n + 1), pow_succ]; ring

end Continuants

/-! ### Formal Power Series Continued Fractions and Coefficient Stabilization -/

section FormalPowerSeriesCF

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If every factor in a finite product of power series has constant term `0`, then the product
vanishes at all degrees strictly below the cardinality of the index set. -/
lemma coeff_prod_eq_zero_of_constantCoeff_zero {ι : Type*} (s : Finset ι)
    (f : ι → R⟦X⟧) (hf : ∀ i ∈ s, (f i).constantCoeff = 0) {d : ℕ} (hd : d < s.card) :
    (∏ i ∈ s, f i).coeff d = 0 := by
  classical
  induction s using Finset.induction generalizing d with
  | empty => simp at hd
  | insert x s hxs ih =>
    rw [Finset.card_insert_of_notMem hxs] at hd
    rw [Finset.prod_insert hxs, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
    rcases eq_or_ne kl.1 0 with h0 | hpos
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hf x (Finset.mem_insert_self x s), zero_mul]
    · have hlt : kl.2 < s.card := by omega
      rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hlt, mul_zero]

/-- If `a (k + 1)` has zero constant term for all `k`, then `∏_{k=0}^n a_k` has zero `d`-th
coefficient for all `d < n`. -/
lemma coeff_cf_prod_a_eq_zero {a : ℕ → R⟦X⟧} (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    {n d : ℕ} (hd : d < n) :
    (∏ k ∈ Finset.range (n + 1), a k).coeff d = 0 := by
  rw [Finset.prod_range_succ', PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
  have hlt : kl.1 < (Finset.range n).card := by rw [Finset.card_range]; omega
  rw [coeff_prod_eq_zero_of_constantCoeff_zero (Finset.range n) (fun k ↦ a (k + 1))
    (fun k _ ↦ ha k) hlt, zero_mul]

/-- Multiplying a power series that vanishes on all degrees `≤ d` by anything still vanishes at
degree `d`. -/
lemma coeff_mul_eq_zero_of_forall_le {f g : R⟦X⟧} {d : ℕ}
    (hf : ∀ j ≤ d, f.coeff j = 0) : (f * g).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hle : kl.1 ≤ d := (HasAntidiagonal.mem_antidiagonal.mp hkl) ▸ Nat.le_add_right kl.1 kl.2
  rw [hf kl.1 hle, zero_mul]

/-- Every continuant denominator `Q_n` has constant term `1` whenever `(b k).constantCoeff = 1`
and `(a (k + 1)).constantCoeff = 0`. -/
theorem constantCoeff_cfDen {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) (n : ℕ) :
    (cfDen a b n).constantCoeff = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp [hb 0]
    | k + 2 =>
      simp only [cfDen_succ_succ, map_add, map_mul, hb (k + 1), ha k,
        ih (k + 1) (by omega), ih k (by omega), mul_one, add_zero]

theorem isUnit_cfDen {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) (n : ℕ) :
    IsUnit (cfDen a b n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_cfDen ha hb n]
  exact isUnit_one

/-- The `n`-th formal convergent `P_n / Q_n = P_n * invOfUnit Q_n 1` in `R⟦X⟧`. -/
noncomputable def cfConv (a b : ℕ → R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  cfNum a b n * PowerSeries.invOfUnit (cfDen a b n) 1

theorem cfConv_mul_cfDen {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) (n : ℕ) :
    cfConv a b n * cfDen a b n = cfNum a b n := by
  rw [cfConv, mul_assoc, PowerSeries.invOfUnit_mul (cfDen a b n) 1
    (by simpa using constantCoeff_cfDen ha hb n), mul_one]

theorem cfConv_succ_sub_cfConv {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) (n : ℕ) :
    cfConv a b (n + 1) - cfConv a b n =
      ((-1 : R⟦X⟧) ^ n * ∏ k ∈ Finset.range (n + 1), a k) *
        (PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 * PowerSeries.invOfUnit (cfDen a b n) 1) := by
  have hQ1 : PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 * cfDen a b (n + 1) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simpa using constantCoeff_cfDen ha hb (n + 1))
  have hQ0 : PowerSeries.invOfUnit (cfDen a b n) 1 * cfDen a b n = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simpa using constantCoeff_cfDen ha hb n)
  have hdet := cf_det a b n
  calc cfConv a b (n + 1) - cfConv a b n
      = (cfNum a b (n + 1) * cfDen a b n - cfNum a b n * cfDen a b (n + 1)) *
          (PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 * PowerSeries.invOfUnit (cfDen a b n) 1) := by
            unfold cfConv
            calc cfNum a b (n + 1) * PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 -
                  cfNum a b n * PowerSeries.invOfUnit (cfDen a b n) 1
                = cfNum a b (n + 1) * PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 *
                    (PowerSeries.invOfUnit (cfDen a b n) 1 * cfDen a b n) -
                  cfNum a b n * PowerSeries.invOfUnit (cfDen a b n) 1 *
                    (PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 * cfDen a b (n + 1)) := by
                      rw [hQ0, hQ1, mul_one, mul_one]
              _ = _ := by ring
    _ = ((-1 : R⟦X⟧) ^ n * ∏ k ∈ Finset.range (n + 1), a k) *
          (PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 * PowerSeries.invOfUnit (cfDen a b n) 1) := by
            rw [hdet]

/-- Consecutive convergents agree on all degrees `< n`. -/
theorem coeff_cfConv_succ_eq {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) {n d : ℕ} (hd : d < n) :
    (cfConv a b (n + 1)).coeff d = (cfConv a b n).coeff d := by
  have hsub : (cfConv a b (n + 1) - cfConv a b n).coeff d = 0 := by
    rw [cfConv_succ_sub_cfConv ha hb n]
    refine coeff_mul_eq_zero_of_forall_le fun j hj ↦ ?_
    rw [mul_comm]
    refine coeff_mul_eq_zero_of_forall_le fun r hr ↦ ?_
    exact coeff_cf_prod_a_eq_zero ha (by omega)
  rw [map_sub] at hsub
  exact sub_eq_zero.mp hsub

/-- The formal power series limit of a continued fraction `a_0 / (b_0 + a_1 / (b_1 + ...))`,
defined coefficientwise by stabilization at convergent index `d + 1`. -/
noncomputable def cfLimit (a b : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (cfConv a b (d + 1)).coeff d

@[simp]
theorem coeff_cfLimit (a b : ℕ → R⟦X⟧) (d : ℕ) :
    (cfLimit a b).coeff d = (cfConv a b (d + 1)).coeff d :=
  PowerSeries.coeff_mk d _

/-- **Coefficient Stabilization Theorem**: for all `N > d`, the `N`-th convergent agrees with
`cfLimit a b` at degree `d`. -/
theorem coeff_cfConv_eq_coeff_cfLimit {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) {d N : ℕ} (hN : d < N) :
    (cfConv a b N).coeff d = (cfLimit a b).coeff d := by
  rw [coeff_cfLimit]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, coeff_cfConv_succ_eq ha hb (by omega), ih]

/-- Topological convergence of convergents `cfConv a b N → cfLimit a b` in
`PowerSeries.WithPiTopology`. -/
theorem tendsto_cfConv_cfLimit [TopologicalSpace R] {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) :
    Tendsto (cfConv a b) atTop (𝓝 (cfLimit a b)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := d + 1) fun N hN ↦ ?_
  exact coeff_cfConv_eq_coeff_cfLimit ha hb (by omega)

theorem constantCoeff_cfLimit {a b : ℕ → R⟦X⟧}
    (hb : (b 0).constantCoeff = 1) :
    (cfLimit a b).constantCoeff = (a 0).constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_cfLimit, cfConv, cfNum_one, cfDen_one,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  have _ := hb
  simp

/-- **Tail Step Identity**:
`(b_0 + cfLimit (shift a) (shift b)) * cfLimit a b = a_0`. -/
theorem cfLimit_step {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) :
    (b 0 + cfLimit (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))) * cfLimit a b = a 0 := by
  let a' : ℕ → R⟦X⟧ := fun k ↦ a (k + 1)
  let b' : ℕ → R⟦X⟧ := fun k ↦ b (k + 1)
  have ha' : ∀ k, (a' (k + 1)).constantCoeff = 0 := fun k ↦ ha (k + 1)
  have hb' : ∀ k, (b' k).constantCoeff = 1 := fun k ↦ hb (k + 1)
  ext d
  set N := d + 1
  have hstep : (b 0 + cfConv a' b' N) * cfConv a b (N + 1) = a 0 := by
    have hQ : cfDen a b (N + 1) = b 0 * cfDen a' b' N + cfNum a' b' N := cfDen_shift a b N
    have hP : cfNum a b (N + 1) = a 0 * cfDen a' b' N := cfNum_shift a b N
    have hmul : (b 0 + cfConv a' b' N) * cfDen a' b' N = cfDen a b (N + 1) := by
      rw [add_mul, cfConv_mul_cfDen ha' hb' N, hQ]
    have h1 : (b 0 + cfConv a' b' N) * cfConv a b (N + 1) * (cfDen a' b' N * cfDen a b (N + 1)) =
        a 0 * (cfDen a' b' N * cfDen a b (N + 1)) := by
      calc (b 0 + cfConv a' b' N) * cfConv a b (N + 1) * (cfDen a' b' N * cfDen a b (N + 1))
          = ((b 0 + cfConv a' b' N) * cfDen a' b' N) * (cfConv a b (N + 1) * cfDen a b (N + 1)) := by
              ring
        _ = cfDen a b (N + 1) * cfNum a b (N + 1) := by
              rw [hmul, cfConv_mul_cfDen ha hb (N + 1)]
        _ = a 0 * (cfDen a' b' N * cfDen a b (N + 1)) := by rw [hP]; ring
    exact ((isUnit_cfDen ha' hb' N).mul (isUnit_cfDen ha hb (N + 1))).mul_right_cancel h1
  rw [← hstep]
  refine coeff_mul_eq_of_forall_coeff_eq ?_ ?_
  · intro j hj
    rw [map_add, map_add, coeff_cfConv_eq_coeff_cfLimit ha' hb' (by omega)]
  · intro j hj
    exact (coeff_cfConv_eq_coeff_cfLimit ha hb (by omega)).symm

/-- **Equivalence Transformation Invariance**: scaling by any sequence `c` with
`(c k).constantCoeff = 1` leaves every convergent and `cfLimit` unchanged. -/
theorem cfConv_equiv {c a b : ℕ → R⟦X⟧}
    (hc : ∀ k, (c k).constantCoeff = 1)
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) (n : ℕ) :
    cfConv (cfEquivA c a) (cfEquivB c b) n = cfConv a b n := by
  have ha' : ∀ k, (cfEquivA c a (k + 1)).constantCoeff = 0 := fun k ↦ by
    simp [cfEquivA, ha k]
  have hb' : ∀ k, (cfEquivB c b k).constantCoeff = 1 := fun k ↦ by
    simp [cfEquivB, hc k, hb k]
  have hprod_unit : IsUnit (∏ k ∈ Finset.range n, c k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_prod]
    have h1 : (∏ k ∈ Finset.range n, (c k).constantCoeff) = 1 :=
      Finset.prod_eq_one fun k _ ↦ hc k
    rw [h1]
    exact isUnit_one
  have h1 : cfConv (cfEquivA c a) (cfEquivB c b) n * cfDen (cfEquivA c a) (cfEquivB c b) n =
      cfConv a b n * cfDen (cfEquivA c a) (cfEquivB c b) n := by
    rw [cfConv_mul_cfDen ha' hb' n, cfNum_equiv, cfDen_equiv]
    calc (∏ k ∈ Finset.range n, c k) * cfNum a b n
        = (∏ k ∈ Finset.range n, c k) * (cfConv a b n * cfDen a b n) := by
            rw [cfConv_mul_cfDen ha hb n]
      _ = cfConv a b n * ((∏ k ∈ Finset.range n, c k) * cfDen a b n) := by ring
  exact (isUnit_cfDen ha' hb' n).mul_right_cancel h1

theorem cfLimit_equiv {c a b : ℕ → R⟦X⟧}
    (hc : ∀ k, (c k).constantCoeff = 1)
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) :
    cfLimit (cfEquivA c a) (cfEquivB c b) = cfLimit a b := by
  ext d
  simp [coeff_cfLimit, cfConv_equiv hc ha hb]

/-- Functoriality of `cfLimit` under coefficient ring homomorphisms. -/
theorem map_cfLimit (φ : R →+* S) {a b : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1) :
    PowerSeries.map φ (cfLimit a b) =
      cfLimit (fun k ↦ PowerSeries.map φ (a k)) (fun k ↦ PowerSeries.map φ (b k)) := by
  have ha' : ∀ k, (PowerSeries.map φ (a (k + 1))).constantCoeff = 0 := fun k ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ha k, map_zero]
  have hb' : ∀ k, (PowerSeries.map φ (b k)).constantCoeff = 1 := fun k ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hb k, map_one]
  have hconv : ∀ n, PowerSeries.map φ (cfConv a b n) =
      cfConv (fun k ↦ PowerSeries.map φ (a k)) (fun k ↦ PowerSeries.map φ (b k)) n := by
    intro n
    have h1 : PowerSeries.map φ (cfConv a b n) *
        cfDen (fun k ↦ PowerSeries.map φ (a k)) (fun k ↦ PowerSeries.map φ (b k)) n =
        cfConv (fun k ↦ PowerSeries.map φ (a k)) (fun k ↦ PowerSeries.map φ (b k)) n *
        cfDen (fun k ↦ PowerSeries.map φ (a k)) (fun k ↦ PowerSeries.map φ (b k)) n := by
      conv_lhs =>
        rw [← map_cfDen (PowerSeries.map φ), ← map_mul, cfConv_mul_cfDen ha hb n,
          map_cfNum (PowerSeries.map φ)]
      rw [cfConv_mul_cfDen ha' hb' n]
    exact (isUnit_cfDen ha' hb' n).mul_right_cancel h1
  ext d
  rw [PowerSeries.coeff_map, coeff_cfLimit, coeff_cfLimit, ← PowerSeries.coeff_map, hconv]

/-- **Master 3-Term Recurrence Theorem for Formal Continued Fractions**:
If `G : ℕ → R⟦X⟧` satisfies `G k = b k * G (k + 1) + a (k + 1) * G (k + 2)` for all `k`,
where `(a (k + 1)).constantCoeff = 0` and `(b k).constantCoeff = 1`, then
`G 0 * cfLimit a b = a 0 * G 1`. -/
theorem cfLimit_of_recurrence {a b G : ℕ → R⟦X⟧}
    (ha : ∀ k, (a (k + 1)).constantCoeff = 0)
    (hb : ∀ k, (b k).constantCoeff = 1)
    (hG : ∀ k, G k = b k * G (k + 1) + a (k + 1) * G (k + 2)) :
    G 0 * cfLimit a b = a 0 * G 1 := by
  ext d
  set n := d
  have helim := cf_recurrence_elim hG n
  have hQinv : PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 * cfDen a b (n + 1) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simpa using constantCoeff_cfDen ha hb (n + 1))
  have hdiff : a 0 * G 1 - G 0 * cfConv a b (n + 1) =
      ((-1 : R⟦X⟧) ^ (n + 1) * (∏ k ∈ Finset.range (n + 2), a k)) *
        (G (n + 2) * PowerSeries.invOfUnit (cfDen a b (n + 1)) 1) := by
    calc a 0 * G 1 - G 0 * cfConv a b (n + 1)
        = (a 0 * G 1 * cfDen a b (n + 1) - G 0 * cfNum a b (n + 1)) *
            PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 := by
              unfold cfConv
              calc a 0 * G 1 - G 0 * (cfNum a b (n + 1) *
                    PowerSeries.invOfUnit (cfDen a b (n + 1)) 1)
                  = a 0 * G 1 * (PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 *
                      cfDen a b (n + 1)) -
                    G 0 * (cfNum a b (n + 1) * PowerSeries.invOfUnit (cfDen a b (n + 1)) 1) := by
                      rw [hQinv, mul_one]
                _ = _ := by ring
      _ = ((-1 : R⟦X⟧) ^ (n + 1) * (∏ k ∈ Finset.range (n + 2), a k) * G (n + 2)) *
            PowerSeries.invOfUnit (cfDen a b (n + 1)) 1 := by rw [helim]
      _ = _ := by ring
  have hzero : (a 0 * G 1 - G 0 * cfConv a b (n + 1)).coeff d = 0 := by
    rw [hdiff]
    refine coeff_mul_eq_zero_of_forall_le fun j hj ↦ ?_
    rw [mul_comm]
    refine coeff_mul_eq_zero_of_forall_le fun r hr ↦ ?_
    exact coeff_cf_prod_a_eq_zero ha (by omega)
  have heq : (G 0 * cfConv a b (n + 1)).coeff d = (a 0 * G 1).coeff d := by
    rw [map_sub] at hzero
    exact (sub_eq_zero.mp hzero).symm
  rw [← heq]
  exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
    (coeff_cfConv_eq_coeff_cfLimit ha hb (by omega)).symm

end FormalPowerSeriesCF

/-! ### Canonical q-Continued Fractions and the Rogers–Ramanujan CF Theorem -/

section CanonicalQCFs

variable (R : Type*) [CommRing R]

/-- The **Rogers–Ramanujan continued fraction** (normalized formal power series):
`rogersCF R = 1 / (1 + q / (1 + q² / (1 + q³ / ...)))` in `R⟦X⟧`. -/
noncomputable def rogersCF : R⟦X⟧ :=
  cfLimit (fun k ↦ (X : R⟦X⟧) ^ k) (fun _ ↦ 1)

/-- **Ramanujan's cubic continued fraction** (normalized formal power series):
`cubicCF R = 1 / (1 + (q + q²) / (1 + (q² + q⁴) / (1 + (q³ + q⁶) / ...)))` in `R⟦X⟧`. -/
noncomputable def cubicCF : R⟦X⟧ :=
  cfLimit (fun k ↦ if k = 0 then 1 else (X : R⟦X⟧) ^ k + X ^ (2 * k)) (fun _ ↦ 1)

/-- The **Ramanujan–Göllnitz–Gordon continued fraction** (normalized formal power series):
`gollitzGordonCF R = 1 / (1 + q + q² / (1 + q³ + q⁴ / (1 + q⁵ + ...)))` in `R⟦X⟧`. -/
noncomputable def gollitzGordonCF : R⟦X⟧ :=
  cfLimit (fun k ↦ (X : R⟦X⟧) ^ (2 * k)) (fun k ↦ 1 + (X : R⟦X⟧) ^ (2 * k + 1))

private lemma rogersCF_ha :
    ∀ k : ℕ, ((X : R⟦X⟧) ^ (k + 1)).constantCoeff = 0 := fun k ↦ by
  simp [map_pow]

private lemma cubicCF_ha :
    ∀ k : ℕ, (if k + 1 = 0 then (1 : R⟦X⟧) else X ^ (k + 1) + X ^ (2 * (k + 1))).constantCoeff = 0 :=
  fun k ↦ by
    have h2 : 2 * (k + 1) ≠ 0 := by omega
    simp [map_pow, zero_pow h2]

private lemma gollitzGordonCF_ha :
    ∀ k : ℕ, ((X : R⟦X⟧) ^ (2 * (k + 1))).constantCoeff = 0 := fun k ↦ by
  have h2 : 2 * (k + 1) ≠ 0 := by omega
  simp [map_pow, zero_pow h2]

private lemma gollitzGordonCF_hb :
    ∀ k : ℕ, ((1 : R⟦X⟧) + X ^ (2 * k + 1)).constantCoeff = 1 := fun k ↦ by
  have h1 : 2 * k + 1 ≠ 0 := by omega
  simp [map_pow, zero_pow h1]

@[simp]
theorem constantCoeff_rogersCF : (rogersCF R).constantCoeff = 1 := by
  rw [rogersCF, constantCoeff_cfLimit (map_one _)]
  simp

@[simp]
theorem constantCoeff_cubicCF : (cubicCF R).constantCoeff = 1 := by
  rw [cubicCF, constantCoeff_cfLimit (map_one _)]
  simp

@[simp]
theorem constantCoeff_gollitzGordonCF : (gollitzGordonCF R).constantCoeff = 1 := by
  rw [gollitzGordonCF, constantCoeff_cfLimit (gollitzGordonCF_hb R 0)]
  simp

theorem isUnit_rogersCF : IsUnit (rogersCF R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rogersCF]
  exact isUnit_one

theorem isUnit_cubicCF : IsUnit (cubicCF R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_cubicCF]
  exact isUnit_one

theorem isUnit_gollitzGordonCF : IsUnit (gollitzGordonCF R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_gollitzGordonCF]
  exact isUnit_one

theorem map_rogersCF {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rogersCF R) = rogersCF S := by
  unfold rogersCF
  rw [map_cfLimit φ (rogersCF_ha R) (fun _ ↦ map_one _)]
  simp

theorem map_cubicCF {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cubicCF R) = cubicCF S := by
  unfold cubicCF
  rw [map_cfLimit φ (cubicCF_ha R) (fun _ ↦ map_one _)]
  congr 1
  · ext k; split_ifs <;> simp
  · ext k; simp

theorem map_gollitzGordonCF {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (gollitzGordonCF R) = gollitzGordonCF S := by
  unfold gollitzGordonCF
  rw [map_cfLimit φ (gollitzGordonCF_ha R) (gollitzGordonCF_hb R)]
  congr 1 <;> ext k <;> simp

/-! #### Generalized Rogers–Ramanujan Series and Proof of `rogersCF R * rogersG R = rogersH R` -/

/-- The `n`-th summand `q^{n² + k n} / (q; q)_n` of the generalized Rogers–Ramanujan series
`F_k(q) = ∑_{n ≥ 0} q^{n² + k n} / (q; q)_n`. -/
noncomputable def rogersGenTerm (k n : ℕ) : R⟦X⟧ :=
  (X : R⟦X⟧) ^ (n * n + k * n) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1

/-- The generalized Rogers–Ramanujan series `F_k(q) = ∑_{n ≥ 0} q^{n² + k n} / (q; q)_n`. -/
noncomputable def rogersGenSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ (∑ n ∈ Finset.range (d + 1), rogersGenTerm R k n).coeff d

lemma coeff_rogersGenTerm_eq_zero_of_lt {k n d : ℕ} (h : d < n * n + k * n) :
    (rogersGenTerm R k n).coeff d = 0 := by
  rw [rogersGenTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

lemma coeff_rogersGenSeries_eq_sum (k d N : ℕ) (hN : d < N) :
    (rogersGenSeries R k).coeff d = (∑ n ∈ Finset.range N, rogersGenTerm R k n).coeff d := by
  rw [rogersGenSeries, PowerSeries.coeff_mk, map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_mono hN) fun n _ hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact coeff_rogersGenTerm_eq_zero_of_lt R (by nlinarith)

theorem rogersGenSeries_zero : rogersGenSeries R 0 = rogersGSum R := by
  ext d
  simp [rogersGenSeries, rogersGenTerm, rogersGSum, rogersGSumTerm]

theorem rogersGenSeries_one : rogersGenSeries R 1 = rogersHSum R := by
  ext d
  have hterm : ∀ n, rogersGenTerm R 1 n = rogersHSumTerm R n := fun n ↦ by
    unfold rogersGenTerm rogersHSumTerm
    congr 2
    ring
  simp [rogersGenSeries, rogersHSum, hterm]

private lemma constantCoeff_qPochhammer_XX (n : ℕ) :
    (qPochhammer (X : R⟦X⟧) X n).constantCoeff = 1 := by
  simp [qPochhammer, map_prod]

/-- Term-level identity:
`q^{n² + k n} (1 - q^n) / (q; q)_n = q^{k + 1} * q^{(n-1)² + (k + 2)(n - 1)} / (q; q)_{n-1}`
for `n = m + 1`. -/
private lemma rogersGenTerm_sub_succ (k m : ℕ) :
    rogersGenTerm R k (m + 1) - rogersGenTerm R (k + 1) (m + 1) =
      (X : R⟦X⟧) ^ (k + 1) * rogersGenTerm R (k + 2) m := by
  unfold rogersGenTerm
  have hunit : IsUnit (qPochhammer (X : R⟦X⟧) X (m + 1)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochhammer_XX]
    exact isUnit_one
  have hinv_succ : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1)) 1 *
      qPochhammer (X : R⟦X⟧) X (m + 1) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simpa using constantCoeff_qPochhammer_XX R (m + 1))
  have hinv_m : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
      qPochhammer (X : R⟦X⟧) X m = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simpa using constantCoeff_qPochhammer_XX R m)
  apply hunit.mul_right_cancel
  have hpoch : qPochhammer (X : R⟦X⟧) X (m + 1) =
      qPochhammer (X : R⟦X⟧) X m * (1 - (X : R⟦X⟧) ^ (m + 1)) := by
    rw [qPochhammer_succ, ← pow_succ']
  have hexp1 : (m + 1) * (m + 1) + (k + 1) * (m + 1) =
      ((m + 1) * (m + 1) + k * (m + 1)) + (m + 1) := by ring
  have hexp2 : (k + 1) + (m * m + (k + 2) * m) = (m + 1) * (m + 1) + k * (m + 1) := by ring
  calc ((X : R⟦X⟧) ^ ((m + 1) * (m + 1) + k * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1)) 1 -
        X ^ ((m + 1) * (m + 1) + (k + 1) * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1)) 1) *
        qPochhammer (X : R⟦X⟧) X (m + 1)
      = (X ^ ((m + 1) * (m + 1) + k * (m + 1)) - X ^ ((m + 1) * (m + 1) + (k + 1) * (m + 1))) *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1)) 1 *
            qPochhammer (X : R⟦X⟧) X (m + 1)) := by ring
    _ = X ^ ((m + 1) * (m + 1) + k * (m + 1)) * (1 - X ^ (m + 1)) := by
          rw [hinv_succ, mul_one, hexp1, pow_add]; ring
    _ = X ^ (k + 1) * X ^ (m * m + (k + 2) * m) *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 * qPochhammer (X : R⟦X⟧) X m) *
          (1 - X ^ (m + 1)) := by
          rw [hinv_m, mul_one, ← pow_add, hexp2]
    _ = X ^ (k + 1) * (X ^ (m * m + (k + 2) * m) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1) *
          qPochhammer (X : R⟦X⟧) X (m + 1) := by
          rw [hpoch]; ring

/-- Fundamental 3-term recurrence of the generalized Rogers–Ramanujan series:
`F_k(q) = F_{k+1}(q) + q^{k+1} F_{k+2}(q)`. -/
theorem rogersGenSeries_recurrence (k : ℕ) :
    rogersGenSeries R k =
      rogersGenSeries R (k + 1) + (X : R⟦X⟧) ^ (k + 1) * rogersGenSeries R (k + 2) := by
  ext d
  rw [map_add, coeff_rogersGenSeries_eq_sum R k d (d + 2) (by omega),
    coeff_rogersGenSeries_eq_sum R (k + 1) d (d + 2) (by omega)]
  have hmul : ((X : R⟦X⟧) ^ (k + 1) * rogersGenSeries R (k + 2)).coeff d =
      ((X : R⟦X⟧) ^ (k + 1) * ∑ m ∈ Finset.range (d + 1), rogersGenTerm R (k + 2) m).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ ?_
    exact coeff_rogersGenSeries_eq_sum R (k + 2) j (d + 1) (by omega)
  rw [hmul, Finset.mul_sum, ← map_add]
  congr 1
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
  have h0 : rogersGenTerm R k 0 = rogersGenTerm R (k + 1) 0 := by simp [rogersGenTerm]
  rw [h0]
  have hsum : ∑ m ∈ Finset.range (d + 1), rogersGenTerm R k (m + 1) =
      (∑ m ∈ Finset.range (d + 1), rogersGenTerm R (k + 1) (m + 1)) +
        ∑ m ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (k + 1) * rogersGenTerm R (k + 2) m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact eq_add_of_sub_eq' (rogersGenTerm_sub_succ R k m)
  rw [hsum]
  ring

/-- **Rogers–Ramanujan Continued Fraction Theorem**:
Over any commutative ring `R`, `rogersCF R * rogersG R = rogersH R`, i.e.,
$$\cfrac{1}{1 + \cfrac{q}{1 + \cfrac{q^2}{1 + \cdots}}} = \frac{H(q)}{G(q)}.$$ -/
theorem rogersCF_eq_rogersH_div_rogersG :
    rogersCF R * rogersG R = rogersH R := by
  have hrec : ∀ k : ℕ, rogersGenSeries R k =
      (1 : R⟦X⟧) * rogersGenSeries R (k + 1) +
        (X : R⟦X⟧) ^ (k + 1) * rogersGenSeries R (k + 2) := fun k ↦ by
    simpa only [one_mul] using rogersGenSeries_recurrence R k
  have h := cfLimit_of_recurrence (rogersCF_ha R) (fun _ ↦ map_one _) hrec
  rw [pow_zero, one_mul, rogersGenSeries_zero, rogersGenSeries_one,
    rogersGSum_eq_rogersG, rogersHSum_eq_rogersH, mul_comm] at h
  exact h

/-- Explicit unit-inverse form: `rogersCF R = rogersH R * invOfUnit (rogersG R) 1`. -/
theorem rogersCF_eq_rogersH_mul_invOfUnit_rogersG :
    rogersCF R = rogersH R * PowerSeries.invOfUnit (rogersG R) 1 := by
  have h := congrArg (· * PowerSeries.invOfUnit (rogersG R) 1) (rogersCF_eq_rogersH_div_rogersG R)
  rwa [mul_assoc, PowerSeries.mul_invOfUnit (rogersG R) 1 (by simp), mul_one] at h

/-- Field division form: `rogersCF K = rogersH K / rogersG K` over any field `K`. -/
theorem rogersCF_eq_div {K : Type*} [Field K] :
    rogersCF K = rogersH K * (rogersG K)⁻¹ := by
  have h1 : rogersCF K * rogersG K = rogersH K := rogersCF_eq_rogersH_div_rogersG K
  have h2 : rogersG K * (rogersG K)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  calc rogersCF K = rogersCF K * (rogersG K * (rogersG K)⁻¹) := by rw [h2, mul_one]
    _ = (rogersCF K * rogersG K) * (rogersG K)⁻¹ := by ring
    _ = rogersH K * (rogersG K)⁻¹ := by rw [h1]

end CanonicalQCFs

end LostNotebook
