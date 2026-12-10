/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.QPochhammer
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Partition Generating Function, Ramanujan's Tau Function, and Dissection Operators

This module provides the shared formal and analytic infrastructure for Ramanujan's manuscript
"Properties of `p(n)` and `τ(n)`" and `m`-dissections across the Lost Notebook:

## Main definitions
* `LostNotebook.dissect m r f`: extracts the `m`-dissection component `∑ n, f.coeff (m*n + r) X^n`.
* `LostNotebook.uOp p f`: the Atkin `U_p` operator (`dissect p 0 f`).
* `LostNotebook.partitionCount n`: the integer partition count `p(n) = Fintype.card (Nat.Partition n)`.
* `LostNotebook.partitionGenFun R`: `∑ n, p(n) X^n ∈ R⟦X⟧`.
* `LostNotebook.tauGenFun R`: `X * (X; X)_∞^24 ∈ R⟦X⟧`.
* `LostNotebook.ramanujanTau n`: Ramanujan's tau function `τ(n) = (tauGenFun ℤ).coeff n`.
* `LostNotebook.sigmaGen R k`, `LostNotebook.eisensteinP`, `LostNotebook.eisensteinQ`,
  `LostNotebook.eisensteinR`, `LostNotebook.qDeriv`: formal Eisenstein series `P, Q, R` and
  Euler operator `q d/dq`.

## Main results
* `LostNotebook.dissect_mul_expand`: `dissect m r (f.expand m hm * g) = f * dissect m r g` (`r < m`).
* `LostNotebook.sum_dissect_expand`: `f = ∑ r ∈ Finset.range m, X^r * (dissect m r f).expand m hm`.
* `LostNotebook.eulerProd_mul_partitionGenFun`: `(X; X)_∞ * partitionGenFun R = 1`.
* `LostNotebook.qExpansion_discriminant_eq_tauGenFun`:
  `UpperHalfPlane.qExpansion 1 CuspForm.discriminant = tauGenFun ℂ`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped ArithmeticFunction.sigma PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### `m`-Dissection and Atkin `U_p` Operators -/

section Dissect

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `(m, r)`-dissection of a formal power series:
`(dissect m r f).coeff n = f.coeff (m * n + r)`. -/
noncomputable def dissect (m r : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ f.coeff (m * n + r)

/-- The Atkin `U_p` operator: `(uOp p f).coeff n = f.coeff (p * n)`. -/
noncomputable abbrev uOp (p : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  dissect p 0 f

@[simp]
theorem coeff_dissect (m r n : ℕ) (f : R⟦X⟧) :
    (dissect m r f).coeff n = f.coeff (m * n + r) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_uOp (p n : ℕ) (f : R⟦X⟧) :
    (uOp p f).coeff n = f.coeff (p * n) := by
  simp [uOp]

@[simp]
theorem dissect_zero (m r : ℕ) : dissect m r (0 : R⟦X⟧) = 0 := by
  ext n; simp

@[simp]
theorem dissect_add (m r : ℕ) (f g : R⟦X⟧) :
    dissect m r (f + g) = dissect m r f + dissect m r g := by
  ext n; simp

@[simp]
theorem dissect_sub (m r : ℕ) (f g : R⟦X⟧) :
    dissect m r (f - g) = dissect m r f - dissect m r g := by
  ext n; simp

@[simp]
theorem dissect_neg (m r : ℕ) (f : R⟦X⟧) :
    dissect m r (-f) = -dissect m r f := by
  ext n; simp

@[simp]
theorem dissect_smul (m r : ℕ) (c : R) (f : R⟦X⟧) :
    dissect m r (c • f) = c • dissect m r f := by
  ext n; simp

theorem dissect_sum {ι : Type*} (s : Finset ι) (m r : ℕ) (f : ι → R⟦X⟧) :
    dissect m r (∑ i ∈ s, f i) = ∑ i ∈ s, dissect m r (f i) := by
  ext n; simp [map_sum]

theorem map_dissect (φ : R →+* S) (m r : ℕ) (f : R⟦X⟧) :
    PowerSeries.map φ (dissect m r f) = dissect m r (PowerSeries.map φ f) := by
  ext n; simp

/-- Shifting a power series by `X^k` inside `dissect m r` when `k ≤ r`. -/
theorem dissect_X_pow_mul_of_le (m : ℕ) {k r : ℕ} (hkr : k ≤ r) (f : R⟦X⟧) :
    dissect m r (X ^ k * f) = dissect m (r - k) f := by
  ext n
  rw [coeff_dissect, coeff_dissect, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : k ≤ m * n + r), Nat.add_sub_assoc hkr]

/-- Projection formula for `m`-dissection when `r < m`:
`dissect m r (f(q^m) * g(q)) = f(q) * dissect m r (g(q))`. -/
theorem dissect_mul_expand {m r : ℕ} (hm : m ≠ 0) (hr : r < m) (f g : R⟦X⟧) :
    dissect m r (f.expand m hm * g) = f * dissect m r g := by
  ext n
  simp only [coeff_dissect, PowerSeries.coeff_mul]
  let emb : ℕ × ℕ ↪ ℕ × ℕ :=
    { toFun := fun p ↦ (m * p.1, m * p.2 + r)
      inj' := fun p q h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext
          (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h.1)
          (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) (Nat.add_right_cancel h.2)) }
  have hemb : ∀ p : ℕ × ℕ, emb p = (m * p.1, m * p.2 + r) := fun _ ↦ rfl
  have hmap_sub : (Finset.antidiagonal n).map emb ⊆ Finset.antidiagonal (m * n + r) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩
    rw [Finset.mem_antidiagonal] at hp ⊢
    rw [hemb]
    have : m * p.1 + m * p.2 = m * n := by rw [← Nat.mul_add, hp]
    omega
  rw [← Finset.sum_subset hmap_sub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hemb, PowerSeries.coeff_expand_mul]
  · intro x hx hnot
    rw [Finset.mem_antidiagonal] at hx
    by_cases hdiv : m ∣ x.1
    · exfalso
      obtain ⟨a, ha⟩ := hdiv
      have hle : a ≤ n := by
        by_contra hgt
        push Not at hgt
        have h1 : m * (n + 1) ≤ m * a := Nat.mul_le_mul_left m hgt
        rw [Nat.mul_succ] at h1
        omega
      have hx2 : x.2 = m * (n - a) + r := by
        have hmul : m * a + m * (n - a) = m * n := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hle]
        omega
      apply hnot
      refine Finset.mem_map.mpr ⟨(a, n - a), Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hle), ?_⟩
      rw [hemb]
      exact Prod.ext ha.symm hx2.symm
    · rw [PowerSeries.coeff_expand_of_not_dvd m hm f hdiv, zero_mul]

/-- Right-handed projection formula for `m`-dissection when `r < m`. -/
theorem dissect_expand_mul {m r : ℕ} (hm : m ≠ 0) (hr : r < m) (f g : R⟦X⟧) :
    dissect m r (g * f.expand m hm) = dissect m r g * f := by
  rw [mul_comm g, dissect_mul_expand hm hr, mul_comm]

/-- Projection formula for the Atkin `U_p` operator:
`uOp p (f(q^p) * g(q)) = f(q) * uOp p (g(q))`. -/
theorem uOp_mul_expand {p : ℕ} (hp : p ≠ 0) (f g : R⟦X⟧) :
    uOp p (f.expand p hp * g) = f * uOp p g :=
  dissect_mul_expand hp (Nat.pos_of_ne_zero hp) f g

theorem uOp_expand_mul {p : ℕ} (hp : p ≠ 0) (f g : R⟦X⟧) :
    uOp p (g * f.expand p hp) = uOp p g * f :=
  dissect_expand_mul hp (Nat.pos_of_ne_zero hp) f g

/-- `m`-dissection decomposition theorem:
`f(q) = ∑_{r=0}^{m-1} q^r * (dissect m r f)(q^m)`. -/
theorem sum_dissect_expand {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    f = ∑ r ∈ Finset.range m, X ^ r * (dissect m r f).expand m hm := by
  ext n
  rw [map_sum]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hmod : n % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt n hmpos)
  rw [Finset.sum_eq_single (n % m)]
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.mod_le n m)]
    have hdiv : n - n % m = m * (n / m) := by
      have := Nat.div_add_mod n m
      omega
    rw [hdiv, PowerSeries.coeff_expand_mul, coeff_dissect, Nat.div_add_mod]
  · intro r hr hne
    rw [Finset.mem_range] at hr
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · apply PowerSeries.coeff_expand_of_not_dvd
      intro hdiv
      obtain ⟨k, hk⟩ := hdiv
      have : n = m * k + r := by omega
      have hrem : n % m = r := by
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      exact hne hrem.symm
    · rfl
  · intro hnot
    exact absurd hmod hnot

/-- Two power series are equal iff all their `m`-dissections agree. -/
theorem eq_iff_forall_dissect_eq {m : ℕ} (hm : m ≠ 0) (f g : R⟦X⟧) :
    f = g ↔ ∀ r < m, dissect m r f = dissect m r g := by
  constructor
  · intro h r _
    rw [h]
  · intro h
    rw [sum_dissect_expand hm f, sum_dissect_expand hm g]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [h r (Finset.mem_range.mp hr)]

end Dissect

/-! ### Partition Generating Function -/

section Partition

variable (R : Type*) [CommRing R]

/-- The integer partition function `p(n)`. -/
noncomputable abbrev partitionCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- The generating function `∑_{n ≥ 0} p(n) X^n` in `R⟦X⟧`. -/
noncomputable def partitionGenFun : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (partitionCount n : R)

@[simp]
theorem coeff_partitionGenFun (n : ℕ) :
    (partitionGenFun R).coeff n = (partitionCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_partitionGenFun : (partitionGenFun R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_partitionGenFun]
  simp

theorem coeff_dissect_partitionGenFun (m r n : ℕ) :
    (dissect m r (partitionGenFun R)).coeff n = (partitionCount (m * n + r) : R) := by
  simp

theorem map_partitionGenFun {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (partitionGenFun R) = partitionGenFun S := by
  ext n
  simp

/-- Link to Mathlib's `Nat.Partition.genFun (fun _ _ => 1)`. -/
theorem partitionGenFun_eq_natPartition_genFun :
    partitionGenFun R = Nat.Partition.genFun (fun _ _ ↦ (1 : R)) := by
  ext n
  rw [coeff_partitionGenFun, Nat.Partition.coeff_genFun]
  simp [Finsupp.prod]

/-- **Euler's Partition Generating Function Theorem**:
`(X; X)_∞ * (∑ p(n) X^n) = 1` in `R⟦X⟧`. -/
theorem eulerProd_mul_partitionGenFun : eulerProd R * partitionGenFun R = 1 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h1 : HasProd (fun i : ℕ ↦ (1 : R⟦X⟧) - X ^ (i + 1)) (eulerProd R) := by
    have h0 := hasProd_qPochhammerInf (a := (X : R⟦X⟧)) (q := X) PowerSeries.constantCoeff_X
    convert h0 using 1
    · ext i
      rw [pow_succ']
    · rfl
  have h2 : HasProd
      (fun i : ℕ ↦ (1 : R⟦X⟧) + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)))
      (partitionGenFun R) := by
    rw [partitionGenFun_eq_natPartition_genFun]
    exact Nat.Partition.hasProd_genFun (R := R) (fun _ _ ↦ (1 : R))
  have hprod : HasProd
      (fun i : ℕ ↦ ((1 : R⟦X⟧) - X ^ (i + 1)) *
        ((1 : R⟦X⟧) + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))))
      (eulerProd R * partitionGenFun R) := by
    rw [HasProd] at h1 h2 ⊢
    simpa only [Finset.prod_mul_distrib] using h1.mul h2
  have hfactor : ∀ i : ℕ,
      ((1 : R⟦X⟧) - X ^ (i + 1)) *
        ((1 : R⟦X⟧) + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    have hconst : ((X : R⟦X⟧) ^ (i + 1)).constantCoeff = 0 := by simp
    have hsum := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hconst
    have hgeom : (1 : R⟦X⟧) + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) =
        ∑' j : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ j := by
      rw [hsum.tsum_eq_zero_add, pow_zero]
      congr 1
      refine tsum_congr fun j ↦ ?_
      rw [one_smul, ← pow_mul]
    rw [hgeom]
    exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hconst
  simp_rw [hfactor] at hprod
  exact hprod.unique hasProd_one

theorem partitionGenFun_mul_eulerProd : partitionGenFun R * eulerProd R = 1 := by
  rw [mul_comm, eulerProd_mul_partitionGenFun]

theorem partitionGenFun_eq_invOfUnit :
    partitionGenFun R = PowerSeries.invOfUnit (eulerProd R) 1 := by
  have h1 := eulerProd_mul_partitionGenFun R
  have h2 : PowerSeries.invOfUnit (eulerProd R) 1 * eulerProd R = 1 :=
    PowerSeries.invOfUnit_mul (eulerProd R) 1 (by simp)
  calc partitionGenFun R = 1 * partitionGenFun R := (one_mul _).symm
    _ = (PowerSeries.invOfUnit (eulerProd R) 1 * eulerProd R) * partitionGenFun R := by rw [h2]
    _ = PowerSeries.invOfUnit (eulerProd R) 1 * (eulerProd R * partitionGenFun R) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit (eulerProd R) 1 := by rw [h1, mul_one]

end Partition

/-! ### Ramanujan's Tau Generating Function and Bridge to `CuspForm.discriminant` -/

section Tau

variable (R : Type*) [CommRing R]

/-- The formal generating function of Ramanujan's tau function:
`Δ(q) = q * (q; q)_∞^24 = ∑_{n ≥ 1} τ(n) q^n` in `R⟦X⟧`. -/
noncomputable def tauGenFun : R⟦X⟧ :=
  (X : R⟦X⟧) * (eulerProd R) ^ 24

/-- Ramanujan's tau function `τ(n) ∈ ℤ`. -/
noncomputable def ramanujanTau (n : ℕ) : ℤ :=
  (tauGenFun ℤ).coeff n

theorem map_tauGenFun {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (tauGenFun R) = tauGenFun S := by
  simp [tauGenFun, map_eulerProd]

theorem coeff_tauGenFun_eq_intCast (n : ℕ) :
    (tauGenFun R).coeff n = (ramanujanTau n : R) := by
  have h := congrArg (PowerSeries.coeff n) (map_tauGenFun ℤ (Int.castRingHom R))
  simpa [ramanujanTau] using h.symm

@[simp]
theorem coeff_tauGenFun_zero : (tauGenFun R).coeff 0 = 0 := by
  simp [tauGenFun]

@[simp]
theorem coeff_tauGenFun_one : (tauGenFun R).coeff 1 = 1 := by
  simp [tauGenFun, PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem ramanujanTau_zero : ramanujanTau 0 = 0 :=
  coeff_tauGenFun_zero ℤ

@[simp]
theorem ramanujanTau_one : ramanujanTau 1 = 1 :=
  coeff_tauGenFun_one ℤ

private lemma hasSum_mul_powerSeries_complex {f g : ℂ⟦X⟧} {q a b : ℂ}
    (hf : HasSum (fun n ↦ f.coeff n * q ^ n) a)
    (hfn : Summable fun n ↦ ‖f.coeff n * q ^ n‖)
    (hg : HasSum (fun n ↦ g.coeff n * q ^ n) b)
    (hgn : Summable fun n ↦ ‖g.coeff n * q ^ n‖) :
    HasSum (fun n ↦ (f * g).coeff n * q ^ n) (a * b) ∧
      Summable fun n ↦ ‖(f * g).coeff n * q ^ n‖ := by
  have hterm : (fun n : ℕ ↦ (f * g).coeff n * q ^ n) =
      fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
        (f.coeff kl.1 * q ^ kl.1) * (g.coeff kl.2 * q ^ kl.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
    ring
  have hsn : Summable fun n ↦ ‖(f * g).coeff n * q ^ n‖ := by
    have h0 := summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn
    exact h0.congr fun n ↦ congrArg norm (congrFun hterm n).symm
  refine ⟨?_, hsn⟩
  have htsum : a * b = ∑' n : ℕ, (f * g).coeff n * q ^ n := by
    rw [← hf.tsum_eq, ← hg.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn]
    exact tsum_congr fun n ↦ (congrFun hterm n).symm
  rw [htsum]
  exact hsn.of_norm.hasSum

private lemma hasSum_eulerProd_pow_complex (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n ↦ ((eulerProd ℂ) ^ k).coeff n * q ^ n) ((eulerFunction q) ^ k) ∧
      Summable fun n ↦ ‖((eulerProd ℂ) ^ k).coeff n * q ^ n‖ := by
  induction k with
  | zero =>
    have h0 : ∀ n : ℕ, ((1 : ℂ⟦X⟧).coeff n * q ^ n) = if n = 0 then 1 else 0 := by
      intro n
      cases n <;> simp
    have h1 : HasSum (fun n : ℕ ↦ (1 : ℂ⟦X⟧).coeff n * q ^ n) 1 := by
      convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
      ext n
      exact h0 n
    have h2 : Summable fun n : ℕ ↦ ‖(1 : ℂ⟦X⟧).coeff n * q ^ n‖ := by
      refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.congr fun n ↦ ?_
      rw [h0 n]
      split_ifs <;> simp
    simpa [pow_zero] using And.intro h1 h2
  | succ k ih =>
    have he : HasSum (fun n ↦ (eulerProd ℂ).coeff n * q ^ n) (eulerFunction q) :=
      hasSum_eulerProd_eulerFunction hq
    have hen : Summable fun n ↦ ‖(eulerProd ℂ).coeff n * q ^ n‖ := by
      refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [eulerProd_eq_pentagonalSeries, norm_mul, norm_pow]
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨m, rfl⟩ := hn
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, norm_pow,
          norm_neg, norm_one, one_pow, one_mul]
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hn, norm_zero, zero_mul]
        positivity
    simpa [pow_succ] using hasSum_mul_powerSeries_complex ih.1 ih.2 he hen

/-- Formal-to-analytic bridge for Ramanujan's tau function:
for `‖q‖ < 1`, `∑_{n ≥ 0} τ(n) q^n = q * eulerFunction(q)^24`. -/
theorem hasSum_tauGenFun_complex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (tauGenFun ℂ).coeff n * q ^ n) (q * (eulerFunction q) ^ 24) := by
  have h24 := (hasSum_eulerProd_pow_complex 24 hq).1.mul_left q
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, coeff_tauGenFun_zero, zero_mul, sub_zero]
  convert h24 using 1
  ext n
  rw [tauGenFun, PowerSeries.coeff_succ_X_mul, pow_succ']
  ring

/-- Bridge to Mathlib's `CuspForm.discriminant` on the upper half-plane:
the `q`-expansion of `CuspForm.discriminant` equals `tauGenFun ℂ`. -/
theorem qExpansion_discriminant_eq_tauGenFun :
    UpperHalfPlane.qExpansion 1 CuspForm.discriminant = tauGenFun ℂ := by
  ext m
  have hsum : ∀ τ : UpperHalfPlane,
      HasSum (fun n : ℕ ↦ (tauGenFun ℂ).coeff n • Function.Periodic.qParam 1 τ ^ n)
        (CuspForm.discriminant τ) := by
    intro τ
    have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
    have hval : CuspForm.discriminant τ =
        Function.Periodic.qParam 1 τ * (eulerFunction (Function.Periodic.qParam 1 τ)) ^ 24 := by
      rw [CuspForm.coe_discriminant, ModularForm.discriminant_eq_q_prod,
        eulerFunction_eq_tprod hq]
      congr 1
      exact ((ModularForm.multipliableLocallyUniformlyOn_eta.multipliable τ.2).tprod_pow 24)
    simpa [smul_eq_mul, hval] using hasSum_tauGenFun_complex hq
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hsum m).symm

/-- Every `q`-expansion coefficient of Mathlib's `CuspForm.discriminant` equals
`ramanujanTau m`. -/
theorem qExpansion_discriminant_coeff (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff m = (ramanujanTau m : ℂ) := by
  rw [qExpansion_discriminant_eq_tauGenFun, coeff_tauGenFun_eq_intCast]

end Tau

/-! ### Formal Eisenstein Series `P, Q, R` and the Euler Operator `q d/dq` -/

section EisensteinAndQDeriv

variable (R : Type*) [CommRing R]

/-- Divisor-sum generating series `∑_{n ≥ 1} σ_k(n) X^n` in `R⟦X⟧`. -/
noncomputable def sigmaGen (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ((ArithmeticFunction.sigma k n : ℕ) : R)

@[simp]
theorem coeff_sigmaGen (k n : ℕ) :
    (sigmaGen R k).coeff n = if n = 0 then 0 else ((ArithmeticFunction.sigma k n : ℕ) : R) :=
  PowerSeries.coeff_mk n _

/-- Ramanujan's formal Eisenstein series `P(q) = E₂(q) = 1 - 24 ∑_{n ≥ 1} σ₁(n) q^n`. -/
noncomputable def eisensteinP : R⟦X⟧ :=
  1 - (24 : R) • sigmaGen R 1

/-- Ramanujan's formal Eisenstein series `Q(q) = E₄(q) = 1 + 240 ∑_{n ≥ 1} σ₃(n) q^n`. -/
noncomputable def eisensteinQ : R⟦X⟧ :=
  1 + (240 : R) • sigmaGen R 3

/-- Ramanujan's formal Eisenstein series `R(q) = E₆(q) = 1 - 504 ∑_{n ≥ 1} σ₅(n) q^n`. -/
noncomputable def eisensteinR : R⟦X⟧ :=
  1 - (504 : R) • sigmaGen R 5

/-- The Euler differential operator `θ = q d/dq` on formal power series:
`(qDeriv f).coeff n = n * f.coeff n`. -/
noncomputable def qDeriv {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n : R) * f.coeff n

variable {R}

@[simp]
theorem coeff_qDeriv (f : R⟦X⟧) (n : ℕ) :
    (qDeriv f).coeff n = (n : R) * f.coeff n :=
  PowerSeries.coeff_mk n _

@[simp]
theorem qDeriv_zero : qDeriv (0 : R⟦X⟧) = 0 := by
  ext n; simp

@[simp]
theorem qDeriv_one : qDeriv (1 : R⟦X⟧) = 0 := by
  ext n
  cases n <;> simp

@[simp]
theorem qDeriv_add (f g : R⟦X⟧) : qDeriv (f + g) = qDeriv f + qDeriv g := by
  ext n; simp [mul_add]

@[simp]
theorem qDeriv_sub (f g : R⟦X⟧) : qDeriv (f - g) = qDeriv f - qDeriv g := by
  ext n; simp [mul_sub]

@[simp]
theorem qDeriv_neg (f : R⟦X⟧) : qDeriv (-f) = -qDeriv f := by
  ext n; simp

@[simp]
theorem qDeriv_smul (c : R) (f : R⟦X⟧) : qDeriv (c • f) = c • qDeriv f := by
  ext n; simp [mul_left_comm]

/-- Leibniz rule for `qDeriv = q d/dq`:
`qDeriv (f * g) = qDeriv f * g + f * qDeriv g`. -/
theorem qDeriv_mul (f g : R⟦X⟧) : qDeriv (f * g) = qDeriv f * g + f * qDeriv g := by
  ext n
  simp only [coeff_qDeriv, map_add, PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hsum : (n : R) = (kl.1 : R) + (kl.2 : R) := by
    rw [← Nat.cast_add, Finset.mem_antidiagonal.mp hkl]
  rw [hsum]
  ring

/-- Power rule for `qDeriv`: `qDeriv (f ^ k) = k • (f ^ (k - 1) * qDeriv f)`. -/
theorem qDeriv_pow (f : R⟦X⟧) (k : ℕ) :
    qDeriv (f ^ k) = k • (f ^ (k - 1) * qDeriv f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, qDeriv_mul, ih]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

theorem qDeriv_expand {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    qDeriv (f.expand k hk) = (k : R) • (qDeriv f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp [PowerSeries.coeff_expand_mul, mul_assoc]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

end EisensteinAndQDeriv

end LostNotebook
