/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# q-Pochhammer Symbols and Euler's Function

This module defines the finite and formal infinite q-Pochhammer symbols `(a; q)_n` and `(a; q)_∞`,
the formal Euler product `eulerProd = (X; X)_∞`, and bridges to Mathlib's
`PowerSeries.pentagonalSeries`, `eulerFunction`, and `ModularForm.eta`.

## Main definitions
* `LostNotebook.qPochhammer a q n`: finite q-Pochhammer symbol `∏ k ∈ Finset.range n, (1 - a * q ^ k)`.
* `LostNotebook.qPochhammerInf a q`: formal power series `(a; q)_∞` defined coefficientwise by
  stabilization at `n + 1` (valid whenever `q.constantCoeff = 0`).
* `LostNotebook.eulerProd R`: the formal Euler product `(X; X)_∞` in `R⟦X⟧`.
* `LostNotebook.eulerProdPow R k`: the expanded Euler product `(X^k; X^k)_∞` in `R⟦X⟧`.
* `LostNotebook.qPochhammerInfC a q`: analytic infinite product `∏' k : ℕ, (1 - a * q ^ k)` on `ℂ`.

## Main results
* `LostNotebook.qPochhammerInf_shift`: `(a; q)_∞ = (1 - a) * (a * q; q)_∞`.
* `LostNotebook.qPochhammerInf_split_even_odd`: `(a; q)_∞ = (a; q²)_∞ * (a * q; q²)_∞`.
* `LostNotebook.qPochhammerInf_neg_mul`: `(a; q)_∞ * (-a; q)_∞ = (a²; q²)_∞`.
* `LostNotebook.qPochhammerInf_multisection`: `(a; q)_∞ = ∏ r < m, (a * q^r; q^m)_∞`.
* `LostNotebook.eulerProd_eq_pentagonalSeries`: `eulerProd R = PowerSeries.pentagonalSeries R`.
* `LostNotebook.eulerFunction_eq_qPochhammerInfC` and
  `LostNotebook.dedekindEta_eq_qParam_mul_eulerFunction`: analytic `ℂ` bridges.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Finite q-Pochhammer Symbol -/

section Finite

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The finite q-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
def qPochhammer (a q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (1 - a * q ^ k)

@[simp]
theorem qPochhammer_zero (a q : R) : qPochhammer a q 0 = 1 := by
  simp [qPochhammer]

@[simp]
theorem qPochhammer_one (a q : R) : qPochhammer a q 1 = 1 - a := by
  simp [qPochhammer]

theorem qPochhammer_succ (a q : R) (n : ℕ) :
    qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := by
  simp [qPochhammer, Finset.prod_range_succ]

theorem qPochhammer_succ' (a q : R) (n : ℕ) :
    qPochhammer a q (n + 1) = (1 - a) * qPochhammer (a * q) q n := by
  rw [qPochhammer, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ', mul_assoc]

theorem qPochhammer_add (a q : R) (m n : ℕ) :
    qPochhammer a q (m + n) = qPochhammer a q m * qPochhammer (a * q ^ m) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, qPochhammer_succ, ih, qPochhammer_succ, mul_assoc]
    congr 2
    rw [pow_add, mul_assoc]

@[simp]
theorem qPochhammer_zero_left (q : R) (n : ℕ) : qPochhammer (0 : R) q n = 1 := by
  simp [qPochhammer]

theorem map_qPochhammer (f : R →+* S) (a q : R) (n : ℕ) :
    f (qPochhammer a q n) = qPochhammer (f a) (f q) n := by
  simp [qPochhammer, map_prod]

/-- Even/odd splitting of a finite q-Pochhammer symbol:
`(a; q)_{2n} = (a; q²)_n * (a q; q²)_n`. -/
theorem qPochhammer_mul_two (a q : R) (n : ℕ) :
    qPochhammer a q (2 * n) = qPochhammer a (q ^ 2) n * qPochhammer (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, qPochhammer_succ, qPochhammer_succ, ih, qPochhammer_succ, qPochhammer_succ]
    have h1 : q ^ (2 * n) = (q ^ 2) ^ n := by rw [pow_mul]
    have h2 : a * q ^ (2 * n + 1) = (a * q) * (q ^ 2) ^ n := by
      rw [pow_succ', pow_mul, mul_assoc]
    rw [h1, h2]
    ring

/-- Sign-pairing identity: `(a; q)_n * (-a; q)_n = (a²; q²)_n`. -/
theorem qPochhammer_neg_mul (a q : R) (n : ℕ) :
    qPochhammer a q n * qPochhammer (-a) q n = qPochhammer (a ^ 2) (q ^ 2) n := by
  simp only [qPochhammer, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hq : (q ^ 2) ^ k = (q ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hq]
  ring

/-- General `m`-fold multisection of a finite q-Pochhammer symbol:
`(a; q)_{m n} = ∏_{r=0}^{m-1} (a q^r; q^m)_n`. -/
theorem qPochhammer_multisection (a q : R) (m n : ℕ) :
    qPochhammer a q (m * n) =
      ∏ r ∈ Finset.range m, qPochhammer (a * q ^ r) (q ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, qPochhammer_add, ih]
    simp_rw [qPochhammer_succ]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [qPochhammer]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have h1 : a * q ^ (m * n) * q ^ r = a * q ^ r * (q ^ m) ^ n := by
      rw [pow_mul]
      ring
    rw [h1]

end Finite

/-! ### Formal Infinite q-Pochhammer Symbol in `R⟦X⟧` -/

section FormalInf

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Helper: if `f.constantCoeff = 0`, then `(f ^ k).coeff j = 0` for `j < k`. -/
lemma coeff_pow_eq_zero_of_lt {f : R⟦X⟧} (hf : f.constantCoeff = 0) {k j : ℕ} (hjk : j < k) :
    (f ^ k).coeff j = 0 := by
  nontriviality R
  apply PowerSeries.coeff_of_lt_order
  have h1 : (1 : ENat) ≤ f.order := by
    by_contra hlt
    push Not at hlt
    have h0 : f.order = 0 := by
      rcases eq_or_ne f.order 0 with h | h
      · exact h
      · exact absurd ((Order.one_le_iff_ne_zero).mpr h) (not_le.mpr hlt)
    have hf0 : f ≠ 0 := fun h ↦ by simp [h] at h0
    have hc : f.coeff 0 ≠ 0 := by
      have := PowerSeries.coeff_order (φ := f) hf0
      simpa [h0] using this
    exact hc (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf)
  have hk : (k : ENat) ≤ (f ^ k).order := by
    calc (k : ENat) = k • (1 : ENat) := by simp
      _ ≤ k • f.order := nsmul_le_nsmul_right h1 k
      _ ≤ (f ^ k).order := PowerSeries.le_order_pow f k
  exact lt_of_lt_of_le (Nat.cast_lt.mpr hjk) hk

/-- Multiplying by `1 - a * q^k` leaves coefficients of degree `< k` unchanged when
`q.constantCoeff = 0`. -/
lemma coeff_mul_one_sub_mul_pow_eq {f a q : R⟦X⟧} (hq : q.constantCoeff = 0)
    {k n : ℕ} (hnk : n < k) :
    (f * (1 - a * q ^ k)).coeff n = f.coeff n := by
  rw [mul_sub, mul_one, map_sub, sub_eq_self]
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hle : x.2 ≤ n := (Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
  have hzero : (a * q ^ k).coeff x.2 = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy2 : y.2 < k := lt_of_le_of_lt
      ((Finset.mem_antidiagonal.mp hy) ▸ Nat.le_add_left y.2 y.1 |>.trans hle) hnk
    rw [coeff_pow_eq_zero_of_lt hq hy2, mul_zero]
  rw [hzero, mul_zero]

/-- The formal infinite q-Pochhammer product `(a; q)_∞ = ∏_{k=0}^∞ (1 - a q^k)` in `R⟦X⟧`.
Whenever `q.constantCoeff = 0`, the finite partial products `(a; q)_N` stabilize at every
coefficient once `N > n`, so the `n`-th coefficient is `(qPochhammer a q (n + 1)).coeff n`. -/
noncomputable def qPochhammerInf (a q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (qPochhammer a q (n + 1)).coeff n

@[simp]
theorem coeff_qPochhammerInf (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammerInf a q).coeff n = (qPochhammer a q (n + 1)).coeff n :=
  PowerSeries.coeff_mk n _

/-- Coefficient stabilization: for any `N > n`, `(a; q)_N` and `(a; q)_∞` have the same
`n`-th coefficient whenever `q.constantCoeff = 0`. -/
theorem coeff_qPochhammer_eq_coeff_qPochhammerInf {a q : R⟦X⟧} (hq : q.constantCoeff = 0)
    {n N : ℕ} (hN : n < N) :
    (qPochhammer a q N).coeff n = (qPochhammerInf a q).coeff n := by
  rw [coeff_qPochhammerInf]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, qPochhammer_succ,
      coeff_mul_one_sub_mul_pow_eq hq (by omega), ih]

/-- Product stabilization: if two pairs of power series agree on all coefficients `≤ n`,
then their products agree on coefficient `n`. -/
theorem coeff_mul_eq_of_forall_coeff_eq {f₁ f₂ g₁ g₂ : R⟦X⟧} {n : ℕ}
    (hf : ∀ j ≤ n, f₁.coeff j = f₂.coeff j)
    (hg : ∀ j ≤ n, g₁.coeff j = g₂.coeff j) :
    (f₁ * g₁).coeff n = (f₂ * g₂).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : x.1 ≤ n := (Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_right x.1 x.2
  have hx2 : x.2 ≤ n := (Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
  rw [hf x.1 hx1, hg x.2 hx2]

/-- General finite-product stabilization for `Finset.prod`. -/
theorem coeff_finset_prod_eq_of_forall_coeff_eq {ι : Type*} (s : Finset ι)
    (f g : ι → R⟦X⟧) {n : ℕ} (h : ∀ i ∈ s, ∀ j ≤ n, (f i).coeff j = (g i).coeff j) :
    (∏ i ∈ s, f i).coeff n = (∏ i ∈ s, g i).coeff n := by
  classical
  induction s using Finset.induction generalizing n with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ h a (Finset.mem_insert_self a s) j hj)
      (fun j hj ↦ ih (fun i hi k hk ↦ h i (Finset.mem_insert_of_mem hi) k (hk.trans hj)))

@[simp]
theorem constantCoeff_qPochhammerInf (a q : R⟦X⟧) :
    (qPochhammerInf a q).constantCoeff = 1 - a.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qPochhammerInf, qPochhammer_one,
    map_sub, PowerSeries.coeff_one, ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff]

theorem constantCoeff_qPochhammerInf_eq_one {a q : R⟦X⟧} (ha : a.constantCoeff = 0) :
    (qPochhammerInf a q).constantCoeff = 1 := by
  simp [ha]

theorem isUnit_qPochhammerInf {a q : R⟦X⟧} (ha : a.constantCoeff = 0) :
    IsUnit (qPochhammerInf a q) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochhammerInf_eq_one ha]
  exact isUnit_one

@[simp]
theorem qPochhammerInf_zero_left (q : R⟦X⟧) : qPochhammerInf (0 : R⟦X⟧) q = 1 := by
  ext n
  simp [coeff_qPochhammerInf]

/-- Shift identity: `(a; q)_∞ = (1 - a) * (a q; q)_∞` when `q.constantCoeff = 0`. -/
theorem qPochhammerInf_shift {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q := by
  ext n
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := n + 2) (by omega),
    qPochhammer_succ']
  exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
    coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)

/-- Even/odd dissection of `(a; q)_∞`:
`(a; q)_∞ = (a; q²)_∞ * (a q; q²)_∞` when `q.constantCoeff = 0`. -/
theorem qPochhammerInf_split_even_odd {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q = qPochhammerInf a (q ^ 2) * qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  ext n
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := 2 * (n + 1)) (by omega),
    qPochhammer_mul_two]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))
    (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (by omega))

/-- Sign-pairing identity for infinite products:
`(a; q)_∞ * (-a; q)_∞ = (a²; q²)_∞` when `q.constantCoeff = 0`. -/
theorem qPochhammerInf_neg_mul {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf a q * qPochhammerInf (-a) q = qPochhammerInf (a ^ 2) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  ext n
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (N := n + 1) (by omega),
    ← qPochhammer_neg_mul]
  exact (coeff_mul_eq_of_forall_coeff_eq
    (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))
    (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))).symm

/-- General `m`-fold multisection of `(a; q)_∞` for `m ≠ 0`:
`(a; q)_∞ = ∏_{r=0}^{m-1} (a q^r; q^m)_∞`. -/
theorem qPochhammerInf_multisection {a q : R⟦X⟧} (hq : q.constantCoeff = 0)
    {m : ℕ} (hm : m ≠ 0) :
    qPochhammerInf a q =
      ∏ r ∈ Finset.range m, qPochhammerInf (a * q ^ r) (q ^ m) := by
  have hqm : (q ^ m).constantCoeff = 0 := by
    rw [map_pow, hq, zero_pow hm]
  ext n
  have hmn : n < m * (n + 1) := by
    have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    nlinarith
  rw [← coeff_qPochhammer_eq_coeff_qPochhammerInf hq hmn, qPochhammer_multisection]
  exact coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun r _ j hj ↦
    coeff_qPochhammer_eq_coeff_qPochhammerInf hqm (by omega)

/-- Functoriality of `qPochhammerInf` under coefficient ring homomorphisms. -/
theorem map_qPochhammerInf (f : R →+* S) (a q : R⟦X⟧) :
    PowerSeries.map f (qPochhammerInf a q) =
      qPochhammerInf (PowerSeries.map f a) (PowerSeries.map f q) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_qPochhammerInf, coeff_qPochhammerInf,
    ← PowerSeries.coeff_map, map_qPochhammer]

/-- Compatibility of `qPochhammerInf` with `PowerSeries.expand`. -/
theorem expand_qPochhammerInf {k : ℕ} (hk : k ≠ 0) {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    (qPochhammerInf a q).expand k hk =
      qPochhammerInf (a.expand k hk) (q.expand k hk) := by
  have hqk : (q.expand k hk).constantCoeff = 0 := by simp [hq]
  have hmap : ∀ N : ℕ, (qPochhammer a q N).expand k hk =
      qPochhammer (a.expand k hk) (q.expand k hk) N := fun N ↦ by
    simp [qPochhammer, map_prod]
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    have h1k : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hlt1 : m < k * m + 1 := by nlinarith
    rw [PowerSeries.coeff_expand_mul,
      ← coeff_qPochhammer_eq_coeff_qPochhammerInf hq hlt1,
      ← coeff_qPochhammer_eq_coeff_qPochhammerInf hqk (N := k * m + 1) (by omega),
      ← hmap, PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, coeff_qPochhammerInf, ← hmap]
    exact (PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv).symm

/-- Topological convergence of `qPochhammerInf` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_qPochhammerInf [TopologicalSpace R] {a q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    HasProd (fun k : ℕ ↦ (1 : R⟦X⟧) - a * q ^ k) (qPochhammerInf a q) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (n + 1)) fun s hs ↦ ?_
  have hsub : s = Finset.range (n + 1) ∪ (s \ Finset.range (n + 1)) :=
    (Finset.union_sdiff_of_subset hs).symm
  rw [hsub, Finset.prod_union Finset.disjoint_sdiff]
  have hmem : ∀ k ∈ s \ Finset.range (n + 1), n < k := by
    intro k hk
    have := (Finset.mem_sdiff.mp hk).2
    rw [Finset.mem_range, not_lt] at this
    omega
  have htail : ∀ (t : Finset ℕ), (∀ k ∈ t, n < k) →
      ∀ j ≤ n, (∏ k ∈ t, ((1 : R⟦X⟧) - a * q ^ k)).coeff j = (1 : R⟦X⟧).coeff j := by
    intro t
    induction t using Finset.induction with
    | empty => intro _ _ _; simp
    | insert k t hkt ih =>
      intro ht j hj
      rw [Finset.prod_insert hkt, mul_comm,
        coeff_mul_one_sub_mul_pow_eq hq (lt_of_le_of_lt hj (ht k (Finset.mem_insert_self k t)))]
      exact ih (fun x hx ↦ ht x (Finset.mem_insert_of_mem hx)) j hj
  rw [coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) (htail _ hmem), mul_one]
  exact (coeff_qPochhammerInf a q n).symm

theorem tprod_qPochhammerInf [TopologicalSpace R] [T2Space R] {a q : R⟦X⟧}
    (hq : q.constantCoeff = 0) :
    ∏' k : ℕ, ((1 : R⟦X⟧) - a * q ^ k) = qPochhammerInf a q :=
  (hasProd_qPochhammerInf hq).tprod_eq

end FormalInf

/-! ### Formal Euler Product `eulerProd` and Link to `PowerSeries.pentagonalSeries` -/

section EulerProd

variable (R : Type*) [CommRing R]

/-- The formal Euler product `(X; X)_∞ = ∏_{k=1}^∞ (1 - X^k)` in `R⟦X⟧`. -/
noncomputable def eulerProd : R⟦X⟧ :=
  qPochhammerInf (X : R⟦X⟧) X

/-- The expanded Euler product `(X^k; X^k)_∞ = ∏_{n=1}^∞ (1 - X^{kn})` in `R⟦X⟧`. -/
noncomputable def eulerProdPow (k : ℕ) : R⟦X⟧ :=
  qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k)

@[simp]
theorem eulerProdPow_one : eulerProdPow R 1 = eulerProd R := by
  simp [eulerProdPow, eulerProd]

theorem eulerProdPow_eq_expand {k : ℕ} (hk : k ≠ 0) :
    eulerProdPow R k = (eulerProd R).expand k hk := by
  rw [eulerProd, expand_qPochhammerInf hk PowerSeries.constantCoeff_X, PowerSeries.expand_X]
  rfl

@[simp]
theorem constantCoeff_eulerProd : (eulerProd R).constantCoeff = 1 :=
  constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X

theorem isUnit_eulerProd : IsUnit (eulerProd R) :=
  isUnit_qPochhammerInf PowerSeries.constantCoeff_X

@[simp]
theorem constantCoeff_eulerProdPow {k : ℕ} (hk : k ≠ 0) :
    (eulerProdPow R k).constantCoeff = 1 := by
  rw [eulerProdPow_eq_expand R hk, PowerSeries.constantCoeff_expand, constantCoeff_eulerProd]

theorem isUnit_eulerProdPow {k : ℕ} (hk : k ≠ 0) : IsUnit (eulerProdPow R k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_eulerProdPow R hk]
  exact isUnit_one

theorem map_eulerProd {S : Type*} [CommRing S] (f : R →+* S) :
    PowerSeries.map f (eulerProd R) = eulerProd S := by
  simp [eulerProd, map_qPochhammerInf]

theorem map_eulerProdPow {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (eulerProdPow R k) = eulerProdPow S k := by
  simp [eulerProdPow, map_qPochhammerInf]

/-- **Euler's Pentagonal Number Theorem** linking `eulerProd` to Mathlib's
`PowerSeries.pentagonalSeries`. -/
theorem eulerProd_eq_pentagonalSeries : eulerProd R = PowerSeries.pentagonalSeries R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h1 : HasProd (fun n : ℕ ↦ (1 : R⟦X⟧) - X ^ (n + 1)) (eulerProd R) := by
    have h0 := hasProd_qPochhammerInf (a := (X : R⟦X⟧)) (q := X) PowerSeries.constantCoeff_X
    convert h0 using 1
    · ext n
      rw [pow_succ']
    · rfl
  have h2 : HasProd (fun n : ℕ ↦ (1 : R⟦X⟧) - X ^ (n + 1)) (PowerSeries.pentagonalSeries R) :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  exact h1.unique h2

/-- Splitting `(X; X)_∞ = (X; X²)_∞ * (X²; X²)_∞`. -/
theorem eulerProd_split_even_odd :
    eulerProd R = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by
  simpa [eulerProd, eulerProdPow, sq] using
    qPochhammerInf_split_even_odd (a := (X : R⟦X⟧)) (q := X) PowerSeries.constantCoeff_X

/-- Sign-pairing `(X; X)_∞ * (-X; X)_∞ = (X²; X²)_∞`. -/
theorem eulerProd_mul_neg :
    eulerProd R * qPochhammerInf (-X : R⟦X⟧) X = eulerProdPow R 2 :=
  qPochhammerInf_neg_mul PowerSeries.constantCoeff_X

end EulerProd

/-! ### Analytic `ℂ` Bridge (`‖q‖ < 1`) to `eulerFunction` and `ModularForm.eta` -/

section AnalyticComplex

/-- The analytic infinite q-Pochhammer symbol `(a; q)_∞ = ∏_{k=0}^∞ (1 - a q^k)` on `ℂ`. -/
noncomputable def qPochhammerInfC (a q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - a * q ^ k)

/-- Convergence of the analytic q-Pochhammer product on the open unit disc `‖q‖ < 1`. -/
theorem multipliable_qPochhammerInfC (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun k : ℕ ↦ (1 : ℂ) - a * q ^ k := by
  simp_rw [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  have hs : Summable fun k : ℕ ↦ ‖a‖ * ‖q‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  refine Summable.of_norm ?_
  simpa [norm_neg, norm_mul, norm_pow] using hs

/-- Link between `qPochhammerInfC q q` and Mathlib's `eulerFunction q` for `‖q‖ < 1`. -/
theorem eulerFunction_eq_qPochhammerInfC {q : ℂ} (hq : ‖q‖ < 1) :
    eulerFunction q = qPochhammerInfC q q := by
  rw [eulerFunction_eq_tprod hq, qPochhammerInfC]
  congr 1
  ext k
  rw [pow_succ']

/-- Formal-to-analytic bridge: evaluating the formal power series `eulerProd ℂ` at any
`q : ℂ` with `‖q‖ < 1` sums to `eulerFunction q`. -/
theorem hasSum_eulerProd_eulerFunction {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (eulerProd ℂ).coeff n * q ^ n) (eulerFunction q) := by
  rw [eulerProd_eq_pentagonalSeries]
  exact hasSum_eulerFunction_pentagonalSeries hq

/-- Bridge from Mathlib's `ModularForm.eta` on the upper half-plane to `eulerFunction` and
`qPochhammerInfC`. -/
theorem dedekindEta_eq_qParam_mul_eulerFunction (z : UpperHalfPlane) :
    ModularForm.eta z = Function.Periodic.qParam 24 z * eulerFunction (Function.Periodic.qParam 1 z) := by
  have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 z
  rw [ModularForm.eta, eulerFunction_eq_tprod hq]

theorem dedekindEta_eq_qParam_mul_qPochhammerInfC (z : UpperHalfPlane) :
    ModularForm.eta z =
      Function.Periodic.qParam 24 z *
        qPochhammerInfC (Function.Periodic.qParam 1 z) (Function.Periodic.qParam 1 z) := by
  have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 z
  rw [dedekindEta_eq_qParam_mul_eulerFunction, eulerFunction_eq_qPochhammerInfC hq]

end AnalyticComplex

end LostNotebook
