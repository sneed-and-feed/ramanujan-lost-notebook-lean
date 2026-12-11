/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HeineBailey

/-!
# Exact Low-Order Coefficient Calculus for Formal Power Series

This module provides a lightweight, purely kernel-verified low-order coefficient
calculus (`Low`, `Low2`, `Low3`) over any commutative ring `R`, designed for instant formal
disproofs of manuscript slips in Ramanujan's Lost Notebook (Wave 3+).

## Main definitions
* `LostNotebook.Core.LowCoeff.Low f c₀ c₁`: records `f.coeff 0 = c₀ ∧ f.coeff 1 = c₁`.
* `LostNotebook.Core.LowCoeff.Low2 f c₀ c₁ c₂`: records `coeff 0, 1, 2`.
* `LostNotebook.Core.LowCoeff.Low3 f c₀ c₁ c₂ c₃`: records `coeff 0, 1, 2, 3`.

## Main results
* Exact ring & unit-inverse propagation: `Low.add`, `Low.sub`, `Low.neg`, `Low.mul`, `Low.sq`,
  `low_invOfUnit`, `low_expand`, `low_negSubst`, `low_qPochhammer`, `low_qPochhammerInf`,
  `low_psSum` (plus `Low2` and `Low3` counterparts).
* Canonical evaluations for Core series: `low_eulerProd`, `low_eulerProdPow`, `low_ramanujanPhi`,
  `low_ramanujanPsi`, `low_ramanujanChi`, `low_rogersG`, `low_rogersH`, `low_partitionGenFun`
  (plus `Low2` and `Low3` evaluations).
* One-line inequality helpers: `ne_of_low_coeff_zero_ne`, `ne_of_low_coeff_one_ne`,
  `ne_of_low2_coeff_two_ne`, `ne_of_low3_coeff_three_ne`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.Core.LowCoeff

open LostNotebook

variable {R : Type*} [CommRing R]

/-! ### Section 1: Exact Antidiagonal Coefficient Formulas (`coeff 0 .. 3`) -/

section AntidiagonalCoeffs

theorem coeff_zero_mul (f g : R⟦X⟧) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [PowerSeries.coeff_mul]

theorem coeff_one_mul (f g : R⟦X⟧) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

theorem coeff_two_mul (f g : R⟦X⟧) :
    (f * g).coeff 2 =
      f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ring

theorem coeff_three_mul (f g : R⟦X⟧) :
    (f * g).coeff 3 =
      f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
        f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ring

end AntidiagonalCoeffs

/-! ### Section 2: Degree-1 Low-Order Calculus (`Low f c₀ c₁`) -/

section LowDegree1

/-- `Low f a b` records `f.coeff 0 = a` and `f.coeff 1 = b`. -/
def Low (f : R⟦X⟧) (a b : R) : Prop :=
  f.coeff 0 = a ∧ f.coeff 1 = b

theorem Low.coeff_zero {f : R⟦X⟧} {a b : R} (hf : Low f a b) : f.coeff 0 = a := hf.1

theorem Low.coeff_one {f : R⟦X⟧} {a b : R} (hf : Low f a b) : f.coeff 1 = b := hf.2

theorem Low.constantCoeff {f : R⟦X⟧} {a b : R} (hf : Low f a b) : f.constantCoeff = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf.1

theorem Low.congr {f : R⟦X⟧} {a b a' b' : R} (hf : Low f a b) (ha : a = a') (hb : b = b') :
    Low f a' b' :=
  ⟨hf.1.trans ha, hf.2.trans hb⟩

theorem low_zero : Low (0 : R⟦X⟧) 0 0 := ⟨by simp, by simp⟩

theorem low_one : Low (1 : R⟦X⟧) 1 0 := ⟨by simp, by simp [PowerSeries.coeff_one]⟩

theorem low_C (c : R) : Low (PowerSeries.C c) c 0 :=
  ⟨by simp, by simp⟩

theorem low_X : Low (X : R⟦X⟧) 0 1 := ⟨by simp, by simp⟩

theorem low_X_pow {k : ℕ} (hk : 2 ≤ k) : Low ((X : R⟦X⟧) ^ k) 0 0 :=
  ⟨by rw [PowerSeries.coeff_X_pow]; simp; omega,
   by rw [PowerSeries.coeff_X_pow]; simp; omega⟩

theorem Low.add {f g : R⟦X⟧} {a b c d : R} (hf : Low f a b) (hg : Low g c d) :
    Low (f + g) (a + c) (b + d) :=
  ⟨by rw [map_add, hf.1, hg.1], by rw [map_add, hf.2, hg.2]⟩

theorem Low.sub {f g : R⟦X⟧} {a b c d : R} (hf : Low f a b) (hg : Low g c d) :
    Low (f - g) (a - c) (b - d) :=
  ⟨by rw [map_sub, hf.1, hg.1], by rw [map_sub, hf.2, hg.2]⟩

theorem Low.neg {f : R⟦X⟧} {a b : R} (hf : Low f a b) : Low (-f) (-a) (-b) :=
  ⟨by rw [map_neg, hf.1], by rw [map_neg, hf.2]⟩

theorem Low.mul {f g : R⟦X⟧} {a b c d : R} (hf : Low f a b) (hg : Low g c d) :
    Low (f * g) (a * c) (a * d + b * c) :=
  ⟨by rw [coeff_zero_mul, hf.1, hg.1], by rw [coeff_one_mul, hf.1, hf.2, hg.1, hg.2]⟩

theorem Low.C_mul (c : R) {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    Low (PowerSeries.C c * f) (c * a) (c * b) :=
  ⟨by rw [PowerSeries.coeff_C_mul, hf.1], by rw [PowerSeries.coeff_C_mul, hf.2]⟩

theorem Low.X_mul {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    Low ((X : R⟦X⟧) * f) 0 a := by
  simpa using low_X.mul hf

theorem Low.sq {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    Low (f ^ 2) (a * a) (2 * a * b) := by
  rw [pow_two]
  exact (hf.mul hf).congr rfl (by ring)

theorem Low.pow {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    ∀ n : ℕ, Low (f ^ n) (a ^ n) ((n : R) * a ^ (n - 1) * b)
  | 0 => by simpa using low_one (R := R)
  | 1 => by simpa using hf
  | n + 2 => by
    rw [pow_succ]
    refine ((hf.pow (n + 1)).mul hf).congr (by ring) ?_
    simp only [show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega,
      Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Inverse of a unit series with `Low u 1 b` satisfies `Low (invOfUnit u 1) 1 (-b)`. -/
theorem low_invOfUnit {u : R⟦X⟧} {b : R} (hu : Low u 1 b) :
    Low (PowerSeries.invOfUnit u 1) 1 (-b) := by
  have h := mul_invOfUnit_of_eq_one hu.constantCoeff
  have h0 : (PowerSeries.invOfUnit u 1).coeff 0 = 1 := by
    have h' := congrArg (PowerSeries.coeff 0) h
    rw [coeff_zero_mul, hu.1, one_mul, PowerSeries.coeff_one, ite_eq_left rfl] at h'
    exact h'
  refine ⟨h0, ?_⟩
  have h' := congrArg (PowerSeries.coeff 1) h
  rw [coeff_one_mul, hu.1, hu.2, h0, one_mul, mul_one, PowerSeries.coeff_one,
    ite_eq_right one_ne_zero] at h'
  linear_combination h'

/-- Expanding a series by `p ≥ 2` kills its linear term. -/
theorem low_expand {p : ℕ} (hp : p ≠ 0) (hp1 : p ≠ 1) {f : R⟦X⟧} {a : R} (hf : f.coeff 0 = a) :
    Low (f.expand p hp) a 0 := by
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.coeff_expand]; simpa using hf
  · rw [PowerSeries.coeff_expand_of_not_dvd]
    intro h
    exact hp1 (Nat.dvd_one.mp h)

/-- Negating `q ↦ -q` negates the linear coefficient. -/
theorem low_negSubst {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    Low (negSubst R f) a (-b) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_negSubst, pow_zero, one_mul, hf.1]
  · rw [coeff_negSubst, pow_one, hf.2, neg_one_mul]

/-- Low-degree data of a finite q-Pochhammer symbol `(a; q)_n` (`n ≥ 1`, `a(0) = q(0) = 0`). -/
theorem low_qPochhammer {a q : R⟦X⟧} (ha : a.coeff 0 = 0) (hq : q.coeff 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    Low (qPochhammer a q n) 1 (-a.coeff 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [qPochhammer_one]
      have h := (low_one (R := R)).sub (show Low a 0 (a.coeff 1) from ⟨ha, rfl⟩)
      simpa using h
    · rw [qPochhammer_succ]
      have haqk : Low (a * q ^ (k + 1)) 0 0 := by
        rcases k with _ | k'
        · have := (show Low a 0 (a.coeff 1) from ⟨ha, rfl⟩).mul
            (show Low (q ^ 1) 0 (q.coeff 1) from by simpa using ⟨hq, rfl⟩)
          simpa using this
        · have hq0 : Low (q ^ (k' + 2)) 0 0 := by
            have hp := (show Low q 0 (q.coeff 1) from ⟨hq, rfl⟩).pow (k' + 2)
            rw [zero_pow (by omega), show k' + 2 - 1 = k' + 1 by omega, zero_pow (by omega),
              mul_zero, zero_mul] at hp
            exact hp
          have := (show Low a 0 (a.coeff 1) from ⟨ha, rfl⟩).mul hq0
          simpa using this
      have hfac : Low (1 - a * q ^ (k + 1)) 1 0 := by
        simpa using (low_one (R := R)).sub haqk
      have hprod := (ih (by omega)).mul hfac
      simpa using hprod

/-- Low-degree data of an infinite q-Pochhammer symbol `(a; q)_∞` with `a(0) = q(0) = 0`. -/
theorem low_qPochhammerInf {a q : R⟦X⟧} (ha : a.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    Low (qPochhammerInf a q) 1 (-a.coeff 1) := by
  have h1 := low_qPochhammer ha hq (n := 1) (by omega)
  have h2 := low_qPochhammer ha hq (n := 2) (by omega)
  refine ⟨?_, ?_⟩
  · rw [coeff_qPochhammerInf]; exact h1.1
  · rw [coeff_qPochhammerInf]; exact h2.2

/-- Low-degree data of `(c * X^k; q)_∞` when `k ≥ 2` and `q(0) = 0`. -/
theorem low_qPochhammerInf_C_mul_X_pow (c : R) {k : ℕ} (hk : 2 ≤ k) {q : R⟦X⟧}
    (hq : q.coeff 0 = 0) :
    Low (qPochhammerInf (PowerSeries.C c * (X : R⟦X⟧) ^ k) q) 1 0 := by
  have ha : Low (PowerSeries.C c * (X : R⟦X⟧) ^ k) 0 0 := by
    simpa using (low_X_pow (R := R) hk).C_mul c
  have h := low_qPochhammerInf ha.1 hq
  rw [ha.2, neg_zero] at h
  exact h

/-- Low-degree data of a formal infinite sum `psSum f`: only `f 0` and `f 1` contribute. -/
theorem low_psSum {f : ℕ → R⟦X⟧} {a₀ b₀ a₁ b₁ : R}
    (h0 : Low (f 0) a₀ b₀) (h1 : Low (f 1) a₁ b₁) :
    Low (psSum f) a₀ (b₀ + b₁) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_psSum, Finset.range_one, Finset.sum_singleton]; exact h0.1
  · rw [coeff_psSum, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      map_add, h0.2, h1.2]

/-- Instant disproof from differing degree-0 coefficients. -/
theorem ne_of_low_coeff_zero_ne {f g : R⟦X⟧} {a b c d : R}
    (hf : Low f a b) (hg : Low g c d) (hne : a ≠ c) : f ≠ g := by
  intro h
  exact hne (by rw [← hf.1, ← hg.1, h])

/-- Instant disproof from differing degree-1 coefficients. -/
theorem ne_of_low_coeff_one_ne {f g : R⟦X⟧} {a b c d : R}
    (hf : Low f a b) (hg : Low g c d) (hne : b ≠ d) : f ≠ g := by
  intro h
  exact hne (by rw [← hf.2, ← hg.2, h])

/-! #### Canonical Core series (`Low`) -/

variable (R)

theorem low_eulerProd : Low (eulerProd R) 1 (-1) := by
  simpa [eulerProd] using low_qPochhammerInf (low_X (R := R)).1 (low_X (R := R)).1

theorem low_eulerProdPow {k : ℕ} (hk : 2 ≤ k) : Low (eulerProdPow R k) 1 0 := by
  have hk' := low_X_pow (R := R) hk
  have h := low_qPochhammerInf hk'.1 hk'.1
  rw [hk'.2, neg_zero] at h
  exact h

theorem low_ramanujanPhi : Low (ramanujanPhi R) 1 2 := by
  refine ⟨by simp [coeff_ramanujanPhi], ?_⟩
  rw [coeff_ramanujanPhi, ite_eq_right one_ne_zero, ite_eq_left ⟨1, by ring⟩]

theorem low_ramanujanPsi : Low (ramanujanPsi R) 1 1 := by
  classical
  exact ⟨by rw [coeff_ramanujanPsi, ite_eq_left ⟨0, rfl⟩],
    by rw [coeff_ramanujanPsi, ite_eq_left ⟨1, rfl⟩]⟩

theorem low_ramanujanChi : Low (ramanujanChi R) 1 1 := by
  have hnx : Low (-(X : R⟦X⟧)) 0 (-1) := by simpa using (low_X (R := R)).neg
  have h := low_qPochhammerInf hnx.1 (low_X_pow (R := R) (k := 2) (by decide)).1
  rw [hnx.2, neg_neg] at h
  exact h

theorem low_rogersGDenom : Low (rogersGDenom R) 1 (-1) := by
  have h5 := (low_X_pow (R := R) (k := 5) (by decide)).1
  have h1 := low_qPochhammerInf (low_X (R := R)).1 h5
  have h4' := low_X_pow (R := R) (k := 4) (by decide)
  have h4 := low_qPochhammerInf h4'.1 h5
  rw [h4'.2, neg_zero] at h4
  simpa [rogersGDenom] using h1.mul h4

theorem low_rogersHDenom : Low (rogersHDenom R) 1 0 := by
  have h5 := (low_X_pow (R := R) (k := 5) (by decide)).1
  have h2' := low_X_pow (R := R) (k := 2) (by decide)
  have h3' := low_X_pow (R := R) (k := 3) (by decide)
  have h2 := low_qPochhammerInf h2'.1 h5
  have h3 := low_qPochhammerInf h3'.1 h5
  rw [h2'.2, neg_zero] at h2
  rw [h3'.2, neg_zero] at h3
  simpa [rogersHDenom] using h2.mul h3

theorem low_rogersG : Low (rogersG R) 1 1 := by
  simpa [rogersG] using low_invOfUnit (low_rogersGDenom R)

theorem low_rogersH : Low (rogersH R) 1 0 := by
  simpa [rogersH] using low_invOfUnit (low_rogersHDenom R)

theorem low_partitionGenFun : Low (partitionGenFun R) 1 1 := by
  rw [partitionGenFun_eq_invOfUnit]
  simpa using low_invOfUnit (low_eulerProd R)

end LowDegree1

/-! ### Section 3: Degree-2 Low-Order Calculus (`Low2 f c₀ c₁ c₂`) -/

section LowDegree2

/-- `Low2 f c₀ c₁ c₂` records `f.coeff 0 = c₀`, `f.coeff 1 = c₁`, and `f.coeff 2 = c₂`. -/
def Low2 (f : R⟦X⟧) (c₀ c₁ c₂ : R) : Prop :=
  f.coeff 0 = c₀ ∧ f.coeff 1 = c₁ ∧ f.coeff 2 = c₂

theorem Low2.toLow {f : R⟦X⟧} {c₀ c₁ c₂ : R} (hf : Low2 f c₀ c₁ c₂) : Low f c₀ c₁ :=
  ⟨hf.1, hf.2.1⟩

theorem Low2.congr {f : R⟦X⟧} {a b c a' b' c' : R} (hf : Low2 f a b c)
    (ha : a = a') (hb : b = b') (hc : c = c') : Low2 f a' b' c' :=
  ⟨hf.1.trans ha, hf.2.1.trans hb, hf.2.2.trans hc⟩

theorem low2_zero : Low2 (0 : R⟦X⟧) 0 0 0 := ⟨by simp, by simp, by simp⟩

theorem low2_one : Low2 (1 : R⟦X⟧) 1 0 0 :=
  ⟨by simp, by simp [PowerSeries.coeff_one], by simp [PowerSeries.coeff_one]⟩

theorem low2_C (c : R) : Low2 (PowerSeries.C c) c 0 0 :=
  ⟨by simp, by simp, by simp⟩

theorem low2_X : Low2 (X : R⟦X⟧) 0 1 0 := ⟨by simp, by simp, by simp [PowerSeries.coeff_X]⟩

theorem low2_X_sq : Low2 ((X : R⟦X⟧) ^ 2) 0 0 1 :=
  ⟨by rw [PowerSeries.coeff_X_pow]; simp,
   by rw [PowerSeries.coeff_X_pow]; simp,
   by rw [PowerSeries.coeff_X_pow]; simp⟩

theorem low2_X_pow {k : ℕ} (hk : 3 ≤ k) : Low2 ((X : R⟦X⟧) ^ k) 0 0 0 :=
  ⟨by rw [PowerSeries.coeff_X_pow]; simp; omega,
   by rw [PowerSeries.coeff_X_pow]; simp; omega,
   by rw [PowerSeries.coeff_X_pow]; simp; omega⟩

theorem Low2.add {f g : R⟦X⟧} {a₀ a₁ a₂ b₀ b₁ b₂ : R}
    (hf : Low2 f a₀ a₁ a₂) (hg : Low2 g b₀ b₁ b₂) :
    Low2 (f + g) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) :=
  ⟨by rw [map_add, hf.1, hg.1], by rw [map_add, hf.2.1, hg.2.1], by rw [map_add, hf.2.2, hg.2.2]⟩

theorem Low2.sub {f g : R⟦X⟧} {a₀ a₁ a₂ b₀ b₁ b₂ : R}
    (hf : Low2 f a₀ a₁ a₂) (hg : Low2 g b₀ b₁ b₂) :
    Low2 (f - g) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) :=
  ⟨by rw [map_sub, hf.1, hg.1], by rw [map_sub, hf.2.1, hg.2.1], by rw [map_sub, hf.2.2, hg.2.2]⟩

theorem Low2.neg {f : R⟦X⟧} {a₀ a₁ a₂ : R} (hf : Low2 f a₀ a₁ a₂) :
    Low2 (-f) (-a₀) (-a₁) (-a₂) :=
  ⟨by rw [map_neg, hf.1], by rw [map_neg, hf.2.1], by rw [map_neg, hf.2.2]⟩

theorem Low2.mul {f g : R⟦X⟧} {a₀ a₁ a₂ b₀ b₁ b₂ : R}
    (hf : Low2 f a₀ a₁ a₂) (hg : Low2 g b₀ b₁ b₂) :
    Low2 (f * g) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) :=
  ⟨by rw [coeff_zero_mul, hf.1, hg.1],
   by rw [coeff_one_mul, hf.1, hf.2.1, hg.1, hg.2.1],
   by rw [coeff_two_mul, hf.1, hf.2.1, hf.2.2, hg.1, hg.2.1, hg.2.2]⟩

theorem Low2.C_mul (c : R) {f : R⟦X⟧} {a₀ a₁ a₂ : R} (hf : Low2 f a₀ a₁ a₂) :
    Low2 (PowerSeries.C c * f) (c * a₀) (c * a₁) (c * a₂) :=
  ⟨by rw [PowerSeries.coeff_C_mul, hf.1],
   by rw [PowerSeries.coeff_C_mul, hf.2.1],
   by rw [PowerSeries.coeff_C_mul, hf.2.2]⟩

theorem Low2.X_mul {f : R⟦X⟧} {a₀ a₁ a₂ : R} (hf : Low2 f a₀ a₁ a₂) :
    Low2 ((X : R⟦X⟧) * f) 0 a₀ a₁ := by
  simpa using low2_X.mul hf

theorem Low2.sq {f : R⟦X⟧} {a₀ a₁ a₂ : R} (hf : Low2 f a₀ a₁ a₂) :
    Low2 (f ^ 2) (a₀ * a₀) (2 * a₀ * a₁) (2 * a₀ * a₂ + a₁ * a₁) := by
  rw [pow_two]
  exact (hf.mul hf).congr rfl (by ring) (by ring)

theorem low2_invOfUnit {u : R⟦X⟧} {b c : R} (hu : Low2 u 1 b c) :
    Low2 (PowerSeries.invOfUnit u 1) 1 (-b) (b * b - c) := by
  have h1 := low_invOfUnit hu.toLow
  refine ⟨h1.1, h1.2, ?_⟩
  have h := congrArg (PowerSeries.coeff 2) (mul_invOfUnit_of_eq_one hu.toLow.constantCoeff)
  rw [coeff_two_mul, hu.1, hu.2.1, hu.2.2, h1.1, h1.2, one_mul, mul_one,
    PowerSeries.coeff_one, ite_eq_right (by decide : (2 : ℕ) ≠ 0)] at h
  linear_combination h

theorem low2_negSubst {f : R⟦X⟧} {a₀ a₁ a₂ : R} (hf : Low2 f a₀ a₁ a₂) :
    Low2 (negSubst R f) a₀ (-a₁) a₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_negSubst, pow_zero, one_mul, hf.1]
  · rw [coeff_negSubst, pow_one, hf.2.1, neg_one_mul]
  · rw [coeff_negSubst, show (-1 : R) ^ 2 = 1 by ring, one_mul, hf.2.2]

theorem low2_expand_two {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    Low2 (f.expand 2 (by decide)) a 0 b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_expand]; simpa using hf.1
  · rw [PowerSeries.coeff_expand_of_not_dvd]; decide
  · have h2 := PowerSeries.coeff_expand_mul 2 (by decide) f 1
    simpa [hf.2] using h2

theorem low2_expand_ge_three {p : ℕ} (hp : 3 ≤ p) {f : R⟦X⟧} {a : R} (hf : f.coeff 0 = a) :
    Low2 (f.expand p (by omega)) a 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_expand]; simpa using hf
  · rw [PowerSeries.coeff_expand_of_not_dvd]; intro h; have := Nat.le_of_dvd (by decide) h; omega
  · rw [PowerSeries.coeff_expand_of_not_dvd]; intro h; have := Nat.le_of_dvd (by decide) h; omega

/-- Exact degree-2 data of `(a; q)_∞` when `a(0) = q(0) = 0`. -/
theorem low2_qPochhammerInf {a q : R⟦X⟧} {a₁ a₂ q₁ : R}
    (ha : Low2 a 0 a₁ a₂) (hq : Low q 0 q₁) :
    Low2 (qPochhammerInf a q) 1 (-a₁) (-(a₂ + a₁ * q₁)) := by
  have h1 := low_qPochhammerInf ha.1 hq.1
  rw [ha.2.1] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  rw [coeff_qPochhammerInf, show (2 : ℕ) + 1 = 3 by rfl,
    qPochhammer_succ, qPochhammer_succ, qPochhammer_one, pow_one]
  have hq2 : Low2 (q ^ 2) 0 0 (q₁ * q₁) := by
    rw [pow_two]
    exact ⟨by rw [coeff_zero_mul, hq.1, mul_zero],
      by rw [coeff_one_mul, hq.1, hq.2, zero_mul, mul_zero, add_zero],
      by rw [coeff_two_mul, hq.1, hq.2, zero_mul, mul_zero, zero_add, add_zero]⟩
  have haq : Low2 (a * q) 0 0 (a₁ * q₁) := by
    refine ⟨by rw [coeff_zero_mul, ha.1, zero_mul],
      by rw [coeff_one_mul, ha.1, hq.1, zero_mul, mul_zero, add_zero],
      by rw [coeff_two_mul, ha.1, ha.2.1, hq.1, hq.2]; ring⟩
  have haq2 : Low2 (a * q ^ 2) 0 0 0 := (ha.mul hq2).congr (by ring) (by ring) (by ring)
  have hf1 : Low2 (1 - a) 1 (-a₁) (-a₂) := (low2_one.sub ha).congr (by ring) (by ring) (by ring)
  have hf2 : Low2 (1 - a * q) 1 0 (-(a₁ * q₁)) :=
    (low2_one.sub haq).congr (by ring) (by ring) (by ring)
  have hf3 : Low2 (1 - a * q ^ 2) 1 0 0 :=
    (low2_one.sub haq2).congr (by ring) (by ring) (by ring)
  rw [((hf1.mul hf2).mul hf3).2.2]
  ring

/-- Instant disproof from differing degree-2 coefficients. -/
theorem ne_of_low2_coeff_two_ne {f g : R⟦X⟧} {a₀ a₁ a₂ b₀ b₁ b₂ : R}
    (hf : Low2 f a₀ a₁ a₂) (hg : Low2 g b₀ b₁ b₂) (hne : a₂ ≠ b₂) : f ≠ g := by
  intro h
  exact hne (by rw [← hf.2.2, ← hg.2.2, h])

/-! #### Canonical Core series (`Low2`) -/

variable (R)

theorem low2_eulerProd : Low2 (eulerProd R) 1 (-1) (-1) := by
  have h := low2_qPochhammerInf (low2_X (R := R)) (low_X (R := R))
  exact h.congr rfl rfl (by ring)

theorem low2_ramanujanPhi : Low2 (ramanujanPhi R) 1 2 0 := by
  refine ⟨(low_ramanujanPhi R).1, (low_ramanujanPhi R).2, ?_⟩
  rw [coeff_ramanujanPhi, ite_eq_right (by decide), ite_eq_right]
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k <;> nlinarith

theorem low2_ramanujanPsi : Low2 (ramanujanPsi R) 1 1 0 := by
  classical
  refine ⟨(low_ramanujanPsi R).1, (low_ramanujanPsi R).2, ?_⟩
  rw [coeff_ramanujanPsi, ite_eq_right]
  rintro ⟨k, hk⟩
  have h2 := two_mul_triNat k
  rw [hk] at h2
  rcases k with _ | _ | k <;> nlinarith

theorem low2_ramanujanChi : Low2 (ramanujanChi R) 1 1 0 := by
  have hnx : Low2 (-(X : R⟦X⟧)) 0 (-1) 0 :=
    (low2_X (R := R)).neg.congr neg_zero rfl neg_zero
  have h := low2_qPochhammerInf hnx (low_X_pow (R := R) (k := 2) (by decide))
  exact h.congr rfl (by ring) (by ring)

theorem low2_rogersGDenom : Low2 (rogersGDenom R) 1 (-1) 0 := by
  have h5 := low_X_pow (R := R) (k := 5) (by decide)
  have h1 := low2_qPochhammerInf (low2_X (R := R)) h5
  have h4 := low2_qPochhammerInf (low2_X_pow (R := R) (k := 4) (by decide)) h5
  exact (h1.mul h4).congr (by ring) (by ring) (by ring)

theorem low2_rogersHDenom : Low2 (rogersHDenom R) 1 0 (-1) := by
  have h5 := low_X_pow (R := R) (k := 5) (by decide)
  have h2 := low2_qPochhammerInf (low2_X_sq (R := R)) h5
  have h3 := low2_qPochhammerInf (low2_X_pow (R := R) (k := 3) (by decide)) h5
  exact (h2.mul h3).congr (by ring) (by ring) (by ring)

theorem low2_rogersG : Low2 (rogersG R) 1 1 1 := by
  exact (low2_invOfUnit (low2_rogersGDenom R)).congr rfl (by ring) (by ring)

theorem low2_rogersH : Low2 (rogersH R) 1 0 1 := by
  exact (low2_invOfUnit (low2_rogersHDenom R)).congr rfl (by ring) (by ring)

theorem low2_partitionGenFun : Low2 (partitionGenFun R) 1 1 2 := by
  rw [partitionGenFun_eq_invOfUnit]
  exact (low2_invOfUnit (low2_eulerProd R)).congr rfl (by ring) (by ring)

end LowDegree2

/-! ### Section 4: Degree-3 Low-Order Calculus (`Low3 f c₀ c₁ c₂ c₃`) -/

section LowDegree3

/-- `Low3 f c₀ c₁ c₂ c₃` records `f.coeff 0 .. 3`. -/
def Low3 (f : R⟦X⟧) (c₀ c₁ c₂ c₃ : R) : Prop :=
  f.coeff 0 = c₀ ∧ f.coeff 1 = c₁ ∧ f.coeff 2 = c₂ ∧ f.coeff 3 = c₃

theorem Low3.toLow2 {f : R⟦X⟧} {c₀ c₁ c₂ c₃ : R} (hf : Low3 f c₀ c₁ c₂ c₃) :
    Low2 f c₀ c₁ c₂ :=
  ⟨hf.1, hf.2.1, hf.2.2.1⟩

theorem Low3.toLow {f : R⟦X⟧} {c₀ c₁ c₂ c₃ : R} (hf : Low3 f c₀ c₁ c₂ c₃) :
    Low f c₀ c₁ :=
  ⟨hf.1, hf.2.1⟩

theorem Low3.congr {f : R⟦X⟧} {a b c d a' b' c' d' : R} (hf : Low3 f a b c d)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : Low3 f a' b' c' d' :=
  ⟨hf.1.trans ha, hf.2.1.trans hb, hf.2.2.1.trans hc, hf.2.2.2.trans hd⟩

theorem low3_zero : Low3 (0 : R⟦X⟧) 0 0 0 0 := ⟨by simp, by simp, by simp, by simp⟩

theorem low3_one : Low3 (1 : R⟦X⟧) 1 0 0 0 :=
  ⟨by simp, by simp [PowerSeries.coeff_one], by simp [PowerSeries.coeff_one],
   by simp [PowerSeries.coeff_one]⟩

theorem low3_C (c : R) : Low3 (PowerSeries.C c) c 0 0 0 :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem low3_X : Low3 (X : R⟦X⟧) 0 1 0 0 :=
  ⟨by simp, by simp, by simp [PowerSeries.coeff_X], by simp [PowerSeries.coeff_X]⟩

theorem low3_X_pow {k : ℕ} (hk : 4 ≤ k) : Low3 ((X : R⟦X⟧) ^ k) 0 0 0 0 :=
  ⟨by rw [PowerSeries.coeff_X_pow]; simp; omega,
   by rw [PowerSeries.coeff_X_pow]; simp; omega,
   by rw [PowerSeries.coeff_X_pow]; simp; omega,
   by rw [PowerSeries.coeff_X_pow]; simp; omega⟩

theorem Low3.add {f g : R⟦X⟧} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R}
    (hf : Low3 f a₀ a₁ a₂ a₃) (hg : Low3 g b₀ b₁ b₂ b₃) :
    Low3 (f + g) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) :=
  ⟨by rw [map_add, hf.1, hg.1], by rw [map_add, hf.2.1, hg.2.1],
   by rw [map_add, hf.2.2.1, hg.2.2.1], by rw [map_add, hf.2.2.2, hg.2.2.2]⟩

theorem Low3.sub {f g : R⟦X⟧} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R}
    (hf : Low3 f a₀ a₁ a₂ a₃) (hg : Low3 g b₀ b₁ b₂ b₃) :
    Low3 (f - g) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) :=
  ⟨by rw [map_sub, hf.1, hg.1], by rw [map_sub, hf.2.1, hg.2.1],
   by rw [map_sub, hf.2.2.1, hg.2.2.1], by rw [map_sub, hf.2.2.2, hg.2.2.2]⟩

theorem Low3.neg {f : R⟦X⟧} {a₀ a₁ a₂ a₃ : R} (hf : Low3 f a₀ a₁ a₂ a₃) :
    Low3 (-f) (-a₀) (-a₁) (-a₂) (-a₃) :=
  ⟨by rw [map_neg, hf.1], by rw [map_neg, hf.2.1],
   by rw [map_neg, hf.2.2.1], by rw [map_neg, hf.2.2.2]⟩

theorem Low3.mul {f g : R⟦X⟧} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R}
    (hf : Low3 f a₀ a₁ a₂ a₃) (hg : Low3 g b₀ b₁ b₂ b₃) :
    Low3 (f * g) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀)
      (a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀) :=
  ⟨by rw [coeff_zero_mul, hf.1, hg.1],
   by rw [coeff_one_mul, hf.1, hf.2.1, hg.1, hg.2.1],
   by rw [coeff_two_mul, hf.1, hf.2.1, hf.2.2.1, hg.1, hg.2.1, hg.2.2.1],
   by rw [coeff_three_mul, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]⟩

theorem Low3.X_mul {f : R⟦X⟧} {a₀ a₁ a₂ a₃ : R} (hf : Low3 f a₀ a₁ a₂ a₃) :
    Low3 ((X : R⟦X⟧) * f) 0 a₀ a₁ a₂ := by
  simpa using low3_X.mul hf

theorem low3_invOfUnit {u : R⟦X⟧} {b c d : R} (hu : Low3 u 1 b c d) :
    Low3 (PowerSeries.invOfUnit u 1) 1 (-b) (b * b - c) (-b * b * b + 2 * b * c - d) := by
  have h2 := low2_invOfUnit hu.toLow2
  refine ⟨h2.1, h2.2.1, h2.2.2, ?_⟩
  have h := congrArg (PowerSeries.coeff 3) (mul_invOfUnit_of_eq_one hu.toLow.constantCoeff)
  rw [coeff_three_mul, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, h2.1, h2.2.1, h2.2.2, one_mul, mul_one,
    PowerSeries.coeff_one, ite_eq_right (by decide : (3 : ℕ) ≠ 0)] at h
  linear_combination h

theorem low3_negSubst {f : R⟦X⟧} {a₀ a₁ a₂ a₃ : R} (hf : Low3 f a₀ a₁ a₂ a₃) :
    Low3 (negSubst R f) a₀ (-a₁) a₂ (-a₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_negSubst, pow_zero, one_mul, hf.1]
  · rw [coeff_negSubst, pow_one, hf.2.1, neg_one_mul]
  · rw [coeff_negSubst, show (-1 : R) ^ 2 = 1 by ring, one_mul, hf.2.2.1]
  · rw [coeff_negSubst, show (-1 : R) ^ 3 = -1 by ring, hf.2.2.2, neg_one_mul]

theorem low3_expand_two {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    Low3 (f.expand 2 (by decide)) a 0 b 0 := by
  have h2 := low2_expand_two hf
  refine ⟨h2.1, h2.2.1, h2.2.2, ?_⟩
  rw [PowerSeries.coeff_expand_of_not_dvd]; decide

theorem low3_expand_three {f : R⟦X⟧} {a b : R} (hf : Low f a b) :
    Low3 (f.expand 3 (by decide)) a 0 0 b := by
  have h2 := low2_expand_ge_three (p := 3) (by decide) hf.1
  refine ⟨h2.1, h2.2.1, h2.2.2, ?_⟩
  have h3 := PowerSeries.coeff_expand_mul 3 (by decide) f 1
  simpa [hf.2] using h3

theorem low3_expand_ge_four {p : ℕ} (hp : 4 ≤ p) {f : R⟦X⟧} {a : R} (hf : f.coeff 0 = a) :
    Low3 (f.expand p (by omega)) a 0 0 0 := by
  have h2 := low2_expand_ge_three (p := p) (by omega) hf
  refine ⟨h2.1, h2.2.1, h2.2.2, ?_⟩
  rw [PowerSeries.coeff_expand_of_not_dvd]; intro h; have := Nat.le_of_dvd (by decide) h; omega

/-- Exact degree-3 data of `(a; q)_∞` when `a(0) = q(0) = 0`. -/
theorem low3_qPochhammerInf {a q : R⟦X⟧} {a₁ a₂ a₃ q₁ q₂ : R}
    (ha : Low3 a 0 a₁ a₂ a₃) (hq : Low2 q 0 q₁ q₂) :
    Low3 (qPochhammerInf a q) 1 (-a₁) (-(a₂ + a₁ * q₁))
      (-(a₃ + a₂ * q₁ + a₁ * q₂) + a₁ * a₁ * q₁ - a₁ * q₁ * q₁) := by
  have h2 := low2_qPochhammerInf ha.toLow2 hq.toLow
  refine ⟨h2.1, h2.2.1, h2.2.2, ?_⟩
  rw [coeff_qPochhammerInf, show (3 : ℕ) + 1 = 4 by rfl,
    qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, qPochhammer_one, pow_one]
  have hq' : Low3 q 0 q₁ q₂ (q.coeff 3) := ⟨hq.1, hq.2.1, hq.2.2, rfl⟩
  have hq2 : Low3 (q ^ 2) 0 0 (q₁ * q₁) (2 * q₁ * q₂) := by
    rw [pow_two]; exact (hq'.mul hq').congr (by ring) (by ring) (by ring) (by ring)
  have hq3 : Low3 (q ^ 3) 0 0 0 (q₁ * q₁ * q₁) := by
    rw [pow_succ]; exact (hq2.mul hq').congr (by ring) (by ring) (by ring) (by ring)
  have haq : Low3 (a * q) 0 0 (a₁ * q₁) (a₁ * q₂ + a₂ * q₁) :=
    (ha.mul hq').congr (by ring) (by ring) (by ring) (by ring)
  have haq2 : Low3 (a * q ^ 2) 0 0 0 (a₁ * q₁ * q₁) :=
    (ha.mul hq2).congr (by ring) (by ring) (by ring) (by ring)
  have haq3 : Low3 (a * q ^ 3) 0 0 0 0 :=
    (ha.mul hq3).congr (by ring) (by ring) (by ring) (by ring)
  have hf1 : Low3 (1 - a) 1 (-a₁) (-a₂) (-a₃) :=
    (low3_one.sub ha).congr (by ring) (by ring) (by ring) (by ring)
  have hf2 : Low3 (1 - a * q) 1 0 (-(a₁ * q₁)) (-(a₁ * q₂ + a₂ * q₁)) :=
    (low3_one.sub haq).congr (by ring) (by ring) (by ring) (by ring)
  have hf3 : Low3 (1 - a * q ^ 2) 1 0 0 (-(a₁ * q₁ * q₁)) :=
    (low3_one.sub haq2).congr (by ring) (by ring) (by ring) (by ring)
  have hf4 : Low3 (1 - a * q ^ 3) 1 0 0 0 :=
    (low3_one.sub haq3).congr (by ring) (by ring) (by ring) (by ring)
  rw [(((hf1.mul hf2).mul hf3).mul hf4).2.2.2]
  ring

/-- Instant disproof from differing degree-3 coefficients. -/
theorem ne_of_low3_coeff_three_ne {f g : R⟦X⟧} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R}
    (hf : Low3 f a₀ a₁ a₂ a₃) (hg : Low3 g b₀ b₁ b₂ b₃) (hne : a₃ ≠ b₃) : f ≠ g := by
  intro h
  exact hne (by rw [← hf.2.2.2, ← hg.2.2.2, h])

/-! #### Canonical Core series (`Low3`) -/

variable (R)

theorem low3_eulerProd : Low3 (eulerProd R) 1 (-1) (-1) 0 := by
  have h := low3_qPochhammerInf (low3_X (R := R)) (low2_X (R := R))
  exact h.congr rfl rfl (by ring) (by ring)

theorem low3_ramanujanPhi : Low3 (ramanujanPhi R) 1 2 0 0 := by
  refine ⟨(low2_ramanujanPhi R).1, (low2_ramanujanPhi R).2.1, (low2_ramanujanPhi R).2.2, ?_⟩
  rw [coeff_ramanujanPhi, ite_eq_right (by decide), ite_eq_right]
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k <;> nlinarith

theorem low3_ramanujanPsi : Low3 (ramanujanPsi R) 1 1 0 1 := by
  classical
  exact ⟨(low2_ramanujanPsi R).1, (low2_ramanujanPsi R).2.1, (low2_ramanujanPsi R).2.2,
    by rw [coeff_ramanujanPsi, ite_eq_left ⟨2, rfl⟩]⟩

theorem low3_rogersGDenom : Low3 (rogersGDenom R) 1 (-1) 0 0 := by
  have h5 := low2_X_pow (R := R) (k := 5) (by decide)
  have h1 := low3_qPochhammerInf (low3_X (R := R)) h5
  have h4 := low3_qPochhammerInf (low3_X_pow (R := R) (k := 4) (by decide)) h5
  exact (h1.mul h4).congr (by ring) (by ring) (by ring) (by ring)

theorem low3_rogersHDenom : Low3 (rogersHDenom R) 1 0 (-1) (-1) := by
  have h5 := low2_X_pow (R := R) (k := 5) (by decide)
  have h2X : Low3 ((X : R⟦X⟧) ^ 2) 0 0 1 0 :=
    ⟨by rw [PowerSeries.coeff_X_pow]; simp, by rw [PowerSeries.coeff_X_pow]; simp,
     by rw [PowerSeries.coeff_X_pow]; simp, by rw [PowerSeries.coeff_X_pow]; simp⟩
  have h3X : Low3 ((X : R⟦X⟧) ^ 3) 0 0 0 1 :=
    ⟨by rw [PowerSeries.coeff_X_pow]; simp, by rw [PowerSeries.coeff_X_pow]; simp,
     by rw [PowerSeries.coeff_X_pow]; simp, by rw [PowerSeries.coeff_X_pow]; simp⟩
  have h2 := low3_qPochhammerInf h2X h5
  have h3 := low3_qPochhammerInf h3X h5
  exact (h2.mul h3).congr (by ring) (by ring) (by ring) (by ring)

theorem low3_rogersG : Low3 (rogersG R) 1 1 1 1 := by
  exact (low3_invOfUnit (low3_rogersGDenom R)).congr rfl (by ring) (by ring) (by ring)

theorem low3_rogersH : Low3 (rogersH R) 1 0 1 1 := by
  exact (low3_invOfUnit (low3_rogersHDenom R)).congr rfl (by ring) (by ring) (by ring)

theorem low3_partitionGenFun : Low3 (partitionGenFun R) 1 1 2 3 := by
  rw [partitionGenFun_eq_invOfUnit]
  exact (low3_invOfUnit (low3_eulerProd R)).congr rfl (by ring) (by ring) (by ring)

end LowDegree3

end LostNotebook.Core.LowCoeff
