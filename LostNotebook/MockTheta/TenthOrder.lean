/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder
public import LostNotebook.Core.HeckeReduction

/-!
# Tenth-Order Mock Theta Functions (Lost Notebook p. 9)

## Main results
* `LostNotebook.MockTheta.TenthOrder.LN_p009_mt10_03_slip_coeff`,
  `LostNotebook.MockTheta.TenthOrder.LN_p009_mt10_03_slip`: formal **disproof** of Ramanujan's
  manuscript slip in identity (3) on Lost Notebook p. 9 (`+` written for `-`), via the exact
  discrepancy `(LHS - RHS).coeff 1 = -2`.
* Hecke-sum 2-, 3-, and 4-dissection theorems: `dissect_two_one_LN_p009_mt10_05`,
  `dissect_two_one_LN_p009_mt10_06`, `X_mul_dissect_three_one_phiNeg_mul_phi10`,
  `dissect_three_two_phiNeg_mul_psi10`, `X_mul_dissect_three_two_psi_mul_X10`,
  `dissect_three_one_psi_mul_chi10`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.TenthOrder

open LostNotebook LostNotebook.MockTheta.SixthOrder

/-! ### Low-degree (`coeff 0`, `coeff 1`) calculus -/

section LowDegree

variable {R : Type*} [CommRing R]

/-- `Low f a b` records `f.coeff 0 = a` and `f.coeff 1 = b`. -/
def Low (f : R⟦X⟧) (a b : R) : Prop := f.coeff 0 = a ∧ f.coeff 1 = b

theorem coeff_one_mul (f g : R⟦X⟧) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

theorem coeff_zero_mul' (f g : R⟦X⟧) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [PowerSeries.coeff_mul]

theorem Low.mul {f g : R⟦X⟧} {a b c d : R} (hf : Low f a b) (hg : Low g c d) :
    Low (f * g) (a * c) (a * d + b * c) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_zero_mul', hf.1, hg.1]
  · rw [coeff_one_mul, hf.1, hf.2, hg.1, hg.2]

theorem Low.add {f g : R⟦X⟧} {a b c d : R} (hf : Low f a b) (hg : Low g c d) :
    Low (f + g) (a + c) (b + d) :=
  ⟨by rw [map_add, hf.1, hg.1], by rw [map_add, hf.2, hg.2]⟩

theorem Low.sub {f g : R⟦X⟧} {a b c d : R} (hf : Low f a b) (hg : Low g c d) :
    Low (f - g) (a - c) (b - d) :=
  ⟨by rw [map_sub, hf.1, hg.1], by rw [map_sub, hf.2, hg.2]⟩

theorem low_one : Low (1 : R⟦X⟧) 1 0 := ⟨by simp, by simp [PowerSeries.coeff_one]⟩

theorem low_X_pow {k : ℕ} (hk : 2 ≤ k) : Low ((X : R⟦X⟧) ^ k) 0 0 :=
  ⟨by rw [PowerSeries.coeff_X_pow]; simp; omega,
   by rw [PowerSeries.coeff_X_pow]; simp; omega⟩

theorem Low.neg {f : R⟦X⟧} {a b : R} (hf : Low f a b) : Low (-f) (-a) (-b) :=
  ⟨by rw [map_neg, hf.1], by rw [map_neg, hf.2]⟩

theorem low_invOfUnit {u : R⟦X⟧} {b : R} (hu : Low u 1 b) :
    Low (PowerSeries.invOfUnit u 1) 1 (-b) := by
  have hcc : u.constantCoeff = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hu.1
  have h := mul_invOfUnit_of_eq_one hcc
  have h0 : (PowerSeries.invOfUnit u 1).coeff 0 = 1 := by
    have := congrArg (PowerSeries.coeff 0) h
    rw [coeff_zero_mul', hu.1, one_mul, PowerSeries.coeff_one, ite_eq_left rfl] at this
    exact this
  refine ⟨h0, ?_⟩
  have := congrArg (PowerSeries.coeff 1) h
  rw [coeff_one_mul, hu.1, hu.2, h0, one_mul, mul_one, PowerSeries.coeff_one,
    ite_eq_right one_ne_zero] at this
  linear_combination this

theorem low_expand {p : ℕ} (hp : p ≠ 0) (hp1 : p ≠ 1) {f : R⟦X⟧} {a : R} (hf : f.coeff 0 = a) :
    Low (f.expand p hp) a 0 := by
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.coeff_expand]; simpa using hf
  · rw [PowerSeries.coeff_expand_of_not_dvd]
    intro h
    exact hp1 (Nat.dvd_one.mp h)

/-- Low-degree data of a formal infinite product `(a; q)_∞` with `a(0) = q(0) = 0`. -/
theorem low_qPochhammerInf {a q : R⟦X⟧} (ha : a.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    Low (qPochhammerInf a q) 1 (-a.coeff 1) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_qPochhammerInf, qPochhammer_one, map_sub, ha]; simp
  · rw [coeff_qPochhammerInf, qPochhammer_succ, qPochhammer_one, pow_one]
    have hl1 : Low (1 - a) 1 (-a.coeff 1) := by
      have := (low_one (R := R)).sub (show Low a 0 (a.coeff 1) from ⟨ha, rfl⟩)
      simpa using this
    have hl2 : Low (1 - a * q) 1 0 := by
      have haq : Low (a * q) 0 0 := by
        have := (show Low a 0 (a.coeff 1) from ⟨ha, rfl⟩).mul
          (show Low q 0 (q.coeff 1) from ⟨hq, rfl⟩)
        simpa using this
      simpa using (low_one (R := R)).sub haq
    rw [(hl1.mul hl2).2]; ring

end LowDegree

/-! ### Lost Notebook p. 9, identity (3): the manuscript slip -/

section Identity3

variable (R : Type*) [CommRing R]

/-- RHS of Lost Notebook p. 9 identity (3) under `q ↦ q³`:
`ψ(q) / ψ(q³) · f(-q¹², -q¹⁸) / (-q³; q³)_∞`. -/
noncomputable def mt10Id3RHS : R⟦X⟧ :=
  ramanujanPsi R * PowerSeries.invOfUnit ((ramanujanPsi R).expand 3 (by decide)) 1 *
    fTheta (-(X : R⟦X⟧) ^ 12) (-(X : R⟦X⟧) ^ 18) *
    PowerSeries.invOfUnit (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3)) 1

/-- LHS of Lost Notebook p. 9 identity (3) **exactly as written by Ramanujan** (under `q ↦ q³`):
`X(q⁹) + (ω χ(ω q) - ω² χ(ω² q)) / (ω - ω²)`. -/
noncomputable def mt10Id3SlipLHS : R⟦X⟧ :=
  (X10 R).expand 9 (by decide) + omegaDiff 1 (chi10 R)

/-- Corrected LHS of Lost Notebook p. 9 identity (3) (Choi 1999), under `q ↦ q³`:
`X(q⁹) - (ω χ(ω q) - ω² χ(ω² q)) / (ω - ω²)`. -/
noncomputable def mt10Id3CorrectedLHS : R⟦X⟧ :=
  (X10 R).expand 9 (by decide) - omegaDiff 1 (chi10 R)

theorem coeff_zero_X10 : (X10 R).coeff 0 = 1 := by
  simp [X10, coeff_psSum, invOfUnit_one_eq_one]

theorem low_chi10 : Low (chi10 R) 0 1 := by
  have hinv : ∀ u : R⟦X⟧, u.constantCoeff = 1 → (PowerSeries.invOfUnit u 1).coeff 0 = 1 :=
    fun u hu ↦ (low_invOfUnit (b := u.coeff 1)
      ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu], rfl⟩).1
  have hcc : (qPochhammer (-X : R⟦X⟧) X (2 * 0 + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) _
  refine ⟨?_, ?_⟩
  · simp [chi10, coeff_psSum]
  · rw [chi10, coeff_psSum, Finset.sum_range_succ, Finset.sum_range_one, map_add]
    have h1 : ((-1 : R⟦X⟧) ^ 1 * (X : R⟦X⟧) ^ ((1 + 1) * (1 + 1)) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * 1 + 1)) 1).coeff 1 = 0 := by
      rw [mul_comm ((-1 : R⟦X⟧) ^ 1), mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp
    rw [h1, add_zero, pow_zero, one_mul, show (0 + 1) * (0 + 1) = 1 by rfl, pow_one,
      PowerSeries.coeff_succ_X_mul, hinv _ hcc]

theorem low_ramanujanPsi : Low (ramanujanPsi R) 1 1 := by
  classical
  exact ⟨by rw [coeff_ramanujanPsi, ite_eq_left ⟨0, rfl⟩],
    by rw [coeff_ramanujanPsi, ite_eq_left ⟨1, rfl⟩]⟩

theorem low_mt10Id3RHS : Low (mt10Id3RHS R) 1 1 := by
  have hA : Low (PowerSeries.invOfUnit ((ramanujanPsi R).expand 3 (by decide)) 1) 1 0 := by
    simpa using low_invOfUnit (low_expand (by decide) (by decide) (low_ramanujanPsi R).1)
  have hab : (-(X : R⟦X⟧) ^ 12) * (-(X : R⟦X⟧) ^ 18) = X ^ 30 := by ring
  have hB : Low (fTheta (-(X : R⟦X⟧) ^ 12) (-(X : R⟦X⟧) ^ 18)) 1 0 := by
    rw [fTheta, hab, neg_neg, neg_neg]
    have h12 := low_X_pow (R := R) (k := 12) (by decide)
    have h18 := low_X_pow (R := R) (k := 18) (by decide)
    have h30 := low_X_pow (R := R) (k := 30) (by decide)
    have := ((low_qPochhammerInf h12.1 h30.1).mul (low_qPochhammerInf h18.1 h30.1)).mul
      (low_qPochhammerInf h30.1 h30.1)
    rw [h12.2, h18.2, h30.2] at this
    simpa using this
  have hC : Low (PowerSeries.invOfUnit (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3)) 1) 1 0 := by
    have h3 : Low (-(X : R⟦X⟧) ^ 3) 0 0 := by
      simpa using (low_X_pow (R := R) (k := 3) (by decide)).neg
    have := low_invOfUnit (low_qPochhammerInf h3.1 (low_X_pow (R := R) (k := 3) (by decide)).1)
    rw [h3.2] at this
    simpa using this
  have := (((low_ramanujanPsi R).mul hA).mul hB).mul hC
  simpa [mt10Id3RHS] using this

theorem low_omegaDiff_chi10 : Low (omegaDiff 1 (chi10 R)) 0 (-1) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_omegaDiff, (low_chi10 R).1, mul_zero]
  · rw [coeff_omegaDiff, (low_chi10 R).2, mul_one]
    simp [cubicSign]

theorem low_X10_expand : Low ((X10 R).expand 9 (by decide)) 1 0 :=
  low_expand (by decide) (by decide) (coeff_zero_X10 R)

/-- Catalog ID: LN_p009_mt10_03_slip

**Exact discrepancy of Ramanujan's manuscript slip** on Lost Notebook p. 9, identity (3)
(written under `q ↦ q³`):
$$X(q^9) + \frac{\omega\chi(\omega q) - \omega^2\chi(\omega^2 q)}{\omega - \omega^2}
  \;\overset{?}{=}\; \frac{\psi(q)}{\psi(q^3)} \cdot \frac{f(-q^{12}, -q^{18})}{(-q^3; q^3)_\infty}.$$
Both sides agree at `q⁰`, but at `q¹` the difference `LHS - RHS` has coefficient exactly `-2`
(over any commutative ring). -/
theorem LN_p009_mt10_03_slip_coeff :
    (mt10Id3SlipLHS R - mt10Id3RHS R).coeff 0 = 0 ∧
      (mt10Id3SlipLHS R - mt10Id3RHS R).coeff 1 = -2 := by
  have h := ((low_X10_expand R).add (low_omegaDiff_chi10 R)).sub (low_mt10Id3RHS R)
  refine ⟨?_, ?_⟩
  · rw [mt10Id3SlipLHS, h.1]; ring
  · rw [mt10Id3SlipLHS, h.2]; ring

/-- Catalog ID: LN_p009_mt10_03_slip

**Formal disproof of Ramanujan's manuscript slip** on Lost Notebook p. 9, identity (3):
the identity with `+` (as written in the manuscript) is false over any commutative ring in which
`2 ≠ 0` (e.g. `ℤ`, `ℚ`, `ℂ`). -/
theorem LN_p009_mt10_03_slip [NeZero (2 : R)] : mt10Id3SlipLHS R ≠ mt10Id3RHS R := by
  intro h
  have h2 := (LN_p009_mt10_03_slip_coeff R).2
  rw [h, sub_self, map_zero] at h2
  exact NeZero.ne (2 : R) (neg_eq_zero.mp h2.symm)

/-- The corrected identity (3) (with `-`, Choi 1999) passes the same low-degree test that the
manuscript version fails: `(LHS_corrected - RHS).coeff 0 = 0` and `(LHS_corrected - RHS).coeff 1 = 0`.
(This is a consistency check, not a proof of the corrected identity.) -/
theorem mt10Id3Corrected_low :
    (mt10Id3CorrectedLHS R - mt10Id3RHS R).coeff 0 = 0 ∧
      (mt10Id3CorrectedLHS R - mt10Id3RHS R).coeff 1 = 0 := by
  have h := ((low_X10_expand R).sub (low_omegaDiff_chi10 R)).sub (low_mt10Id3RHS R)
  refine ⟨?_, ?_⟩
  · rw [mt10Id3CorrectedLHS, h.1]; ring
  · rw [mt10Id3CorrectedLHS, h.2]; ring

/-- The manuscript LHS and the corrected LHS differ by exactly twice the `ω`-difference of `χ₁₀`. -/
theorem mt10Id3SlipLHS_sub_correctedLHS :
    mt10Id3SlipLHS R - mt10Id3CorrectedLHS R = 2 * omegaDiff 1 (chi10 R) := by
  rw [mt10Id3SlipLHS, mt10Id3CorrectedLHS]; ring

end Identity3

/-! ### Exact formal statements of the remaining 10th-order identities (deferred)

The algebraic 10th-order identities (1), (2), (3) [corrected], (4), (5), (6) of Lost Notebook p. 9
are recorded below as exact `Prop`s over any commutative ring (in the integral-exponent forms of
`catalog/pages/mock_theta.json`, i.e. under `q ↦ q³` for (1)–(4) and `q ↦ q²` for (5)–(6); powers
of `q` in non-unit denominators are cleared, unit denominators use `PowerSeries.invOfUnit`).

**All six algebraic identities are DEFERRED (no proof of the full identities in this file).**
Exact Hecke double-sum 2-, 3-, and 4-dissections (including complete odd-part vanishing for
`LN_p009_mt10_05` and `LN_p009_mt10_06`) are proved below using `LostNotebook.Core.HeckeReduction`;
closing the full identities (Choi 1999/2000) requires additional two-variable Hecke-to-theta
reduction machinery. Identities (7)–(8) (`LN_p009_mt10_07_mordell`, Mordell integrals) are
`TIER3_ISOLATED` and are not formalized. -/

section Statements

variable (R : Type*) [CommRing R]

/-- Deferred statement (ref: LN_p009_mt10_01).
Under `q ↦ q³`: `q² φ₁₀(q⁹) - (ψ₁₀(ωq) - ψ₁₀(ω²q))/(ω - ω²)
  = -q · φ(-q)/φ(-q³) · f(-q³, -q¹²)/(q³; q⁶)_∞`. -/
def LN_p009_mt10_01_statement : Prop :=
  X ^ 2 * (phi10 R).expand 9 (by decide) - omegaDiff 0 (psi10 R) =
    -(X * negSubst R (ramanujanPhi R) *
      PowerSeries.invOfUnit ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) 1 *
      fTheta (-(X : R⟦X⟧) ^ 3) (-(X : R⟦X⟧) ^ 12) *
      PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6)) 1)

/-- Deferred statement (ref: LN_p009_mt10_02).
Under `q ↦ q³`: `q⁻²ψ₁₀(q⁹) + (ωφ₁₀(ωq) - ω²φ₁₀(ω²q))/(ω - ω²)
  = φ(-q)/φ(-q³) · f(-q⁶, -q⁹)/(q³; q⁶)_∞`, cleared by `q²`. -/
def LN_p009_mt10_02_statement : Prop :=
  (psi10 R).expand 9 (by decide) + X ^ 2 * omegaDiff 1 (phi10 R) =
    X ^ 2 * (negSubst R (ramanujanPhi R) *
      PowerSeries.invOfUnit ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) 1 *
      fTheta (-(X : R⟦X⟧) ^ 6) (-(X : R⟦X⟧) ^ 9) *
      PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6)) 1)

/-- Deferred statement (ref: LN_p009_mt10_03_slip, corrected form, Choi 1999).
Under `q ↦ q³`: `X₁₀(q⁹) - (ωχ₁₀(ωq) - ω²χ₁₀(ω²q))/(ω - ω²)
  = ψ(q)/ψ(q³) · f(-q¹², -q¹⁸)/(-q³; q³)_∞`. -/
def LN_p009_mt10_03_corrected_statement : Prop :=
  mt10Id3CorrectedLHS R = mt10Id3RHS R

/-- Deferred statement (ref: LN_p009_mt10_04).
Under `q ↦ q³`: `χ₁₀(q⁹) + q² (X₁₀(ωq) - X₁₀(ω²q))/(ω - ω²)
  = -q³ · ψ(q)/ψ(q³) · f(-q⁶, -q²⁴)/(-q³; q³)_∞`. -/
def LN_p009_mt10_04_statement : Prop :=
  (chi10 R).expand 9 (by decide) + X ^ 2 * omegaDiff 0 (X10 R) =
    -(X ^ 3 * ramanujanPsi R * PowerSeries.invOfUnit ((ramanujanPsi R).expand 3 (by decide)) 1 *
      fTheta (-(X : R⟦X⟧) ^ 6) (-(X : R⟦X⟧) ^ 24) *
      PowerSeries.invOfUnit (qPochhammerInf (-(X : R⟦X⟧) ^ 3) (X ^ 3)) 1)

/-- Deferred statement (ref: LN_p009_mt10_05).
Under `q ↦ q²`: `φ₁₀(q) - q⁻¹ψ₁₀(-q⁴) + q⁻²χ₁₀(q⁸) = φ(q) f(q², -q⁸)/f(-q², -q⁶)`,
cleared by `q²`. -/
def LN_p009_mt10_05_statement : Prop :=
  X ^ 2 * phi10 R - X * (negSubst R (psi10 R)).expand 4 (by decide) +
      (chi10 R).expand 8 (by decide) =
    X ^ 2 * (ramanujanPhi R * fTheta ((X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 8) *
      PowerSeries.invOfUnit (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)) 1)

/-- Deferred statement (ref: LN_p009_mt10_06).
Under `q ↦ q²`: `ψ₁₀(q) + q φ₁₀(-q⁴) + X₁₀(q⁸) = φ(q) f(-q⁴, q⁶)/f(-q², -q⁶)`. -/
def LN_p009_mt10_06_statement : Prop :=
  psi10 R + X * (negSubst R (phi10 R)).expand 4 (by decide) + (X10 R).expand 8 (by decide) =
    ramanujanPhi R * fTheta (-(X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) *
      PowerSeries.invOfUnit (fTheta (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 6)) 1

end Statements

/-! ### Hecke Double-Sum 4-Dissections and Odd-Part Vanishing of `LN_p009_mt10_05`, `_06` -/

section HeckeDissections

variable (R : Type*) [CommRing R]

private lemma neg_one_pow_mul_coeff (k : ℕ) (f : R⟦X⟧) (d : ℕ) :
    ((-1 : R⟦X⟧) ^ k * f).coeff d = (-1 : R) ^ k * f.coeff d := by
  have h1 : (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) := by rw [map_pow, map_neg, map_one]
  rw [h1, PowerSeries.coeff_C_mul]

private lemma two_mul_coeff (f : R⟦X⟧) (d : ℕ) :
    ((2 : R⟦X⟧) * f).coeff d = 2 * f.coeff d := by
  have h2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat (PowerSeries.C (R := R)) 2).symm
  rw [h2, PowerSeries.coeff_C_mul]

private lemma odd_prod_eq {m j : ℕ} (h : j < m) :
    (2 * j + 1) * (2 * (m - 1 - j) + 1) = 4 * (j * (m - 1 - j)) + 2 * m - 1 := by
  have h1 : j + (m - 1 - j) = m - 1 := by omega
  have h2 : (2 * j + 1) * (2 * (m - 1 - j) + 1) =
      4 * (j * (m - 1 - j)) + 2 * (j + (m - 1 - j)) + 1 := by ring
  omega

private lemma negSubst_X_pow (k : ℕ) :
    negSubst R ((X : R⟦X⟧) ^ k) = (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ k := by
  ext d
  rw [coeff_negSubst, neg_one_pow_mul_coeff, PowerSeries.coeff_X_pow]
  by_cases h : d = k
  · subst h; simp
  · rw [ite_eq_right h, mul_zero, mul_zero]

private lemma negSubst_ramanujanPhi_dissect_two :
    negSubst R (ramanujanPhi R) =
      (ramanujanPhi R).expand 4 (by decide) -
        2 * (X * (ramanujanPsi R).expand 8 (by decide)) := by
  have h := congrArg (negSubst R) (ramanujanPhi_dissect_two R)
  have he4 : negSubst R ((ramanujanPhi R).expand 4 (by decide)) =
      (ramanujanPhi R).expand 4 (by decide) := by
    ext d
    rw [coeff_negSubst]
    by_cases h4 : 4 ∣ d
    · obtain ⟨m, rfl⟩ := h4
      have hev : (-1 : R) ^ (4 * m) = 1 := by
        rw [show 4 * m = 2 * (2 * m) by ring, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
      rw [hev, one_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4, mul_zero]
  have he8 : negSubst R ((X : R⟦X⟧) * (ramanujanPsi R).expand 8 (by decide)) =
      -((X : R⟦X⟧) * (ramanujanPsi R).expand 8 (by decide)) := by
    ext d
    rw [coeff_negSubst, map_neg]
    cases d with
    | zero => simp
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_cases h8 : 8 ∣ d'
      · obtain ⟨m, rfl⟩ := h8
        have hodd : (-1 : R) ^ (8 * m + 1) = -1 := by
          rw [pow_succ, show 8 * m = 2 * (4 * m) by ring, pow_mul, show (-1 : R) ^ 2 = 1 by ring,
            one_pow]; ring
        rw [hodd, neg_one_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd 8 (by decide) _ h8, mul_zero, neg_zero]
  rw [map_add, he4, show ((2 : R) • ((X : R⟦X⟧) * (ramanujanPsi R).expand 8 (by decide))) =
      (2 : R⟦X⟧) * (X * (ramanujanPsi R).expand 8 (by decide)) by
        ext d; rw [PowerSeries.coeff_smul, smul_eq_mul, two_mul_coeff],
    map_mul, map_ofNat, he8] at h
  rw [h]; ring

private lemma phiNeg_mul_phi10_eq_compact :
    negSubst R (ramanujanPhi R) * phi10 R =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1),
          ((X : R⟦X⟧) ^ (r * (r + 1) + k * (r - k)) -
            X ^ (r * (r + 1) + 3 * r + 3 + k * (r - k))) := by
  rw [negSubst_ramanujanPhi_mul_phi10_eq_hecke R]
  have hsplit : psSum (fun r ↦ (X : R⟦X⟧) ^ triNat r *
      (heckePPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r) * heckePPoly X (r - 1))) =
      psSum (fun r ↦ (X : R⟦X⟧) ^ triNat r * heckePPoly (X : R⟦X⟧) r) -
      psSum (fun r ↦ (X : R⟦X⟧) ^ triNat r *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r) * heckePPoly X (r - 1))) := by
    rw [← psSum_sub]; refine psSum_congr fun r ↦ ?_; ring
  rw [hsplit]
  have hord2 : ∀ r d, d < r →
      ((X : R⟦X⟧) ^ triNat r *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r) * heckePPoly (X : R⟦X⟧) (r - 1))).coeff d = 0 := by
    intro r d hd
    cases r with
    | zero => simp at hd
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [show (X : R⟦X⟧) ^ triNat (r' + 1) * (X ^ (2 * (r' + 1)) * heckePPoly (X : R⟦X⟧) r') =
          heckePPoly (X : R⟦X⟧) r' * X ^ (triNat (r' + 1) + 2 * (r' + 1)) by rw [pow_add]; ring]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  rw [psSum_succ hord2]
  simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel]
  rw [← psSum_sub]
  refine psSum_congr fun r ↦ ?_
  unfold heckePPoly
  have h2t := two_mul_triNat r
  have h2t1 := two_mul_triNat (r + 1)
  have h1 : (X : R⟦X⟧) ^ triNat r * ((-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (triNat r + k * (r - k))) =
      (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
        (X : R⟦X⟧) ^ (r * (r + 1) + k * (r - k)) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_add]; congr 1; omega
  have h2 : (X : R⟦X⟧) ^ triNat (r + 1) * ((X : R⟦X⟧) ^ (2 * (r + 1)) *
        ((-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (triNat r + k * (r - k)))) =
      (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
        (X : R⟦X⟧) ^ (r * (r + 1) + 3 * r + 3 + k * (r - k)) := by
    rw [show (X : R⟦X⟧) ^ triNat (r + 1) * ((X : R⟦X⟧) ^ (2 * (r + 1)) *
        ((-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (triNat r + k * (r - k)))) =
        (-1 : R⟦X⟧) ^ r * (((X : R⟦X⟧) ^ triNat (r + 1) * X ^ (2 * (r + 1))) *
          ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (triNat r + k * (r - k))) by ring,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_add, ← pow_add]; congr 1
    have hmul : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
    omega
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]

private lemma phiNeg_mul_psi10_eq_compact :
    negSubst R (ramanujanPhi R) * psi10 R =
      psSum fun r ↦ (-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1),
          ((X : R⟦X⟧) ^ ((r + 1) * (r + 1) + k * (r - k)) -
            X ^ ((r + 1) * (r + 2) + k * (r - k))) := by
  rw [negSubst_ramanujanPhi_mul_psi10_eq_hecke R]
  refine psSum_congr fun r ↦ ?_
  unfold heckePPoly
  have h2t := two_mul_triNat r
  have h2t1 := two_mul_triNat (r + 1)
  have hsum : triNat (r + 1) + triNat r = (r + 1) * (r + 1) := by
    have : (r + 1) * (r + 1 + 1) + r * (r + 1) = 2 * ((r + 1) * (r + 1)) := by ring
    omega
  rw [show (X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1)) *
      ((-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (triNat r + k * (r - k))) =
      (-1 : R⟦X⟧) ^ r * (((X : R⟦X⟧) ^ triNat (r + 1) * (1 - X ^ (r + 1))) *
        ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (triNat r + k * (r - k))) by ring,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_sub, mul_one, sub_mul, ← pow_add, ← pow_add, ← pow_add]
  have he1 : triNat (r + 1) + (triNat r + k * (r - k)) = (r + 1) * (r + 1) + k * (r - k) := by omega
  have he2 : triNat (r + 1) + (r + 1) + (triNat r + k * (r - k)) =
      (r + 1) * (r + 2) + k * (r - k) := by
    have : (r + 1) * (r + 1) + (r + 1) = (r + 1) * (r + 2) := by ring
    omega
  rw [he1, he2]

private lemma psi_mul_X10_eq_compact :
    ramanujanPsi R * X10 R =
      psSum fun r ↦ ∑ k ∈ Finset.range (r + 1),
        ((X : R⟦X⟧) ^ (2 * r * r + r + 2 * (k * (r - k))) -
          X ^ (2 * r * r + 9 * r + 8 + 2 * (k * (r - k)))) := by
  rw [ramanujanPsi_mul_X10_eq_hecke R]
  have hsplit : psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
      (heckePPoly ((X : R⟦X⟧) ^ 2) r -
        if r < 2 then 0 else X ^ (4 * r - 4) * heckePPoly (X ^ 2) (r - 2))) =
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) * heckePPoly ((X : R⟦X⟧) ^ 2) r) -
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r < 2 then 0 else (X : R⟦X⟧) ^ (4 * r - 4) * heckePPoly (X ^ 2) (r - 2))) := by
    rw [← psSum_sub]; refine psSum_congr fun r ↦ ?_; ring
  rw [hsplit]
  have hord2 : ∀ r d, d < r →
      ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r < 2 then 0 else (X : R⟦X⟧) ^ (4 * r - 4) * heckePPoly ((X : R⟦X⟧) ^ 2) (r - 2))).coeff d = 0 := by
    intro r d hd
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r < 2 then 0 else (X : R⟦X⟧) ^ (4 * r - 4) * heckePPoly ((X : R⟦X⟧) ^ 2) (r - 2)) =
        ((-1 : R⟦X⟧) ^ r *
          (if r < 2 then 0 else (X : R⟦X⟧) ^ (4 * r - 4) * heckePPoly ((X : R⟦X⟧) ^ 2) (r - 2))) *
          X ^ (r * r) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hord2' : ∀ r d, d < r →
      ((-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
        (if r + 1 < 2 then 0 else
          (X : R⟦X⟧) ^ (4 * (r + 1) - 4) * heckePPoly ((X : R⟦X⟧) ^ 2) (r + 1 - 2))).coeff d = 0 :=
    fun r d hd ↦ hord2 (r + 1) d (by omega)
  rw [psSum_succ hord2, psSum_succ hord2']
  simp only [show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte, mul_zero, zero_add]
  rw [← psSum_sub]
  refine psSum_congr fun r ↦ ?_
  rw [ite_eq_right (by omega : ¬ r + 1 + 1 < 2), show r + 1 + 1 - 2 = r by omega]
  unfold heckePPoly
  have h2t := two_mul_triNat r
  have hsq1 : (-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r = 1 := by
    rw [← pow_add, show r + r = 2 * r by ring, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
  have hsq2 : (-1 : R⟦X⟧) ^ (r + 1 + 1) * (-1 : R⟦X⟧) ^ r = 1 := by
    rw [← pow_add, show r + 1 + 1 + r = 2 * (r + 1) by ring, pow_mul,
      show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
  have h1 : (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) * ((-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) =
      ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (2 * r * r + r + 2 * (k * (r - k))) := by
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) * ((-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) =
        ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r) * ((X : R⟦X⟧) ^ (r * r) *
          ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) by ring,
      hsq1, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_add]; congr 1
    have : r * r + 2 * (triNat r + k * (r - k)) = r * r + 2 * triNat r + 2 * (k * (r - k)) := by ring
    have : r * r + r * (r + 1) = 2 * r * r + r := by ring
    omega
  have h2 : (-1 : R⟦X⟧) ^ (r + 1 + 1) * (X : R⟦X⟧) ^ ((r + 1 + 1) * (r + 1 + 1)) *
      ((X : R⟦X⟧) ^ (4 * (r + 1 + 1) - 4) * ((-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k)))) =
      ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (2 * r * r + 9 * r + 8 + 2 * (k * (r - k))) := by
    rw [show (-1 : R⟦X⟧) ^ (r + 1 + 1) * (X : R⟦X⟧) ^ ((r + 1 + 1) * (r + 1 + 1)) *
        ((X : R⟦X⟧) ^ (4 * (r + 1 + 1) - 4) * ((-1 : R⟦X⟧) ^ r *
          ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k)))) =
        ((-1 : R⟦X⟧) ^ (r + 1 + 1) * (-1 : R⟦X⟧) ^ r) *
          (((X : R⟦X⟧) ^ ((r + 1 + 1) * (r + 1 + 1)) * X ^ (4 * (r + 1 + 1) - 4)) *
            ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) by ring,
      hsq2, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
    have ha : (r + 1 + 1) * (r + 1 + 1) + (4 * (r + 1 + 1) - 4) + r * (r + 1) =
        2 * r * r + 9 * r + 8 := by
      have : 4 * (r + 1 + 1) - 4 = 4 * r + 4 := by omega
      rw [this]; ring
    omega
  rw [h1, h2, ← Finset.sum_sub_distrib]

private lemma psi_mul_chi10_eq_compact :
    ramanujanPsi R * chi10 R =
      psSum fun r ↦ ∑ k ∈ Finset.range (r + 1),
        ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1 + 2 * (k * (r - k))) -
          X ^ (2 * r * r + 7 * r + 5 + 2 * (k * (r - k)))) := by
  rw [ramanujanPsi_mul_chi10_eq_hecke R]
  have hsplit : psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
      (heckePPoly ((X : R⟦X⟧) ^ 2) r +
        if r = 0 then 0 else X ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))) =
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) * heckePPoly ((X : R⟦X⟧) ^ 2) r) +
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckePPoly (X ^ 2) (r - 1))) := by
    rw [← psSum_add]; refine psSum_congr fun r ↦ ?_; ring
  rw [hsplit]
  have hord2 : ∀ r d, d < r →
      ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckePPoly ((X : R⟦X⟧) ^ 2) (r - 1))).coeff d = 0 := by
    intro r d hd
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckePPoly ((X : R⟦X⟧) ^ 2) (r - 1)) =
        ((-1 : R⟦X⟧) ^ r *
          (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckePPoly ((X : R⟦X⟧) ^ 2) (r - 1))) *
          X ^ ((r + 1) * (r + 1)) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [psSum_succ hord2]
  simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel]
  rw [← psSum_add]
  refine psSum_congr fun r ↦ ?_
  unfold heckePPoly
  have h2t := two_mul_triNat r
  have hsq1 : (-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r = 1 := by
    rw [← pow_add, show r + r = 2 * r by ring, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
  have hsq2 : (-1 : R⟦X⟧) ^ (r + 1) * (-1 : R⟦X⟧) ^ r = -1 := by
    rw [pow_succ, mul_right_comm, hsq1]; ring
  have h1 : (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) * ((-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) =
      ∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1 + 2 * (k * (r - k))) := by
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) * ((-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) =
        ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ r) * ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) by ring,
      hsq1, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_add]; congr 1
    have : (r + 1) * (r + 1) + r * (r + 1) = 2 * r * r + 3 * r + 1 := by ring
    omega
  have h2 : (-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((r + 1 + 1) * (r + 1 + 1)) *
      ((X : R⟦X⟧) ^ (2 * (r + 1) - 1) * ((-1 : R⟦X⟧) ^ r *
        ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k)))) =
      -(∑ k ∈ Finset.range (r + 1), (X : R⟦X⟧) ^ (2 * r * r + 7 * r + 5 + 2 * (k * (r - k)))) := by
    rw [show (-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((r + 1 + 1) * (r + 1 + 1)) *
        ((X : R⟦X⟧) ^ (2 * (r + 1) - 1) * ((-1 : R⟦X⟧) ^ r *
          ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k)))) =
        ((-1 : R⟦X⟧) ^ (r + 1) * (-1 : R⟦X⟧) ^ r) *
          (((X : R⟦X⟧) ^ ((r + 1 + 1) * (r + 1 + 1)) * X ^ (2 * (r + 1) - 1)) *
            ∑ k ∈ Finset.range (r + 1), ((X : R⟦X⟧) ^ 2) ^ (triNat r + k * (r - k))) by ring,
      hsq2, neg_one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
    have : (r + 1 + 1) * (r + 1 + 1) + (2 * (r + 1) - 1) + r * (r + 1) =
        2 * r * r + 7 * r + 5 := by
      have : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [this]; ring
    omega
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]

/-- **4-Dissection Vanishing of `φ(-q) φ₁₀(q)`** over any commutative ring `R`:
all coefficients of `q^{4n+1}` in `φ(-q) φ₁₀(q)` vanish identically. -/
theorem dissect_four_one_phiNeg_mul_phi10 :
    dissect 4 1 (negSubst R (ramanujanPhi R) * phi10 R) = 0 := by
  rw [phiNeg_mul_phi10_eq_compact R]
  ext n
  rw [coeff_dissect, map_zero, coeff_psSum, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [neg_one_pow_mul_coeff, map_sum]
  convert mul_zero ((-1 : R) ^ r)
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have hne1 : 4 * n + 1 ≠ r * (r + 1) + k * (r - k) := by
    intro h
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hmul : (m + m) * (m + m + 1) + (j + j) * (m + m - (j + j)) =
            2 * (m * (2 * m + 1) + 2 * j * (m - j)) := by
          have : m + m - (j + j) = 2 * (m - j) := by omega
          rw [this]; ring
        omega
      · have hjlt : j < m := by omega
        have hsub : m + m - (2 * j + 1) = 2 * (m - 1 - j) + 1 := by omega
        have h1 := odd_prod_eq hjlt
        have h2 : (m + m) * (m + m + 1) = 4 * (m * m) + 2 * m := by ring
        rw [hsub, h1, h2] at h
        omega
    · have hev1 : 2 ∣ (2 * m + 1) * (2 * m + 1 + 1) := ⟨(2 * m + 1) * (m + 1), by ring⟩
      have hev2 : 2 ∣ k * (2 * m + 1 - k) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * m + 1 - (j + j)), by ring⟩
        · exact ⟨(2 * j + 1) * (m - j), by
            have : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
            rw [this]; ring⟩
      omega
  have hne2 : 4 * n + 1 ≠ r * (r + 1) + 3 * r + 3 + k * (r - k) := by
    intro h
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hmul : (m + m) * (m + m + 1) + 3 * (m + m) + 3 + (j + j) * (m + m - (j + j)) =
            4 * (m * m + 2 * m + j * (m - j)) + 3 := by
          have : m + m - (j + j) = 2 * (m - j) := by omega
          rw [this]; ring
        omega
      · have hjlt : j < m := by omega
        have hsub : m + m - (2 * j + 1) = 2 * (m - 1 - j) + 1 := by omega
        have h1 := odd_prod_eq hjlt
        have h2 : (m + m) * (m + m + 1) + 3 * (m + m) + 3 = 4 * (m * m) + 8 * m + 3 := by ring
        rw [hsub, h1, h2] at h
        omega
    · have h2 : (2 * m + 1) * (2 * m + 1 + 1) + 3 * (2 * m + 1) + 3 =
          2 * (2 * m * m + 6 * m + 4) := by ring
      have hev2 : 2 ∣ k * (2 * m + 1 - k) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * m + 1 - (j + j)), by ring⟩
        · exact ⟨(2 * j + 1) * (m - j), by
            have : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
            rw [this]; ring⟩
      omega
  rw [ite_eq_right hne1, ite_eq_right hne2, sub_self]

/-- **4-Dissection Vanishing of `φ(-q) ψ₁₀(q)`** over any commutative ring `R`:
all coefficients of `q^{4n+3}` in `φ(-q) ψ₁₀(q)` vanish identically. -/
theorem dissect_four_three_phiNeg_mul_psi10 :
    dissect 4 3 (negSubst R (ramanujanPhi R) * psi10 R) = 0 := by
  rw [phiNeg_mul_psi10_eq_compact R]
  ext n
  rw [coeff_dissect, map_zero, coeff_psSum, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [neg_one_pow_mul_coeff, map_sum]
  convert mul_zero ((-1 : R) ^ r)
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have hne1 : 4 * n + 3 ≠ (r + 1) * (r + 1) + k * (r - k) := by
    intro h
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hmul : (m + m + 1) * (m + m + 1) + (j + j) * (m + m - (j + j)) =
            4 * (m * m + m + j * (m - j)) + 1 := by
          have : m + m - (j + j) = 2 * (m - j) := by omega
          rw [this]; ring
        omega
      · have hjlt : j < m := by omega
        have hsub : m + m - (2 * j + 1) = 2 * (m - 1 - j) + 1 := by omega
        have h1 := odd_prod_eq hjlt
        have h2 : (m + m + 1) * (m + m + 1) = 4 * (m * m) + 4 * m + 1 := by ring
        rw [hsub, h1, h2] at h
        omega
    · have hev1 : 2 ∣ (2 * m + 1 + 1) * (2 * m + 1 + 1) := ⟨2 * (m + 1) * (m + 1), by ring⟩
      have hev2 : 2 ∣ k * (2 * m + 1 - k) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * m + 1 - (j + j)), by ring⟩
        · exact ⟨(2 * j + 1) * (m - j), by
            have : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
            rw [this]; ring⟩
      omega
  have hne2 : 4 * n + 3 ≠ (r + 1) * (r + 2) + k * (r - k) := by
    intro h
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hev : (m + m + 1) * (m + m + 2) + (j + j) * (m + m - (j + j)) =
            2 * ((2 * m + 1) * (m + 1) + 2 * j * (m - j)) := by
          have : m + m - (j + j) = 2 * (m - j) := by omega
          rw [this]; ring
        omega
      · have hjlt : j < m := by omega
        have hsub : m + m - (2 * j + 1) = 2 * (m - 1 - j) + 1 := by omega
        have h1 := odd_prod_eq hjlt
        have h2 : (m + m + 1) * (m + m + 2) = 4 * (m * m) + 6 * m + 2 := by ring
        rw [hsub, h1, h2] at h
        omega
    · have hev1 : 2 ∣ (2 * m + 1 + 1) * (2 * m + 1 + 2) := ⟨(m + 1) * (2 * m + 3), by ring⟩
      have hev2 : 2 ∣ k * (2 * m + 1 - k) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * m + 1 - (j + j)), by ring⟩
        · exact ⟨(2 * j + 1) * (m - j), by
            have : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
            rw [this]; ring⟩
      omega
  rw [ite_eq_right hne1, ite_eq_right hne2, sub_self]

private lemma dissect_four_three_phi10_term_odd (m : ℕ) :
    dissect 4 3 ((-1 : R⟦X⟧) ^ (2 * m + 1) *
      ∑ k ∈ Finset.range (2 * m + 1 + 1),
        ((X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1 + 1) + k * (2 * m + 1 - k)) -
          X ^ ((2 * m + 1) * (2 * m + 1 + 1) + 3 * (2 * m + 1) + 3 + k * (2 * m + 1 - k)))) = 0 := by
  ext n
  rw [coeff_dissect, map_zero, neg_one_pow_mul_coeff, map_sum]
  convert mul_zero ((-1 : R) ^ (2 * m + 1))
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkle : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hev_k : 2 ∣ k * (2 * m + 1 - k) := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (2 * m + 1 - (j + j)), by ring⟩
    · exact ⟨(2 * j + 1) * (m - j), by
        have : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
        rw [this]; ring⟩
  have hev1 : 2 ∣ (2 * m + 1) * (2 * m + 1 + 1) := ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hev2 : 2 ∣ (2 * m + 1) * (2 * m + 1 + 1) + 3 * (2 * m + 1) + 3 :=
    ⟨2 * m * m + 6 * m + 4, by ring⟩
  rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_self]

private lemma X_mul_dissect_four_three_phi10_term_even (m : ℕ) :
    (X : R⟦X⟧) * dissect 4 3 ((-1 : R⟦X⟧) ^ (2 * m) *
      ∑ k ∈ Finset.range (2 * m + 1),
        ((X : R⟦X⟧) ^ (2 * m * (2 * m + 1) + k * (2 * m - k)) -
          X ^ (2 * m * (2 * m + 1) + 3 * (2 * m) + 3 + k * (2 * m - k)))) =
      (∑ j ∈ Finset.range m, (X : R⟦X⟧) ^ (m * (m + 1) + j * (m - 1 - j))) -
        ∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ ((m + 1) * (m + 1) + j * (m - j)) := by
  have hs : (-1 : R⟦X⟧) ^ (2 * m) = 1 := by
    rw [pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
  rw [hs, one_mul, dissect_sum, Finset.mul_sum]
  have hsplit : Finset.range (2 * m + 1) =
      (Finset.range (m + 1)).image (fun j ↦ 2 * j) ∪
        (Finset.range m).image (fun j ↦ 2 * j + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · left; exact ⟨j, by omega, by omega⟩
      · right; exact ⟨j, by omega, by omega⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (m + 1)).image (fun j ↦ 2 * j))
      ((Finset.range m).image (fun j ↦ 2 * j + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_range] at hk1 hk2
    rcases hk1 with ⟨j1, _, rfl⟩
    rcases hk2 with ⟨j2, _, hj⟩
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    add_comm, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hsub : 2 * m - (2 * j + 1) = 2 * (m - 1 - j) + 1 := by omega
    have h1 := odd_prod_eq hjlt
    have he1 : 2 * m * (2 * m + 1) + (2 * j + 1) * (2 * m - (2 * j + 1)) =
        4 * (m * (m + 1) + j * (m - 1 - j) - 1) + 3 := by
      rw [hsub, h1]
      have hpos : 1 ≤ m * (m + 1) := by nlinarith
      have h2m : 2 * m * (2 * m + 1) + 2 * m = 4 * (m * (m + 1)) := by ring
      omega
    have he2 : 2 * m * (2 * m + 1) + 3 * (2 * m) + 3 + (2 * j + 1) * (2 * m - (2 * j + 1)) =
        4 * (m * m + 2 * m + j * (m - 1 - j)) + 2 * m + 2 := by
      rw [hsub, h1]
      have h2m : 2 * m * (2 * m + 1) + 3 * (2 * m) + 3 = 4 * (m * m + 2 * m) + 3 := by ring
      omega
    ext d
    cases d with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow,
        ite_eq_right (by nlinarith)]
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_dissect, map_sub, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, he1, he2]
      have hne2 : 4 * d' + 3 ≠ 4 * (m * m + 2 * m + j * (m - 1 - j)) + 2 * m + 2 := by omega
      rw [ite_eq_right hne2, sub_zero]
      have hpos : 1 ≤ m * (m + 1) + j * (m - 1 - j) := by nlinarith
      congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
    have he1 : 2 * m * (2 * m + 1) + 2 * j * (2 * m - 2 * j) =
        2 * (m * (2 * m + 1) + 2 * j * (m - j)) := by rw [hsub]; ring
    have he2 : 2 * m * (2 * m + 1) + 3 * (2 * m) + 3 + 2 * j * (2 * m - 2 * j) =
        4 * ((m + 1) * (m + 1) + j * (m - j) - 1) + 3 := by
      rw [hsub]
      have : 1 ≤ (m + 1) * (m + 1) := by nlinarith
      have : 2 * m * (2 * m + 1) + 3 * (2 * m) + 3 + 2 * j * (2 * (m - j)) =
          4 * (m * m + 2 * m + j * (m - j)) + 3 := by ring
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      omega
    ext d
    cases d with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, map_neg, PowerSeries.coeff_X_pow,
        ite_eq_right (by nlinarith), neg_zero]
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_dissect, map_sub, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_X_pow, map_neg, PowerSeries.coeff_X_pow, he1, he2,
        ite_eq_right (by omega), zero_sub]
      have hpos : 1 ≤ (m + 1) * (m + 1) + j * (m - j) := by nlinarith
      congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma dissect_four_one_psi10_term_odd (m : ℕ) :
    dissect 4 1 ((-1 : R⟦X⟧) ^ (2 * m + 1) *
      ∑ k ∈ Finset.range (2 * m + 1 + 1),
        ((X : R⟦X⟧) ^ ((2 * m + 1 + 1) * (2 * m + 1 + 1) + k * (2 * m + 1 - k)) -
          X ^ ((2 * m + 1 + 1) * (2 * m + 1 + 2) + k * (2 * m + 1 - k)))) = 0 := by
  ext n
  rw [coeff_dissect, map_zero, neg_one_pow_mul_coeff, map_sum]
  convert mul_zero ((-1 : R) ^ (2 * m + 1))
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkle : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hev_k : 2 ∣ k * (2 * m + 1 - k) := by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (2 * m + 1 - (j + j)), by ring⟩
    · exact ⟨(2 * j + 1) * (m - j), by
        have : 2 * m + 1 - (2 * j + 1) = 2 * (m - j) := by omega
        rw [this]; ring⟩
  have hev1 : 2 ∣ (2 * m + 1 + 1) * (2 * m + 1 + 1) := ⟨2 * (m + 1) * (m + 1), by ring⟩
  have hev2 : 2 ∣ (2 * m + 1 + 1) * (2 * m + 1 + 2) := ⟨(m + 1) * (2 * m + 3), by ring⟩
  rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_self]

private lemma dissect_four_one_psi10_term_even (m : ℕ) :
    dissect 4 1 ((-1 : R⟦X⟧) ^ (2 * m) *
      ∑ k ∈ Finset.range (2 * m + 1),
        ((X : R⟦X⟧) ^ ((2 * m + 1) * (2 * m + 1) + k * (2 * m - k)) -
          X ^ ((2 * m + 1) * (2 * m + 2) + k * (2 * m - k)))) =
      (∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ (m * (m + 1) + j * (m - j))) -
        ∑ j ∈ Finset.range m, (X : R⟦X⟧) ^ (m * (m + 2) + j * (m - 1 - j)) := by
  have hs : (-1 : R⟦X⟧) ^ (2 * m) = 1 := by
    rw [pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
  rw [hs, one_mul, dissect_sum]
  have hsplit : Finset.range (2 * m + 1) =
      (Finset.range (m + 1)).image (fun j ↦ 2 * j) ∪
        (Finset.range m).image (fun j ↦ 2 * j + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · left; exact ⟨j, by omega, by omega⟩
      · right; exact ⟨j, by omega, by omega⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (m + 1)).image (fun j ↦ 2 * j))
      ((Finset.range m).image (fun j ↦ 2 * j + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_range] at hk1 hk2
    rcases hk1 with ⟨j1, _, rfl⟩
    rcases hk2 with ⟨j2, _, hj⟩
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
    have he1 : (2 * m + 1) * (2 * m + 1) + 2 * j * (2 * m - 2 * j) =
        4 * (m * (m + 1) + j * (m - j)) + 1 := by rw [hsub]; ring
    have he2 : (2 * m + 1) * (2 * m + 2) + 2 * j * (2 * m - 2 * j) =
        2 * ((2 * m + 1) * (m + 1) + 2 * j * (m - j)) := by rw [hsub]; ring
    ext d
    rw [coeff_dissect, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow, he1, he2]
    have hne2 : 4 * d + 1 ≠ 2 * ((2 * m + 1) * (m + 1) + 2 * j * (m - j)) := by omega
    rw [ite_eq_right hne2, sub_zero]
    congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hsub : 2 * m - (2 * j + 1) = 2 * (m - 1 - j) + 1 := by omega
    have h1 := odd_prod_eq hjlt
    have he1 : (2 * m + 1) * (2 * m + 1) + (2 * j + 1) * (2 * m - (2 * j + 1)) =
        4 * (m * m + m + j * (m - 1 - j)) + 2 * m := by
      rw [hsub, h1]
      have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by ring
      omega
    have he2 : (2 * m + 1) * (2 * m + 2) + (2 * j + 1) * (2 * m - (2 * j + 1)) =
        4 * (m * (m + 2) + j * (m - 1 - j)) + 1 := by
      rw [hsub, h1]
      have : (2 * m + 1) * (2 * m + 2) = 4 * (m * m) + 6 * m + 2 := by ring
      have : 4 * (m * (m + 2) + j * (m - 1 - j)) + 1 = 4 * (m * m) + 8 * m + 4 * (j * (m - 1 - j)) + 1 := by ring
      omega
    ext d
    rw [coeff_dissect, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      map_neg, PowerSeries.coeff_X_pow, he1, he2]
    have hne1 : 4 * d + 1 ≠ 4 * (m * m + m + j * (m - 1 - j)) + 2 * m := by omega
    rw [ite_eq_right hne1, zero_sub]
    congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- **Exact `q^{4n+3}` 4-Dissection Identity for `φ(-q) φ₁₀(q)`** over any commutative ring `R`:
$$q \cdot \operatorname{dissect}_{4,3}\bigl(\phi(-q)\,\phi_{10}(q)\bigr)
  = \phi(q)\,\psi_{10}(-q) + 2\,\psi(q^2)\,\chi_{10}(q^2).$$
Proved purely algebraically by matching the Hecke double sums of `φ₁₀`, `ψ₁₀`, and `χ₁₀`. -/
theorem X_mul_dissect_four_three_phiNeg_mul_phi10 :
    (X : R⟦X⟧) * dissect 4 3 (negSubst R (ramanujanPhi R) * phi10 R) =
      negSubst R (negSubst R (ramanujanPhi R) * psi10 R) +
        2 * (ramanujanPsi R * chi10 R).expand 2 (by decide) := by
  let A : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (r * (r + 1) + k * (r - k)) - X ^ (r * (r + 1) + 3 * r + 3 + k * (r - k)))
  let B : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ ((r + 1) * (r + 1) + k * (r - k)) - X ^ ((r + 1) * (r + 2) + k * (r - k)))
  let C : ℕ → R⟦X⟧ := fun r ↦
    ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1 + 2 * (k * (r - k))) -
        X ^ (2 * r * r + 7 * r + 5 + 2 * (k * (r - k))))
  have hA_ord : ∀ r d, d < r → (A r).coeff d = 0 := by
    intro r d hd
    dsimp only [A]
    rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r)
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hB_ord : ∀ r d, d < r → (B r).coeff d = 0 := by
    intro r d hd
    dsimp only [B]
    rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r)
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hC_ord : ∀ r d, d < r → (C r).coeff d = 0 := by
    intro r d hd
    dsimp only [C]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  -- Pairwise algebraic match: X * d43(A) - negSubst(B) = 2 * expand 2 C
  -- First express X * d43(A) as a psSum over m:
  have hLHS_sum : ∀ d : ℕ,
      ((X : R⟦X⟧) * dissect 4 3 (negSubst R (ramanujanPhi R) * phi10 R)).coeff d =
      (∑ m ∈ Finset.range (2 * d + 4),
        ((∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ ((m + 1) * (m + 2) + j * (m - j))) -
          ∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ ((m + 1) * (m + 1) + j * (m - j)))).coeff d := by
    intro d
    set M := 2 * d + 4
    have hsum2 : ∑ r ∈ Finset.range (2 * (M + 1)), dissect 4 3 (A r) =
        ∑ m ∈ Finset.range (M + 1), (dissect 4 3 (A (2 * m)) + dissect 4 3 (A (2 * m + 1))) := by
      clear hA_ord hB_ord hC_ord
      induction (M + 1) with
      | zero => simp
      | succ K ih =>
        rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ]; ring
    have htrunc : ((X : R⟦X⟧) * dissect 4 3 (negSubst R (ramanujanPhi R) * phi10 R)).coeff d =
        ((X : R⟦X⟧) * ∑ r ∈ Finset.range (2 * (M + 1)), dissect 4 3 (A r)).coeff d := by
      rw [← dissect_sum, phiNeg_mul_phi10_eq_compact R]
      cases d with
      | zero => simp
      | succ d' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_dissect, coeff_dissect]
        exact coeff_psSum_eq_sum hA_ord (by omega)
    rw [htrunc, hsum2, Finset.mul_sum]
    have hsimp : ∑ m ∈ Finset.range (M + 1),
        (X : R⟦X⟧) * (dissect 4 3 (A (2 * m)) + dissect 4 3 (A (2 * m + 1))) =
        ∑ m ∈ Finset.range (M + 1),
          ((∑ j ∈ Finset.range m, (X : R⟦X⟧) ^ (m * (m + 1) + j * (m - 1 - j))) -
            ∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ ((m + 1) * (m + 1) + j * (m - j))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dissect_four_three_phi10_term_odd R m, add_zero,
        X_mul_dissect_four_three_phi10_term_even R m]
    rw [hsimp, Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty,
      add_zero, Finset.sum_range_succ (fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (X : R⟦X⟧) ^ ((m + 1) * (m + 1) + j * (m - j)))]
    have htail : (∑ j ∈ Finset.range (M + 1), (X : R⟦X⟧) ^ ((M + 1) * (M + 1) + j * (M - j))).coeff d = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by dsimp only [M]; nlinarith)]
    rw [map_sub, map_add, htail, add_zero, ← map_sub, ← Finset.sum_sub_distrib]
    simp only [Nat.add_sub_cancel]
  -- Now compare coefficient d of LHS - negSubst(B) with 2 * expand 2 C:
  ext d
  set M := 2 * d + 4
  have hLHS := hLHS_sum d
  have hB_trunc : (negSubst R (negSubst R (ramanujanPhi R) * psi10 R)).coeff d =
      (∑ m ∈ Finset.range M, negSubst R (B m)).coeff d := by
    rw [← map_sum, phiNeg_mul_psi10_eq_compact R, coeff_negSubst, coeff_negSubst]
    congr 1
    exact coeff_psSum_eq_sum hB_ord (by omega)
  have hC_trunc : (2 * (ramanujanPsi R * chi10 R).expand 2 (by decide)).coeff d =
      (2 * ∑ a ∈ Finset.range (M / 2), (C a).expand 2 (by decide)).coeff d := by
    rw [two_mul_coeff, two_mul_coeff, ← map_sum, psi_mul_chi10_eq_compact R]
    congr 1
    by_cases h2 : 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
      exact coeff_psSum_eq_sum hC_ord (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2,
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
  rw [map_add, hLHS, hB_trunc, hC_trunc, ← map_add]
  -- Show the finite sums match up to coeff d!
  have hM2 : M = 2 * (d + 2) := by omega
  have hMd : M / 2 = d + 2 := by omega
  rw [hMd]
  -- Check that for each a < d + 2, the difference at m = 2a and m = 2a+1 matches 2 * (C a).expand 2!
  have hdiff_odd : ∀ a : ℕ,
      ((∑ j ∈ Finset.range (2 * a + 1 + 1),
          (X : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 2) + j * (2 * a + 1 - j))) -
        ∑ j ∈ Finset.range (2 * a + 1 + 1),
          (X : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 1) + j * (2 * a + 1 - j))) -
      negSubst R (B (2 * a + 1)) = 0 := by
    intro a
    dsimp only [B]
    rw [map_mul, map_pow, map_neg, map_one, map_sum]
    have hs : (-1 : R⟦X⟧) ^ (2 * a + 1) = -1 := by
      rw [pow_succ, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]; ring
    rw [hs, neg_one_mul, sub_neg_eq_add]
    have hB_simp : ∑ k ∈ Finset.range (2 * a + 1 + 1),
        negSubst R ((X : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 1) + k * (2 * a + 1 - k)) -
          X ^ ((2 * a + 1 + 1) * (2 * a + 1 + 2) + k * (2 * a + 1 - k))) =
        ∑ k ∈ Finset.range (2 * a + 1 + 1),
          ((X : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 1) + k * (2 * a + 1 - k)) -
            X ^ ((2 * a + 1 + 1) * (2 * a + 1 + 2) + k * (2 * a + 1 - k))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ 2 * a + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hev_k : 2 ∣ k * (2 * a + 1 - k) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * a + 1 - (j + j)), by ring⟩
        · exact ⟨(2 * j + 1) * (a - j), by
            have : 2 * a + 1 - (2 * j + 1) = 2 * (a - j) := by omega
            rw [this]; ring⟩
      obtain ⟨c, hc⟩ := hev_k
      rw [map_sub, negSubst_X_pow, negSubst_X_pow]
      have h1 : (-1 : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 1) + k * (2 * a + 1 - k)) = 1 := by
        rw [hc, show (2 * a + 1 + 1) * (2 * a + 1 + 1) + 2 * c = 2 * (2 * (a + 1) * (a + 1) + c) by ring,
          pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      have h2 : (-1 : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 2) + k * (2 * a + 1 - k)) = 1 := by
        rw [hc, show (2 * a + 1 + 1) * (2 * a + 1 + 2) + 2 * c = 2 * ((a + 1) * (2 * a + 3) + c) by ring,
          pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      rw [h1, h2, one_mul, one_mul]
    rw [hB_simp, Finset.sum_sub_distrib]; ring
  have hdiff_even : ∀ a : ℕ,
      ((∑ j ∈ Finset.range (2 * a + 1),
          (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 2) + j * (2 * a - j))) -
        ∑ j ∈ Finset.range (2 * a + 1),
          (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1) + j * (2 * a - j))) -
      negSubst R (B (2 * a)) =
      2 * (∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b)))) -
        ∑ b ∈ Finset.range a, (X : R⟦X⟧) ^ (2 * (2 * (a - 1) * (a - 1) + 7 * (a - 1) + 5 + 2 * (b * (a - 1 - b))))) := by
    intro a
    dsimp only [B]
    rw [map_mul, map_pow, map_neg, map_one,
      show (-1 : R⟦X⟧) ^ (2 * a) = 1 by rw [pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow],
      one_mul, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit : Finset.range (2 * a + 1) =
        (Finset.range (a + 1)).image (fun b ↦ 2 * b) ∪
          (Finset.range a).image (fun b ↦ 2 * b + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · left; exact ⟨b, by omega, by omega⟩
        · right; exact ⟨b, by omega, by omega⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (a + 1)).image (fun b ↦ 2 * b))
        ((Finset.range a).image (fun b ↦ 2 * b + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_image, Finset.mem_range] at hj1 hj2
      rcases hj1 with ⟨b1, _, rfl⟩
      rcases hj2 with ⟨b2, _, hb⟩
      omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hble : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hsub : 2 * a - 2 * b = 2 * (a - b) := by omega
      rw [map_sub, negSubst_X_pow, negSubst_X_pow, hsub]
      have hp1 : (-1 : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1) + 2 * b * (2 * (a - b))) = -1 := by
        rw [show (2 * a + 1) * (2 * a + 1) + 2 * b * (2 * (a - b)) =
            2 * (2 * a * a + 2 * a + 2 * b * (a - b)) + 1 by ring,
          pow_succ, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]; ring
      have hp2 : (-1 : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 2) + 2 * b * (2 * (a - b))) = 1 := by
        rw [show (2 * a + 1) * (2 * a + 2) + 2 * b * (2 * (a - b)) =
            2 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b))) by ring,
          pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      have he : (2 * a + 1) * (2 * a + 2) + 2 * b * (2 * (a - b)) =
          2 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b))) := by ring
      rw [hp1, hp2, he]; ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hblt : b < a := Finset.mem_range.mp hb
      have hsub : 2 * a - (2 * b + 1) = 2 * (a - 1 - b) + 1 := by omega
      have h1 := odd_prod_eq hblt
      rw [map_sub, negSubst_X_pow, negSubst_X_pow, hsub, h1]
      have hp1 : (-1 : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1) + (4 * (b * (a - 1 - b)) + 2 * a - 1)) = 1 := by
        have heven : (2 * a + 1) * (2 * a + 1) + (4 * (b * (a - 1 - b)) + 2 * a - 1) =
            2 * (2 * (a * a) + 3 * a + 2 * (b * (a - 1 - b))) := by
          have : 1 ≤ 2 * a := by omega
          have : (2 * a + 1) * (2 * a + 1) = 4 * (a * a) + 4 * a + 1 := by ring
          omega
        rw [heven, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      have hp2 : (-1 : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 2) + (4 * (b * (a - 1 - b)) + 2 * a - 1)) = -1 := by
        have hodd : (2 * a + 1) * (2 * a + 2) + (4 * (b * (a - 1 - b)) + 2 * a - 1) =
            2 * (2 * (a * a) + 4 * a + 2 * (b * (a - 1 - b))) + 1 := by
          have : 1 ≤ 2 * a := by omega
          have : (2 * a + 1) * (2 * a + 2) = 4 * (a * a) + 6 * a + 2 := by ring
          omega
        rw [hodd, pow_succ, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]; ring
      have he : (2 * a + 1) * (2 * a + 1) + (4 * (b * (a - 1 - b)) + 2 * a - 1) =
          2 * (2 * (a - 1) * (a - 1) + 7 * (a - 1) + 5 + 2 * (b * (a - 1 - b))) := by
        obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have : (2 * (c + 1) + 1) * (2 * (c + 1) + 1) = 4 * (c * c) + 12 * c + 9 := by ring
        have : 2 * (2 * c * c + 7 * c + 5 + 2 * (b * (c - b))) =
            4 * (c * c) + 14 * c + 10 + 4 * (b * (c - b)) := by ring
        omega
      rw [hp1, hp2, he]; ring
  -- Now assemble sum over m ∈ range (2*(d+2)) by pairing 2a and 2a+1!
  have hpair : ∀ (K : ℕ) (f : ℕ → R⟦X⟧),
      ∑ m ∈ Finset.range (2 * K), f m = ∑ a ∈ Finset.range K, (f (2 * a) + f (2 * a + 1)) := by
    intro K f
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]; ring
  have hgoal_eq : (∑ m ∈ Finset.range M,
        (((∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ ((m + 1) * (m + 2) + j * (m - j))) -
          ∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ ((m + 1) * (m + 1) + j * (m - j))) -
          negSubst R (B m))).coeff d =
      (2 * ∑ a ∈ Finset.range (d + 2), (C a).expand 2 (by decide)).coeff d := by
    rw [hM2, hpair (d + 2)]
    have hstep : ∑ a ∈ Finset.range (d + 2),
        ((((∑ j ∈ Finset.range (2 * a + 1), (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 2) + j * (2 * a - j))) -
            ∑ j ∈ Finset.range (2 * a + 1), (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1) + j * (2 * a - j))) -
            negSubst R (B (2 * a))) +
          (((∑ j ∈ Finset.range (2 * a + 1 + 1), (X : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 2) + j * (2 * a + 1 - j))) -
            ∑ j ∈ Finset.range (2 * a + 1 + 1), (X : R⟦X⟧) ^ ((2 * a + 1 + 1) * (2 * a + 1 + 1) + j * (2 * a + 1 - j))) -
            negSubst R (B (2 * a + 1)))) =
        2 * ∑ a ∈ Finset.range (d + 2),
          (∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b)))) -
            ∑ b ∈ Finset.range a, (X : R⟦X⟧) ^ (2 * (2 * (a - 1) * (a - 1) + 7 * (a - 1) + 5 + 2 * (b * (a - 1 - b))))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hdiff_odd a, add_zero, hdiff_even a]
    rw [hstep, two_mul_coeff, two_mul_coeff]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (fun a ↦
        ∑ b ∈ Finset.range a, (X : R⟦X⟧) ^ (2 * (2 * (a - 1) * (a - 1) + 7 * (a - 1) + 5 + 2 * (b * (a - 1 - b))))),
      Finset.range_zero, Finset.sum_empty, add_zero]
    have hC_exp : ∀ a : ℕ, (C a).expand 2 (by decide) =
        ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b)))) -
          ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + 7 * a + 5 + 2 * (b * (a - b)))) := by
      intro a
      dsimp only [C]
      rw [Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_ <;>
        rw [map_pow, PowerSeries.expand_X, ← pow_mul]
    simp_rw [hC_exp, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ (fun a ↦ ∑ b ∈ Finset.range (a + 1),
      (X : R⟦X⟧) ^ (2 * (2 * a * a + 7 * a + 5 + 2 * (b * (a - b))))) (d + 1)]
    have htail : (∑ b ∈ Finset.range (d + 1 + 1),
        (X : R⟦X⟧) ^ (2 * (2 * (d + 1) * (d + 1) + 7 * (d + 1) + 5 + 2 * (b * (d + 1 - b))))).coeff d = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]
    rw [map_sub, map_sub, map_add, htail, add_zero]
    simp only [Nat.add_sub_cancel]
  rw [Finset.sum_sub_distrib, map_sub] at hgoal_eq
  rw [map_add]
  linear_combination hgoal_eq

/-- **Exact `q^{4n+1}` 4-Dissection Identity for `φ(-q) ψ₁₀(q)`** over any commutative ring `R`:
$$\operatorname{dissect}_{4,1}\bigl(\phi(-q)\,\psi_{10}(q)\bigr) + \phi(q)\,\phi_{10}(-q)
  = 2\,\psi(q^2)\,X_{10}(q^2).$$
Proved purely algebraically by matching the Hecke double sums of `ψ₁₀`, `φ₁₀`, and `X₁₀`. -/
theorem dissect_four_one_phiNeg_mul_psi10 :
    dissect 4 1 (negSubst R (ramanujanPhi R) * psi10 R) +
        negSubst R (negSubst R (ramanujanPhi R) * phi10 R) =
      2 * (ramanujanPsi R * X10 R).expand 2 (by decide) := by
  let A : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (r * (r + 1) + k * (r - k)) - X ^ (r * (r + 1) + 3 * r + 3 + k * (r - k)))
  let B : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ ((r + 1) * (r + 1) + k * (r - k)) - X ^ ((r + 1) * (r + 2) + k * (r - k)))
  let D : ℕ → R⟦X⟧ := fun r ↦
    ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (2 * r * r + r + 2 * (k * (r - k))) -
        X ^ (2 * r * r + 9 * r + 8 + 2 * (k * (r - k))))
  have hA_ord : ∀ r d, d < r → (A r).coeff d = 0 := by
    intro r d hd; dsimp only [A]; rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r); refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hB_ord : ∀ r d, d < r → (B r).coeff d = 0 := by
    intro r d hd; dsimp only [B]; rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r); refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hD_ord : ∀ r d, d < r → (D r).coeff d = 0 := by
    intro r d hd; dsimp only [D]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hpair : ∀ (K : ℕ) (f : ℕ → R⟦X⟧),
      ∑ m ∈ Finset.range (2 * K), f m = ∑ a ∈ Finset.range K, (f (2 * a) + f (2 * a + 1)) := by
    intro K f
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]; ring
  have hsum_odd : ∀ a : ℕ,
      ((∑ j ∈ Finset.range (2 * a + 1 + 1),
          (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + j * (2 * a + 1 - j))) -
        ∑ j ∈ Finset.range (2 * a + 1 + 1),
          (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + 3 * (2 * a + 1) + 3 + j * (2 * a + 1 - j))) +
      negSubst R (A (2 * a + 1)) = 0 := by
    intro a
    dsimp only [A]
    rw [map_mul, map_pow, map_neg, map_one, map_sum,
      show (-1 : R⟦X⟧) ^ (2 * a + 1) = -1 by
        rw [pow_succ, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]; ring,
      neg_one_mul]
    have hA_simp : ∑ k ∈ Finset.range (2 * a + 1 + 1),
        negSubst R ((X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + k * (2 * a + 1 - k)) -
          X ^ ((2 * a + 1) * (2 * a + 1 + 1) + 3 * (2 * a + 1) + 3 + k * (2 * a + 1 - k))) =
        ∑ k ∈ Finset.range (2 * a + 1 + 1),
          ((X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + k * (2 * a + 1 - k)) -
            X ^ ((2 * a + 1) * (2 * a + 1 + 1) + 3 * (2 * a + 1) + 3 + k * (2 * a + 1 - k))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ 2 * a + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hev_k : 2 ∣ k * (2 * a + 1 - k) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * a + 1 - (j + j)), by ring⟩
        · exact ⟨(2 * j + 1) * (a - j), by
            have : 2 * a + 1 - (2 * j + 1) = 2 * (a - j) := by omega
            rw [this]; ring⟩
      obtain ⟨c, hc⟩ := hev_k
      rw [map_sub, negSubst_X_pow, negSubst_X_pow]
      have h1 : (-1 : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + k * (2 * a + 1 - k)) = 1 := by
        rw [hc, show (2 * a + 1) * (2 * a + 1 + 1) + 2 * c = 2 * ((2 * a + 1) * (a + 1) + c) by ring,
          pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      have h2 : (-1 : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + 3 * (2 * a + 1) + 3 + k * (2 * a + 1 - k)) = 1 := by
        rw [hc, show (2 * a + 1) * (2 * a + 1 + 1) + 3 * (2 * a + 1) + 3 + 2 * c =
            2 * (2 * a * a + 6 * a + 4 + c) by ring,
          pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      rw [h1, h2, one_mul, one_mul]
    rw [hA_simp, Finset.sum_sub_distrib]; ring
  have hsum_even : ∀ a : ℕ,
      ((∑ j ∈ Finset.range (2 * a + 1),
          (X : R⟦X⟧) ^ (2 * a * (2 * a + 1) + j * (2 * a - j))) -
        ∑ j ∈ Finset.range (2 * a + 1),
          (X : R⟦X⟧) ^ (2 * a * (2 * a + 1) + 3 * (2 * a) + 3 + j * (2 * a - j))) +
      negSubst R (A (2 * a)) =
      2 * (∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + a + 2 * (b * (a - b)))) -
        ∑ b ∈ Finset.range a, (X : R⟦X⟧) ^ (2 * (2 * (a - 1) * (a - 1) + 9 * (a - 1) + 8 + 2 * (b * (a - 1 - b))))) := by
    intro a
    dsimp only [A]
    rw [map_mul, map_pow, map_neg, map_one,
      show (-1 : R⟦X⟧) ^ (2 * a) = 1 by rw [pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow],
      one_mul, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hsplit : Finset.range (2 * a + 1) =
        (Finset.range (a + 1)).image (fun b ↦ 2 * b) ∪
          (Finset.range a).image (fun b ↦ 2 * b + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · left; exact ⟨b, by omega, by omega⟩
        · right; exact ⟨b, by omega, by omega⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (a + 1)).image (fun b ↦ 2 * b))
        ((Finset.range a).image (fun b ↦ 2 * b + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_image, Finset.mem_range] at hj1 hj2
      rcases hj1 with ⟨b1, _, rfl⟩
      rcases hj2 with ⟨b2, _, hb⟩
      omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      Finset.sum_image (fun x _ y _ h ↦ by omega),
      mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hble : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hsub : 2 * a - 2 * b = 2 * (a - b) := by omega
      rw [map_sub, negSubst_X_pow, negSubst_X_pow, hsub]
      have hp1 : (-1 : R⟦X⟧) ^ (2 * a * (2 * a + 1) + 2 * b * (2 * (a - b))) = 1 := by
        rw [show 2 * a * (2 * a + 1) + 2 * b * (2 * (a - b)) =
            2 * (2 * a * a + a + 2 * (b * (a - b))) by ring,
          pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      have hp2 : (-1 : R⟦X⟧) ^ (2 * a * (2 * a + 1) + 3 * (2 * a) + 3 + 2 * b * (2 * (a - b))) = -1 := by
        rw [show 2 * a * (2 * a + 1) + 3 * (2 * a) + 3 + 2 * b * (2 * (a - b)) =
            2 * (2 * a * a + 4 * a + 1 + 2 * (b * (a - b))) + 1 by ring,
          pow_succ, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]; ring
      have he : 2 * a * (2 * a + 1) + 2 * b * (2 * (a - b)) =
          2 * (2 * a * a + a + 2 * (b * (a - b))) := by ring
      rw [hp1, hp2, he]; ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hblt : b < a := Finset.mem_range.mp hb
      have hsub : 2 * a - (2 * b + 1) = 2 * (a - 1 - b) + 1 := by omega
      have h1 := odd_prod_eq hblt
      rw [map_sub, negSubst_X_pow, negSubst_X_pow, hsub, h1]
      have hp1 : (-1 : R⟦X⟧) ^ (2 * a * (2 * a + 1) + (4 * (b * (a - 1 - b)) + 2 * a - 1)) = -1 := by
        have hodd : 2 * a * (2 * a + 1) + (4 * (b * (a - 1 - b)) + 2 * a - 1) =
            2 * (2 * (a * a) + 2 * a - 1 + 2 * (b * (a - 1 - b))) + 1 := by
          have : 1 ≤ a := by omega
          have : 2 * a * (2 * a + 1) = 4 * (a * a) + 2 * a := by ring
          omega
        rw [hodd, pow_succ, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]; ring
      have hp2 : (-1 : R⟦X⟧) ^ (2 * a * (2 * a + 1) + 3 * (2 * a) + 3 + (4 * (b * (a - 1 - b)) + 2 * a - 1)) = 1 := by
        have heven : 2 * a * (2 * a + 1) + 3 * (2 * a) + 3 + (4 * (b * (a - 1 - b)) + 2 * a - 1) =
            2 * (2 * (a * a) + 5 * a + 1 + 2 * (b * (a - 1 - b))) := by
          have : 1 ≤ 2 * a := by omega
          have : 2 * a * (2 * a + 1) + 3 * (2 * a) + 3 = 4 * (a * a) + 8 * a + 3 := by ring
          omega
        rw [heven, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring, one_pow]
      have he : 2 * a * (2 * a + 1) + 3 * (2 * a) + 3 + (4 * (b * (a - 1 - b)) + 2 * a - 1) =
          2 * (2 * (a - 1) * (a - 1) + 9 * (a - 1) + 8 + 2 * (b * (a - 1 - b))) := by
        obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have : 2 * (c + 1) * (2 * (c + 1) + 1) + 3 * (2 * (c + 1)) + 3 = 4 * (c * c) + 16 * c + 15 := by ring
        have : 2 * (2 * c * c + 9 * c + 8 + 2 * (b * (c - b))) =
            4 * (c * c) + 18 * c + 16 + 4 * (b * (c - b)) := by ring
        omega
      rw [hp1, hp2, he]; ring
  ext d
  set M := 2 * d + 4
  have hLHS1 : (dissect 4 1 (negSubst R (ramanujanPhi R) * psi10 R)).coeff d =
      (∑ m ∈ Finset.range M,
        ((∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ (m * (m + 1) + j * (m - j))) -
          ∑ j ∈ Finset.range (m + 1),
            (X : R⟦X⟧) ^ (m * (m + 1) + 3 * m + 3 + j * (m - j)))).coeff d := by
    have htrunc : (dissect 4 1 (negSubst R (ramanujanPhi R) * psi10 R)).coeff d =
        (∑ r ∈ Finset.range (2 * (M + 1)), dissect 4 1 (B r)).coeff d := by
      rw [← dissect_sum, phiNeg_mul_psi10_eq_compact R, coeff_dissect, coeff_dissect]
      exact coeff_psSum_eq_sum hB_ord (by omega)
    rw [htrunc, hpair (M + 1)]
    have hsimp : ∑ m ∈ Finset.range (M + 1), (dissect 4 1 (B (2 * m)) + dissect 4 1 (B (2 * m + 1))) =
        ∑ m ∈ Finset.range (M + 1),
          ((∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ (m * (m + 1) + j * (m - j))) -
            ∑ j ∈ Finset.range m, (X : R⟦X⟧) ^ (m * (m + 2) + j * (m - 1 - j))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dissect_four_one_psi10_term_odd R m, add_zero, dissect_four_one_psi10_term_even R m]
    rw [hsimp, Finset.sum_sub_distrib,
      Finset.sum_range_succ (fun m ↦ ∑ j ∈ Finset.range (m + 1), (X : R⟦X⟧) ^ (m * (m + 1) + j * (m - j))),
      Finset.sum_range_succ' (fun m ↦ ∑ j ∈ Finset.range m, (X : R⟦X⟧) ^ (m * (m + 2) + j * (m - 1 - j))),
      Finset.range_zero, Finset.sum_empty, add_zero]
    have htail : (∑ j ∈ Finset.range (M + 1), (X : R⟦X⟧) ^ (M * (M + 1) + j * (M - j))).coeff d = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by dsimp only [M]; nlinarith)]
    rw [map_sub, map_add, htail, add_zero, ← map_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    congr 1; ring
  have hLHS2 : (negSubst R (negSubst R (ramanujanPhi R) * phi10 R)).coeff d =
      (∑ m ∈ Finset.range M, negSubst R (A m)).coeff d := by
    rw [← map_sum, phiNeg_mul_phi10_eq_compact R, coeff_negSubst, coeff_negSubst]
    congr 1; exact coeff_psSum_eq_sum hA_ord (by omega)
  have hRHS : (2 * (ramanujanPsi R * X10 R).expand 2 (by decide)).coeff d =
      (2 * ∑ a ∈ Finset.range (d + 2), (D a).expand 2 (by decide)).coeff d := by
    rw [two_mul_coeff, two_mul_coeff, ← map_sum, psi_mul_X10_eq_compact R]
    congr 1
    by_cases h2 : 2 ∣ d
    · obtain ⟨k, rfl⟩ := h2
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
      exact coeff_psSum_eq_sum hD_ord (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2,
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
  rw [map_add, hLHS1, hLHS2, hRHS, ← map_add, ← Finset.sum_add_distrib,
    show M = 2 * (d + 2) by omega, hpair (d + 2)]
  have hstep : ∑ a ∈ Finset.range (d + 2),
      ((((∑ j ∈ Finset.range (2 * a + 1), (X : R⟦X⟧) ^ (2 * a * (2 * a + 1) + j * (2 * a - j))) -
          ∑ j ∈ Finset.range (2 * a + 1), (X : R⟦X⟧) ^ (2 * a * (2 * a + 1) + 3 * (2 * a) + 3 + j * (2 * a - j))) +
          negSubst R (A (2 * a))) +
        (((∑ j ∈ Finset.range (2 * a + 1 + 1), (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + j * (2 * a + 1 - j))) -
          ∑ j ∈ Finset.range (2 * a + 1 + 1), (X : R⟦X⟧) ^ ((2 * a + 1) * (2 * a + 1 + 1) + 3 * (2 * a + 1) + 3 + j * (2 * a + 1 - j))) +
          negSubst R (A (2 * a + 1)))) =
      2 * ∑ a ∈ Finset.range (d + 2),
        (∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + a + 2 * (b * (a - b)))) -
          ∑ b ∈ Finset.range a, (X : R⟦X⟧) ^ (2 * (2 * (a - 1) * (a - 1) + 9 * (a - 1) + 8 + 2 * (b * (a - 1 - b))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsum_odd a, add_zero, hsum_even a]
  rw [hstep, two_mul_coeff, two_mul_coeff]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (fun a ↦
      ∑ b ∈ Finset.range a, (X : R⟦X⟧) ^ (2 * (2 * (a - 1) * (a - 1) + 9 * (a - 1) + 8 + 2 * (b * (a - 1 - b))))),
    Finset.range_zero, Finset.sum_empty, add_zero]
  have hD_exp : ∀ a : ℕ, (D a).expand 2 (by decide) =
      ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + a + 2 * (b * (a - b)))) -
        ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (2 * (2 * a * a + 9 * a + 8 + 2 * (b * (a - b)))) := by
    intro a; dsimp only [D]
    rw [Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_ <;>
      rw [map_pow, PowerSeries.expand_X, ← pow_mul]
  simp_rw [hD_exp, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ (fun a ↦ ∑ b ∈ Finset.range (a + 1),
    (X : R⟦X⟧) ^ (2 * (2 * a * a + 9 * a + 8 + 2 * (b * (a - b))))) (d + 1)]
  have htail : (∑ b ∈ Finset.range (d + 1 + 1),
      (X : R⟦X⟧) ^ (2 * (2 * (d + 1) * (d + 1) + 9 * (d + 1) + 8 + 2 * (b * (d + 1 - b))))).coeff d = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]
  rw [map_sub, map_sub, map_add, htail, add_zero]
  simp only [Nat.add_sub_cancel]

/-- **Exact Odd-Part Vanishing for `LN_p009_mt10_05`** over any commutative ring `R`:
multiplying the LHS of `LN_p009_mt10_05` by `φ(-q)` yields a purely even power series:
$$\operatorname{dissect}_{2,1}\!\left(\phi(-q)\bigl(q^2\phi_{10}(q) - q\,\psi_{10}(-q^4) + \chi_{10}(q^8)\bigr)\right) = 0.$$
This proves the entire odd half of `LN_p009_mt10_05` (matching `φ(-q) · RHS_05`, which is purely even
since `φ(-q) φ(q) = φ(-q²)²`). -/
theorem dissect_two_one_LN_p009_mt10_05 :
    dissect 2 1 (negSubst R (ramanujanPhi R) *
      (X ^ 2 * phi10 R - X * (negSubst R (psi10 R)).expand 4 (by decide) +
        (chi10 R).expand 8 (by decide))) = 0 := by
  have hphi := negSubst_ramanujanPhi_dissect_two R
  have hneg_phi : negSubst R (negSubst R (ramanujanPhi R) * psi10 R) =
      ramanujanPhi R * negSubst R (psi10 R) := by
    rw [map_mul, negSubst_negSubst]
  have hdecomp : negSubst R (ramanujanPhi R) *
      (X ^ 2 * phi10 R - X * (negSubst R (psi10 R)).expand 4 (by decide) +
        (chi10 R).expand 8 (by decide)) =
      X ^ 2 * (negSubst R (ramanujanPhi R) * phi10 R) -
        X * (negSubst R (negSubst R (ramanujanPhi R) * psi10 R)).expand 4 (by decide) +
        2 * X ^ 2 * ((ramanujanPsi R).expand 2 (by decide) * negSubst R (psi10 R)).expand 4 (by decide) +
        (ramanujanPhi R * (chi10 R).expand 2 (by decide)).expand 4 (by decide) -
        2 * X * (ramanujanPsi R * chi10 R).expand 8 (by decide) := by
    have hsplit : negSubst R (ramanujanPhi R) *
        (X ^ 2 * phi10 R - X * (negSubst R (psi10 R)).expand 4 (by decide) +
          (chi10 R).expand 8 (by decide)) =
        X ^ 2 * (negSubst R (ramanujanPhi R) * phi10 R) -
          X * (negSubst R (ramanujanPhi R) * (negSubst R (psi10 R)).expand 4 (by decide)) +
          negSubst R (ramanujanPhi R) * (chi10 R).expand 8 (by decide) := by ring
    rw [hsplit]
    conv_lhs =>
      arg 1; arg 2; arg 2; arg 1; rw [hphi]
    conv_lhs =>
      arg 2; arg 1; rw [hphi]
    rw [hneg_phi]
    simp only [map_mul, expand_expand_eq]
    ring
  have hd_X2 : ∀ f : R⟦X⟧, dissect 2 1 ((X : R⟦X⟧) ^ 2 * f) = X * dissect 2 1 f := by
    intro f; ext n
    rw [coeff_dissect, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ n' =>
      rw [ite_eq_left (by omega), PowerSeries.coeff_succ_X_mul, coeff_dissect,
        show 2 * (n' + 1) + 1 - 2 = 2 * n' + 1 by omega]
  have hd_ev : ∀ f : R⟦X⟧, dissect 2 1 (f.expand 4 (by decide)) = 0 := by
    intro f; ext n
    rw [coeff_dissect, map_zero, PowerSeries.coeff_expand_of_not_dvd 4 (by decide) f (by omega)]
  have hd_X2_ev : ∀ f : R⟦X⟧, dissect 2 1 (2 * (X : R⟦X⟧) ^ 2 * f.expand 4 (by decide)) = 0 := by
    intro f; ext n
    rw [coeff_dissect, map_zero, mul_assoc, two_mul_coeff, PowerSeries.coeff_X_pow_mul']
    by_cases h : 2 ≤ 2 * n + 1
    · rw [ite_eq_left h, PowerSeries.coeff_expand_of_not_dvd 4 (by decide) f (by omega), mul_zero]
    · rw [ite_eq_right h, mul_zero]
  have hd_X_ev : ∀ f : R⟦X⟧, dissect 2 1 ((X : R⟦X⟧) * f.expand 4 (by decide)) = f.expand 2 (by decide) := by
    intro f; ext n
    rw [coeff_dissect, PowerSeries.coeff_succ_X_mul]
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      rw [show 2 * (2 * k) = 4 * k by ring, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) f (by omega),
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) f h2]
  have hd_2X_ev8 : ∀ f : R⟦X⟧,
      dissect 2 1 (2 * (X : R⟦X⟧) * f.expand 8 (by decide)) =
        2 * (f.expand 2 (by decide)).expand 2 (by decide) := by
    intro f
    rw [mul_assoc, show (2 : R⟦X⟧) * ((X : R⟦X⟧) * f.expand 8 (by decide)) =
        (2 : R) • ((X : R⟦X⟧) * (f.expand 2 (by decide)).expand 4 (by decide)) by
          rw [expand_expand_eq]; ext n; rw [PowerSeries.coeff_smul, smul_eq_mul, two_mul_coeff],
      dissect_smul, hd_X_ev]
    ext n; rw [PowerSeries.coeff_smul, smul_eq_mul, two_mul_coeff]
  have hd_phi10 : (X : R⟦X⟧) * dissect 2 1 (negSubst R (ramanujanPhi R) * phi10 R) =
      ((X : R⟦X⟧) * dissect 4 3 (negSubst R (ramanujanPhi R) * phi10 R)).expand 2 (by decide) := by
    have h0 := dissect_four_one_phiNeg_mul_phi10 R
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_zero_X_mul]
    | succ n' =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_dissect]
      by_cases h2 : 2 ∣ n' + 1
      · obtain ⟨k, hk⟩ := h2
        cases k with
        | zero => omega
        | succ k' =>
          rw [hk, PowerSeries.coeff_expand_mul, PowerSeries.coeff_succ_X_mul, coeff_dissect,
            show 2 * n' + 1 = 4 * k' + 3 by omega]
      · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
        obtain ⟨k, hk⟩ : ∃ k, n' = 2 * k := ⟨n' / 2, by omega⟩
        rw [hk, show 2 * (2 * k) + 1 = 4 * k + 1 by ring]
        have hk0 := congrArg (PowerSeries.coeff k) h0
        simpa [coeff_dissect] using hk0
  rw [hdecomp, dissect_sub, dissect_add, dissect_add, dissect_sub, hd_X2, hd_phi10, hd_X_ev,
    hd_X2_ev, hd_ev, hd_2X_ev8, add_zero, add_zero, X_mul_dissect_four_three_phiNeg_mul_phi10 R]
  simp only [map_add, map_mul, map_ofNat]
  ring

/-- **Exact Odd-Part Vanishing for `LN_p009_mt10_06`** over any commutative ring `R`:
multiplying the LHS of `LN_p009_mt10_06` by `φ(-q)` yields a purely even power series:
$$\operatorname{dissect}_{2,1}\!\left(\phi(-q)\bigl(\psi_{10}(q) + q\,\phi_{10}(-q^4) + X_{10}(q^8)\bigr)\right) = 0.$$
This proves the entire odd half of `LN_p009_mt10_06` (matching `φ(-q) · RHS_06`, which is purely even
since `φ(-q) φ(q) = φ(-q²)²`). -/
theorem dissect_two_one_LN_p009_mt10_06 :
    dissect 2 1 (negSubst R (ramanujanPhi R) *
      (psi10 R + X * (negSubst R (phi10 R)).expand 4 (by decide) +
        (X10 R).expand 8 (by decide))) = 0 := by
  have hphi := negSubst_ramanujanPhi_dissect_two R
  have hneg_phi : negSubst R (negSubst R (ramanujanPhi R) * phi10 R) =
      ramanujanPhi R * negSubst R (phi10 R) := by
    rw [map_mul, negSubst_negSubst]
  have hdecomp : negSubst R (ramanujanPhi R) *
      (psi10 R + X * (negSubst R (phi10 R)).expand 4 (by decide) +
        (X10 R).expand 8 (by decide)) =
      negSubst R (ramanujanPhi R) * psi10 R +
        X * (negSubst R (negSubst R (ramanujanPhi R) * phi10 R)).expand 4 (by decide) -
        2 * X ^ 2 * ((ramanujanPsi R).expand 2 (by decide) * negSubst R (phi10 R)).expand 4 (by decide) +
        (ramanujanPhi R * (X10 R).expand 2 (by decide)).expand 4 (by decide) -
        2 * X * (ramanujanPsi R * X10 R).expand 8 (by decide) := by
    have hsplit : negSubst R (ramanujanPhi R) *
        (psi10 R + X * (negSubst R (phi10 R)).expand 4 (by decide) +
          (X10 R).expand 8 (by decide)) =
        negSubst R (ramanujanPhi R) * psi10 R +
          X * (negSubst R (ramanujanPhi R) * (negSubst R (phi10 R)).expand 4 (by decide)) +
          negSubst R (ramanujanPhi R) * (X10 R).expand 8 (by decide) := by ring
    rw [hsplit]
    conv_lhs =>
      arg 1; arg 2; arg 2; arg 1; rw [hphi]
    conv_lhs =>
      arg 2; arg 1; rw [hphi]
    rw [hneg_phi]
    simp only [map_mul, expand_expand_eq]
    ring
  have hd_ev : ∀ f : R⟦X⟧, dissect 2 1 (f.expand 4 (by decide)) = 0 := by
    intro f; ext n
    rw [coeff_dissect, map_zero, PowerSeries.coeff_expand_of_not_dvd 4 (by decide) f (by omega)]
  have hd_X2_ev : ∀ f : R⟦X⟧, dissect 2 1 (2 * (X : R⟦X⟧) ^ 2 * f.expand 4 (by decide)) = 0 := by
    intro f; ext n
    rw [coeff_dissect, map_zero, mul_assoc, two_mul_coeff, PowerSeries.coeff_X_pow_mul']
    by_cases h : 2 ≤ 2 * n + 1
    · rw [ite_eq_left h, PowerSeries.coeff_expand_of_not_dvd 4 (by decide) f (by omega), mul_zero]
    · rw [ite_eq_right h, mul_zero]
  have hd_X_ev : ∀ f : R⟦X⟧, dissect 2 1 ((X : R⟦X⟧) * f.expand 4 (by decide)) = f.expand 2 (by decide) := by
    intro f; ext n
    rw [coeff_dissect, PowerSeries.coeff_succ_X_mul]
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      rw [show 2 * (2 * k) = 4 * k by ring, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
    · rw [PowerSeries.coeff_expand_of_not_dvd 4 (by decide) f (by omega),
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) f h2]
  have hd_2X_ev8 : ∀ f : R⟦X⟧,
      dissect 2 1 (2 * (X : R⟦X⟧) * f.expand 8 (by decide)) =
        2 * (f.expand 2 (by decide)).expand 2 (by decide) := by
    intro f
    rw [mul_assoc, show (2 : R⟦X⟧) * ((X : R⟦X⟧) * f.expand 8 (by decide)) =
        (2 : R) • ((X : R⟦X⟧) * (f.expand 2 (by decide)).expand 4 (by decide)) by
          rw [expand_expand_eq]; ext n; rw [PowerSeries.coeff_smul, smul_eq_mul, two_mul_coeff],
      dissect_smul, hd_X_ev]
    ext n; rw [PowerSeries.coeff_smul, smul_eq_mul, two_mul_coeff]
  have hd_psi10 : dissect 2 1 (negSubst R (ramanujanPhi R) * psi10 R) =
      (dissect 4 1 (negSubst R (ramanujanPhi R) * psi10 R)).expand 2 (by decide) := by
    have h0 := dissect_four_three_phiNeg_mul_psi10 R
    ext n
    rw [coeff_dissect]
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      rw [PowerSeries.coeff_expand_mul, coeff_dissect, show 2 * (2 * k) + 1 = 4 * k + 1 by ring]
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [hk, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring]
      have hk0 := congrArg (PowerSeries.coeff k) h0
      simpa [coeff_dissect] using hk0
  rw [hdecomp, dissect_sub, dissect_add, dissect_sub, dissect_add, hd_psi10, hd_X_ev,
    hd_X2_ev, hd_ev, hd_2X_ev8, sub_zero, add_zero, ← map_add,
    dissect_four_one_phiNeg_mul_psi10 R, map_mul, map_ofNat]
  ring

private lemma sum_range_mul_three {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ r ∈ Finset.range (3 * M), f r =
      ∑ a ∈ Finset.range M, (f (3 * a) + f (3 * a + 1) + f (3 * a + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    simp only [add_assoc]

private lemma neg_one_pow_three_mul (a : ℕ) :
    (-1 : R⟦X⟧) ^ (3 * a) = (-1 : R⟦X⟧) ^ a := by
  rw [show 3 * a = a + 2 * a by ring, pow_add, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring,
    one_pow, mul_one]

/-- **Exact `q^{3n+1}` 3-Dissection Identity for `φ(-q) φ₁₀(q)`** over any commutative ring `R`:
$$q \cdot \operatorname{dissect}_{3,1}\bigl(\phi(-q)\,\phi_{10}(q)\bigr)
  = \phi(-q^3)\,\psi_{10}(q^3).$$
This is the exact Hecke-sum 3-dissection identity underlying Choi's reduction of `LN_p009_mt10_02`. -/
theorem X_mul_dissect_three_one_phiNeg_mul_phi10 :
    (X : R⟦X⟧) * dissect 3 1 (negSubst R (ramanujanPhi R) * phi10 R) =
      (negSubst R (ramanujanPhi R) * psi10 R).expand 3 (by decide) := by
  let A : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (r * (r + 1) + k * (r - k)) - X ^ (r * (r + 1) + 3 * r + 3 + k * (r - k)))
  let B : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ ((r + 1) * (r + 1) + k * (r - k)) - X ^ ((r + 1) * (r + 2) + k * (r - k)))
  have hA_ord : ∀ r d, d < r → (A r).coeff d = 0 := by
    intro r d hd; dsimp only [A]; rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r); refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hB_ord : ∀ r d, d < r → (B r).coeff d = 0 := by
    intro r d hd; dsimp only [B]; rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r); refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have h0 : ∀ a : ℕ, dissect 3 1 (A (3 * a)) = 0 := by
    intro a; ext n; dsimp only [A]
    rw [coeff_dissect, map_zero, neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ (3 * a))
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ 3 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmod : (k * (3 * a - k)) % 3 = 0 ∨ (k * (3 * a - k)) % 3 = 2 := by
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hsub : (3 * a - k) % 3 = (3 - k % 3) % 3 := by omega
      rcases hm with hm | hm | hm
      · left; rw [Nat.mul_mod, hm]; simp
      · right; rw [Nat.mul_mod, hm, hsub, hm]
      · right; rw [Nat.mul_mod, hm, hsub, hm]
    have ha0 : (3 * a) * (3 * a + 1) = 3 * (a * (3 * a + 1)) := by ring
    rw [ha0, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have h1 : ∀ a : ℕ, dissect 3 1 (A (3 * a + 1)) = 0 := by
    intro a; ext n; dsimp only [A]
    rw [coeff_dissect, map_zero, neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ (3 * a + 1))
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ 3 * a + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmod : (k * (3 * a + 1 - k)) % 3 = 0 ∨ (k * (3 * a + 1 - k)) % 3 = 1 := by
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hsub : (3 * a + 1 - k) % 3 = (4 - k % 3) % 3 := by omega
      rcases hm with hm | hm | hm
      · left; rw [Nat.mul_mod, hm]; simp
      · left; rw [Nat.mul_mod, hm, hsub, hm]
      · right; rw [Nat.mul_mod, hm, hsub, hm]
    have h3a : (3 * a + 1) * (3 * a + 1 + 1) = 3 * (3 * a * a + 3 * a) + 2 := by ring
    rw [h3a, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have h2 : ∀ a : ℕ, (X : R⟦X⟧) * dissect 3 1 (A (3 * a + 2)) = (B a).expand 3 (by decide) := by
    intro a
    dsimp only [A, B]
    have hs : (-1 : R⟦X⟧) ^ (3 * a + 2) = (-1 : R⟦X⟧) ^ a := by
      rw [pow_succ, pow_succ, neg_one_pow_three_mul]; ring
    rw [hs, map_mul, map_pow, map_neg, map_one, map_sum]
    ext d
    rw [neg_one_pow_mul_coeff]
    have hLHS_sign : ((X : R⟦X⟧) * dissect 3 1 ((-1 : R⟦X⟧) ^ a * ∑ k ∈ Finset.range (3 * a + 2 + 1),
        ((X : R⟦X⟧) ^ ((3 * a + 2) * (3 * a + 2 + 1) + k * (3 * a + 2 - k)) -
          X ^ ((3 * a + 2) * (3 * a + 2 + 1) + 3 * (3 * a + 2) + 3 + k * (3 * a + 2 - k))))).coeff d =
        (-1 : R) ^ a * ((X : R⟦X⟧) * dissect 3 1 (∑ k ∈ Finset.range (3 * a + 2 + 1),
        ((X : R⟦X⟧) ^ ((3 * a + 2) * (3 * a + 2 + 1) + k * (3 * a + 2 - k)) -
          X ^ ((3 * a + 2) * (3 * a + 2 + 1) + 3 * (3 * a + 2) + 3 + k * (3 * a + 2 - k))))).coeff d := by
      cases d with
      | zero => simp
      | succ d' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_dissect, coeff_dissect,
          neg_one_pow_mul_coeff]
    rw [hLHS_sign]
    congr 1
    rw [dissect_sum, Finset.mul_sum, map_sum, map_sum]
    have hfilt : ∑ k ∈ Finset.range (3 * a + 2 + 1),
        ((X : R⟦X⟧) * dissect 3 1 ((X : R⟦X⟧) ^ ((3 * a + 2) * (3 * a + 2 + 1) + k * (3 * a + 2 - k)) -
          X ^ ((3 * a + 2) * (3 * a + 2 + 1) + 3 * (3 * a + 2) + 3 + k * (3 * a + 2 - k)))).coeff d =
        ∑ k ∈ (Finset.range (3 * a + 2 + 1)).filter (fun k ↦ k % 3 = 1),
        ((X : R⟦X⟧) * dissect 3 1 ((X : R⟦X⟧) ^ ((3 * a + 2) * (3 * a + 2 + 1) + k * (3 * a + 2 - k)) -
          X ^ ((3 * a + 2) * (3 * a + 2 + 1) + 3 * (3 * a + 2) + 3 + k * (3 * a + 2 - k)))).coeff d := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
      have hkle : k ≤ 3 * a + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne1 : k % 3 ≠ 1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
      have hmod0 : (k * (3 * a + 2 - k)) % 3 = 0 := by
        have hm : k % 3 = 0 ∨ k % 3 = 2 := by omega
        have hsub : (3 * a + 2 - k) % 3 = (5 - k % 3) % 3 := by omega
        rcases hm with hm | hm
        · rw [Nat.mul_mod, hm]; simp
        · rw [Nat.mul_mod, hm, hsub, hm]
      cases d with
      | zero => simp
      | succ d' =>
        rw [PowerSeries.coeff_succ_X_mul, coeff_dissect, map_sub, PowerSeries.coeff_X_pow,
          PowerSeries.coeff_X_pow]
        have h3a : (3 * a + 2) * (3 * a + 2 + 1) = 3 * (3 * a * a + 5 * a + 2) := by ring
        rw [h3a, ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
    rw [hfilt]
    have himg : (Finset.range (3 * a + 2 + 1)).filter (fun k ↦ k % 3 = 1) =
        (Finset.range (a + 1)).image (fun b ↦ 3 * b + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hmod⟩; exact ⟨k / 3, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hble : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hsub : 3 * a + 2 - (3 * b + 1) = 3 * (a - b) + 1 := by omega
    have h1 : (3 * b + 1) * (3 * (a - b) + 1) = 9 * (b * (a - b)) + 3 * a + 1 := by
      have : b + (a - b) = a := Nat.add_sub_cancel' hble
      nlinarith
    have he1 : (3 * a + 2) * (3 * a + 2 + 1) + (3 * b + 1) * (3 * a + 2 - (3 * b + 1)) =
        3 * (3 * ((a + 1) * (a + 1) + b * (a - b)) - 1) + 1 := by
      rw [hsub, h1]
      have hpos : 1 ≤ (a + 1) * (a + 1) := by nlinarith
      have : (3 * a + 2) * (3 * a + 2 + 1) + (9 * (b * (a - b)) + 3 * a + 1) =
          9 * ((a + 1) * (a + 1) + b * (a - b)) - 2 := by
        have : 9 * ((a + 1) * (a + 1) + b * (a - b)) =
            (3 * a + 2) * (3 * a + 2 + 1) + (9 * (b * (a - b)) + 3 * a + 1) + 2 := by ring
        omega
      omega
    have he2 : (3 * a + 2) * (3 * a + 2 + 1) + 3 * (3 * a + 2) + 3 +
          (3 * b + 1) * (3 * a + 2 - (3 * b + 1)) =
        3 * (3 * ((a + 1) * (a + 2) + b * (a - b)) - 1) + 1 := by
      rw [hsub, h1]
      have hpos : 1 ≤ (a + 1) * (a + 2) := by nlinarith
      have : 9 * ((a + 1) * (a + 2) + b * (a - b)) =
          (3 * a + 2) * (3 * a + 2 + 1) + 3 * (3 * a + 2) + 3 + (9 * (b * (a - b)) + 3 * a + 1) + 2 := by ring
      omega
    rw [map_sub, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, map_sub,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    cases d with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_dissect, map_sub, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_X_pow, he1, he2]
      have hp1 : 1 ≤ (a + 1) * (a + 1) + b * (a - b) := by nlinarith
      have hp2 : 1 ≤ (a + 1) * (a + 2) + b * (a - b) := by nlinarith
      congr 1
      · congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  ext d
  set M := d + 2
  have hLHS : ((X : R⟦X⟧) * dissect 3 1 (negSubst R (ramanujanPhi R) * phi10 R)).coeff d =
      ((X : R⟦X⟧) * ∑ a ∈ Finset.range M,
        (dissect 3 1 (A (3 * a)) + dissect 3 1 (A (3 * a + 1)) + dissect 3 1 (A (3 * a + 2)))).coeff d := by
    rw [← sum_range_mul_three M (fun r ↦ dissect 3 1 (A r)), ← dissect_sum, phiNeg_mul_phi10_eq_compact R]
    cases d with
    | zero => simp
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_dissect, coeff_dissect]
      exact coeff_psSum_eq_sum hA_ord (by omega)
  have hRHS : ((negSubst R (ramanujanPhi R) * psi10 R).expand 3 (by decide)).coeff d =
      (∑ a ∈ Finset.range M, (B a).expand 3 (by decide)).coeff d := by
    rw [← map_sum, phiNeg_mul_psi10_eq_compact R]
    by_cases h3 : 3 ∣ d
    · obtain ⟨k, rfl⟩ := h3
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
      exact coeff_psSum_eq_sum hB_ord (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  rw [hLHS, hRHS, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h0 a, h1 a, zero_add, zero_add, h2 a]

/-- **Exact `q^{3n+2}` 3-Dissection Identity for `φ(-q) ψ₁₀(q)`** over any commutative ring `R`:
$$\operatorname{dissect}_{3,2}\bigl(\phi(-q)\,\psi_{10}(q)\bigr)
  = -\phi(-q^3)\,\phi_{10}(q^3).$$
This is the exact Hecke-sum 3-dissection identity underlying Choi's reduction of `LN_p009_mt10_01`. -/
theorem dissect_three_two_phiNeg_mul_psi10 :
    dissect 3 2 (negSubst R (ramanujanPhi R) * psi10 R) =
      -((negSubst R (ramanujanPhi R) * phi10 R).expand 3 (by decide)) := by
  let A : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (r * (r + 1) + k * (r - k)) - X ^ (r * (r + 1) + 3 * r + 3 + k * (r - k)))
  let B : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ ((r + 1) * (r + 1) + k * (r - k)) - X ^ ((r + 1) * (r + 2) + k * (r - k)))
  have hA_ord : ∀ r d, d < r → (A r).coeff d = 0 := by
    intro r d hd; dsimp only [A]; rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r); refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hB_ord : ∀ r d, d < r → (B r).coeff d = 0 := by
    intro r d hd; dsimp only [B]; rw [neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ r); refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have h2 : ∀ a : ℕ, dissect 3 2 (B (3 * a + 2)) = 0 := by
    intro a; ext n; dsimp only [B]
    rw [coeff_dissect, map_zero, neg_one_pow_mul_coeff, map_sum]
    convert mul_zero ((-1 : R) ^ (3 * a + 2))
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ 3 * a + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmod : (k * (3 * a + 2 - k)) % 3 = 0 ∨ (k * (3 * a + 2 - k)) % 3 = 1 := by
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hsub : (3 * a + 2 - k) % 3 = (5 - k % 3) % 3 := by omega
      rcases hm with hm | hm | hm
      · left; rw [Nat.mul_mod, hm]; simp
      · right; rw [Nat.mul_mod, hm, hsub, hm]
      · left; rw [Nat.mul_mod, hm, hsub, hm]
    have h1' : (3 * a + 2 + 1) * (3 * a + 2 + 1) = 3 * (3 * (a + 1) * (a + 1)) := by ring
    have h2' : (3 * a + 2 + 1) * (3 * a + 2 + 2) = 3 * ((a + 1) * (3 * a + 4)) := by ring
    rw [h1', h2', map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have h0 : ∀ a : ℕ, dissect 3 2 (B (3 * a)) =
      -((-1 : R⟦X⟧) ^ a * ∑ b ∈ Finset.range (a + 1),
        (X : R⟦X⟧) ^ (3 * (a * (a + 1) + b * (a - b)))) := by
    intro a; dsimp only [B]; rw [neg_one_pow_three_mul]; ext n
    rw [coeff_dissect, map_neg, neg_one_pow_mul_coeff, neg_one_pow_mul_coeff, ← mul_neg, map_sum, map_sum]
    congr 1
    have hfilt : ∑ k ∈ Finset.range (3 * a + 1),
        ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + k * (3 * a - k)) -
          X ^ ((3 * a + 1) * (3 * a + 2) + k * (3 * a - k))).coeff (3 * n + 2) =
        ∑ k ∈ (Finset.range (3 * a + 1)).filter (fun k ↦ k % 3 = 0),
        ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + k * (3 * a - k)) -
          X ^ ((3 * a + 1) * (3 * a + 2) + k * (3 * a - k))).coeff (3 * n + 2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
      have hkle : k ≤ 3 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne0 : k % 3 ≠ 0 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
      have hmod2 : (k * (3 * a - k)) % 3 = 2 := by
        have hm : k % 3 = 1 ∨ k % 3 = 2 := by omega
        have hsub : (3 * a - k) % 3 = (3 - k % 3) % 3 := by omega
        rcases hm with hm | hm
        · rw [Nat.mul_mod, hm, hsub, hm]
        · rw [Nat.mul_mod, hm, hsub, hm]
      have ha1 : (3 * a + 1) * (3 * a + 1) = 3 * (3 * a * a + 2 * a) + 1 := by ring
      have ha2 : (3 * a + 1) * (3 * a + 2) = 3 * (3 * a * a + 3 * a) + 2 := by ring
      rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
    rw [hfilt]
    have himg : (Finset.range (3 * a + 1)).filter (fun k ↦ k % 3 = 0) =
        (Finset.range (a + 1)).image (fun b ↦ 3 * b) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hmod⟩; exact ⟨k / 3, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hble : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hsub : 3 * a - 3 * b = 3 * (a - b) := by omega
    have he1 : (3 * a + 1) * (3 * a + 1) + 3 * b * (3 * a - 3 * b) =
        3 * (3 * a * a + 2 * a + 3 * (b * (a - b))) + 1 := by rw [hsub]; ring
    have he2 : (3 * a + 1) * (3 * a + 2) + 3 * b * (3 * a - 3 * b) =
        3 * (3 * (a * (a + 1) + b * (a - b))) + 2 := by rw [hsub]; ring
    rw [he1, he2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    have hne1 : 3 * n + 2 ≠ 3 * (3 * a * a + 2 * a + 3 * (b * (a - b))) + 1 := by omega
    rw [ite_eq_right hne1, zero_sub]
    congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have h1 : ∀ a : ℕ, dissect 3 2 (B (3 * a + 1)) =
      if a = 0 then 0 else
        (-1 : R⟦X⟧) ^ (a - 1) * ∑ b ∈ Finset.range a,
          (X : R⟦X⟧) ^ (3 * ((a - 1) * a + 3 * (a - 1) + 3 + b * (a - 1 - b))) := by
    intro a; dsimp only [B]
    rcases a with _ | m
    · simp only [↓reduceIte, mul_zero, zero_add]
      ext n; rw [coeff_dissect, map_zero, neg_one_pow_mul_coeff, map_sum]
      convert mul_zero ((-1 : R) ^ 1)
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkle : k ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      interval_cases k <;> (rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self])
    · rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      have hs : (-1 : R⟦X⟧) ^ (3 * (m + 1) + 1) = (-1 : R⟦X⟧) ^ m := by
        rw [show 3 * (m + 1) + 1 = 3 * m + 4 by ring, pow_add, neg_one_pow_three_mul,
          show (-1 : R⟦X⟧) ^ 4 = 1 by ring, mul_one]
      rw [hs]; ext n
      rw [coeff_dissect, neg_one_pow_mul_coeff, neg_one_pow_mul_coeff, map_sum, map_sum]
      congr 1
      have hfilt : ∑ k ∈ Finset.range (3 * (m + 1) + 1 + 1),
          ((X : R⟦X⟧) ^ ((3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 1) + k * (3 * (m + 1) + 1 - k)) -
            X ^ ((3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 2) + k * (3 * (m + 1) + 1 - k))).coeff (3 * n + 2) =
          ∑ k ∈ (Finset.range (3 * (m + 1) + 1 + 1)).filter (fun k ↦ k % 3 = 2),
          ((X : R⟦X⟧) ^ ((3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 1) + k * (3 * (m + 1) + 1 - k)) -
            X ^ ((3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 2) + k * (3 * (m + 1) + 1 - k))).coeff (3 * n + 2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        have hkle : k ≤ 3 * (m + 1) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne2 : k % 3 ≠ 2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
        have hmod0 : (k * (3 * (m + 1) + 1 - k)) % 3 = 0 := by
          have hm : k % 3 = 0 ∨ k % 3 = 1 := by omega
          have hsub : (3 * (m + 1) + 1 - k) % 3 = (4 - k % 3) % 3 := by omega
          rcases hm with hm | hm
          · rw [Nat.mul_mod, hm]; simp
          · rw [Nat.mul_mod, hm, hsub, hm]
        have ha1 : (3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 1) = 3 * (3 * m * m + 10 * m + 8) + 1 := by ring
        have ha2 : (3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 2) = 3 * ((3 * m + 5) * (m + 2)) := by ring
        rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
          ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      rw [hfilt]
      have himg : (Finset.range (3 * (m + 1) + 1 + 1)).filter (fun k ↦ k % 3 = 2) =
          (Finset.range (m + 1)).image (fun b ↦ 3 * b + 2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hk, hmod⟩; exact ⟨k / 3, by omega, by omega⟩
        · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
      rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hble : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hsub : 3 * (m + 1) + 1 - (3 * b + 2) = 3 * (m - b) + 2 := by omega
      have hprod : (3 * b + 2) * (3 * (m - b) + 2) = 9 * (b * (m - b)) + 6 * m + 4 := by
        have : b + (m - b) = m := Nat.add_sub_cancel' hble
        nlinarith
      have he1 : (3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 1) +
            (3 * b + 2) * (3 * (m + 1) + 1 - (3 * b + 2)) =
          3 * (3 * (m * (m + 1) + 3 * m + 3 + b * (m - b))) + 2 := by
        rw [hsub, hprod]; ring
      have he2 : (3 * (m + 1) + 1 + 1) * (3 * (m + 1) + 1 + 2) +
            (3 * b + 2) * (3 * (m + 1) + 1 - (3 * b + 2)) =
          3 * (3 * m * m + 13 * m + 11 + 3 * (b * (m - b))) + 1 := by
        rw [hsub, hprod]; ring
      rw [he1, he2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      have hne2 : 3 * n + 2 ≠ 3 * (3 * m * m + 13 * m + 11 + 3 * (b * (m - b))) + 1 := by omega
      rw [ite_eq_right hne2, sub_zero]
      congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  ext d
  set M := d + 2
  have hLHS : (dissect 3 2 (negSubst R (ramanujanPhi R) * psi10 R)).coeff d =
      (∑ a ∈ Finset.range (M + 1),
        (dissect 3 2 (B (3 * a)) + dissect 3 2 (B (3 * a + 1)) + dissect 3 2 (B (3 * a + 2)))).coeff d := by
    rw [← sum_range_mul_three (M + 1) (fun r ↦ dissect 3 2 (B r)), ← dissect_sum,
      phiNeg_mul_psi10_eq_compact R, coeff_dissect, coeff_dissect]
    exact coeff_psSum_eq_sum hB_ord (by omega)
  have hRHS : (-((negSubst R (ramanujanPhi R) * phi10 R).expand 3 (by decide))).coeff d =
      (-(∑ a ∈ Finset.range M, (A a).expand 3 (by decide))).coeff d := by
    rw [← map_sum, map_neg, map_neg, phiNeg_mul_phi10_eq_compact R]
    congr 1
    by_cases h3 : 3 ∣ d
    · obtain ⟨k, rfl⟩ := h3
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
      exact coeff_psSum_eq_sum hA_ord (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  rw [hLHS, hRHS]
  have hsimp : ∑ a ∈ Finset.range (M + 1),
      (dissect 3 2 (B (3 * a)) + dissect 3 2 (B (3 * a + 1)) + dissect 3 2 (B (3 * a + 2))) =
      ∑ a ∈ Finset.range (M + 1),
        (-((-1 : R⟦X⟧) ^ a * ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (a * (a + 1) + b * (a - b))))) +
      ∑ a ∈ Finset.range (M + 1),
        (if a = 0 then 0 else (-1 : R⟦X⟧) ^ (a - 1) * ∑ b ∈ Finset.range a,
          (X : R⟦X⟧) ^ (3 * ((a - 1) * a + 3 * (a - 1) + 3 + b * (a - 1 - b)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h2 a, add_zero, h0 a, h1 a]
  rw [hsimp, Finset.sum_range_succ (fun a ↦
      -((-1 : R⟦X⟧) ^ a * ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (a * (a + 1) + b * (a - b))))) M,
    Finset.sum_range_succ' (fun a ↦
      if a = 0 then 0 else (-1 : R⟦X⟧) ^ (a - 1) * ∑ b ∈ Finset.range a,
        (X : R⟦X⟧) ^ (3 * ((a - 1) * a + 3 * (a - 1) + 3 + b * (a - 1 - b)))) M]
  simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero]
  have htail : (-((-1 : R⟦X⟧) ^ M * ∑ b ∈ Finset.range (M + 1),
      (X : R⟦X⟧) ^ (3 * (M * (M + 1) + b * (M - b))))).coeff d = 0 := by
    rw [map_neg, neg_one_pow_mul_coeff, map_sum]
    rw [Finset.sum_eq_zero fun b _ ↦ by rw [PowerSeries.coeff_X_pow, ite_eq_right (by dsimp only [M]; nlinarith)],
      mul_zero, neg_zero]
  rw [map_add, map_add, htail, add_zero, ← map_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [A]
  rw [map_mul, map_pow, map_neg, map_one, map_sum]
  have hA_exp : ∑ k ∈ Finset.range (a + 1),
      ((X : R⟦X⟧) ^ (a * (a + 1) + k * (a - k)) - X ^ (a * (a + 1) + 3 * a + 3 + k * (a - k))).expand 3 (by decide) =
      (∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (a * (a + 1) + b * (a - b)))) -
        ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (a * (a + 1) + 3 * a + 3 + b * (a - b))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sub, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul]
  rw [hA_exp]; ring

/-- **Exact `q^{3n+2}` 3-Dissection Identity for `ψ(q) X₁₀(q)`** over any commutative ring `R`:
$$q \cdot \operatorname{dissect}_{3,2}\bigl(\psi(q)\,X_{10}(q)\bigr)
  = -\psi(q^3)\,\chi_{10}(q^3).$$
This is the exact Hecke-sum 3-dissection identity underlying Choi's reduction of `LN_p009_mt10_04`. -/
theorem X_mul_dissect_three_two_psi_mul_X10 :
    (X : R⟦X⟧) * dissect 3 2 (ramanujanPsi R * X10 R) =
      -((ramanujanPsi R * chi10 R).expand 3 (by decide)) := by
  let C : ℕ → R⟦X⟧ := fun r ↦
    ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1 + 2 * (k * (r - k))) -
        X ^ (2 * r * r + 7 * r + 5 + 2 * (k * (r - k))))
  let D : ℕ → R⟦X⟧ := fun r ↦
    ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (2 * r * r + r + 2 * (k * (r - k))) -
        X ^ (2 * r * r + 9 * r + 8 + 2 * (k * (r - k))))
  have hC_ord : ∀ r d, d < r → (C r).coeff d = 0 := by
    intro r d hd; dsimp only [C]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hD_ord : ∀ r d, d < r → (D r).coeff d = 0 := by
    intro r d hd; dsimp only [D]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have h2 : ∀ a : ℕ, dissect 3 2 (D (3 * a + 2)) = 0 := by
    intro a; ext n; dsimp only [D]
    rw [coeff_dissect, map_zero, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ 3 * a + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmod : (k * (3 * a + 2 - k)) % 3 = 0 ∨ (k * (3 * a + 2 - k)) % 3 = 1 := by
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hsub : (3 * a + 2 - k) % 3 = (5 - k % 3) % 3 := by omega
      rcases hm with hm | hm | hm
      · left; rw [Nat.mul_mod, hm]; simp
      · right; rw [Nat.mul_mod, hm, hsub, hm]
      · left; rw [Nat.mul_mod, hm, hsub, hm]
    have ha1 : 2 * (3 * a + 2) * (3 * a + 2) + (3 * a + 2) = 3 * (6 * a * a + 9 * a + 3) + 1 := by ring
    have ha2 : 2 * (3 * a + 2) * (3 * a + 2) + 9 * (3 * a + 2) + 8 = 3 * (6 * a * a + 17 * a + 11) + 1 := by ring
    rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have h0 : ∀ a : ℕ, (X : R⟦X⟧) * dissect 3 2 (D (3 * a)) =
      -(∑ b ∈ Finset.range (a + 1),
        (X : R⟦X⟧) ^ (3 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b))))) := by
    intro a; dsimp only [D]; ext d
    rw [map_neg, map_sum]
    cases d with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, Finset.sum_eq_zero fun b _ ↦ by
        rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)], neg_zero]
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_dissect, map_sum]
      have hfilt : ∑ k ∈ Finset.range (3 * a + 1),
          ((X : R⟦X⟧) ^ (2 * (3 * a) * (3 * a) + 3 * a + 2 * (k * (3 * a - k))) -
            X ^ (2 * (3 * a) * (3 * a) + 9 * (3 * a) + 8 + 2 * (k * (3 * a - k)))).coeff (3 * d' + 2) =
          ∑ k ∈ (Finset.range (3 * a + 1)).filter (fun k ↦ k % 3 = 0),
          ((X : R⟦X⟧) ^ (2 * (3 * a) * (3 * a) + 3 * a + 2 * (k * (3 * a - k))) -
            X ^ (2 * (3 * a) * (3 * a) + 9 * (3 * a) + 8 + 2 * (k * (3 * a - k)))).coeff (3 * d' + 2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        have hkle : k ≤ 3 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne0 : k % 3 ≠ 0 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
        have hmod2 : (k * (3 * a - k)) % 3 = 2 := by
          have hm : k % 3 = 1 ∨ k % 3 = 2 := by omega
          have hsub : (3 * a - k) % 3 = (3 - k % 3) % 3 := by omega
          rcases hm with hm | hm
          · rw [Nat.mul_mod, hm, hsub, hm]
          · rw [Nat.mul_mod, hm, hsub, hm]
        have ha1 : 2 * (3 * a) * (3 * a) + 3 * a = 3 * (6 * a * a + a) := by ring
        have ha2 : 2 * (3 * a) * (3 * a) + 9 * (3 * a) + 8 = 3 * (6 * a * a + 9 * a + 2) + 2 := by ring
        rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
          ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      rw [hfilt]
      have himg : (Finset.range (3 * a + 1)).filter (fun k ↦ k % 3 = 0) =
          (Finset.range (a + 1)).image (fun b ↦ 3 * b) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hk, hmod⟩; exact ⟨k / 3, by omega, by omega⟩
        · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
      rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hble : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hsub : 3 * a - 3 * b = 3 * (a - b) := by omega
      have he1 : 2 * (3 * a) * (3 * a) + 3 * a + 2 * (3 * b * (3 * a - 3 * b)) =
          3 * (6 * a * a + a + 6 * (b * (a - b))) := by rw [hsub]; ring
      have he2 : 2 * (3 * a) * (3 * a) + 9 * (3 * a) + 8 + 2 * (3 * b * (3 * a - 3 * b)) =
          3 * (3 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b))) - 1) + 2 := by
        rw [hsub]
        have hpos : 1 ≤ 2 * a * a + 3 * a + 1 + 2 * (b * (a - b)) := by nlinarith
        have : 9 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b))) =
            2 * (3 * a) * (3 * a) + 9 * (3 * a) + 8 + 2 * (3 * b * (3 * (a - b))) + 1 := by ring
        omega
      rw [he1, he2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      have hne1 : 3 * d' + 2 ≠ 3 * (6 * a * a + a + 6 * (b * (a - b))) := by omega
      rw [ite_eq_right hne1, zero_sub]
      have hpos : 1 ≤ 2 * a * a + 3 * a + 1 + 2 * (b * (a - b)) := by nlinarith
      congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have h1 : ∀ a : ℕ, (X : R⟦X⟧) * dissect 3 2 (D (3 * a + 1)) =
      if a = 0 then 0 else
        ∑ b ∈ Finset.range a,
          (X : R⟦X⟧) ^ (3 * (2 * (a - 1) * (a - 1) + 7 * (a - 1) + 5 + 2 * (b * (a - 1 - b)))) := by
    intro a; dsimp only [D]
    rcases a with _ | m
    · simp only [↓reduceIte, mul_zero, zero_add]
      ext d
      cases d with
      | zero => simp
      | succ d' =>
        rw [PowerSeries.coeff_succ_X_mul, coeff_dissect, map_zero, map_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkle : k ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        interval_cases k <;> (rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
          ite_eq_right (by omega), ite_eq_right (by omega), sub_self])
    · rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      ext d
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_X_mul, map_sum, Finset.sum_eq_zero fun b _ ↦ by
          rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]]
      | succ d' =>
        rw [PowerSeries.coeff_succ_X_mul, coeff_dissect, map_sum, map_sum]
        have hfilt : ∑ k ∈ Finset.range (3 * (m + 1) + 1 + 1),
            ((X : R⟦X⟧) ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + (3 * (m + 1) + 1) +
                2 * (k * (3 * (m + 1) + 1 - k))) -
              X ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 9 * (3 * (m + 1) + 1) + 8 +
                2 * (k * (3 * (m + 1) + 1 - k)))).coeff (3 * d' + 2) =
            ∑ k ∈ (Finset.range (3 * (m + 1) + 1 + 1)).filter (fun k ↦ k % 3 = 2),
            ((X : R⟦X⟧) ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + (3 * (m + 1) + 1) +
                2 * (k * (3 * (m + 1) + 1 - k))) -
              X ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 9 * (3 * (m + 1) + 1) + 8 +
                2 * (k * (3 * (m + 1) + 1 - k)))).coeff (3 * d' + 2) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
          have hkle : k ≤ 3 * (m + 1) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hne2 : k % 3 ≠ 2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
          have hmod0 : (k * (3 * (m + 1) + 1 - k)) % 3 = 0 := by
            have hm : k % 3 = 0 ∨ k % 3 = 1 := by omega
            have hsub : (3 * (m + 1) + 1 - k) % 3 = (4 - k % 3) % 3 := by omega
            rcases hm with hm | hm
            · rw [Nat.mul_mod, hm]; simp
            · rw [Nat.mul_mod, hm, hsub, hm]
          have ha1 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + (3 * (m + 1) + 1) =
              3 * (6 * m * m + 17 * m + 12) := by ring
          have ha2 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 9 * (3 * (m + 1) + 1) + 8 =
              3 * (6 * m * m + 25 * m + 25) + 1 := by ring
          rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
            ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
        rw [hfilt]
        have himg : (Finset.range (3 * (m + 1) + 1 + 1)).filter (fun k ↦ k % 3 = 2) =
            (Finset.range (m + 1)).image (fun b ↦ 3 * b + 2) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hk, hmod⟩; exact ⟨k / 3, by omega, by omega⟩
          · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
        rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hble : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hsub : 3 * (m + 1) + 1 - (3 * b + 2) = 3 * (m - b) + 2 := by omega
        have hprod : (3 * b + 2) * (3 * (m - b) + 2) = 9 * (b * (m - b)) + 6 * m + 4 := by
          have : b + (m - b) = m := Nat.add_sub_cancel' hble
          nlinarith
        have he1 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + (3 * (m + 1) + 1) +
              2 * ((3 * b + 2) * (3 * (m + 1) + 1 - (3 * b + 2))) =
            3 * (3 * (2 * m * m + 7 * m + 5 + 2 * (b * (m - b))) - 1) + 2 := by
          rw [hsub, hprod]
          have hpos : 1 ≤ 2 * m * m + 7 * m + 5 + 2 * (b * (m - b)) := by nlinarith
          have : 9 * (2 * m * m + 7 * m + 5 + 2 * (b * (m - b))) =
              2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + (3 * (m + 1) + 1) +
                2 * (9 * (b * (m - b)) + 6 * m + 4) + 1 := by ring
          omega
        have he2 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 9 * (3 * (m + 1) + 1) + 8 +
              2 * ((3 * b + 2) * (3 * (m + 1) + 1 - (3 * b + 2))) =
            3 * (6 * m * m + 29 * m + 28 + 6 * (b * (m - b))) := by
          rw [hsub, hprod]; ring
        rw [he1, he2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
        have hne2 : 3 * d' + 2 ≠ 3 * (6 * m * m + 29 * m + 28 + 6 * (b * (m - b))) := by omega
        rw [ite_eq_right hne2, sub_zero]
        have hpos : 1 ≤ 2 * m * m + 7 * m + 5 + 2 * (b * (m - b)) := by nlinarith
        congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  ext d
  set M := d + 2
  have hLHS : ((X : R⟦X⟧) * dissect 3 2 (ramanujanPsi R * X10 R)).coeff d =
      (∑ a ∈ Finset.range (M + 1),
        ((X : R⟦X⟧) * dissect 3 2 (D (3 * a)) + (X : R⟦X⟧) * dissect 3 2 (D (3 * a + 1)) +
          (X : R⟦X⟧) * dissect 3 2 (D (3 * a + 2)))).coeff d := by
    have hpull : ∑ a ∈ Finset.range (M + 1),
        ((X : R⟦X⟧) * dissect 3 2 (D (3 * a)) + (X : R⟦X⟧) * dissect 3 2 (D (3 * a + 1)) +
          (X : R⟦X⟧) * dissect 3 2 (D (3 * a + 2))) =
        (X : R⟦X⟧) * ∑ r ∈ Finset.range (3 * (M + 1)), dissect 3 2 (D r) := by
      rw [sum_range_mul_three (M + 1) (fun r ↦ dissect 3 2 (D r)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    rw [hpull, ← dissect_sum, psi_mul_X10_eq_compact R]
    cases d with
    | zero => simp
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_dissect, coeff_dissect]
      exact coeff_psSum_eq_sum hD_ord (by omega)
  have hRHS : (-((ramanujanPsi R * chi10 R).expand 3 (by decide))).coeff d =
      (-(∑ a ∈ Finset.range M, (C a).expand 3 (by decide))).coeff d := by
    rw [← map_sum, map_neg, map_neg, psi_mul_chi10_eq_compact R]
    congr 1
    by_cases h3 : 3 ∣ d
    · obtain ⟨k, rfl⟩ := h3
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
      exact coeff_psSum_eq_sum hC_ord (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  rw [hLHS, hRHS]
  have hsimp : ∑ a ∈ Finset.range (M + 1),
      ((X : R⟦X⟧) * dissect 3 2 (D (3 * a)) + (X : R⟦X⟧) * dissect 3 2 (D (3 * a + 1)) +
        (X : R⟦X⟧) * dissect 3 2 (D (3 * a + 2))) =
      ∑ a ∈ Finset.range (M + 1),
        (-(∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b)))))) +
      ∑ a ∈ Finset.range (M + 1),
        (if a = 0 then 0 else ∑ b ∈ Finset.range a,
          (X : R⟦X⟧) ^ (3 * (2 * (a - 1) * (a - 1) + 7 * (a - 1) + 5 + 2 * (b * (a - 1 - b))))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h2 a, mul_zero, add_zero, h0 a, h1 a]
  rw [hsimp, Finset.sum_range_succ (fun a ↦
      -(∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b)))))) M,
    Finset.sum_range_succ' (fun a ↦
      if a = 0 then 0 else ∑ b ∈ Finset.range a,
        (X : R⟦X⟧) ^ (3 * (2 * (a - 1) * (a - 1) + 7 * (a - 1) + 5 + 2 * (b * (a - 1 - b))))) M]
  simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero]
  have htail : (-(∑ b ∈ Finset.range (M + 1),
      (X : R⟦X⟧) ^ (3 * (2 * M * M + 3 * M + 1 + 2 * (b * (M - b)))))).coeff d = 0 := by
    rw [map_neg, map_sum, Finset.sum_eq_zero fun b _ ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by dsimp only [M]; nlinarith)], neg_zero]
  rw [map_add, map_add, htail, add_zero, ← map_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [C]
  rw [Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
  have hC1 : ∑ b ∈ Finset.range (a + 1),
      ((X : R⟦X⟧) ^ (2 * a * a + 3 * a + 1 + 2 * (b * (a - b)))).expand 3 (by decide) =
      ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + 3 * a + 1 + 2 * (b * (a - b)))) :=
    Finset.sum_congr rfl fun b _ ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul]
  have hC2 : ∑ b ∈ Finset.range (a + 1),
      ((X : R⟦X⟧) ^ (2 * a * a + 7 * a + 5 + 2 * (b * (a - b)))).expand 3 (by decide) =
      ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + 7 * a + 5 + 2 * (b * (a - b)))) :=
    Finset.sum_congr rfl fun b _ ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [hC1, hC2]; ring

/-- **Exact `q^{3n+1}` 3-Dissection Identity for `ψ(q) χ₁₀(q)`** over any commutative ring `R`:
$$\operatorname{dissect}_{3,1}\bigl(\psi(q)\,\chi_{10}(q)\bigr)
  = \psi(q^3)\,X_{10}(q^3).$$
This is the exact Hecke-sum 3-dissection identity underlying Choi's reduction of `LN_p009_mt10_03`
(corrected form). -/
theorem dissect_three_one_psi_mul_chi10 :
    dissect 3 1 (ramanujanPsi R * chi10 R) =
      (ramanujanPsi R * X10 R).expand 3 (by decide) := by
  let C : ℕ → R⟦X⟧ := fun r ↦
    ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1 + 2 * (k * (r - k))) -
        X ^ (2 * r * r + 7 * r + 5 + 2 * (k * (r - k))))
  let D : ℕ → R⟦X⟧ := fun r ↦
    ∑ k ∈ Finset.range (r + 1),
      ((X : R⟦X⟧) ^ (2 * r * r + r + 2 * (k * (r - k))) -
        X ^ (2 * r * r + 9 * r + 8 + 2 * (k * (r - k))))
  have hC_ord : ∀ r d, d < r → (C r).coeff d = 0 := by
    intro r d hd; dsimp only [C]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have hD_ord : ∀ r d, d < r → (D r).coeff d = 0 := by
    intro r d hd; dsimp only [D]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by nlinarith), ite_eq_right (by nlinarith), sub_self]
  have h2 : ∀ a : ℕ, dissect 3 1 (C (3 * a + 2)) = 0 := by
    intro a; ext n; dsimp only [C]
    rw [coeff_dissect, map_zero, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ 3 * a + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmod : (k * (3 * a + 2 - k)) % 3 = 0 ∨ (k * (3 * a + 2 - k)) % 3 = 1 := by
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hsub : (3 * a + 2 - k) % 3 = (5 - k % 3) % 3 := by omega
      rcases hm with hm | hm | hm
      · left; rw [Nat.mul_mod, hm]; simp
      · right; rw [Nat.mul_mod, hm, hsub, hm]
      · left; rw [Nat.mul_mod, hm, hsub, hm]
    have ha1 : 2 * (3 * a + 2) * (3 * a + 2) + 3 * (3 * a + 2) + 1 = 3 * (6 * a * a + 11 * a + 5) := by ring
    have ha2 : 2 * (3 * a + 2) * (3 * a + 2) + 7 * (3 * a + 2) + 5 = 3 * (6 * a * a + 15 * a + 9) := by ring
    rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  have h0 : ∀ a : ℕ, dissect 3 1 (C (3 * a)) =
      ∑ b ∈ Finset.range (a + 1),
        (X : R⟦X⟧) ^ (3 * (2 * a * a + a + 2 * (b * (a - b)))) := by
    intro a; dsimp only [C]; ext n
    rw [coeff_dissect, map_sum, map_sum]
    have hfilt : ∑ k ∈ Finset.range (3 * a + 1),
        ((X : R⟦X⟧) ^ (2 * (3 * a) * (3 * a) + 3 * (3 * a) + 1 + 2 * (k * (3 * a - k))) -
          X ^ (2 * (3 * a) * (3 * a) + 7 * (3 * a) + 5 + 2 * (k * (3 * a - k)))).coeff (3 * n + 1) =
        ∑ k ∈ (Finset.range (3 * a + 1)).filter (fun k ↦ k % 3 = 0),
        ((X : R⟦X⟧) ^ (2 * (3 * a) * (3 * a) + 3 * (3 * a) + 1 + 2 * (k * (3 * a - k))) -
          X ^ (2 * (3 * a) * (3 * a) + 7 * (3 * a) + 5 + 2 * (k * (3 * a - k)))).coeff (3 * n + 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
      have hkle : k ≤ 3 * a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne0 : k % 3 ≠ 0 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
      have hmod2 : (k * (3 * a - k)) % 3 = 2 := by
        have hm : k % 3 = 1 ∨ k % 3 = 2 := by omega
        have hsub : (3 * a - k) % 3 = (3 - k % 3) % 3 := by omega
        rcases hm with hm | hm
        · rw [Nat.mul_mod, hm, hsub, hm]
        · rw [Nat.mul_mod, hm, hsub, hm]
      have ha1 : 2 * (3 * a) * (3 * a) + 3 * (3 * a) + 1 = 3 * (6 * a * a + 3 * a) + 1 := by ring
      have ha2 : 2 * (3 * a) * (3 * a) + 7 * (3 * a) + 5 = 3 * (6 * a * a + 7 * a + 1) + 2 := by ring
      rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
    rw [hfilt]
    have himg : (Finset.range (3 * a + 1)).filter (fun k ↦ k % 3 = 0) =
        (Finset.range (a + 1)).image (fun b ↦ 3 * b) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hmod⟩; exact ⟨k / 3, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hble : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hsub : 3 * a - 3 * b = 3 * (a - b) := by omega
    have he1 : 2 * (3 * a) * (3 * a) + 3 * (3 * a) + 1 + 2 * (3 * b * (3 * a - 3 * b)) =
        3 * (3 * (2 * a * a + a + 2 * (b * (a - b)))) + 1 := by rw [hsub]; ring
    have he2 : 2 * (3 * a) * (3 * a) + 7 * (3 * a) + 5 + 2 * (3 * b * (3 * a - 3 * b)) =
        3 * (6 * a * a + 7 * a + 1 + 6 * (b * (a - b))) + 2 := by rw [hsub]; ring
    rw [he1, he2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    have hne2 : 3 * n + 1 ≠ 3 * (6 * a * a + 7 * a + 1 + 6 * (b * (a - b))) + 2 := by omega
    rw [ite_eq_right hne2, sub_zero]
    congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  have h1 : ∀ a : ℕ, dissect 3 1 (C (3 * a + 1)) =
      if a = 0 then 0 else
        -(∑ b ∈ Finset.range a,
          (X : R⟦X⟧) ^ (3 * (2 * (a - 1) * (a - 1) + 9 * (a - 1) + 8 + 2 * (b * (a - 1 - b))))) := by
    intro a; dsimp only [C]
    rcases a with _ | m
    · simp only [↓reduceIte, mul_zero, zero_add]
      ext n; rw [coeff_dissect, map_zero, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkle : k ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      interval_cases k <;> (rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self])
    · rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      ext n
      rw [coeff_dissect, map_neg, map_sum, map_sum]
      have hfilt : ∑ k ∈ Finset.range (3 * (m + 1) + 1 + 1),
          ((X : R⟦X⟧) ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 3 * (3 * (m + 1) + 1) + 1 +
              2 * (k * (3 * (m + 1) + 1 - k))) -
            X ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 7 * (3 * (m + 1) + 1) + 5 +
              2 * (k * (3 * (m + 1) + 1 - k)))).coeff (3 * n + 1) =
          ∑ k ∈ (Finset.range (3 * (m + 1) + 1 + 1)).filter (fun k ↦ k % 3 = 2),
          ((X : R⟦X⟧) ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 3 * (3 * (m + 1) + 1) + 1 +
              2 * (k * (3 * (m + 1) + 1 - k))) -
            X ^ (2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 7 * (3 * (m + 1) + 1) + 5 +
              2 * (k * (3 * (m + 1) + 1 - k)))).coeff (3 * n + 1) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        have hkle : k ≤ 3 * (m + 1) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne2 : k % 3 ≠ 2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
        have hmod0 : (k * (3 * (m + 1) + 1 - k)) % 3 = 0 := by
          have hm : k % 3 = 0 ∨ k % 3 = 1 := by omega
          have hsub : (3 * (m + 1) + 1 - k) % 3 = (4 - k % 3) % 3 := by omega
          rcases hm with hm | hm
          · rw [Nat.mul_mod, hm]; simp
          · rw [Nat.mul_mod, hm, hsub, hm]
        have ha1 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 3 * (3 * (m + 1) + 1) + 1 =
            3 * (6 * m * m + 19 * m + 15) := by ring
        have ha2 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 7 * (3 * (m + 1) + 1) + 5 =
            3 * (6 * m * m + 23 * m + 21) + 2 := by ring
        rw [ha1, ha2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
          ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      rw [hfilt]
      have himg : (Finset.range (3 * (m + 1) + 1 + 1)).filter (fun k ↦ k % 3 = 2) =
          (Finset.range (m + 1)).image (fun b ↦ 3 * b + 2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hk, hmod⟩; exact ⟨k / 3, by omega, by omega⟩
        · rintro ⟨b, hb, rfl⟩; exact ⟨by omega, by omega⟩
      rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hble : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hsub : 3 * (m + 1) + 1 - (3 * b + 2) = 3 * (m - b) + 2 := by omega
      have hprod : (3 * b + 2) * (3 * (m - b) + 2) = 9 * (b * (m - b)) + 6 * m + 4 := by
        have : b + (m - b) = m := Nat.add_sub_cancel' hble
        nlinarith
      have he1 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 3 * (3 * (m + 1) + 1) + 1 +
            2 * ((3 * b + 2) * (3 * (m + 1) + 1 - (3 * b + 2))) =
          3 * (6 * m * m + 23 * m + 17 + 6 * (b * (m - b))) + 2 := by
        rw [hsub, hprod]; ring
      have he2 : 2 * (3 * (m + 1) + 1) * (3 * (m + 1) + 1) + 7 * (3 * (m + 1) + 1) + 5 +
            2 * ((3 * b + 2) * (3 * (m + 1) + 1 - (3 * b + 2))) =
          3 * (3 * (2 * m * m + 9 * m + 8 + 2 * (b * (m - b)))) + 1 := by
        rw [hsub, hprod]; ring
      rw [he1, he2, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      have hne1 : 3 * n + 1 ≠ 3 * (6 * m * m + 23 * m + 17 + 6 * (b * (m - b))) + 2 := by omega
      rw [ite_eq_right hne1, zero_sub]
      congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  ext d
  set M := d + 2
  have hLHS : (dissect 3 1 (ramanujanPsi R * chi10 R)).coeff d =
      (∑ a ∈ Finset.range (M + 1),
        (dissect 3 1 (C (3 * a)) + dissect 3 1 (C (3 * a + 1)) + dissect 3 1 (C (3 * a + 2)))).coeff d := by
    rw [← sum_range_mul_three (M + 1) (fun r ↦ dissect 3 1 (C r)), ← dissect_sum,
      psi_mul_chi10_eq_compact R, coeff_dissect, coeff_dissect]
    exact coeff_psSum_eq_sum hC_ord (by omega)
  have hRHS : ((ramanujanPsi R * X10 R).expand 3 (by decide)).coeff d =
      (∑ a ∈ Finset.range M, (D a).expand 3 (by decide)).coeff d := by
    rw [← map_sum, psi_mul_X10_eq_compact R]
    by_cases h3 : 3 ∣ d
    · obtain ⟨k, rfl⟩ := h3
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
      exact coeff_psSum_eq_sum hD_ord (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  rw [hLHS, hRHS]
  have hsimp : ∑ a ∈ Finset.range (M + 1),
      (dissect 3 1 (C (3 * a)) + dissect 3 1 (C (3 * a + 1)) + dissect 3 1 (C (3 * a + 2))) =
      ∑ a ∈ Finset.range (M + 1),
        (∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + a + 2 * (b * (a - b))))) +
      ∑ a ∈ Finset.range (M + 1),
        (if a = 0 then 0 else -(∑ b ∈ Finset.range a,
          (X : R⟦X⟧) ^ (3 * (2 * (a - 1) * (a - 1) + 9 * (a - 1) + 8 + 2 * (b * (a - 1 - b)))))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h2 a, add_zero, h0 a, h1 a]
  rw [hsimp, Finset.sum_range_succ (fun a ↦
      ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + a + 2 * (b * (a - b))))) M,
    Finset.sum_range_succ' (fun a ↦
      if a = 0 then 0 else -(∑ b ∈ Finset.range a,
        (X : R⟦X⟧) ^ (3 * (2 * (a - 1) * (a - 1) + 9 * (a - 1) + 8 + 2 * (b * (a - 1 - b)))))) M]
  simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero]
  have htail : (∑ b ∈ Finset.range (M + 1),
      (X : R⟦X⟧) ^ (3 * (2 * M * M + M + 2 * (b * (M - b))))).coeff d = 0 := by
    rw [map_sum, Finset.sum_eq_zero fun b _ ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by dsimp only [M]; nlinarith)]]
  rw [map_add, map_add, htail, add_zero, ← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [D]
  rw [Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
  have hD1 : ∑ b ∈ Finset.range (a + 1),
      ((X : R⟦X⟧) ^ (2 * a * a + a + 2 * (b * (a - b)))).expand 3 (by decide) =
      ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + a + 2 * (b * (a - b)))) :=
    Finset.sum_congr rfl fun b _ ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul]
  have hD2 : ∑ b ∈ Finset.range (a + 1),
      ((X : R⟦X⟧) ^ (2 * a * a + 9 * a + 8 + 2 * (b * (a - b)))).expand 3 (by decide) =
      ∑ b ∈ Finset.range (a + 1), (X : R⟦X⟧) ^ (3 * (2 * a * a + 9 * a + 8 + 2 * (b * (a - b)))) :=
    Finset.sum_congr rfl fun b _ ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [hD1, hD2]; ring

end HeckeDissections

end LostNotebook.MockTheta.TenthOrder
