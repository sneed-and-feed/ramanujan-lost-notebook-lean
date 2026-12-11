/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder
public import LostNotebook.Core.HeckeReduction

/-!
# Tenth-Order Mock Theta Slip Disproof and Formal Statements (Lost Notebook p. 9)

Low-degree coefficient calculus, formal disproof of Ramanujan's manuscript slip in identity (3)
(`LN_p009_mt10_03_slip_coeff`, `LN_p009_mt10_03_slip`), and exact formal statements of the
remaining 10th-order identities.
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


end LostNotebook.MockTheta.TenthOrder
