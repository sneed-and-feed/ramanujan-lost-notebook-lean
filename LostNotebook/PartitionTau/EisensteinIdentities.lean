/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Eisenstein Series, Discriminant, and Divisor-Sum Identities

This module bridges the formal power series `eisensteinP`, `eisensteinQ`, `eisensteinR`,
`tauGenFun`, and `qDeriv` from `LostNotebook.Core.PartitionTau` to Mathlib's analytic
level-1 modular forms `E2`, `E₄`, `E₆`, `E k`, and `CuspForm.discriminant`, and proves
Ramanujan's flagship Eisenstein and divisor-sum identities from Section 3 ("Properties of
`p(n)` and `τ(n)`", Book pp. 135–153):

* `LN_p135_eq1_1`: `Q^3 - R^2 = 1728 Δ`
* `LN_p135_eq1_4`: `Q - P^2 = 288 ∑ n σ₁(n) x^n`
* `LN_p138_eq3_2`: `Q^2 - PR = 1008 ∑ n σ₅(n) x^n`
* `LN_p140_eq5_1`: `Q^2 = 1 + 480 ∑ σ₇(n) x^n`
* `LN_p140_eq5_4a`: `PQ - R = 720 ∑ n σ₃(n) x^n`
* `LN_p140_eq5_4b`: `P^3 - 3PQ + 2R = -1728 ∑ n^2 σ₁(n) x^n`
* `LN_p143_eq7_1b`: `3Q^3 + 2R^2 - 5PQR = 1584 ∑ n σ₉(n) x^n`
* `LN_p143_eq7_1c`: `5Q^3 + 4R^2 - 18PQR + 9P^2 Q^2 = 8640 ∑ n^2 σ₇(n) x^n`
* `LN_p147_eq9_1a`: `QR = 1 - 264 ∑ σ₉(n) x^n`
* `LN_p147_eq9_1b`: `441 Q^3 + 250 R^2 = 691 + 65520 ∑ σ₁₁(n) x^n`
* `LN_p152_eq12_psi8`: `x ψ(x)^8 = ∑ σ₃(n) x^n - ∑ σ₃(n) x^{2n}`
* `LN_p153_eq13_1`: `Q^2 R = 1 - 24 ∑ σ₁₃(n) x^n`
* Exact weight-12 `Γ₀(2)` identity `σ₁₁(q) - σ₁₁(q²) = Δ(q) + 2072 Δ(q²) + 176896 (σ₃(q) - σ₃(q²))³`
  driving Ramanujan's mod-256 and mod-176896 congruences for `τ(n)` at odd `n`.
-/

@[expose] public section

open Complex Filter Function PowerSeries
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Derivative
open scoped ArithmeticFunction.sigma Real Topology Manifold MatrixGroups

namespace LostNotebook

/-! ### Ring Homomorphism Transport and Basic Lemmas -/

section MapLemmas

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp]
theorem constantCoeff_sigmaGen (R : Type*) [CommRing R] (k : ℕ) :
    (sigmaGen R k).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sigmaGen]
  simp

@[simp]
theorem constantCoeff_eisensteinP (R : Type*) [CommRing R] :
    (eisensteinP R).constantCoeff = 1 := by
  simp [eisensteinP]

@[simp]
theorem constantCoeff_eisensteinQ (R : Type*) [CommRing R] :
    (eisensteinQ R).constantCoeff = 1 := by
  simp [eisensteinQ]

@[simp]
theorem constantCoeff_eisensteinR (R : Type*) [CommRing R] :
    (eisensteinR R).constantCoeff = 1 := by
  simp [eisensteinR]

theorem smul_eq_natCast_mul (n : ℕ) (f : R⟦X⟧) : (n : R) • f = (n : R⟦X⟧) * f := by
  ext m
  simp

theorem smul_eq_intCast_mul (z : ℤ) (f : R⟦X⟧) : (z : R) • f = (z : R⟦X⟧) * f := by
  ext m
  simp

theorem smul_eq_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : R⟦X⟧) :
    (OfNat.ofNat n : R) • f = (OfNat.ofNat n : R⟦X⟧) * f := by
  ext m
  simp

theorem coeff_ofNat_powerSeries (n : ℕ) [n.AtLeastTwo] (m : ℕ) :
    (OfNat.ofNat n : R⟦X⟧).coeff m = if m = 0 then OfNat.ofNat n else 0 := by
  have h : (OfNat.ofNat n : R⟦X⟧) = PowerSeries.C (OfNat.ofNat n : R) := by
    simp [map_ofNat]
  rw [h, PowerSeries.coeff_C]

@[simp]
theorem qDeriv_ofNat (n : ℕ) [n.AtLeastTwo] :
    qDeriv (OfNat.ofNat n : R⟦X⟧) = 0 := by
  ext m
  rw [coeff_qDeriv, coeff_ofNat_powerSeries]
  split_ifs with hm
  · subst hm; simp
  · simp

theorem qDeriv_ofNat_mul (n : ℕ) [n.AtLeastTwo] (f : R⟦X⟧) :
    qDeriv ((OfNat.ofNat n : R⟦X⟧) * f) = (OfNat.ofNat n : R⟦X⟧) * qDeriv f := by
  rw [qDeriv_mul, qDeriv_ofNat, zero_mul, zero_add]

@[simp]
theorem map_sigmaGen (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (sigmaGen R k) = sigmaGen S k := by
  ext n
  by_cases hn : n = 0 <;> simp [hn]

@[simp]
theorem map_eisensteinP (φ : R →+* S) :
    PowerSeries.map φ (eisensteinP R) = eisensteinP S := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · simp [eisensteinP, hn, map_ofNat]

@[simp]
theorem map_eisensteinQ (φ : R →+* S) :
    PowerSeries.map φ (eisensteinQ R) = eisensteinQ S := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · simp [eisensteinQ, hn, map_ofNat]

@[simp]
theorem map_eisensteinR (φ : R →+* S) :
    PowerSeries.map φ (eisensteinR R) = eisensteinR S := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · simp [eisensteinR, hn, map_ofNat]

@[simp]
theorem map_qDeriv (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (qDeriv f) = qDeriv (PowerSeries.map φ f) := by
  ext n
  simp

/-- Pull back a formal power series identity from `ℂ⟦X⟧` to `ℤ⟦X⟧`. -/
theorem powerSeries_eq_of_map_intCast_complex {f g : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom ℂ) f = PowerSeries.map (Int.castRingHom ℂ) g) :
    f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simpa using Int.cast_injective (α := ℂ) hn

/-- Coefficientwise cancellation of a nonzero integer factor in `ℤ⟦X⟧`. -/
theorem intCast_mul_cancel_powerSeries {c : ℤ} (hc : c ≠ 0) {f g : ℤ⟦X⟧}
    (h : (c : ℤ⟦X⟧) * f = (c : ℤ⟦X⟧) * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [← smul_eq_intCast_mul, ← smul_eq_intCast_mul, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    smul_eq_mul, smul_eq_mul] at hn
  exact mul_left_cancel₀ hc hn

end MapLemmas

/-! ### Bernoulli Numbers and `q`-Expansions of Level-1 Eisenstein Series -/

section AnalyticBridge

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by decide +kernel
private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel
private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by decide +kernel
private lemma bernoulli_ten : bernoulli 10 = 5 / 66 := by decide +kernel
private lemma bernoulli_twelve : bernoulli 12 = -691 / 2730 := by decide +kernel
private lemma bernoulli_fourteen : bernoulli 14 = 7 / 6 := by decide +kernel

/-- The `q`-expansion of Mathlib's `E₄` equals `eisensteinQ ℂ`. -/
theorem qExpansion_E4_eq_eisensteinQ :
    qExpansion 1 (E₄ : ℍ → ℂ) = eisensteinQ ℂ := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨2, rfl⟩ m]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [eisensteinQ, hm, bernoulli_four]
    ring

/-- The `q`-expansion of Mathlib's `E₆` equals `eisensteinR ℂ`. -/
theorem qExpansion_E6_eq_eisensteinR :
    qExpansion 1 (E₆ : ℍ → ℂ) = eisensteinR ℂ := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨3, rfl⟩ m]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [eisensteinR, hm, bernoulli_six]
    ring

/-- The `q`-expansion of the normalized weight-8 Eisenstein series `E₈`. -/
theorem qExpansion_E8_eq :
    qExpansion 1 (E (k := 8) (by decide) : ℍ → ℂ) =
      1 + 480 * sigmaGen ℂ 7 := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨4, rfl⟩ m]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, bernoulli_eight]
    ring

/-- The `q`-expansion of the normalized weight-10 Eisenstein series `E₁₀`. -/
theorem qExpansion_E10_eq :
    qExpansion 1 (E (k := 10) (by decide) : ℍ → ℂ) =
      1 - 264 * sigmaGen ℂ 9 := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨5, rfl⟩ m]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, bernoulli_ten]
    ring

/-- The `q`-expansion of `691 • E₁₂`. -/
theorem qExpansion_691_smul_E12_eq :
    (691 : ℂ) • qExpansion 1 (E (k := 12) (by decide) : ℍ → ℂ) =
      691 + 65520 * sigmaGen ℂ 11 := by
  ext m
  rw [PowerSeries.coeff_smul, EisensteinSeries.E_qExpansion_coeff (by decide) ⟨6, rfl⟩ m,
    map_add, coeff_ofNat_powerSeries]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, bernoulli_twelve]
    ring

/-- The `q`-expansion of the normalized weight-14 Eisenstein series `E₁₄`. -/
theorem qExpansion_E14_eq :
    qExpansion 1 (E (k := 14) (by decide) : ℍ → ℂ) =
      1 - 24 * sigmaGen ℂ 13 := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by decide) ⟨7, rfl⟩ m]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm, bernoulli_fourteen]
    ring

/-- `E2 ∘ ofComplex` is 1-periodic. -/
private lemma periodic_E2_comp_ofComplex : Periodic (E2 ∘ ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    have hT := congrFun (EisensteinSeries.E2_slash_action ModularGroup.T) ⟨z, hz⟩
    rw [SL_slash_def] at hT
    dsimp only at hT
    rw [modular_T_smul, EisensteinSeries.D2_T] at hT
    have hdenom : denom (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) z = 1 := by
      simp [denom, ModularGroup.T]
    rw [hdenom] at hT
    simp only [one_zpow, mul_one, smul_zero, sub_zero] at hT
    have hEq : (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) = ⟨z + 1, hz1⟩ := by
      ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    rwa [hEq] at hT
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

/-- The `q`-expansion of Mathlib's quasi-modular `E2` equals `eisensteinP ℂ`. -/
theorem qExpansion_E2_eq_eisensteinP :
    qExpansion 1 E2 = eisensteinP ℂ := by
  have han : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex E2_mdifferentiable
      isBoundedAtImInfty_E2
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ (eisensteinP ℂ).coeff m • Function.Periodic.qParam 1 τ ^ m) (E2 τ) := by
    intro τ
    have hfun : (fun m : ℕ ↦ (eisensteinP ℂ).coeff m • Function.Periodic.qParam 1 τ ^ m) =
        (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else -24 * (σ 1 m : ℂ)) •
          cexp (2 * π * I * τ) ^ m) := by
      funext m
      have hq : Function.Periodic.qParam 1 τ = cexp (2 * π * I * τ) := by
        simp [Function.Periodic.qParam]
      rw [hq]
      congr 1
      by_cases hm : m = 0
      · subst hm; simp
      · simp [eisensteinP, hm]
    rw [hfun]
    exact EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 E2)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 E2).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have heq := h2.eq_formalMultilinearSeries h1
  ext m
  have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hm

/-- `cuspFunction 1 (D f)` equals `q ↦ q * deriv (cuspFunction 1 f) q` on the open unit disc
for any 1-periodic holomorphic function `f : ℍ → ℂ` bounded at `i∞`. -/
private lemma cuspFunction_normalizedDerivOfComplex_eqOn {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    Set.EqOn (cuspFunction 1 (D f)) (fun q ↦ q * deriv (cuspFunction 1 f) q) (Metric.ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [zero_mul]
    exact (isZeroAtImInfty_normalizedDerivOfComplex hfhol hfbdd).cuspFunction_apply_zero one_pos
  · have him : 0 < (Function.Periodic.invQParam 1 q).im :=
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq' hq0
    let τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : Function.Periodic.qParam 1 τ = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hDper : Periodic (D f ∘ ofComplex) 1 := by
      intro z
      by_cases hz : 0 < z.im
      · have hz1 : 0 < (z + 1).im := by simpa using hz
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz,
          ofComplex_apply_of_im_pos hz1, normalizedDerivOfComplex]
        congr 1
        have heq : (fun x : ℂ ↦ (f ∘ ofComplex) (x + 1)) = f ∘ ofComplex := by
          ext w; exact hfper w
        have hderiv := deriv_comp_add_const (f ∘ ofComplex) (1 : ℂ) z
        rw [← hderiv, heq]
      · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
        simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
          ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
    rw [← hqτ, eq_cuspFunction τ one_ne_zero hDper]
    have hFdiff : DifferentiableAt ℂ (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) :=
      differentiableAt_cuspFunction one_pos hfper hfhol hfbdd (hqτ.symm ▸ hq')
    have hqParam_deriv : HasDerivAt (fun w : ℂ ↦ Function.Periodic.qParam 1 w)
        (2 * π * I * Function.Periodic.qParam 1 τ) (τ : ℂ) := by
      have hlin : HasDerivAt (fun w : ℂ ↦ (2 * π * I : ℂ) * w) (2 * π * I) (τ : ℂ) := by
        simpa using (hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I : ℂ)
      simpa [Function.Periodic.qParam, mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
    have hcomp_eq : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        (cuspFunction 1 f ∘ fun w : ℂ ↦ Function.Periodic.qParam 1 w) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      have h1 := eq_cuspFunction (⟨w, hw⟩ : ℍ) one_ne_zero hfper
      simpa [Function.comp_apply, ofComplex_apply_of_im_pos hw] using h1.symm
    have hchain : HasDerivAt (f ∘ ofComplex)
        (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
          (2 * π * I * Function.Periodic.qParam 1 τ)) (τ : ℂ) :=
      (hFdiff.hasDerivAt.comp (τ : ℂ) hqParam_deriv).congr_of_eventuallyEq hcomp_eq
    rw [normalizedDerivOfComplex, hchain.deriv]
    have h2piI : (2 * π * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    field_simp [h2piI]

/-- The `q`-expansion of `D f = (2πi)⁻¹ d/dz f` equals `qDeriv (qExpansion 1 f)`. -/
theorem qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (D f) = qDeriv (qExpansion 1 f) := by
  have hEq : cuspFunction 1 (D f) =ᶠ[𝓝 (0 : ℂ)]
      ((fun q : ℂ ↦ q) * deriv (cuspFunction 1 f)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos,
        cuspFunction_normalizedDerivOfComplex_eqOn hfper hfhol hfbdd⟩
  have hFana : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  ext m
  rw [qExpansion_coeff, coeff_qDeriv, qExpansion_coeff]
  rw [Filter.EventuallyEq.iteratedDeriv_eq m hEq]
  cases m with
  | zero =>
    simp
  | succ m =>
    have hmul := iteratedDeriv_mul (x := (0 : ℂ)) (n := m + 1)
      (f := fun q : ℂ ↦ q) (g := deriv (cuspFunction 1 f))
      contDiffAt_id hFana.deriv.contDiffAt
    rw [hmul]
    have hsingle :
        ∑ i ∈ Finset.range (m + 2),
          ((m + 1).choose i : ℂ) * iteratedDeriv i (fun q : ℂ ↦ q) 0 *
            iteratedDeriv (m + 1 - i) (deriv (cuspFunction 1 f)) 0 =
        ((m + 1 : ℕ) : ℂ) * iteratedDeriv m (deriv (cuspFunction 1 f)) 0 := by
      rw [Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right, iteratedDeriv_succ, deriv_id'']
      · intro i hi hne
        cases i with
        | zero => simp
        | succ j =>
          cases j with
          | zero => exact absurd rfl hne
          | succ k =>
            have hder : iteratedDeriv (k + 2) (fun q : ℂ ↦ q) 0 = 0 := by
              rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_id'']
              have hconst : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (0 : ℂ) := by
                ext w; exact deriv_const w (1 : ℂ)
              rw [hconst]
              simp
            simp [hder]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsingle, ← iteratedDeriv_succ' (f := cuspFunction 1 f)]
    push_cast [Nat.factorial_succ]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hne, hfac]

end AnalyticBridge

/-! ### Level-1 Eisenstein Series & Discriminant Identities -/

section LevelOneIdentities

/-- Helper for Sturm bound: `(n : ℕ∞) < f.order` whenever all coefficients `i ≤ n` vanish. -/
private lemma natCast_lt_order_of_forall_le {f : ℂ⟦X⟧} {n : ℕ}
    (h : ∀ i ≤ n, f.coeff i = 0) : (n : ℕ∞) < f.order := by
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ f.order := by
    rw [PowerSeries.nat_le_order_iff]
    intro i hi
    exact h i (Nat.lt_succ_iff.mp hi)
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hle

/-- Catalog ID: LN_p135_eq1_1
Fundamental discriminant identity `Q^3 - R^2 = 1728 Δ` in `R⟦X⟧`. -/
theorem eisensteinQ_cube_sub_eisensteinR_sq (R : Type*) [CommRing R] :
    (eisensteinQ R) ^ 3 - (eisensteinR R) ^ 2 = 1728 * tauGenFun R := by
  suffices hZ : (eisensteinQ ℤ) ^ 3 - (eisensteinR ℤ) ^ 2 = 1728 * tauGenFun ℤ by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_tauGenFun, map_eisensteinQ, map_eisensteinR] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_sub, map_pow, map_mul, map_ofNat, map_eisensteinQ, map_eisensteinR, map_tauGenFun]
  rw [← qExpansion_E4_eq_eisensteinQ, ← qExpansion_E6_eq_eisensteinR,
    ← qExpansion_discriminant_eq_tauGenFun, ← smul_eq_ofNat_mul 1728]
  have h1728 : (1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) =
      (E₄.pow 3 : ℍ → ℂ) - (E₆.pow 2 : ℍ → ℂ) := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant, Pi.sub_apply,
      ModularForm.coe_pow, Pi.pow_apply, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₆ 2,
    ← ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E₄.pow 3) (E₆.pow 2),
    ← ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ) CuspForm.discriminant]
  exact congrArg (qExpansion 1) h1728.symm

/-- Weight-8 modular form equality `E₈ = E₄²`. -/
private lemma E8_eq_E4_pow_two :
    (E (k := 8) (by decide) : ModularForm 𝒮ℒ 8) =
      ModularForm.mcast (by decide) (E₄.pow 2) := by
  have hsub : E (k := 8) (by decide) - ModularForm.mcast (by decide) (E₄.pow 2) = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 8)
    rw [show 8 / 12 = 0 by decide]
    apply natCast_lt_order_of_forall_le
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_E8_eq, qExpansion_E4_eq_eisensteinQ]
    simp
  exact sub_eq_zero.mp hsub

/-- Catalog ID: LN_p140_eq5_1
Weight-8 Eisenstein series identity `Q^2 = 1 + 480 ∑ σ₇(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinQ_sq_eq (R : Type*) [CommRing R] :
    (eisensteinQ R) ^ 2 = 1 + 480 * sigmaGen R 7 := by
  suffices hZ : (eisensteinQ ℤ) ^ 2 = 1 + 480 * sigmaGen ℤ 7 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinQ, map_sigmaGen] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_pow, map_add, map_one, map_mul, map_ofNat, map_eisensteinQ, map_sigmaGen]
  rw [← qExpansion_E4_eq_eisensteinQ, ← qExpansion_E8_eq,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 2]
  exact congrArg (qExpansion 1) (congrArg DFunLike.coe E8_eq_E4_pow_two.symm)

/-- Weight-10 modular form equality `E₁₀ = E₄ E₆`. -/
private lemma E10_eq_E4_mul_E6 :
    (E (k := 10) (by decide) : ModularForm 𝒮ℒ 10) =
      ModularForm.mcast (by decide) (E₄.mul E₆) := by
  have hsub : E (k := 10) (by decide) - ModularForm.mcast (by decide) (E₄.mul E₆) = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 10)
    rw [show 10 / 12 = 0 by decide]
    apply natCast_lt_order_of_forall_le
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      qExpansion_E10_eq, qExpansion_E4_eq_eisensteinQ, qExpansion_E6_eq_eisensteinR]
    simp
  exact sub_eq_zero.mp hsub

/-- Catalog ID: LN_p147_eq9_1a
Weight-10 Eisenstein series identity `Q R = 1 - 264 ∑ σ₉(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinQ_mul_eisensteinR_eq (R : Type*) [CommRing R] :
    eisensteinQ R * eisensteinR R = 1 - 264 * sigmaGen R 9 := by
  suffices hZ : eisensteinQ ℤ * eisensteinR ℤ = 1 - 264 * sigmaGen ℤ 9 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinQ, map_eisensteinR, map_sigmaGen] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_mul, map_sub, map_one, map_ofNat, map_eisensteinQ, map_eisensteinR, map_sigmaGen]
  rw [← qExpansion_E4_eq_eisensteinQ, ← qExpansion_E6_eq_eisensteinR, ← qExpansion_E10_eq,
    ← ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL E₄ E₆]
  exact congrArg (qExpansion 1) (congrArg DFunLike.coe E10_eq_E4_mul_E6.symm)

/-- Weight-12 modular form equality `691 E₁₂ = 441 E₄³ + 250 E₆²`. -/
private lemma E12_linear_comb :
    (691 : ℂ) • (E (k := 12) (by decide) : ModularForm 𝒮ℒ 12) =
      (441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3) +
        (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2) := by
  have hsub : (691 : ℂ) • (E (k := 12) (by decide) : ModularForm 𝒮ℒ 12) -
      ((441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3) +
        (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2)) = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 12)
    rw [show 12 / 12 = 1 by decide]
    apply natCast_lt_order_of_forall_le
    intro i hi
    have hq : qExpansion 1
        (((691 : ℂ) • (E (k := 12) (by decide) : ModularForm 𝒮ℒ 12) -
          ((441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3) +
            (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2)) : ModularForm 𝒮ℒ 12) : ℍ → ℂ) =
        (691 + 65520 * sigmaGen ℂ 11) -
          ((441 : ℂ) • (eisensteinQ ℂ) ^ 3 + (250 : ℂ) • (eisensteinR ℂ) ^ 2) := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        qExpansion_691_smul_E12_eq, qExpansion_E4_eq_eisensteinQ, qExpansion_E6_eq_eisensteinR]
    rw [hq]
    have hQ0 : (eisensteinQ ℂ).coeff 0 = 1 := by simp
    have hQ1 : (eisensteinQ ℂ).coeff 1 = 240 := by
      simp [eisensteinQ, ArithmeticFunction.sigma_one]
    have hR0 : (eisensteinR ℂ).coeff 0 = 1 := by simp
    have hR1 : (eisensteinR ℂ).coeff 1 = -504 := by
      simp [eisensteinR, ArithmeticFunction.sigma_one]
    interval_cases i
    · simp only [map_sub, map_add, PowerSeries.coeff_smul, smul_eq_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_sigmaGen,
        constantCoeff_eisensteinQ, constantCoeff_eisensteinR, map_ofNat]
      norm_num
    · have hmul1 : ∀ f g : ℂ⟦X⟧, (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
        intro f g
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp
      have hQ3 : ((eisensteinQ ℂ) ^ 3).coeff 1 = 720 := by
        rw [pow_succ, pow_two, hmul1, hmul1, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          constantCoeff_eisensteinQ, hQ1]
        norm_num
      have hR2 : ((eisensteinR ℂ) ^ 2).coeff 1 = -1008 := by
        rw [pow_two, hmul1, hR0, hR1]
        norm_num
      have h691 : ((691 : ℂ⟦X⟧)).coeff 1 = 0 := by
        rw [coeff_ofNat_powerSeries]
        simp
      have hs11 : ((65520 : ℂ⟦X⟧) * sigmaGen ℂ 11).coeff 1 = 65520 := by
        rw [← smul_eq_ofNat_mul 65520, PowerSeries.coeff_smul, coeff_sigmaGen]
        simp [ArithmeticFunction.sigma_one]
      rw [map_sub, map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        smul_eq_mul, smul_eq_mul, h691, hs11, hQ3, hR2]
      norm_num
  exact sub_eq_zero.mp hsub

/-- Catalog ID: LN_p147_eq9_1b
Weight-12 Eisenstein identity `441 Q^3 + 250 R^2 = 691 + 65520 ∑ σ₁₁(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinQ_cube_eisensteinR_sq_eq_sigma11 (R : Type*) [CommRing R] :
    441 * (eisensteinQ R) ^ 3 + 250 * (eisensteinR R) ^ 2 =
      691 + 65520 * sigmaGen R 11 := by
  suffices hZ : 441 * (eisensteinQ ℤ) ^ 3 + 250 * (eisensteinR ℤ) ^ 2 =
      691 + 65520 * sigmaGen ℤ 11 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinQ, map_eisensteinR, map_sigmaGen] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_add, map_mul, map_ofNat, map_pow, map_eisensteinQ, map_eisensteinR, map_sigmaGen]
  rw [← qExpansion_E4_eq_eisensteinQ, ← qExpansion_E6_eq_eisensteinR, ← qExpansion_691_smul_E12_eq,
    ← smul_eq_ofNat_mul 441, ← smul_eq_ofNat_mul 250]
  have hq := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦ qExpansion 1 (f : ℍ → ℂ)) E12_linear_comb.symm
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at hq
  exact hq

/-- Weight-14 modular form equality `E₁₄ = E₄² E₆`. -/
private lemma E14_eq_E4_sq_mul_E6 :
    (E (k := 14) (by decide) : ModularForm 𝒮ℒ 14) =
      ModularForm.mcast (by decide) ((E₄.pow 2).mul E₆) := by
  have hrank : Module.rank ℂ (ModularForm 𝒮ℒ 14) = 1 := by
    simpa [Nat.ModEq] using ModularForm.dimension_level_one 14 ⟨7, rfl⟩
  have hne : (E (k := 14) (by decide) : ModularForm 𝒮ℒ 14) ≠ 0 :=
    EisensteinSeries.E_ne_zero (by decide) ⟨7, rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp hrank)
    (ModularForm.mcast (by decide) ((E₄.pow 2).mul E₆))
  have hc1 : c = 1 := by
    have h0 := congrArg (fun f : ModularForm 𝒮ℒ 14 ↦ (qExpansion 1 (f : ℍ → ℂ)).coeff 0) hc
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_E14_eq, qExpansion_E4_eq_eisensteinQ, qExpansion_E6_eq_eisensteinR] at h0
    simp at h0
    exact h0
  rw [hc1, one_smul] at hc
  exact hc

/-- Catalog ID: LN_p153_eq13_1
Weight-14 Eisenstein series identity `Q^2 R = 1 - 24 ∑ σ₁₃(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinQ_sq_mul_eisensteinR_eq (R : Type*) [CommRing R] :
    (eisensteinQ R) ^ 2 * eisensteinR R = 1 - 24 * sigmaGen R 13 := by
  suffices hZ : (eisensteinQ ℤ) ^ 2 * eisensteinR ℤ = 1 - 24 * sigmaGen ℤ 13 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinQ, map_eisensteinR, map_sigmaGen] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_eisensteinQ, map_eisensteinR,
    map_sigmaGen]
  rw [← qExpansion_E4_eq_eisensteinQ, ← qExpansion_E6_eq_eisensteinR, ← qExpansion_E14_eq,
    ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 2,
    ← ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL (E₄.pow 2) E₆]
  exact congrArg (qExpansion 1) (congrArg DFunLike.coe E14_eq_E4_sq_mul_E6.symm)

end LevelOneIdentities

/-! ### Ramanujan's Differential Equations and Derived Identities -/

section RamanujanDiffEq

/-- Ramanujan's first differential equation in integral form:
`12 * qDeriv P = P^2 - Q` in `R⟦X⟧`. -/
theorem twelve_mul_qDeriv_eisensteinP (R : Type*) [CommRing R] :
    12 * qDeriv (eisensteinP R) = (eisensteinP R) ^ 2 - eisensteinQ R := by
  suffices hZ : 12 * qDeriv (eisensteinP ℤ) = (eisensteinP ℤ) ^ 2 - eisensteinQ ℤ by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinP, map_eisensteinQ, map_qDeriv] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_mul, map_ofNat, map_qDeriv, map_sub, map_pow, map_eisensteinP, map_eisensteinQ]
  rw [← qExpansion_E2_eq_eisensteinP, ← qExpansion_E4_eq_eisensteinQ,
    ← qExpansion_normalizedDerivOfComplex periodic_E2_comp_ofComplex E2_mdifferentiable
      isBoundedAtImInfty_E2,
    Derivative.normalizedDerivOfComplex_E₂]
  have han2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex E2_mdifferentiable
      isBoundedAtImInfty_E2
  have han2sq : AnalyticAt ℂ (cuspFunction 1 (E2 ^ 2)) 0 := by
    rw [pow_two, cuspFunction_mul han2.continuousAt han2.continuousAt]
    exact han2.mul han2
  have han4 : AnalyticAt ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  rw [qExpansion_smul
      (by rw [cuspFunction_sub han2sq.continuousAt han4.continuousAt]; exact han2sq.sub han4),
    qExpansion_sub han2sq han4, pow_two, qExpansion_mul han2 han2, ← pow_two,
    ← smul_eq_ofNat_mul 12, smul_smul]
  norm_num

/-- Ramanujan's second differential equation in integral form:
`3 * qDeriv Q = P * Q - R` in `R⟦X⟧`. -/
theorem three_mul_qDeriv_eisensteinQ (R : Type*) [CommRing R] :
    3 * qDeriv (eisensteinQ R) = eisensteinP R * eisensteinQ R - eisensteinR R := by
  suffices hZ : 3 * qDeriv (eisensteinQ ℤ) =
      eisensteinP ℤ * eisensteinQ ℤ - eisensteinR ℤ by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinP, map_eisensteinQ, map_eisensteinR, map_qDeriv] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_mul, map_ofNat, map_qDeriv, map_sub, map_eisensteinP, map_eisensteinQ,
    map_eisensteinR]
  rw [← qExpansion_E2_eq_eisensteinP, ← qExpansion_E4_eq_eisensteinQ,
    ← qExpansion_E6_eq_eisensteinR,
    ← qExpansion_normalizedDerivOfComplex
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
      E₄.holo' (ModularFormClass.bdd_at_infty E₄),
    Derivative.normalizedDerivOfComplex_E₄]
  have han2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex E2_mdifferentiable
      isBoundedAtImInfty_E2
  have han4 : AnalyticAt ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have han6 : AnalyticAt ℂ (cuspFunction 1 (E₆ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have han24 : AnalyticAt ℂ (cuspFunction 1 (E2 * (E₄ : ℍ → ℂ))) 0 := by
    rw [cuspFunction_mul han2.continuousAt han4.continuousAt]
    exact han2.mul han4
  rw [qExpansion_smul
      (by rw [cuspFunction_sub han24.continuousAt han6.continuousAt]; exact han24.sub han6),
    qExpansion_sub han24 han6, qExpansion_mul han2 han4, ← smul_eq_ofNat_mul 3, smul_smul]
  norm_num

/-- Ramanujan's third differential equation in integral form:
`2 * qDeriv R = P * R - Q^2` in `R⟦X⟧`. -/
theorem two_mul_qDeriv_eisensteinR (R : Type*) [CommRing R] :
    2 * qDeriv (eisensteinR R) = eisensteinP R * eisensteinR R - (eisensteinQ R) ^ 2 := by
  suffices hZ : 2 * qDeriv (eisensteinR ℤ) =
      eisensteinP ℤ * eisensteinR ℤ - (eisensteinQ ℤ) ^ 2 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinP, map_eisensteinQ, map_eisensteinR, map_qDeriv] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  simp only [map_mul, map_ofNat, map_qDeriv, map_sub, map_pow, map_eisensteinP, map_eisensteinQ,
    map_eisensteinR]
  rw [← qExpansion_E2_eq_eisensteinP, ← qExpansion_E4_eq_eisensteinQ,
    ← qExpansion_E6_eq_eisensteinR,
    ← qExpansion_normalizedDerivOfComplex
      (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
      E₆.holo' (ModularFormClass.bdd_at_infty E₆),
    Derivative.normalizedDerivOfComplex_E₆]
  have han2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
    analyticAt_cuspFunction_zero one_pos periodic_E2_comp_ofComplex E2_mdifferentiable
      isBoundedAtImInfty_E2
  have han4 : AnalyticAt ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have han6 : AnalyticAt ℂ (cuspFunction 1 (E₆ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have han26 : AnalyticAt ℂ (cuspFunction 1 (E2 * (E₆ : ℍ → ℂ))) 0 := by
    rw [cuspFunction_mul han2.continuousAt han6.continuousAt]
    exact han2.mul han6
  have han4sq : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) ^ 2)) 0 := by
    rw [pow_two, cuspFunction_mul han4.continuousAt han4.continuousAt]
    exact han4.mul han4
  rw [qExpansion_smul
      (by rw [cuspFunction_sub han26.continuousAt han4sq.continuousAt]; exact han26.sub han4sq),
    qExpansion_sub han26 han4sq, qExpansion_mul han2 han6, pow_two, qExpansion_mul han4 han4,
    ← pow_two, ← smul_eq_ofNat_mul 2, smul_smul]
  norm_num

/-- Catalog ID: LN_p135_eq1_4
Ramanujan's identity `Q - P^2 = 288 ∑ n σ₁(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinQ_sub_eisensteinP_sq (R : Type*) [CommRing R] :
    eisensteinQ R - (eisensteinP R) ^ 2 = 288 * qDeriv (sigmaGen R 1) := by
  have h := twelve_mul_qDeriv_eisensteinP R
  have hP : qDeriv (eisensteinP R) = -(24 * qDeriv (sigmaGen R 1)) := by
    rw [eisensteinP, qDeriv_sub, qDeriv_one, zero_sub, qDeriv_smul, smul_eq_ofNat_mul]
  rw [hP] at h
  linear_combination h

/-- Catalog ID: LN_p140_eq5_4a
Ramanujan's identity `P Q - R = 720 ∑ n σ₃(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinP_mul_eisensteinQ_sub_eisensteinR (R : Type*) [CommRing R] :
    eisensteinP R * eisensteinQ R - eisensteinR R = 720 * qDeriv (sigmaGen R 3) := by
  have h := three_mul_qDeriv_eisensteinQ R
  have hQ : qDeriv (eisensteinQ R) = 240 * qDeriv (sigmaGen R 3) := by
    rw [eisensteinQ, qDeriv_add, qDeriv_one, zero_add, qDeriv_smul, smul_eq_ofNat_mul]
  rw [hQ] at h
  linear_combination -h

/-- Catalog ID: LN_p138_eq3_2
Ramanujan's identity `Q^2 - P R = 1008 ∑ n σ₅(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinQ_sq_sub_eisensteinP_mul_eisensteinR (R : Type*) [CommRing R] :
    (eisensteinQ R) ^ 2 - eisensteinP R * eisensteinR R = 1008 * qDeriv (sigmaGen R 5) := by
  have h := two_mul_qDeriv_eisensteinR R
  have hR : qDeriv (eisensteinR R) = -(504 * qDeriv (sigmaGen R 5)) := by
    rw [eisensteinR, qDeriv_sub, qDeriv_one, zero_sub, qDeriv_smul, smul_eq_ofNat_mul]
  rw [hR] at h
  linear_combination h

/-- Catalog ID: LN_p140_eq5_4b
Ramanujan's identity `P^3 - 3 P Q + 2 R = -1728 ∑ n^2 σ₁(n) x^n` in `R⟦X⟧`. -/
theorem eisensteinP_cube_sub_three_PQ_add_two_R (R : Type*) [CommRing R] :
    (eisensteinP R) ^ 3 - 3 * eisensteinP R * eisensteinQ R + 2 * eisensteinR R =
      -1728 * qDeriv (qDeriv (sigmaGen R 1)) := by
  have h1 := congrArg qDeriv (eisensteinQ_sub_eisensteinP_sq R)
  rw [qDeriv_sub, qDeriv_pow, qDeriv_ofNat_mul, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat] at h1
  have hP := twelve_mul_qDeriv_eisensteinP R
  have hQ := three_mul_qDeriv_eisensteinQ R
  linear_combination -6 * h1 + 2 * hQ - eisensteinP R * hP

/-- Catalog ID: LN_p143_eq7_1b
Ramanujan's identity `3 Q^3 + 2 R^2 - 5 P Q R = 1584 ∑ n σ₉(n) x^n` in `R⟦X⟧`. -/
theorem three_Q_cube_add_two_R_sq_sub_five_PQR (R : Type*) [CommRing R] :
    3 * (eisensteinQ R) ^ 3 + 2 * (eisensteinR R) ^ 2 -
      5 * eisensteinP R * eisensteinQ R * eisensteinR R =
      1584 * qDeriv (sigmaGen R 9) := by
  have h1 := congrArg qDeriv (eisensteinQ_mul_eisensteinR_eq R)
  rw [qDeriv_mul, qDeriv_sub, qDeriv_one, qDeriv_ofNat_mul, zero_sub] at h1
  have hQ := three_mul_qDeriv_eisensteinQ R
  have hR := two_mul_qDeriv_eisensteinR R
  linear_combination -6 * h1 + 2 * eisensteinR R * hQ + 3 * eisensteinQ R * hR

/-- Catalog ID: LN_p143_eq7_1c
Ramanujan's identity `5 Q^3 + 4 R^2 - 18 P Q R + 9 P^2 Q^2 = 8640 ∑ n^2 σ₇(n) x^n` in `R⟦X⟧`. -/
theorem five_Q_cube_add_four_R_sq_sub_eighteen_PQR_add_nine_P_sq_Q_sq (R : Type*) [CommRing R] :
    5 * (eisensteinQ R) ^ 3 + 4 * (eisensteinR R) ^ 2 -
      18 * eisensteinP R * eisensteinQ R * eisensteinR R +
      9 * (eisensteinP R) ^ 2 * (eisensteinQ R) ^ 2 =
      8640 * qDeriv (qDeriv (sigmaGen R 7)) := by
  have hP := twelve_mul_qDeriv_eisensteinP R
  have hQ := three_mul_qDeriv_eisensteinQ R
  have hR := two_mul_qDeriv_eisensteinR R
  have h1 := congrArg qDeriv (eisensteinQ_sq_eq R)
  rw [qDeriv_pow, qDeriv_add, qDeriv_one, qDeriv_ofNat_mul, zero_add,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have h1' : 2 * eisensteinQ R * (eisensteinP R * eisensteinQ R - eisensteinR R) =
      1440 * qDeriv (sigmaGen R 7) := by
    linear_combination 3 * h1 - 2 * eisensteinQ R * hQ
  have h2 := congrArg qDeriv h1'
  rw [qDeriv_mul, qDeriv_ofNat_mul, qDeriv_sub, qDeriv_mul, qDeriv_ofNat_mul] at h2
  linear_combination 6 * h2 -
    4 * (eisensteinP R * eisensteinQ R - eisensteinR R) * hQ -
    eisensteinQ R ^ 2 * hP -
    4 * eisensteinP R * eisensteinQ R * hQ +
    6 * eisensteinQ R * hR

/-! ### Exact Auxiliary Identities Driving the `τ(n)` Congruences -/

/-- Exact identity `Δ = qDeriv^2(σ₇) - 540 * (qDeriv(σ₃))^2` in `R⟦X⟧`.
Immediately yields Ramanujan's mod-27 congruence `τ(n) ≡ n^2 σ₇(n) (mod 27)`! -/
theorem tauGenFun_eq_qDeriv2_sigma7_sub (R : Type*) [CommRing R] :
    tauGenFun R = qDeriv (qDeriv (sigmaGen R 7)) -
      540 * (qDeriv (sigmaGen R 3)) ^ 2 := by
  suffices hZ : tauGenFun ℤ = qDeriv (qDeriv (sigmaGen ℤ 7)) -
      540 * (qDeriv (sigmaGen ℤ 3)) ^ 2 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_tauGenFun, map_sigmaGen, map_qDeriv] using hmap
  apply intCast_mul_cancel_powerSeries (c := 8640) (by decide)
  have h71c := five_Q_cube_add_four_R_sq_sub_eighteen_PQR_add_nine_P_sq_Q_sq ℤ
  have h11 := eisensteinQ_cube_sub_eisensteinR_sq ℤ
  have h54a := eisensteinP_mul_eisensteinQ_sub_eisensteinR ℤ
  push_cast
  linear_combination h71c - 5 * h11 -
    9 * (eisensteinP ℤ * eisensteinQ ℤ - eisensteinR ℤ + 720 * qDeriv (sigmaGen ℤ 3)) * h54a

/-- Exact identity `65520 * (σ₁₁ - Δ) = 691 * (Q^3 - 1 - 720 * Δ)` in `R⟦X⟧`.
Immediately yields Ramanujan's mod-691 congruence `τ(n) ≡ σ₁₁(n) (mod 691)`! -/
theorem mul_sigma11_sub_tauGenFun (R : Type*) [CommRing R] :
    65520 * (sigmaGen R 11 - tauGenFun R) =
      691 * ((eisensteinQ R) ^ 3 - 1 - 720 * tauGenFun R) := by
  have h91b := eisensteinQ_cube_eisensteinR_sq_eq_sigma11 R
  have h11 := eisensteinQ_cube_sub_eisensteinR_sq R
  linear_combination h91b.symm - 250 * h11

/-- Exact identity for `qDeriv^3 (σ₅) - Δ` in terms of `P, Q, R`:
`2592 * (qDeriv^3(σ₅) - Δ) = -(P^3 R - 3 P^2 Q^2 + 3 P Q R + Q^3 - 2 R^2)`.
Drives Ramanujan's mod-32 and mod-16 congruences for `τ(n)`! -/
theorem mul_qDeriv3_sigma5_sub_tauGenFun (R : Type*) [CommRing R] :
    2592 * (qDeriv (qDeriv (qDeriv (sigmaGen R 5))) - tauGenFun R) =
      -((eisensteinP R) ^ 3 * eisensteinR R -
        3 * (eisensteinP R) ^ 2 * (eisensteinQ R) ^ 2 +
        3 * eisensteinP R * eisensteinQ R * eisensteinR R +
        (eisensteinQ R) ^ 3 - 2 * (eisensteinR R) ^ 2) := by
  suffices hZ : 2592 * (qDeriv (qDeriv (qDeriv (sigmaGen ℤ 5))) - tauGenFun ℤ) =
      -((eisensteinP ℤ) ^ 3 * eisensteinR ℤ -
        3 * (eisensteinP ℤ) ^ 2 * (eisensteinQ ℤ) ^ 2 +
        3 * eisensteinP ℤ * eisensteinQ ℤ * eisensteinR ℤ +
        (eisensteinQ ℤ) ^ 3 - 2 * (eisensteinR ℤ) ^ 2) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_ofNat, map_eisensteinP, map_eisensteinQ, map_eisensteinR, map_tauGenFun,
      map_sigmaGen, map_qDeriv] using hmap
  have hP := twelve_mul_qDeriv_eisensteinP ℤ
  have hQ := three_mul_qDeriv_eisensteinQ ℤ
  have hR := two_mul_qDeriv_eisensteinR ℤ
  have h11 := eisensteinQ_cube_sub_eisensteinR_sq ℤ
  have h32 := eisensteinQ_sq_sub_eisensteinP_mul_eisensteinR ℤ
  -- Differentiate `Q^2 - PR = 1008 * qDeriv(σ₅)` once:
  have hD1 := congrArg qDeriv h32
  rw [qDeriv_sub, qDeriv_pow, qDeriv_mul, qDeriv_ofNat_mul,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at hD1
  have hD1' : 2 * eisensteinP ℤ * (eisensteinQ ℤ) ^ 2 -
      (eisensteinP ℤ) ^ 2 * eisensteinR ℤ - eisensteinQ ℤ * eisensteinR ℤ =
      1728 * qDeriv (qDeriv (sigmaGen ℤ 5)) := by
    apply intCast_mul_cancel_powerSeries (c := 7) (by decide)
    push_cast
    linear_combination 12 * hD1 - 8 * eisensteinQ ℤ * hQ + eisensteinR ℤ * hP +
      6 * eisensteinP ℤ * hR
  -- Differentiate `hD1'` once more:
  have hD2 := congrArg qDeriv hD1'
  rw [qDeriv_sub, qDeriv_sub, qDeriv_mul, qDeriv_mul, qDeriv_ofNat, zero_mul, zero_add,
    qDeriv_pow, qDeriv_mul, qDeriv_pow, qDeriv_mul, qDeriv_ofNat_mul] at hD2
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at hD2
  apply intCast_mul_cancel_powerSeries (c := 4) (by decide)
  push_cast
  linear_combination -6 * hD2 +
    eisensteinQ ℤ ^ 2 * hP +
    8 * eisensteinP ℤ * eisensteinQ ℤ * hQ -
    eisensteinP ℤ * eisensteinR ℤ * hP -
    3 * eisensteinP ℤ ^ 2 * hR -
    2 * eisensteinR ℤ * hQ -
    3 * eisensteinQ ℤ * hR +
    6 * h11

end RamanujanDiffEq

/-! ### `Γ₀(2)` Norm-to-Level-One Sturm Bound, `x ψ(x)^8`, and Weight-12 Identity -/

section Gamma0Two

/-- Scaling a function on `ℍ` by `τ ↦ 2τ`. -/
private noncomputable def scaleTwo (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  f ⟨2 * (τ : ℂ), by simp [τ.im_pos]⟩

/-- Scaling a function on `ℍ` by `τ ↦ τ / 2`. -/
private noncomputable def scaleHalf (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  f ⟨(τ : ℂ) / 2, by simp [τ.im_pos]⟩

/-- `SL(2, ℤ)` matrix identity `S * T * S = T⁻¹ * S * T⁻¹`. -/
private lemma SL2Z_S_mul_T_mul_S :
    ModularGroup.S * ModularGroup.T * ModularGroup.S =
      ModularGroup.T⁻¹ * ModularGroup.S * ModularGroup.T⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- `SL(2, ℤ)` matrix identity `S * S = -1`. -/
private lemma SL2Z_S_mul_S : ModularGroup.S * ModularGroup.S = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

/-- Even-weight slash action of `-1 ∈ SL(2, ℤ)` is the identity. -/
private lemma slash_neg_one_of_even {k : ℕ} (hk : Even k) (F : ℍ → ℂ) :
    F ∣[(k : ℤ)] (-1 : SL(2, ℤ)) = F := by
  ext τ
  rw [SL_slash_apply]
  have hsmul : (-1 : SL(2, ℤ)) • τ = τ := by
    ext
    simp
  have hden : denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) τ = -1 := by
    simp [denom]
  rw [hsmul, hden, zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one, mul_one]

/-- Slash action of `T` on a function is translation by `1`. -/
private lemma slash_T_apply (k : ℤ) (F : ℍ → ℂ) (τ : ℍ) :
    (F ∣[k] ModularGroup.T) τ = F ((1 : ℝ) +ᵥ τ) := by
  rw [SL_slash_apply, modular_T_smul]
  have hden : denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) τ = 1 := by
    simp [denom, ModularGroup.T]
  rw [hden, one_zpow, mul_one]

/-- Slash action of `T^2` is translation by `2`. -/
private lemma slash_T_sq_apply (k : ℤ) (F : ℍ → ℂ) (τ : ℍ) :
    (F ∣[k] (ModularGroup.T ^ 2)) τ = F ((2 : ℝ) +ᵥ τ) := by
  rw [pow_two, SlashAction.slash_mul, slash_T_apply, slash_T_apply, vadd_vadd]
  norm_num

/-- `F ∣[k] T = F` implies `F ∘ ofComplex` is 1-periodic. -/
private lemma periodic_one_of_slash_T {k : ℤ} {F : ℍ → ℂ} (hT : F ∣[k] ModularGroup.T = F) :
    Periodic (F ∘ ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    have h1 := congrFun hT ⟨z, hz⟩
    rw [slash_T_apply] at h1
    have hEq : (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) = ⟨z + 1, hz1⟩ := by
      ext; simp [UpperHalfPlane.coe_vadd, add_comm]
    rwa [hEq] at h1
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

/-- `F ∣[k] T^2 = F` implies `F ∘ ofComplex` is 2-periodic. -/
private lemma periodic_two_of_slash_T_sq {k : ℤ} {F : ℍ → ℂ}
    (hT2 : F ∣[k] (ModularGroup.T ^ 2) = F) :
    Periodic (F ∘ ofComplex) 2 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz2 : 0 < (z + 2).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz2]
    have h2 := congrFun hT2 ⟨z, hz⟩
    rw [slash_T_sq_apply] at h2
    have hEq : (2 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) = ⟨z + 2, hz2⟩ := by
      ext; simp [UpperHalfPlane.coe_vadd, add_comm]
    rwa [hEq] at h2
  · have hz2 : ¬ 0 < (z + 2).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz2)]

/-- `IsBoundedAtImInfty` is preserved under translation `τ ↦ τ + 1` (i.e. `∣[k] T`). -/
private lemma isBoundedAtImInfty_slash_T {k : ℤ} {F : ℍ → ℂ} (hb : IsBoundedAtImInfty F) :
    IsBoundedAtImInfty (F ∣[k] ModularGroup.T) := by
  rw [isBoundedAtImInfty_iff] at hb ⊢
  obtain ⟨M, A, hMA⟩ := hb
  refine ⟨M, A, fun τ hτ ↦ ?_⟩
  rw [slash_T_apply]
  exact hMA ((1 : ℝ) +ᵥ τ) (by simpa [UpperHalfPlane.vadd_im] using hτ)

/-- Product of `IsBoundedAtImInfty` functions is `IsBoundedAtImInfty`. -/
private lemma isBoundedAtImInfty_mul {F G : ℍ → ℂ}
    (hF : IsBoundedAtImInfty F) (hG : IsBoundedAtImInfty G) :
    IsBoundedAtImInfty (F * G) :=
  hF.mul hG

/-- **Master `Γ₀(2)` Sturm-Bound Theorem** (proved via norm-to-`SL(2, ℤ)` and
`ModularForm.sturm_bound_levelOne_nat`):
If `F : ℍ → ℂ` is holomorphic of even weight `k` with `F ∣[k] T = F`,
`(F ∣[k] S) ∣[k] T^2 = F ∣[k] S`, both `F` and `F ∣[k] S` bounded at `i∞`,
and `(qExpansion 1 F).coeff i = 0` for all `i ≤ (3 * k) / 12`, then `F = 0`. -/
private theorem eq_zero_of_gamma0_two_sturm {k : ℕ} (hk : Even k) {F : ℍ → ℂ}
    (hhol : MDiff F) (hT : F ∣[(k : ℤ)] ModularGroup.T = F)
    (hST2 : (F ∣[(k : ℤ)] ModularGroup.S) ∣[(k : ℤ)] (ModularGroup.T ^ 2) =
      F ∣[(k : ℤ)] ModularGroup.S)
    (hbF : IsBoundedAtImInfty F) (hbg : IsBoundedAtImInfty (F ∣[(k : ℤ)] ModularGroup.S))
    (hord : ∀ i ≤ (3 * k) / 12, (qExpansion 1 F).coeff i = 0) :
    F = 0 := by
  let g : ℍ → ℂ := F ∣[(k : ℤ)] ModularGroup.S
  let h : ℍ → ℂ := g ∣[(k : ℤ)] ModularGroup.T
  have hT_inv : F ∣[(k : ℤ)] ModularGroup.T⁻¹ = F := by
    calc F ∣[(k : ℤ)] ModularGroup.T⁻¹
        = (F ∣[(k : ℤ)] ModularGroup.T) ∣[(k : ℤ)] ModularGroup.T⁻¹ := by rw [hT]
      _ = F ∣[(k : ℤ)] (ModularGroup.T * ModularGroup.T⁻¹) := (SlashAction.slash_mul _ _ _ _).symm
      _ = F := by simp
  have hg_T : g ∣[(k : ℤ)] ModularGroup.T = h := rfl
  have hh_T : h ∣[(k : ℤ)] ModularGroup.T = g := by
    change (g ∣[(k : ℤ)] ModularGroup.T) ∣[(k : ℤ)] ModularGroup.T = g
    rw [← SlashAction.slash_mul, ← pow_two]
    exact hST2
  have hg_S : g ∣[(k : ℤ)] ModularGroup.S = F := by
    change (F ∣[(k : ℤ)] ModularGroup.S) ∣[(k : ℤ)] ModularGroup.S = F
    rw [← SlashAction.slash_mul, SL2Z_S_mul_S]
    exact slash_neg_one_of_even hk F
  have hh_S : h ∣[(k : ℤ)] ModularGroup.S = h := by
    change ((F ∣[(k : ℤ)] ModularGroup.S) ∣[(k : ℤ)] ModularGroup.T) ∣[(k : ℤ)] ModularGroup.S = h
    rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, ← mul_assoc, SL2Z_S_mul_T_mul_S,
      SlashAction.slash_mul, SlashAction.slash_mul, hT_inv]
    change g ∣[(k : ℤ)] ModularGroup.T⁻¹ = h
    calc g ∣[(k : ℤ)] ModularGroup.T⁻¹
        = (g ∣[(k : ℤ)] (ModularGroup.T ^ 2)) ∣[(k : ℤ)] ModularGroup.T⁻¹ := by rw [hST2]
      _ = g ∣[(k : ℤ)] (ModularGroup.T ^ 2 * ModularGroup.T⁻¹) :=
            (SlashAction.slash_mul _ _ _ _).symm
      _ = g ∣[(k : ℤ)] ModularGroup.T := by rw [pow_two, mul_assoc, mul_inv_cancel, mul_one]
  -- Package `H = F * (g * h)` as a level-1 modular form of weight `3 * k`.
  have hgh_T : (g * h) ∣[(2 * k : ℤ)] ModularGroup.T = g * h := by
    rw [show (2 * k : ℤ) = (k : ℤ) + (k : ℤ) by ring, ModularForm.mul_slash_SL2, hg_T, hh_T,
      mul_comm]
  have hH_T : (F * (g * h)) ∣[((3 * k : ℕ) : ℤ)] ModularGroup.T = F * (g * h) := by
    rw [show ((3 * k : ℕ) : ℤ) = (k : ℤ) + (2 * k : ℤ) by push_cast; ring,
      ModularForm.mul_slash_SL2, hT, hgh_T]
  have hH_S : (F * (g * h)) ∣[((3 * k : ℕ) : ℤ)] ModularGroup.S = F * (g * h) := by
    rw [show ((3 * k : ℕ) : ℤ) = (k : ℤ) + ((k : ℤ) + (k : ℤ)) by push_cast; ring,
      ModularForm.mul_slash_SL2, ModularForm.mul_slash_SL2, hg_S, hh_S]
    change g * (F * h) = F * (g * h)
    ring
  have hhol_g : MDiff g := hhol.slash (k : ℤ) ModularGroup.S
  have hhol_h : MDiff h := hhol_g.slash (k : ℤ) ModularGroup.T
  have hbh : IsBoundedAtImInfty h := isBoundedAtImInfty_slash_T hbg
  have hbgh : IsBoundedAtImInfty (g * h) := isBoundedAtImInfty_mul hbg hbh
  let H : ModularForm 𝒮ℒ ((3 * k : ℕ) : ℤ) :=
    { toFun := F * (g * h)
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦
        hγ ▸ SlashInvariantForm.slash_action_generators_SL2Z hH_S hH_T γ
      holo' := hhol.mul (hhol_g.mul hhol_h)
      bdd_at_cusps' := fun hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [SlashInvariantForm.slash_action_generators_SL2Z hH_S hH_T γ]
        exact isBoundedAtImInfty_mul hbF hbgh }
  -- `qExpansion 1 H = qExpansion 1 F * qExpansion 1 (g * h)` vanishes through `(3 * k) / 12`.
  have hH_zero : H = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 3 * k)
    apply natCast_lt_order_of_forall_le
    intro i hi
    have hanF : AnalyticAt ℂ (cuspFunction 1 F) 0 :=
      analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T hT) hhol hbF
    have hangh : AnalyticAt ℂ (cuspFunction 1 (g * h)) 0 :=
      analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T hgh_T)
        (hhol_g.mul hhol_h) hbgh
    change (qExpansion 1 (F * (g * h))).coeff i = 0
    rw [UpperHalfPlane.qExpansion_mul hanF hangh, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hkle : kl.1 ≤ (3 * k) / 12 := by
      have : kl.1 + kl.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
      omega
    rw [hord kl.1 hkle, zero_mul]
  -- Deduce `F = 0` via `qExpansion 2` in the integral domain `ℂ⟦X⟧`.
  have hF_T2 : F ∣[(k : ℤ)] (ModularGroup.T ^ 2) = F := by
    rw [pow_two, SlashAction.slash_mul, hT, hT]
  have hh_T2 : h ∣[(k : ℤ)] (ModularGroup.T ^ 2) = h := by
    rw [pow_two, SlashAction.slash_mul, hh_T, hg_T]
  have hpF2 : Periodic (F ∘ ofComplex) 2 := periodic_two_of_slash_T_sq hF_T2
  have hpg2 : Periodic (g ∘ ofComplex) 2 := periodic_two_of_slash_T_sq hST2
  have hph2 : Periodic (h ∘ ofComplex) 2 := periodic_two_of_slash_T_sq hh_T2
  have hanF2 : AnalyticAt ℂ (cuspFunction 2 F) 0 :=
    analyticAt_cuspFunction_zero two_pos hpF2 hhol hbF
  have hang2 : AnalyticAt ℂ (cuspFunction 2 g) 0 :=
    analyticAt_cuspFunction_zero two_pos hpg2 hhol_g hbg
  have hanh2 : AnalyticAt ℂ (cuspFunction 2 h) 0 :=
    analyticAt_cuspFunction_zero two_pos hph2 hhol_h hbh
  have hprod0 : qExpansion 2 F * (qExpansion 2 g * qExpansion 2 h) = 0 := by
    rw [← UpperHalfPlane.qExpansion_mul hang2 hanh2,
      ← UpperHalfPlane.qExpansion_mul hanF2
        (by rw [cuspFunction_mul hang2.continuousAt hanh2.continuousAt]; exact hang2.mul hanh2)]
    have hcoe : (F * (g * h) : ℍ → ℂ) = 0 := congrArg DFunLike.coe hH_zero
    rw [hcoe, UpperHalfPlane.qExpansion_zero]
  rcases mul_eq_zero.mp hprod0 with hF0 | hgh0
  · exact (UpperHalfPlane.qExpansion_eq_zero_iff two_pos hpF2 hhol hbF).mp hF0
  · rcases mul_eq_zero.mp hgh0 with hg0 | hh0
    · have hg_zero : g = 0 :=
        (UpperHalfPlane.qExpansion_eq_zero_iff two_pos hpg2 hhol_g hbg).mp hg0
      rw [← hg_S, hg_zero, SlashAction.zero_slash]
    · have hh_zero : h = 0 :=
        (UpperHalfPlane.qExpansion_eq_zero_iff two_pos hph2 hhol_h hbh).mp hh0
      have hg_zero : g = 0 := by rw [← hh_T, hh_zero, SlashAction.zero_slash]
      rw [← hg_S, hg_zero, SlashAction.zero_slash]

/-! #### `scaleTwo` / `scaleHalf` Properties for Level-1 Modular Forms -/

private lemma scaleTwo_mdifferentiable {f : ℍ → ℂ} (hf : MDiff f) : MDiff (scaleTwo f) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have hmul : DifferentiableOn ℂ (fun z : ℂ ↦ 2 * z) upperHalfPlaneSet := by fun_prop
  have hcomp : DifferentiableOn ℂ ((f ∘ ofComplex) ∘ (fun z : ℂ ↦ 2 * z)) upperHalfPlaneSet :=
    hf.comp hmul fun z hz ↦ by simp [upperHalfPlaneSet] at hz ⊢; linarith
  refine hcomp.congr fun z hz ↦ ?_
  have hz2 : 0 < (2 * z).im := by simp at hz ⊢; linarith
  simp [scaleTwo, Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz2]

private lemma scaleTwo_T_invariant {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    (scaleTwo f) ∣[k] ModularGroup.T = scaleTwo f := by
  ext τ
  rw [slash_T_apply]
  have hT1 : (f : ℍ → ℂ) ∣[k] ModularGroup.T = f := f.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hT2 : (f : ℍ → ℂ) ∣[k] (ModularGroup.T ^ 2) = f := by
    rw [pow_two, SlashAction.slash_mul, hT1, hT1]
  have hstep := congrFun hT2 ⟨2 * (τ : ℂ), by simp [τ.im_pos]⟩
  rw [slash_T_sq_apply] at hstep
  have hEq : (⟨2 * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ), by simp [UpperHalfPlane.coe_vadd, τ.im_pos]⟩ : ℍ) =
      (2 : ℝ) +ᵥ ⟨2 * (τ : ℂ), by simp [τ.im_pos]⟩ := by
    ext
    simp [UpperHalfPlane.coe_vadd]
    ring
  change f ⟨2 * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ), _⟩ = f ⟨2 * (τ : ℂ), _⟩
  rw [hEq]
  exact hstep

private lemma scaleTwo_slash_S {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    (scaleTwo f) ∣[k] ModularGroup.S = (2 : ℂ) ^ (-k) • scaleHalf f := by
  ext τ
  rw [SL_slash_apply, modular_S_smul, Pi.smul_apply, smul_eq_mul]
  have hS : (f : ℍ → ℂ) ∣[k] ModularGroup.S = f := f.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have hdenS : denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) τ = (τ : ℂ) := by
    simp [denom, ModularGroup.S]
  rw [hdenS]
  let τ2 : ℍ := ⟨(τ : ℂ) / 2, by simp [τ.im_pos]⟩
  have hSτ2 := congrFun hS τ2
  rw [SL_slash_apply, modular_S_smul] at hSτ2
  have hden2 : denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) τ2 = (τ : ℂ) / 2 := by
    simp [denom, ModularGroup.S, τ2]
  rw [hden2] at hSτ2
  have hEq : (⟨2 * (-(τ : ℂ))⁻¹, by
      have hpos := τ.im_inv_neg_coe_pos
      simpa using mul_pos two_pos hpos⟩ : ℍ) =
      ⟨(-(τ2 : ℂ))⁻¹, τ2.im_inv_neg_coe_pos⟩ := by
    ext
    simp only [τ2, div_eq_mul_inv]
    ring
  change f ⟨2 * (-(τ : ℂ))⁻¹, _⟩ * (τ : ℂ) ^ (-k) = (2 : ℂ) ^ (-k) * f τ2
  rw [hEq, ← hSτ2, div_zpow]
  field_simp

private lemma scaleHalf_T2_invariant {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    (scaleHalf f) ∣[k] (ModularGroup.T ^ 2) = scaleHalf f := by
  ext τ
  rw [slash_T_sq_apply]
  have hT1 : (f : ℍ → ℂ) ∣[k] ModularGroup.T = f := f.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hstep := congrFun hT1 ⟨(τ : ℂ) / 2, by simp [τ.im_pos]⟩
  rw [slash_T_apply] at hstep
  have hEq : (⟨(((2 : ℝ) +ᵥ τ : ℍ) : ℂ) / 2, by simp [UpperHalfPlane.coe_vadd, τ.im_pos]⟩ : ℍ) =
      (1 : ℝ) +ᵥ ⟨(τ : ℂ) / 2, by simp [τ.im_pos]⟩ := by
    ext
    simp [UpperHalfPlane.coe_vadd]
    ring
  change f ⟨(((2 : ℝ) +ᵥ τ : ℍ) : ℂ) / 2, _⟩ = f ⟨(τ : ℂ) / 2, _⟩
  rw [hEq]
  exact hstep

private lemma scaleTwo_isBoundedAtImInfty {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsBoundedAtImInfty (scaleTwo f) := by
  have hb := ModularFormClass.bdd_at_infty f
  rw [isBoundedAtImInfty_iff] at hb ⊢
  obtain ⟨M, A, hMA⟩ := hb
  refine ⟨M, max A 0 / 2, fun τ hτ ↦ ?_⟩
  exact hMA ⟨2 * (τ : ℂ), by simp [τ.im_pos]⟩ (by simp; linarith [le_max_left A 0])

private lemma scaleHalf_isBoundedAtImInfty {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsBoundedAtImInfty (scaleHalf f) := by
  have hb := ModularFormClass.bdd_at_infty f
  rw [isBoundedAtImInfty_iff] at hb ⊢
  obtain ⟨M, A, hMA⟩ := hb
  refine ⟨M, 2 * max A 0, fun τ hτ ↦ ?_⟩
  exact hMA ⟨(τ : ℂ) / 2, by simp [τ.im_pos]⟩ (by simp; linarith [le_max_left A 0])

/-- The `q`-expansion of `τ ↦ f(2τ)` equals `(qExpansion 1 f).expand 2`. -/
private lemma qExpansion_scaleTwo {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (scaleTwo f) = (qExpansion 1 f).expand 2 (by decide) := by
  have han : AnalyticAt ℂ (cuspFunction 1 (scaleTwo f)) 0 :=
    analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T (scaleTwo_T_invariant f))
      (scaleTwo_mdifferentiable f.holo') (scaleTwo_isBoundedAtImInfty f)
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ ((qExpansion 1 f).expand 2 (by decide)).coeff m •
        Function.Periodic.qParam 1 τ ^ m) (scaleTwo f τ) := by
    intro τ
    let τ2 : ℍ := ⟨2 * (τ : ℂ), by simp [τ.im_pos]⟩
    have h0 := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL τ2
    have hq2 : Function.Periodic.qParam 1 τ2 = (Function.Periodic.qParam 1 τ) ^ 2 := by
      simp [Function.Periodic.qParam, τ2, ← Complex.exp_nat_mul]
      congr 1; ring
    have h0' : HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n •
        Function.Periodic.qParam 1 τ ^ (2 * n)) (scaleTwo f τ) := by
      change HasSum _ (f τ2)
      convert h0 using 1
      ext n
      rw [hq2, ← pow_mul, smul_eq_mul]
    refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ 2 * n)
      (fun a b h ↦ by dsimp at h; omega) ?_).mp ?_
    · intro m hm
      have hndvd : ¬ 2 ∣ m := by
        intro ⟨n, hn⟩
        exact hm ⟨n, hn.symm⟩
      rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hndvd, zero_smul]
    · convert h0' using 1
      ext n
      rw [Function.comp_apply, PowerSeries.coeff_expand_mul]
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (scaleTwo f))
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 (scaleTwo f)).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have heq := h2.eq_formalMultilinearSeries h1
  ext m
  have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hm

/-! #### Exact Weight-12 `Γ₀(2)` Identity (Driving Mod 256 and Mod 176896) -/

/-- Exact low-order values of `ramanujanTau` (`τ(0)=0, τ(1)=1, τ(2)=-24, τ(3)=252`). -/
private lemma ramanujanTau_two : ramanujanTau 2 = -24 := by
  have h := congrArg (PowerSeries.coeff 2) (tauGenFun_eq_qDeriv2_sigma7_sub ℤ)
  rw [coeff_tauGenFun_eq_intCast, Int.cast_id, map_sub, ← smul_eq_ofNat_mul 540,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_qDeriv, coeff_qDeriv, coeff_sigmaGen] at h
  have hsq : ((qDeriv (sigmaGen ℤ 3)) ^ 2).coeff 2 = 1 := by
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ]
    simp [ArithmeticFunction.sigma_one]
  have hs7 : σ 7 2 = 129 := by
    rw [ArithmeticFunction.sigma_apply]
    decide
  simp only [OfNat.ofNat_ne_zero, hsq, hs7] at h
  norm_num at h
  exact h

private lemma ramanujanTau_three : ramanujanTau 3 = 252 := by
  have h := congrArg (PowerSeries.coeff 3) (tauGenFun_eq_qDeriv2_sigma7_sub ℤ)
  rw [coeff_tauGenFun_eq_intCast, Int.cast_id, map_sub, ← smul_eq_ofNat_mul 540,
    PowerSeries.coeff_smul, smul_eq_mul, coeff_qDeriv, coeff_qDeriv, coeff_sigmaGen] at h
  have hsq : ((qDeriv (sigmaGen ℤ 3)) ^ 2).coeff 3 = 36 := by
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    have hs3_2 : σ 3 2 = 9 := by rw [ArithmeticFunction.sigma_apply]; decide
    simp [ArithmeticFunction.sigma_one, hs3_2]
  have hs7 : σ 7 3 = 2188 := by
    rw [ArithmeticFunction.sigma_apply]
    decide
  simp only [OfNat.ofNat_ne_zero, hsq, hs7] at h
  norm_num at h
  exact h

/-- **Exact weight-12 `Γ₀(2)` identity** in `R⟦X⟧`:
`σ₁₁(q) - σ₁₁(q²) = Δ(q) + 2072 Δ(q²) + 176896 (σ₃(q) - σ₃(q²))³`.
Note `176896 = 256 * 691`; restricting to odd powers of `q` immediately yields both
`LN_p176_insJ_mod256` (`τ(n) ≡ σ₁₁(n) (mod 256)`) and
`LN_p177_insJ_mod176896` (`τ(n) ≡ σ₁₁(n) (mod 176896)`). -/
theorem sigma11_sub_expand2_eq (R : Type*) [CommRing R] :
    sigmaGen R 11 - (sigmaGen R 11).expand 2 (by decide) =
      tauGenFun R + 2072 * (tauGenFun R).expand 2 (by decide) +
        176896 * (sigmaGen R 3 - (sigmaGen R 3).expand 2 (by decide)) ^ 3 := by
  suffices hZ : sigmaGen ℤ 11 - (sigmaGen ℤ 11).expand 2 (by decide) =
      tauGenFun ℤ + 2072 * (tauGenFun ℤ).expand 2 (by decide) +
        176896 * (sigmaGen ℤ 3 - (sigmaGen ℤ 3).expand 2 (by decide)) ^ 3 by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hexp : ∀ f : ℤ⟦X⟧,
        PowerSeries.map (Int.castRingHom R) (f.expand 2 (by decide)) =
          (PowerSeries.map (Int.castRingHom R) f).expand 2 (by decide) := by
      intro f; ext n
      by_cases hdiv : 2 ∣ n
      · obtain ⟨m, rfl⟩ := hdiv
        simp [PowerSeries.coeff_expand_mul]
      · simp [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv]
    simpa [map_ofNat, map_sigmaGen, map_tauGenFun, hexp] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  have hexpC : ∀ f : ℤ⟦X⟧,
      PowerSeries.map (Int.castRingHom ℂ) (f.expand 2 (by decide)) =
        (PowerSeries.map (Int.castRingHom ℂ) f).expand 2 (by decide) := by
    intro f; ext n
    by_cases hdiv : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      simp [PowerSeries.coeff_expand_mul]
    · simp [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_sigmaGen, map_tauGenFun, hexpC]
  -- Define the analytic weight-12 `Γ₀(2)` discrepancy function `F : ℍ → ℂ`.
  let E12 : ModularForm 𝒮ℒ 12 := E (k := 12) (by decide)
  let Δmf : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  let Vfn : ℍ → ℂ := ((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - scaleTwo E₄)
  let F : ℍ → ℂ :=
    ((691 / 65520 : ℂ) • ((E12 : ℍ → ℂ) - scaleTwo E12)) -
      ((Δmf : ℍ → ℂ) + (2072 : ℂ) • scaleTwo Δmf + (176896 : ℂ) • (Vfn ^ 3))
  have hE12_T : (E12 : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.T = E12 :=
    E12.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hΔ_T : (Δmf : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.T = Δmf :=
    Δmf.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hE4_T : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T = E₄ :=
    E₄.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hV_T : Vfn ∣[(4 : ℤ)] ModularGroup.T = Vfn := by
    dsimp only [Vfn]
    rw [SL_smul_slash, SlashAction.sub_slash, hE4_T, scaleTwo_T_invariant E₄]
  have hV3_T : (Vfn ^ 3) ∣[(12 : ℤ)] ModularGroup.T = Vfn ^ 3 := by
    rw [show (12 : ℤ) = (3 : ℕ) * (4 : ℤ) by decide, pow_slash_SL2, hV_T]
  have hF_T : F ∣[(12 : ℤ)] ModularGroup.T = F := by
    dsimp only [F]
    rw [SlashAction.sub_slash, SL_smul_slash, SlashAction.sub_slash, hE12_T,
      scaleTwo_T_invariant E12, SlashAction.add_slash, SlashAction.add_slash, hΔ_T,
      SL_smul_slash, scaleTwo_T_invariant Δmf, SL_smul_slash, hV3_T]
  -- Compute `F ∣[12] S` explicitly in terms of `E12, scaleHalf E12, Δmf, scaleHalf Δmf, E₄, scaleHalf E₄`.
  have hE12_S : (E12 : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.S = E12 :=
    E12.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have hΔ_S : (Δmf : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.S = Δmf :=
    Δmf.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have hE4_S : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S = E₄ :=
    E₄.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have hV_S : Vfn ∣[(4 : ℤ)] ModularGroup.S =
      ((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄) := by
    dsimp only [Vfn]
    rw [SL_smul_slash, SlashAction.sub_slash, hE4_S, scaleTwo_slash_S E₄]
  have hV3_S : (Vfn ^ 3) ∣[(12 : ℤ)] ModularGroup.S =
      (((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄)) ^ 3 := by
    rw [show (12 : ℤ) = (3 : ℕ) * (4 : ℤ) by decide, pow_slash_SL2, hV_S]
  have hF_S : F ∣[(12 : ℤ)] ModularGroup.S =
      ((691 / 65520 : ℂ) • ((E12 : ℍ → ℂ) - (2 : ℂ) ^ (-12 : ℤ) • scaleHalf E12)) -
        ((Δmf : ℍ → ℂ) + (2072 : ℂ) • ((2 : ℂ) ^ (-12 : ℤ) • scaleHalf Δmf) +
          (176896 : ℂ) •
            (((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄)) ^ 3) := by
    dsimp only [F]
    rw [SlashAction.sub_slash, SL_smul_slash, SlashAction.sub_slash, hE12_S,
      scaleTwo_slash_S E12, SlashAction.add_slash, SlashAction.add_slash, hΔ_S,
      SL_smul_slash, scaleTwo_slash_S Δmf, SL_smul_slash, hV3_S]
  have hF_ST2 : (F ∣[(12 : ℤ)] ModularGroup.S) ∣[(12 : ℤ)] (ModularGroup.T ^ 2) =
      F ∣[(12 : ℤ)] ModularGroup.S := by
    have hE12_T2 : (E12 : ℍ → ℂ) ∣[(12 : ℤ)] (ModularGroup.T ^ 2) = E12 := by
      rw [pow_two, SlashAction.slash_mul, hE12_T, hE12_T]
    have hΔ_T2 : (Δmf : ℍ → ℂ) ∣[(12 : ℤ)] (ModularGroup.T ^ 2) = Δmf := by
      rw [pow_two, SlashAction.slash_mul, hΔ_T, hΔ_T]
    have hE4_T2 : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] (ModularGroup.T ^ 2) = E₄ := by
      rw [pow_two, SlashAction.slash_mul, hE4_T, hE4_T]
    have hVS_T2 : (((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄)) ∣[(4 : ℤ)]
        (ModularGroup.T ^ 2) =
        ((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄) := by
      rw [SL_smul_slash, SlashAction.sub_slash, hE4_T2, SL_smul_slash, scaleHalf_T2_invariant E₄]
    have hVS3_T2 : ((((240 : ℂ)⁻¹) •
        ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄)) ^ 3) ∣[(12 : ℤ)]
        (ModularGroup.T ^ 2) =
        (((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄)) ^ 3 := by
      rw [show (12 : ℤ) = (3 : ℕ) * (4 : ℤ) by decide, pow_slash_SL2, hVS_T2]
    rw [hF_S, SlashAction.sub_slash, SL_smul_slash, SlashAction.sub_slash, hE12_T2, SL_smul_slash,
      scaleHalf_T2_invariant E12, SlashAction.add_slash, SlashAction.add_slash, hΔ_T2,
      SL_smul_slash, SL_smul_slash, scaleHalf_T2_invariant Δmf, SL_smul_slash, hVS3_T2]
  -- Holomorphicity and boundedness of `F` and `F ∣[12] S`.
  have hhol_V : MDiff Vfn :=
    mdifferentiable_const.mul (E₄.holo'.sub (scaleTwo_mdifferentiable E₄.holo'))
  have hhol_F : MDiff F :=
    (mdifferentiable_const.mul (E12.holo'.sub (scaleTwo_mdifferentiable E12.holo'))).sub
      ((Δmf.holo'.add (mdifferentiable_const.mul (scaleTwo_mdifferentiable Δmf.holo'))).add
        (mdifferentiable_const.mul (hhol_V.pow 3)))
  have hb_smul : ∀ (c : ℂ) (f : ℍ → ℂ), IsBoundedAtImInfty f → IsBoundedAtImInfty (c • f) :=
    fun c _ hf ↦ (Filter.const_boundedAtFilter atImInfty c).mul hf
  have hb_V : IsBoundedAtImInfty Vfn :=
    hb_smul _ _ ((ModularFormClass.bdd_at_infty E₄).sub (scaleTwo_isBoundedAtImInfty E₄))
  have hb_F : IsBoundedAtImInfty F :=
    (hb_smul _ _ ((ModularFormClass.bdd_at_infty E12).sub (scaleTwo_isBoundedAtImInfty E12))).sub
      (((ModularFormClass.bdd_at_infty Δmf).add
          (hb_smul _ _ (scaleTwo_isBoundedAtImInfty Δmf))).add
        (hb_smul _ _ (by
          rw [pow_succ, pow_two]
          exact isBoundedAtImInfty_mul (isBoundedAtImInfty_mul hb_V hb_V) hb_V)))
  have hb_VS : IsBoundedAtImInfty
      (((240 : ℂ)⁻¹) • ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄)) :=
    hb_smul _ _ ((ModularFormClass.bdd_at_infty E₄).sub
      (hb_smul _ _ (scaleHalf_isBoundedAtImInfty E₄)))
  have hb_FS : IsBoundedAtImInfty (F ∣[(12 : ℤ)] ModularGroup.S) := by
    rw [hF_S]
    exact (hb_smul _ _ ((ModularFormClass.bdd_at_infty E12).sub
      (hb_smul _ _ (scaleHalf_isBoundedAtImInfty E12)))).sub
      (((ModularFormClass.bdd_at_infty Δmf).add
          (hb_smul _ _ (hb_smul _ _ (scaleHalf_isBoundedAtImInfty Δmf)))).add
        (hb_smul _ _ (by
          rw [pow_succ, pow_two]
          exact isBoundedAtImInfty_mul (isBoundedAtImInfty_mul hb_VS hb_VS) hb_VS)))
  -- Compute `qExpansion 1 F` explicitly.
  have hanE12 : AnalyticAt ℂ (cuspFunction 1 (E12 : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E12 one_pos one_mem_strictPeriods_SL
  have hanE12_2 : AnalyticAt ℂ (cuspFunction 1 (scaleTwo E12)) 0 :=
    analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T (scaleTwo_T_invariant E12))
      (scaleTwo_mdifferentiable E12.holo') (scaleTwo_isBoundedAtImInfty E12)
  have hanΔ : AnalyticAt ℂ (cuspFunction 1 (Δmf : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero Δmf one_pos one_mem_strictPeriods_SL
  have hanΔ_2 : AnalyticAt ℂ (cuspFunction 1 (scaleTwo Δmf)) 0 :=
    analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T (scaleTwo_T_invariant Δmf))
      (scaleTwo_mdifferentiable Δmf.holo') (scaleTwo_isBoundedAtImInfty Δmf)
  have hanE4 : AnalyticAt ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hanE4_2 : AnalyticAt ℂ (cuspFunction 1 (scaleTwo E₄)) 0 :=
    analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T (scaleTwo_T_invariant E₄))
      (scaleTwo_mdifferentiable E₄.holo') (scaleTwo_isBoundedAtImInfty E₄)
  have hanV : AnalyticAt ℂ (cuspFunction 1 Vfn) 0 := by
    dsimp only [Vfn]
    have hsub : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) - scaleTwo E₄)) 0 := by
      rw [cuspFunction_sub hanE4.continuousAt hanE4_2.continuousAt]
      exact hanE4.sub hanE4_2
    rw [cuspFunction_smul hsub.continuousAt]
    exact hsub.const_smul
  have hqV : qExpansion 1 Vfn = sigmaGen ℂ 3 - (sigmaGen ℂ 3).expand 2 (by decide) := by
    dsimp only [Vfn]
    have hsub : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) - scaleTwo E₄)) 0 := by
      rw [cuspFunction_sub hanE4.continuousAt hanE4_2.continuousAt]
      exact hanE4.sub hanE4_2
    rw [qExpansion_smul hsub, qExpansion_sub hanE4 hanE4_2, qExpansion_scaleTwo E₄,
      qExpansion_E4_eq_eisensteinQ, eisensteinQ, map_add, map_one, map_smul]
    ext m
    simp only [PowerSeries.coeff_smul, map_sub, map_add, smul_eq_mul]
    ring
  have hqE12_diff : (691 / 65520 : ℂ) • qExpansion 1 ((E12 : ℍ → ℂ) - scaleTwo E12) =
      sigmaGen ℂ 11 - (sigmaGen ℂ 11).expand 2 (by decide) := by
    rw [qExpansion_sub hanE12 hanE12_2, qExpansion_scaleTwo E12]
    have h691 := qExpansion_691_smul_E12_eq
    have hE12_q : qExpansion 1 (E12 : ℍ → ℂ) = 1 + (65520 / 691 : ℂ) • sigmaGen ℂ 11 := by
      ext m
      have hm := congrArg (PowerSeries.coeff m) h691
      rw [PowerSeries.coeff_smul, smul_eq_mul, map_add, coeff_ofNat_powerSeries,
        ← smul_eq_ofNat_mul 65520, PowerSeries.coeff_smul, smul_eq_mul] at hm
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_smul, smul_eq_mul]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, coeff_sigmaGen, mul_zero, add_zero] at hm ⊢
        linear_combination hm / 691
      · simp only [ite_eq_right hm0, zero_add] at hm ⊢
        linear_combination hm / 691
    rw [hE12_q, map_add, map_one, map_smul]
    ext m
    rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, map_sub, map_add, map_add,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hqF : qExpansion 1 F =
      (sigmaGen ℂ 11 - (sigmaGen ℂ 11).expand 2 (by decide)) -
        (tauGenFun ℂ + 2072 * (tauGenFun ℂ).expand 2 (by decide) +
          176896 * (sigmaGen ℂ 3 - (sigmaGen ℂ 3).expand 2 (by decide)) ^ 3) := by
    have hanV2 : AnalyticAt ℂ (cuspFunction 1 (Vfn * Vfn)) 0 := by
      rw [cuspFunction_mul hanV.continuousAt hanV.continuousAt]; exact hanV.mul hanV
    have hanV3 : AnalyticAt ℂ (cuspFunction 1 (Vfn ^ 3)) 0 := by
      rw [pow_succ, pow_two, cuspFunction_mul hanV2.continuousAt hanV.continuousAt]
      exact hanV2.mul hanV
    have hanE12sub : AnalyticAt ℂ (cuspFunction 1 ((E12 : ℍ → ℂ) - scaleTwo E12)) 0 := by
      rw [cuspFunction_sub hanE12.continuousAt hanE12_2.continuousAt]
      exact hanE12.sub hanE12_2
    have hanLHS : AnalyticAt ℂ (cuspFunction 1
        ((691 / 65520 : ℂ) • ((E12 : ℍ → ℂ) - scaleTwo E12))) 0 := by
      rw [cuspFunction_smul hanE12sub.continuousAt]; exact hanE12sub.const_smul
    have hanΔ2s : AnalyticAt ℂ (cuspFunction 1 ((2072 : ℂ) • scaleTwo Δmf)) 0 := by
      rw [cuspFunction_smul hanΔ_2.continuousAt]; exact hanΔ_2.const_smul
    have hanΔsum : AnalyticAt ℂ (cuspFunction 1 ((Δmf : ℍ → ℂ) + (2072 : ℂ) • scaleTwo Δmf)) 0 := by
      rw [cuspFunction_add hanΔ.continuousAt hanΔ2s.continuousAt]; exact hanΔ.add hanΔ2s
    have hanV3s : AnalyticAt ℂ (cuspFunction 1 ((176896 : ℂ) • (Vfn ^ 3))) 0 := by
      rw [cuspFunction_smul hanV3.continuousAt]; exact hanV3.const_smul
    have hanRHS : AnalyticAt ℂ (cuspFunction 1
        ((Δmf : ℍ → ℂ) + (2072 : ℂ) • scaleTwo Δmf + (176896 : ℂ) • (Vfn ^ 3))) 0 := by
      rw [cuspFunction_add hanΔsum.continuousAt hanV3s.continuousAt]; exact hanΔsum.add hanV3s
    dsimp only [F]
    rw [qExpansion_sub hanLHS hanRHS, qExpansion_smul hanE12sub, hqE12_diff,
      qExpansion_add hanΔsum hanV3s, qExpansion_add hanΔ hanΔ2s,
      qExpansion_smul hanΔ_2, qExpansion_smul hanV3,
      pow_succ, pow_two, qExpansion_mul hanV2 hanV, qExpansion_mul hanV hanV,
      ← pow_two, ← pow_succ, hqV, qExpansion_scaleTwo Δmf,
      show qExpansion 1 (Δmf : ℍ → ℂ) = tauGenFun ℂ from qExpansion_discriminant_eq_tauGenFun,
      smul_eq_ofNat_mul 2072, smul_eq_ofNat_mul 176896]
  -- Apply the Master `Γ₀(2)` Sturm-Bound Theorem (`3 * 12 / 12 = 3`).
  have hF0 : F = 0 := by
    refine eq_zero_of_gamma0_two_sturm (k := 12) ⟨6, rfl⟩ hhol_F hF_T hF_ST2 hb_F hb_FS ?_
    intro i hi
    rw [hqF]
    let Vps : ℂ⟦X⟧ := sigmaGen ℂ 3 - (sigmaGen ℂ 3).expand 2 (by decide)
    have hV0 : Vps.coeff 0 = 0 := by simp [Vps]
    have hV1 : Vps.coeff 1 = 1 := by
      simp [Vps, ArithmeticFunction.sigma_one,
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by decide : ¬ 2 ∣ 1)]
    have hexp2 : ∀ f : ℂ⟦X⟧, (f.expand 2 (by decide)).coeff 2 = f.coeff 1 :=
      fun f ↦ PowerSeries.coeff_expand_mul 2 (by decide) f 1
    have hV2 : Vps.coeff 2 = 8 := by
      have hs3_2 : σ 3 2 = 9 := by rw [ArithmeticFunction.sigma_apply]; decide
      rw [map_sub, hexp2, coeff_sigmaGen, coeff_sigmaGen]
      simp [hs3_2, ArithmeticFunction.sigma_one]
      norm_num
    have hV3_0 : (Vps ^ 3).coeff 0 = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hV0]; norm_num
    have hV3_1 : (Vps ^ 3).coeff 1 = 0 := by
      rw [pow_succ, pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp [PowerSeries.coeff_mul, hV0]
    have hV3_2 : (Vps ^ 3).coeff 2 = 0 := by
      rw [pow_succ, pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ]
      simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hV0]
    have hV3_3 : (Vps ^ 3).coeff 3 = 1 := by
      rw [pow_succ, pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hV0, hV1]
    have hτ2 : (tauGenFun ℂ).coeff 2 = -24 := by
      rw [coeff_tauGenFun_eq_intCast, ramanujanTau_two]; norm_num
    have hτ3 : (tauGenFun ℂ).coeff 3 = 252 := by
      rw [coeff_tauGenFun_eq_intCast, ramanujanTau_three]; norm_num
    have hs11_2 : σ 11 2 = 2049 := by rw [ArithmeticFunction.sigma_apply]; decide
    have hs11_3 : σ 11 3 = 177148 := by rw [ArithmeticFunction.sigma_apply]; decide
    have hi3 : i ≤ 3 := by omega
    interval_cases i
    · have hexp0 : ∀ f : ℂ⟦X⟧, (PowerSeries.expand 2 (by decide) f).coeff 0 = f.coeff 0 := fun f ↦ by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
          ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [map_sub, map_add, ← smul_eq_ofNat_mul 2072, ← smul_eq_ofNat_mul 176896,
        PowerSeries.coeff_smul, smul_eq_mul, hexp0, coeff_sigmaGen, ↓reduceIte,
        coeff_tauGenFun_zero]
      rw [hV3_0]; norm_num
    · simp only [map_sub, map_add, ← smul_eq_ofNat_mul 2072, ← smul_eq_ofNat_mul 176896,
        PowerSeries.coeff_smul, smul_eq_mul, coeff_sigmaGen, one_ne_zero,
        ArithmeticFunction.sigma_one, coeff_tauGenFun_one,
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by decide : ¬ 2 ∣ 1)]
      rw [hV3_1]; norm_num
    · rw [map_sub, map_sub, map_add, map_add, ← smul_eq_ofNat_mul 2072,
        ← smul_eq_ofNat_mul 176896, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        smul_eq_mul, smul_eq_mul, coeff_sigmaGen, hexp2, hexp2, coeff_sigmaGen,
        coeff_tauGenFun_one, hτ2, hV3_2]
      simp only [OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte, hs11_2,
        ArithmeticFunction.sigma_one]
      norm_num
    · rw [map_sub, map_sub, map_add, map_add, ← smul_eq_ofNat_mul 2072,
        ← smul_eq_ofNat_mul 176896, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        smul_eq_mul, smul_eq_mul, coeff_sigmaGen,
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by decide : ¬ 2 ∣ 3),
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by decide : ¬ 2 ∣ 3), hτ3, hV3_3]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hs11_3]
      norm_num
  have hq0 : qExpansion 1 F = 0 := by rw [hF0, UpperHalfPlane.qExpansion_zero]
  rw [hqF] at hq0
  exact sub_eq_zero.mp hq0

/-! #### Exact Weight-4 `Γ₀(2)` Identity `x ψ(x)^8 = σ₃(x) - σ₃(x²)` (`LN_p152_eq12_psi8`) -/

/-- Auxiliary analytic function `ψ₈(τ) = η(2τ)^16 / η(τ)^8` on `ℍ`. -/
private noncomputable def etaPsi8 (τ : ℍ) : ℂ :=
  (ModularForm.eta (2 * (τ : ℂ))) ^ 16 / (ModularForm.eta (τ : ℂ)) ^ 8

private lemma csqrt_pow_8_eq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 8 = z ^ 4 := by
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  rw [show (8 : ℕ) * (Complex.log z * (2 : ℂ)⁻¹) = (4 : ℕ) * Complex.log z by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_log hz]

private lemma csqrt_pow_16_eq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 16 = z ^ 8 := by
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  rw [show (16 : ℕ) * (Complex.log z * (2 : ℂ)⁻¹) = (8 : ℕ) * Complex.log z by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_log hz]

private lemma csqrt_I_pow_8 : Complex.sqrt Complex.I ^ 8 = 1 := by
  rw [csqrt_pow_8_eq Complex.I_ne_zero, Complex.I_pow_four]

private lemma csqrt_I_pow_16 : Complex.sqrt Complex.I ^ 16 = 1 := by
  rw [csqrt_pow_16_eq Complex.I_ne_zero, show (8 : ℕ) = 4 * 2 by decide, pow_mul,
    Complex.I_pow_four, one_pow]

/-- Product representation `η(2τ)^16 / η(τ)^8 = q * eulerFunction(q²)^16 / eulerFunction(q)^8`. -/
private lemma etaPsi8_eq_q_eulerFunction (τ : ℍ) :
    etaPsi8 τ = Function.Periodic.qParam 1 τ *
      (eulerFunction (Function.Periodic.qParam 1 τ ^ 2)) ^ 16 /
      (eulerFunction (Function.Periodic.qParam 1 τ)) ^ 8 := by
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hq2 : ‖Function.Periodic.qParam 1 τ ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (Function.Periodic.qParam 1 τ)]
  have hq_2τ : Function.Periodic.qParam 1 (2 * (τ : ℂ)) = Function.Periodic.qParam 1 τ ^ 2 := by
    simp [Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; ring
  have hpref : Function.Periodic.qParam 24 (2 * (τ : ℂ)) ^ 16 /
      Function.Periodic.qParam 24 (τ : ℂ) ^ 8 = Function.Periodic.qParam 1 τ := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hprod1 : ∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ)) =
      eulerFunction (Function.Periodic.qParam 1 τ) :=
    (eulerFunction_eq_tprod hq).symm
  have hprod2 : ∏' n : ℕ, (1 - ModularForm.eta_q n (2 * (τ : ℂ))) =
      eulerFunction (Function.Periodic.qParam 1 τ ^ 2) := by
    rw [eulerFunction_eq_tprod hq2]
    refine tprod_congr fun n ↦ ?_
    simp [ModularForm.eta_q, hq_2τ]
  simp only [etaPsi8, ModularForm.eta, mul_pow, hprod1, hprod2]
  rw [mul_div_mul_comm, hpref]
  ring

private lemma etaPsi8_T_invariant : etaPsi8 ∣[(4 : ℤ)] ModularGroup.T = etaPsi8 := by
  ext τ
  rw [slash_T_apply, etaPsi8_eq_q_eulerFunction, etaPsi8_eq_q_eulerFunction]
  have hqT : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 τ := by
    simp [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, mul_add, Complex.exp_add]
  rw [hqT]

private lemma etaPsi8_slash_S :
    etaPsi8 ∣[(4 : ℤ)] ModularGroup.S =
      fun τ : ℍ ↦ (256 : ℂ)⁻¹ * ((ModularForm.eta ((τ : ℂ) / 2)) ^ 16 / (ModularForm.eta (τ : ℂ)) ^ 8) := by
  ext τ
  rw [SL_slash_apply, modular_S_smul]
  have hdenS : denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) τ = (τ : ℂ) := by
    simp [denom, ModularGroup.S]
  rw [hdenS]
  have h1 := ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
  have h2 := ModularForm.eta_comp_eq_csqrt_I_inv (show 0 < ((τ : ℂ) / 2).im by simp [τ.im_pos])
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, neg_div] at h1 h2
  have heq1 : -(1 / (τ : ℂ)) = (-(τ : ℂ))⁻¹ := by simp [one_div]
  have heq2 : -(1 / ((τ : ℂ) / 2)) = 2 * (-(τ : ℂ))⁻¹ := by field_simp
  rw [heq1] at h1
  rw [heq2] at h2
  have hτ2_ne : (τ : ℂ) / 2 ≠ 0 := div_ne_zero τ.ne_zero two_ne_zero
  change ((ModularForm.eta (2 * (-(τ : ℂ))⁻¹)) ^ 16 / (ModularForm.eta ((-(τ : ℂ))⁻¹)) ^ 8) *
      (τ : ℂ) ^ (-4 : ℤ) =
    (256 : ℂ)⁻¹ * (ModularForm.eta ((τ : ℂ) / 2) ^ 16 / ModularForm.eta (τ : ℂ) ^ 8)
  rw [h2, h1, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
    csqrt_I_pow_16, csqrt_I_pow_8, csqrt_pow_16_eq hτ2_ne, csqrt_pow_8_eq τ.ne_zero]
  have hη_ne : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  field_simp [τ.ne_zero, hη_ne]
  ring

private lemma etaPsi8_slash_S_T2_invariant :
    (etaPsi8 ∣[(4 : ℤ)] ModularGroup.S) ∣[(4 : ℤ)] (ModularGroup.T ^ 2) =
      etaPsi8 ∣[(4 : ℤ)] ModularGroup.S := by
  ext τ
  rw [slash_T_sq_apply, etaPsi8_slash_S]
  dsimp only
  have hform : ∀ z : ℍ,
      (ModularForm.eta ((z : ℂ) / 2)) ^ 16 / (ModularForm.eta (z : ℂ)) ^ 8 =
        (eulerFunction (Function.Periodic.qParam 2 z)) ^ 16 /
        (eulerFunction (Function.Periodic.qParam 1 z)) ^ 8 := by
    intro z
    have hq1 : ‖Function.Periodic.qParam 1 z‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 z
    have hq2 : ‖Function.Periodic.qParam 2 z‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 2 z
    have hq_half : Function.Periodic.qParam 1 ((z : ℂ) / 2) = Function.Periodic.qParam 2 z := by
      simp [Function.Periodic.qParam]; congr 1; ring
    have hpref : Function.Periodic.qParam 24 ((z : ℂ) / 2) ^ 16 /
        Function.Periodic.qParam 24 (z : ℂ) ^ 8 = 1 := by
      simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
      convert Complex.exp_zero
      push_cast; ring
    have hprod1 : ∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) =
        eulerFunction (Function.Periodic.qParam 1 z) := (eulerFunction_eq_tprod hq1).symm
    have hprod2 : ∏' n : ℕ, (1 - ModularForm.eta_q n ((z : ℂ) / 2)) =
        eulerFunction (Function.Periodic.qParam 2 z) := by
      rw [eulerFunction_eq_tprod hq2]
      refine tprod_congr fun n ↦ ?_
      simp [ModularForm.eta_q, hq_half]
    simp only [ModularForm.eta, mul_pow, hprod1, hprod2]
    rw [mul_div_mul_comm, hpref, one_mul]
  rw [hform, hform]
  have hq1 : Function.Periodic.qParam 1 (((2 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 τ := by
    simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_ofNat, ofReal_one, div_one]
    rw [show 2 * ↑π * I * (2 + (τ : ℂ)) = 2 * ↑π * I * τ + ((2 : ℕ) : ℂ) * (2 * ↑π * I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have hq2 : Function.Periodic.qParam 2 (((2 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 2 τ := by
    simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_ofNat]
    rw [show 2 * ↑π * I * (2 + (τ : ℂ)) / 2 = 2 * ↑π * I * τ / 2 + 2 * ↑π * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hq1, hq2]

private lemma tendsto_eulerFunction_zero :
    Tendsto (fun q : ℂ ↦ eulerFunction q) (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousOn (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have ht0 : Tendsto (fun q : ℂ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    have h1 := hcont.continuousAt (Metric.ball_mem_nhds 0 one_pos)
    simpa [tprod_one] using h1.tendsto
  refine ht0.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  exact (eulerFunction_eq_tprod (by simpa [Metric.mem_ball, dist_zero_right] using hq)).symm

private lemma etaPsi8_isBoundedAtImInfty : IsBoundedAtImInfty etaPsi8 := by
  have ht1 : Tendsto (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ))
      atImInfty (𝓝 1) :=
    tendsto_eulerFunction_zero.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have ht2 : Tendsto (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ ^ 2))
      atImInfty (𝓝 1) :=
    tendsto_eulerFunction_zero.comp
      (by simpa using (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow 2)
  have ht : Tendsto etaPsi8 atImInfty (𝓝 0) := by
    have h0 := (((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).mul (ht2.pow 16)).div
      (ht1.pow 8) (by norm_num))
    simp only [one_pow, mul_one, zero_div] at h0
    exact h0.congr fun τ ↦ (etaPsi8_eq_q_eulerFunction τ).symm
  exact ht.isBigO_one ℝ

private lemma etaPsi8_slash_S_isBoundedAtImInfty :
    IsBoundedAtImInfty (etaPsi8 ∣[(4 : ℤ)] ModularGroup.S) := by
  have ht1 : Tendsto (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 1 τ))
      atImInfty (𝓝 1) :=
    tendsto_eulerFunction_zero.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have ht2 : Tendsto (fun τ : ℍ ↦ eulerFunction (Function.Periodic.qParam 2 τ))
      atImInfty (𝓝 1) :=
    tendsto_eulerFunction_zero.comp (UpperHalfPlane.qParam_tendsto_atImInfty two_pos)
  have ht : Tendsto (etaPsi8 ∣[(4 : ℤ)] ModularGroup.S) atImInfty (𝓝 (256 : ℂ)⁻¹) := by
    have h0 := ((ht2.pow 16).div (ht1.pow 8) (by norm_num)).const_mul (256 : ℂ)⁻¹
    simp only [one_pow, div_one, mul_one] at h0
    refine h0.congr fun τ ↦ ?_
    rw [etaPsi8_slash_S]
    congr 1
    have hq1 : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
    have hq2 : ‖Function.Periodic.qParam 2 τ‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 2 τ
    have hq_half : Function.Periodic.qParam 1 ((τ : ℂ) / 2) = Function.Periodic.qParam 2 τ := by
      simp [Function.Periodic.qParam]; congr 1; ring
    have hpref : Function.Periodic.qParam 24 ((τ : ℂ) / 2) ^ 16 /
        Function.Periodic.qParam 24 (τ : ℂ) ^ 8 = 1 := by
      simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
      convert Complex.exp_zero; push_cast; ring
    have hprod1 : ∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ)) =
        eulerFunction (Function.Periodic.qParam 1 τ) := (eulerFunction_eq_tprod hq1).symm
    have hprod2 : ∏' n : ℕ, (1 - ModularForm.eta_q n ((τ : ℂ) / 2)) =
        eulerFunction (Function.Periodic.qParam 2 τ) := by
      rw [eulerFunction_eq_tprod hq2]
      refine tprod_congr fun n ↦ ?_
      simp [ModularForm.eta_q, hq_half]
    simp only [ModularForm.eta, mul_pow, hprod1, hprod2]
    rw [mul_div_mul_comm, hpref, one_mul]
    rfl
  exact ht.isBigO_one ℝ

private lemma etaPsi8_mdifferentiable : MDiff etaPsi8 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta z ^ 8) upperHalfPlaneSet :=
    fun z hz ↦ ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 8).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta (2 * z) ^ 16) upperHalfPlaneSet := by
    intro z hz
    have hz2 : 2 * z ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet] at hz ⊢; linarith
    have hmul : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w) z := by fun_prop
    exact (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz2).comp z hmul).pow 16).differentiableWithinAt
  refine (h2.div h1 fun z hz ↦ pow_ne_zero 8 (ModularForm.eta_ne_zero hz)).congr fun z hz ↦ ?_
  simp [etaPsi8, Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- `q`-expansion of `etaPsi8` equals `X * (ramanujanPsi ℂ)^8`. -/
private lemma qExpansion_etaPsi8 :
    qExpansion 1 etaPsi8 = X * (ramanujanPsi ℂ) ^ 8 := by
  -- Multiply by `eulerFunction(q)^8` on `ℍ`, whose `q`-expansion is `(eulerProd ℂ)^8`.
  let e8 : ℍ → ℂ := fun τ ↦ (eulerFunction (Function.Periodic.qParam 1 τ)) ^ 8
  have he8_per : Periodic (e8 ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz1 : 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1, e8]
      have hq : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      rw [hq]
    · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]
  have he8_hol : MDiff e8 := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 z) ^ (n + 1))) ^ 8)
        upperHalfPlaneSet :=
      (ModularForm.differentiableOn_tprod_one_sub_pow.comp
        (by fun_prop) fun z hz ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩).pow 8
    refine hd.congr fun z hz ↦ ?_
    have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    simp [e8, Function.comp_apply, ofComplex_apply_of_im_pos hz, eulerFunction_eq_tprod hq]
  have he8_bdd : IsBoundedAtImInfty e8 := by
    have ht : Tendsto e8 atImInfty (𝓝 1) := by
      simpa using (tendsto_eulerFunction_zero.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)).pow 8
    exact ht.isBigO_one ℝ
  have han_e8 : AnalyticAt ℂ (cuspFunction 1 e8) 0 :=
    analyticAt_cuspFunction_zero one_pos he8_per he8_hol he8_bdd
  have han_psi8 : AnalyticAt ℂ (cuspFunction 1 etaPsi8) 0 :=
    analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T etaPsi8_T_invariant)
      etaPsi8_mdifferentiable etaPsi8_isBoundedAtImInfty
  have hq_e8 : qExpansion 1 e8 = (eulerProd ℂ) ^ 8 := by
    have hsum : ∀ τ : ℍ,
        HasSum (fun m : ℕ ↦ ((eulerProd ℂ) ^ 8).coeff m • Function.Periodic.qParam 1 τ ^ m) (e8 τ) := by
      intro τ
      have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
        simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
      have he : HasSum (fun n : ℕ ↦ (eulerProd ℂ).coeff n * Function.Periodic.qParam 1 τ ^ n)
          (eulerFunction (Function.Periodic.qParam 1 τ)) := hasSum_eulerProd_eulerFunction hq
      have hen : Summable fun n : ℕ ↦ ‖(eulerProd ℂ).coeff n * Function.Periodic.qParam 1 τ ^ n‖ := by
        refine (summable_geometric_of_lt_one (norm_nonneg _) hq).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        rw [eulerProd_eq_pentagonalSeries, norm_mul, norm_pow]
        by_cases hn : n ∈ Set.range pentagonal
        · obtain ⟨m, rfl⟩ := hn
          rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, norm_pow,
            norm_neg, norm_one, one_pow, one_mul]
        · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hn, norm_zero, zero_mul]
          positivity
      -- Multiply the HasSum 8 times via Cauchy product.
      have hmul : ∀ {f g : ℂ⟦X⟧} {a b : ℂ},
          HasSum (fun n ↦ f.coeff n * Function.Periodic.qParam 1 τ ^ n) a →
          Summable (fun n ↦ ‖f.coeff n * Function.Periodic.qParam 1 τ ^ n‖) →
          HasSum (fun n ↦ g.coeff n * Function.Periodic.qParam 1 τ ^ n) b →
          Summable (fun n ↦ ‖g.coeff n * Function.Periodic.qParam 1 τ ^ n‖) →
          HasSum (fun n ↦ (f * g).coeff n * Function.Periodic.qParam 1 τ ^ n) (a * b) ∧
            Summable (fun n ↦ ‖(f * g).coeff n * Function.Periodic.qParam 1 τ ^ n‖) := by
        intro f g a b hf hfn hg hgn
        have hterm : (fun n : ℕ ↦ (f * g).coeff n * Function.Periodic.qParam 1 τ ^ n) =
            fun n : ℕ ↦ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
              (f.coeff kl.1 * Function.Periodic.qParam 1 τ ^ kl.1) *
              (g.coeff kl.2 * Function.Periodic.qParam 1 τ ^ kl.2) := by
          funext n
          rw [PowerSeries.coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]; ring
        have hsn : Summable fun n ↦ ‖(f * g).coeff n * Function.Periodic.qParam 1 τ ^ n‖ :=
          (summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn).congr
            fun n ↦ congrArg norm (congrFun hterm n).symm
        refine ⟨?_, hsn⟩
        have htsum : a * b = ∑' n : ℕ, (f * g).coeff n * Function.Periodic.qParam 1 τ ^ n := by
          rw [← hf.tsum_eq, ← hg.tsum_eq,
            tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn]
          exact tsum_congr fun n ↦ (congrFun hterm n).symm
        rw [htsum]
        exact hsn.of_norm.hasSum
      have h2 := hmul he hen he hen
      have h4 := hmul h2.1 h2.2 h2.1 h2.2
      have h8 := hmul h4.1 h4.2 h4.1 h4.2
      simpa [e8, pow_succ, pow_two, smul_eq_mul, mul_assoc] using h8.1
    have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han_e8 hsum).hasFPowerSeriesAt
    have h2 : HasFPowerSeriesAt (cuspFunction 1 e8)
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 e8).coeff m) 0 := by
      simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han_e8.hasFPowerSeriesAt
    have heq := h2.eq_formalMultilinearSeries h1
    ext m
    have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) heq
    simpa [FormalMultilinearSeries.coeff_ofScalars] using hm
  have hq_prod : qExpansion 1 (etaPsi8 * e8) = X * (eulerProdPow ℂ 2) ^ 16 := by
    have han_p : AnalyticAt ℂ (cuspFunction 1 (etaPsi8 * e8)) 0 := by
      rw [cuspFunction_mul han_psi8.continuousAt han_e8.continuousAt]
      exact han_psi8.mul han_e8
    have hsum : ∀ τ : ℍ,
        HasSum (fun m : ℕ ↦ (X * (eulerProdPow ℂ 2) ^ 16).coeff m • Function.Periodic.qParam 1 τ ^ m)
          ((etaPsi8 * e8) τ) := by
      intro τ
      have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 := by
        simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
      have hq2 : ‖Function.Periodic.qParam 1 τ ^ 2‖ < 1 := by
        rw [norm_pow]; nlinarith [norm_nonneg (Function.Periodic.qParam 1 τ)]
      have he2 : HasSum (fun n : ℕ ↦ (eulerProd ℂ).coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n)
          (eulerFunction (Function.Periodic.qParam 1 τ ^ 2)) := hasSum_eulerProd_eulerFunction hq2
      have hen2 : Summable fun n : ℕ ↦ ‖(eulerProd ℂ).coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n‖ := by
        refine (summable_geometric_of_lt_one (norm_nonneg _) hq2).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        rw [eulerProd_eq_pentagonalSeries, norm_mul, norm_pow]
        by_cases hn : n ∈ Set.range pentagonal
        · obtain ⟨m, rfl⟩ := hn
          rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, norm_pow,
            norm_neg, norm_one, one_pow, one_mul]
        · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hn, norm_zero, zero_mul]
          positivity
      have hmul : ∀ {f g : ℂ⟦X⟧} {a b : ℂ},
          HasSum (fun n ↦ f.coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n) a →
          Summable (fun n ↦ ‖f.coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n‖) →
          HasSum (fun n ↦ g.coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n) b →
          Summable (fun n ↦ ‖g.coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n‖) →
          HasSum (fun n ↦ (f * g).coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n) (a * b) ∧
            Summable (fun n ↦ ‖(f * g).coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n‖) := by
        intro f g a b hf hfn hg hgn
        have hterm : (fun n : ℕ ↦ (f * g).coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n) =
            fun n : ℕ ↦ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
              (f.coeff kl.1 * (Function.Periodic.qParam 1 τ ^ 2) ^ kl.1) *
              (g.coeff kl.2 * (Function.Periodic.qParam 1 τ ^ 2) ^ kl.2) := by
          funext n
          rw [PowerSeries.coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]; ring
        have hsn : Summable fun n ↦ ‖(f * g).coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n‖ :=
          (summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn).congr
            fun n ↦ congrArg norm (congrFun hterm n).symm
        refine ⟨?_, hsn⟩
        have htsum : a * b = ∑' n : ℕ, (f * g).coeff n * (Function.Periodic.qParam 1 τ ^ 2) ^ n := by
          rw [← hf.tsum_eq, ← hg.tsum_eq,
            tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn]
          exact tsum_congr fun n ↦ (congrFun hterm n).symm
        rw [htsum]
        exact hsn.of_norm.hasSum
      have h2 := hmul he2 hen2 he2 hen2
      have h4 := hmul h2.1 h2.2 h2.1 h2.2
      have h8 := hmul h4.1 h4.2 h4.1 h4.2
      have h16 := hmul h8.1 h8.2 h8.1 h8.2
      have hval : (etaPsi8 * e8) τ =
          Function.Periodic.qParam 1 τ * (eulerFunction (Function.Periodic.qParam 1 τ ^ 2)) ^ 16 := by
        simp only [Pi.mul_apply, etaPsi8_eq_q_eulerFunction, e8]
        have hne : eulerFunction (Function.Periodic.qParam 1 τ) ≠ 0 := by
          rw [eulerFunction_eq_tprod hq]
          exact ModularForm.eta_tprod_ne_zero τ.im_pos
        field_simp [hne]
      rw [hval, ← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X_mul, zero_smul,
        sub_zero]
      have h16' : HasSum (fun n : ℕ ↦ ((eulerProd ℂ) ^ 16).coeff n *
          Function.Periodic.qParam 1 τ ^ (2 * n + 1))
          (Function.Periodic.qParam 1 τ * (eulerFunction (Function.Periodic.qParam 1 τ ^ 2)) ^ 16) := by
        have hm1 := h16.1.mul_left (Function.Periodic.qParam 1 τ)
        convert hm1 using 1
        · ext n
          rw [show (eulerProd ℂ) ^ 16 = (((eulerProd ℂ * eulerProd ℂ) * (eulerProd ℂ * eulerProd ℂ)) *
            ((eulerProd ℂ * eulerProd ℂ) * (eulerProd ℂ * eulerProd ℂ))) *
            (((eulerProd ℂ * eulerProd ℂ) * (eulerProd ℂ * eulerProd ℂ)) *
            ((eulerProd ℂ * eulerProd ℂ) * (eulerProd ℂ * eulerProd ℂ))) by ring,
            ← pow_mul, pow_succ]
          ring
        · ring
      refine (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ 2 * n)
        (fun a b h ↦ by dsimp at h; omega) ?_).mp ?_
      · intro m hm
        have hndvd : ¬ 2 ∣ m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
        rw [PowerSeries.coeff_succ_X_mul, eulerProdPow_eq_expand ℂ (by decide), ← map_pow,
          PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hndvd, zero_smul]
      · convert h16' using 1
        ext n
        rw [Function.comp_apply, PowerSeries.coeff_succ_X_mul,
          eulerProdPow_eq_expand ℂ (by decide), ← map_pow, PowerSeries.coeff_expand_mul,
          smul_eq_mul]
    have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han_p hsum).hasFPowerSeriesAt
    have h2 : HasFPowerSeriesAt (cuspFunction 1 (etaPsi8 * e8))
        (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 (etaPsi8 * e8)).coeff m) 0 := by
      simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han_p.hasFPowerSeriesAt
    have heq := h2.eq_formalMultilinearSeries h1
    ext m
    have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m) heq
    simpa [FormalMultilinearSeries.coeff_ofScalars] using hm
  have hmul_eq : qExpansion 1 etaPsi8 * (eulerProd ℂ) ^ 8 =
      (X * (ramanujanPsi ℂ) ^ 8) * (eulerProd ℂ) ^ 8 := by
    nth_rw 1 [← hq_e8]
    rw [← UpperHalfPlane.qExpansion_mul han_psi8 han_e8, hq_prod]
    have hpsi := ramanujanPsi_mul_eulerProd ℂ
    calc X * (eulerProdPow ℂ 2) ^ 16
        = X * ((eulerProdPow ℂ 2) ^ 2) ^ 8 := by ring
      _ = X * (eulerProd ℂ * ramanujanPsi ℂ) ^ 8 := by rw [← hpsi]
      _ = (X * (ramanujanPsi ℂ) ^ 8) * (eulerProd ℂ) ^ 8 := by ring
  exact ((isUnit_eulerProd ℂ).pow 8).mul_right_cancel hmul_eq

/-- Catalog ID: LN_p152_eq12_psi8
Ramanujan's Section 12 identity `x ψ(x)^8 = ∑ σ₃(n) x^n - ∑ σ₃(n) x^{2n}` in `R⟦X⟧`. -/
theorem X_mul_ramanujanPsi_pow_eight (R : Type*) [CommRing R] :
    X * (ramanujanPsi R) ^ 8 = sigmaGen R 3 - (sigmaGen R 3).expand 2 (by decide) := by
  suffices hZ : X * (ramanujanPsi ℤ) ^ 8 = sigmaGen ℤ 3 - (sigmaGen ℤ 3).expand 2 (by decide) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hexp : PowerSeries.map (Int.castRingHom R) ((sigmaGen ℤ 3).expand 2 (by decide)) =
        (sigmaGen R 3).expand 2 (by decide) := by
      ext n
      by_cases hdiv : 2 ∣ n
      · obtain ⟨m, rfl⟩ := hdiv
        simp [PowerSeries.coeff_expand_mul]
      · simp [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv]
    simpa [map_ramanujanPsi, map_sigmaGen, hexp] using hmap
  apply powerSeries_eq_of_map_intCast_complex
  have hexpC : PowerSeries.map (Int.castRingHom ℂ) ((sigmaGen ℤ 3).expand 2 (by decide)) =
      (sigmaGen ℂ 3).expand 2 (by decide) := by
    ext n
    by_cases hdiv : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      simp [PowerSeries.coeff_expand_mul]
    · simp [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hdiv]
  simp only [map_mul, map_pow, map_sub, PowerSeries.map_X, map_ramanujanPsi, map_sigmaGen, hexpC]
  -- Apply Master `Γ₀(2)` Sturm-Bound Theorem to `F = 240 • etaPsi8 - (E₄ - scaleTwo E₄)` (weight 4).
  let F : ℍ → ℂ := (240 : ℂ) • etaPsi8 - ((E₄ : ℍ → ℂ) - scaleTwo E₄)
  have hE4_T : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T = E₄ :=
    E₄.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩
  have hE4_S : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S = E₄ :=
    E₄.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have hF_T : F ∣[(4 : ℤ)] ModularGroup.T = F := by
    dsimp only [F]
    rw [SlashAction.sub_slash, SL_smul_slash, etaPsi8_T_invariant, SlashAction.sub_slash,
      hE4_T, scaleTwo_T_invariant E₄]
  have hF_S : F ∣[(4 : ℤ)] ModularGroup.S =
      (240 : ℂ) • (etaPsi8 ∣[(4 : ℤ)] ModularGroup.S) -
        ((E₄ : ℍ → ℂ) - (2 : ℂ) ^ (-4 : ℤ) • scaleHalf E₄) := by
    dsimp only [F]
    rw [SlashAction.sub_slash, SL_smul_slash, SlashAction.sub_slash, hE4_S, scaleTwo_slash_S E₄]
  have hF_ST2 : (F ∣[(4 : ℤ)] ModularGroup.S) ∣[(4 : ℤ)] (ModularGroup.T ^ 2) =
      F ∣[(4 : ℤ)] ModularGroup.S := by
    have hE4_T2 : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] (ModularGroup.T ^ 2) = E₄ := by
      rw [pow_two, SlashAction.slash_mul, hE4_T, hE4_T]
    rw [hF_S, SlashAction.sub_slash, SL_smul_slash, etaPsi8_slash_S_T2_invariant,
      SlashAction.sub_slash, hE4_T2, SL_smul_slash, scaleHalf_T2_invariant E₄]
  have hhol_F : MDiff F :=
    (mdifferentiable_const.mul etaPsi8_mdifferentiable).sub
      (E₄.holo'.sub (scaleTwo_mdifferentiable E₄.holo'))
  have hb_smul : ∀ (c : ℂ) (f : ℍ → ℂ), IsBoundedAtImInfty f → IsBoundedAtImInfty (c • f) :=
    fun c _ hf ↦ (Filter.const_boundedAtFilter atImInfty c).mul hf
  have hb_F : IsBoundedAtImInfty F :=
    (hb_smul _ _ etaPsi8_isBoundedAtImInfty).sub
      ((ModularFormClass.bdd_at_infty E₄).sub (scaleTwo_isBoundedAtImInfty E₄))
  have hb_FS : IsBoundedAtImInfty (F ∣[(4 : ℤ)] ModularGroup.S) := by
    rw [hF_S]
    exact (hb_smul _ _ etaPsi8_slash_S_isBoundedAtImInfty).sub
      ((ModularFormClass.bdd_at_infty E₄).sub (hb_smul _ _ (scaleHalf_isBoundedAtImInfty E₄)))
  have han_psi8 : AnalyticAt ℂ (cuspFunction 1 etaPsi8) 0 :=
    analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T etaPsi8_T_invariant)
      etaPsi8_mdifferentiable etaPsi8_isBoundedAtImInfty
  have hanE4 : AnalyticAt ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hanE4_2 : AnalyticAt ℂ (cuspFunction 1 (scaleTwo E₄)) 0 :=
    analyticAt_cuspFunction_zero one_pos (periodic_one_of_slash_T (scaleTwo_T_invariant E₄))
      (scaleTwo_mdifferentiable E₄.holo') (scaleTwo_isBoundedAtImInfty E₄)
  have hqF : qExpansion 1 F =
      (240 : ℂ) • (X * (ramanujanPsi ℂ) ^ 8 - (sigmaGen ℂ 3 - (sigmaGen ℂ 3).expand 2 (by decide))) := by
    dsimp only [F]
    have hanLHS : AnalyticAt ℂ (cuspFunction 1 ((240 : ℂ) • etaPsi8)) 0 := by
      rw [cuspFunction_smul han_psi8.continuousAt]; exact han_psi8.const_smul
    have hanRHS : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) - scaleTwo E₄)) 0 := by
      rw [cuspFunction_sub hanE4.continuousAt hanE4_2.continuousAt]; exact hanE4.sub hanE4_2
    rw [qExpansion_sub hanLHS hanRHS, qExpansion_smul han_psi8, qExpansion_sub hanE4 hanE4_2,
      qExpansion_etaPsi8, qExpansion_scaleTwo E₄, qExpansion_E4_eq_eisensteinQ,
      eisensteinQ, map_add, map_one, map_smul]
    ext m
    simp only [map_sub, map_add, PowerSeries.coeff_smul, smul_eq_mul]
    ring
  have hF0 : F = 0 := by
    refine eq_zero_of_gamma0_two_sturm (k := 4) ⟨2, rfl⟩ hhol_F hF_T hF_ST2 hb_F hb_FS ?_
    intro i hi
    rw [hqF, PowerSeries.coeff_smul, smul_eq_mul]
    have hi1 : i ≤ 1 := by omega
    interval_cases i
    · simp
    · rw [map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        map_pow, constantCoeff_ramanujanPsi, one_pow, coeff_sigmaGen,
        PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by decide : ¬ 2 ∣ 1)]
      simp [ArithmeticFunction.sigma_one]
  have hq0 : qExpansion 1 F = 0 := by rw [hF0, UpperHalfPlane.qExpansion_zero]
  rw [hqF] at hq0
  ext m
  have hm := congrArg (PowerSeries.coeff m) hq0
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, map_zero] at hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by norm_num))

end Gamma0Two

end LostNotebook
