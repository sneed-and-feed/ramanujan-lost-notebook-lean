/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.HeckeReduction

/-!
# Sixth-Order Mock Theta Statements, Cube-Root Differences, and Cubic Dissection Implication

Cube-root-of-unity differences `cubicSign`/`omegaDiff`, Ramanujan's general theta `fTheta`,
exact formal statements of the ten 6th-order catalog identities, cyclotomic representation of
`γ₆(q)`, and the exact implication `LN_p013_mt6_05_implies_06`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Cube-root-of-unity differences and Ramanujan's general theta function -/

section OmegaDiff

variable {R : Type*} [CommRing R]

/-- `cubicSign r = (ω^r - ω^{2r}) / (ω - ω²)` for a primitive cube root of unity `ω`:
equal to `1` if `r ≡ 1 (mod 3)`, `-1` if `r ≡ 2 (mod 3)`, and `0` if `3 ∣ r`. -/
def cubicSign (r : ℕ) : ℤ :=
  if r % 3 = 1 then 1 else if r % 3 = 2 then -1 else 0

/-- The exact cube-root-of-unity difference
`omegaDiff s f = (ω^s f(ω q) - ω^{2s} f(ω² q)) / (ω - ω²)`, computed coefficientwise:
`(omegaDiff s f).coeff n = cubicSign (n + s) * f.coeff n`. -/
noncomputable def omegaDiff (s : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (cubicSign (n + s) : R) * f.coeff n

@[simp]
theorem coeff_omegaDiff (s n : ℕ) (f : R⟦X⟧) :
    (omegaDiff s f).coeff n = (cubicSign (n + s) : R) * f.coeff n :=
  PowerSeries.coeff_mk n _

theorem omegaDiff_add (s : ℕ) (f g : R⟦X⟧) :
    omegaDiff s (f + g) = omegaDiff s f + omegaDiff s g := by
  ext n; simp [mul_add]

theorem omegaDiff_sub (s : ℕ) (f g : R⟦X⟧) :
    omegaDiff s (f - g) = omegaDiff s f - omegaDiff s g := by
  ext n; simp [mul_sub]

/-- Key arithmetic fact: if `w² + w + 1 = 0` then `(w - w²) * cubicSign r = w^r - w^{2r}`. -/
theorem cubicSign_spec {w : R} (hw : w ^ 2 + w + 1 = 0) (r : ℕ) :
    (w - w ^ 2) * (cubicSign r : R) = w ^ r - w ^ (2 * r) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  obtain ⟨k, t, ht, rfl⟩ : ∃ k t, t < 3 ∧ r = 3 * k + t :=
    ⟨r / 3, r % 3, Nat.mod_lt _ (by decide), (Nat.div_add_mod r 3).symm⟩
  have hpow : ∀ j : ℕ, w ^ (3 * k + j) = w ^ j := fun j ↦ by
    rw [pow_add, pow_mul, hw3, one_pow, one_mul]
  have hmod : (3 * k + t) % 3 = t := by omega
  have h2 : 2 * (3 * k + t) = 3 * (2 * k) + 2 * t := by ring
  have hpow2 : w ^ (2 * (3 * k + t)) = w ^ (2 * t) := by
    rw [h2, pow_add, pow_mul, hw3, one_pow, one_mul]
  rw [cubicSign, hmod, hpow t, hpow2]
  have h4 : w ^ (2 * 2) = w := by
    rw [show 2 * 2 = 3 + 1 by rfl, pow_add, hw3, one_mul, pow_one]
  interval_cases t
  · norm_num
  · norm_num
  · rw [h4]; norm_num

/-- **Bridge theorem**: for any `w` with `w² + w + 1 = 0` (a primitive cube root of unity),
`(w - w²) • omegaDiff s f = w^s • f(w q) - w^{2s} • f(w² q)`. -/
theorem omegaDiff_spec {w : R} (hw : w ^ 2 + w + 1 = 0) (s : ℕ) (f : R⟦X⟧) :
    (w - w ^ 2) • omegaDiff s f =
      w ^ s • PowerSeries.rescale w f - (w ^ (2 * s)) • PowerSeries.rescale (w ^ 2) f := by
  ext n
  simp only [PowerSeries.coeff_smul, coeff_omegaDiff, map_sub, PowerSeries.coeff_rescale,
    smul_eq_mul]
  have h := cubicSign_spec hw (n + s)
  have e1 : w ^ (n + s) = w ^ s * w ^ n := by rw [pow_add, mul_comm]
  have e2 : w ^ (2 * (n + s)) = w ^ (2 * s) * (w ^ 2) ^ n := by
    rw [← pow_mul, ← pow_add]; ring_nf
  calc (w - w ^ 2) * ((cubicSign (n + s) : R) * f.coeff n)
      = ((w - w ^ 2) * (cubicSign (n + s) : R)) * f.coeff n := by ring
    _ = (w ^ (n + s) - w ^ (2 * (n + s))) * f.coeff n := by rw [h]
    _ = w ^ s * (w ^ n * f.coeff n) - w ^ (2 * s) * ((w ^ 2) ^ n * f.coeff n) := by
        rw [e1, e2]; ring

/-- Ramanujan's general theta function `f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞`. -/
noncomputable def fTheta (a b : R⟦X⟧) : R⟦X⟧ :=
  qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) * qPochhammerInf (a * b) (a * b)

end OmegaDiff

/-! ### Exact formal statements of the ten 6th-order catalog identities

The ten 6th-order `CAS_PASS` identities of `catalog/pages/mock_theta.json` are recorded below as
exact `Prop`s over any commutative ring `R` (denominators that are not units are cleared by
multiplying by the corresponding power of `q`; unit denominators use `PowerSeries.invOfUnit`;
the factor `1/2` is cleared by multiplying by `2`). Every statement has been re-validated through
`O(q⁴⁰)` against `tools/cas_gate.py` in the cleared form written here.

**Status**: `LN_p004_mt6_01` and `LN_p004_mt6_03` are **PROVED** below over any commutative ring `R`
via `hecke121_slice_eq` from `LostNotebook.Core.HeckeReduction`. The remaining eight 6th-order
identities (`LN_p013_mt6_01`–`06`, `LN_p017_mt6_01`, `LN_p006_mt6_01`) are **DEFERRED** (structural
reductions including `LN_p013_mt6_05_implies_06`, `LN_p013_mt6_05_iff_hecke_d0`, and
`eulerProd_mul_gamma6` are proved below; closing them requires additional two-variable Hecke /
three-term theta reduction identities). -/

section Statements

variable (R : Type*) [CommRing R]

/-- Divisor-sum form of the Legendre–Lambert series `∑_{n ≥ 1} (n/3) q^n / (1 - q^n)`:
its `m`-th coefficient is `∑_{d ∣ m} (d/3)`, where the Legendre symbol `(d/3) = cubicSign d`. -/
noncomputable def legendreLambert3 : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ d ∈ m.divisors, (cubicSign d : R)

/-- Deferred statement (ref: LN_p013_mt6_01).
`q⁻¹ψ₆(q²) + ρ₆(q) = (-q; q²)²_∞ f(q, q⁵)`, cleared by `q`. -/
def LN_p013_mt6_01_statement : Prop :=
  (psi6 R).expand 2 (by decide) + X * rho6 R =
    X * (ramanujanChi R ^ 2 * fTheta (X : R⟦X⟧) (X ^ 5))

/-- Deferred statement (ref: LN_p013_mt6_02).
`½φ₆(q²) + σ₆(q) = ½(-q; q²)²_∞ φ(q³)`, cleared by `2`. -/
def LN_p013_mt6_02_statement : Prop :=
  (phi6 R).expand 2 (by decide) + 2 * sigma6 R =
    ramanujanChi R ^ 2 * (ramanujanPhi R).expand 3 (by decide)

/-- Deferred statement (ref: LN_p013_mt6_03).
`φ₆(q²) - μ₆(-q) = ½(-q; q²)²_∞ φ(q³)`, cleared by `2` (with `twoMu6 = 2μ₆`). -/
def LN_p013_mt6_03_statement : Prop :=
  2 * (phi6 R).expand 2 (by decide) - negSubst R (twoMu6 R) =
    ramanujanChi R ^ 2 * (ramanujanPhi R).expand 3 (by decide)

/-- Deferred statement (ref: LN_p013_mt6_04).
`2q⁻¹ψ₆(q²) + λ₆(-q) = (-q; q²)²_∞ f(q, q⁵)`, cleared by `q`. -/
def LN_p013_mt6_04_statement : Prop :=
  2 * (psi6 R).expand 2 (by decide) + X * negSubst R (lambda6 R) =
    X * (ramanujanChi R ^ 2 * fTheta (X : R⟦X⟧) (X ^ 5))

/-- Deferred statement (ref: LN_p013_mt6_05).
Under `q ↦ q³`: `φ₆(q⁹) - ψ₆(q) - q⁻³ψ₆(q⁹) = ψ(q³) f(-q⁶)² / (ψ(q) ψ(q⁹))`, cleared by `q³`. -/
def LN_p013_mt6_05_statement : Prop :=
  X ^ 3 * (phi6 R).expand 9 (by decide) - X ^ 3 * psi6 R - (psi6 R).expand 9 (by decide) =
    X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2 *
      PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1)

/-- Deferred statement (ref: LN_p013_mt6_06).
Under `q ↦ q³`: `(ψ₆(ωq) - ψ₆(ω²q)) / ((ω - ω²) q) = ψ(q) ψ(q⁹) (q³; q⁶)²_∞ / ψ(q³)`,
cleared by `q`. -/
def LN_p013_mt6_06_statement : Prop :=
  omegaDiff 0 (psi6 R) =
    X * (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 2 *
      PowerSeries.invOfUnit ((ramanujanPsi R).expand 3 (by decide)) 1)

/-- Deferred statement (ref: LN_p017_mt6_01).
`γ₆(q) = (3/2) φ₆(q) - (1/2) φ(-q)² / f(q, q²)`, cleared by `2`. -/
def LN_p017_mt6_01_statement : Prop :=
  2 * gamma6 R = 3 * phi6 R -
    negSubst R (ramanujanPhi R) ^ 2 * PowerSeries.invOfUnit (fTheta (X : R⟦X⟧) (X ^ 2)) 1

/-- Formal statement of Lost Notebook p. 4 (`φ₆` Appell–Lerch identity, proved below as
`LN_p004_mt6_01`):
`f(q, q²) φ₆(q) = 1 + 2 ∑_{n ≥ 1} q^{n(3n+1)/2} (1 + q^{2n}) / (1 + q^{3n})`. -/
def LN_p004_mt6_01_statement : Prop :=
  fTheta (X : R⟦X⟧) (X ^ 2) * phi6 R =
    1 + 2 * psSum fun m ↦ (X : R⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
      (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1

/-- Formal statement of Lost Notebook p. 4 (`ψ₆` Appell–Lerch identity, proved below as
`LN_p004_mt6_03`):
`f(q, q²) ψ₆(q) = ∑_{n ∈ ℤ} q^{(n+1)(3n+2)/2} / (1 + q^{3n+1})`, written with the bilateral sum
folded onto `n ≥ 0` (the terms `n` and `-n-1`). -/
def LN_p004_mt6_03_statement : Prop :=
  fTheta (X : R⟦X⟧) (X ^ 2) * psi6 R =
    psSum fun n ↦ (X : R⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) *
        PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
      (X : R⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1

/-- Deferred statement (ref: LN_p006_mt6_01).
`φ₆(q) + 2 ∑_{n ≥ 1} q^n (-q; q)_{2n-1} / (q; q²)_n
  = (-q; q²)_∞ / φ(-q²) · (1 + 6 ∑_{n ≥ 1} (n/3) q^{2n} / (1 - q^{2n}))`. -/
def LN_p006_mt6_01_statement : Prop :=
  phi6 R + 2 * (psSum fun m ↦ (X : R⟦X⟧) ^ (m + 1) * qPochhammer (-X : R⟦X⟧) X (2 * m + 1) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1) =
    ramanujanChi R *
      PowerSeries.invOfUnit ((negSubst R (ramanujanPhi R)).expand 2 (by decide)) 1 *
      (1 + 6 * (legendreLambert3 R).expand 2 (by decide))

end Statements

/-! ### Cyclotomic Representation of `γ₆(q)` and Exact Implication `LN_p013_mt6_05 → LN_p013_mt6_06` -/

section CyclotomicGamma6

variable (R : Type*) [CommRing R]

/-- Ramanujan's cyclotomic-denominator representation of 6th-order `γ₆(q)` (Lost Notebook p. 17):
`γ₆(q) = ∑_{n ≥ 0} q^{n²} / ∏_{k=1}^n (1 + q^k + q^{2k})`. -/
theorem gamma6_eq_cyclotomic_sum :
    gamma6 R = psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit
        (∏ k ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))) 1 := by
  unfold gamma6
  refine psSum_congr fun n ↦ ?_
  have hfac : qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 3) n =
      qPochhammer (X : R⟦X⟧) X n *
        ∏ k ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1))) := by
    unfold qPochhammer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1 : (X : R⟦X⟧) ^ 3 * (X ^ 3) ^ k = (X ^ (k + 1)) ^ 3 := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
    have h2 : (X : R⟦X⟧) * X ^ k = X ^ (k + 1) := (pow_succ' _ _).symm
    have h3 : (X : R⟦X⟧) ^ (2 * (k + 1)) = (X ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h1, h2, h3]
    ring
  have hcc1 : (qPochhammer (X : R⟦X⟧) X n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n
  have hcc2 : (∏ k ∈ Finset.range n,
      (1 + (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))).constantCoeff = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have h2 : 2 * (k + 1) ≠ 0 := by omega
    simp [map_pow, zero_pow h2]
  rw [hfac, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
  have hcancel := mul_invOfUnit_of_eq_one hcc1
  calc (X : R⟦X⟧) ^ (n * n) * qPochhammer (X : R⟦X⟧) X n *
        (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
          PowerSeries.invOfUnit
            (∏ k ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))) 1)
      = (X : R⟦X⟧) ^ (n * n) *
          (qPochhammer (X : R⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1) *
          PowerSeries.invOfUnit
            (∏ k ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))) 1 := by ring
    _ = _ := by rw [hcancel, mul_one]

end CyclotomicGamma6

section CubicDissectionImplication

section Helpers

variable {R : Type*} [CommRing R]

lemma X_pow_mul_left_cancel {k : ℕ} {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ k * f = (X : R⟦X⟧) ^ k * g) : f = g := by
  ext d
  have hd := congrArg (PowerSeries.coeff (d + k)) h
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left k d), ite_eq_left (Nat.le_add_left k d),
    Nat.add_sub_cancel] at hd
  exact hd

lemma expand_qPochhammerInf' (k : ℕ) (hk : k ≠ 0) {a q : R⟦X⟧}
    (hq : q.constantCoeff = 0) :
    (qPochhammerInf a q).expand k hk = qPochhammerInf (a.expand k hk) (q.expand k hk) := by
  ext d
  by_cases hdiv : k ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    have hle : m < k * m + 1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hk))
    rw [PowerSeries.coeff_expand_mul, coeff_qPochhammerInf (a.expand k hk),
      show qPochhammer (a.expand k hk) (q.expand k hk) (k * m + 1) =
          (qPochhammer a q (k * m + 1)).expand k hk by simp [qPochhammer, map_prod],
      PowerSeries.coeff_expand_mul, coeff_qPochhammer_eq_coeff_qPochhammerInf hq hle]
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, coeff_qPochhammerInf,
      show qPochhammer (a.expand k hk) (q.expand k hk) (d + 1) =
          (qPochhammer a q (d + 1)).expand k hk by simp [qPochhammer, map_prod],
      PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

private lemma omegaDiff_zero_expand_three (f : R⟦X⟧) :
    omegaDiff 0 (f.expand 3 (by decide)) = 0 := by
  ext n
  rw [coeff_omegaDiff, map_zero]
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    have hcs : cubicSign (3 * m + 0) = 0 := by
      simp [cubicSign]
    rw [hcs]; simp
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) f h3, mul_zero]

private lemma omegaDiff_zero_expand_three_mul (f g : R⟦X⟧) :
    omegaDiff 0 (f.expand 3 (by decide) * g) = f.expand 3 (by decide) * omegaDiff 0 g := by
  ext n
  rw [coeff_omegaDiff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hsum : kl.1 + kl.2 = n := HasAntidiagonal.mem_antidiagonal.mp hkl
  by_cases h3 : 3 ∣ kl.1
  · obtain ⟨m, hm⟩ := h3
    rw [coeff_omegaDiff]
    have hmod : n % 3 = kl.2 % 3 := by omega
    have hcs : cubicSign (n + 0) = cubicSign (kl.2 + 0) := by simp [cubicSign, hmod]
    rw [hcs]; ring
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) f h3]; simp

private lemma omegaDiff_zero_X_mul_expand_three (f : R⟦X⟧) :
    omegaDiff 0 (X * f.expand 3 (by decide)) = X * f.expand 3 (by decide) := by
  ext n
  rw [coeff_omegaDiff]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    by_cases h3 : 3 ∣ m
    · obtain ⟨k, rfl⟩ := h3
      have hcs : cubicSign (3 * k + 1 + 0) = 1 := by
        simp [cubicSign, show (3 * k + 1) % 3 = 1 by omega]
      rw [hcs]; simp
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) f h3, mul_zero]

private lemma omegaDiff_zero_X_sq_mul_expand_three (f : R⟦X⟧) :
    omegaDiff 0 (X ^ 2 * f.expand 3 (by decide)) = -(X ^ 2 * f.expand 3 (by decide)) := by
  ext n
  rw [coeff_omegaDiff, map_neg]
  by_cases hge : 2 ≤ n
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hge]
    by_cases h3 : 3 ∣ n - 2
    · obtain ⟨k, hk⟩ := h3
      have hcs : cubicSign (n + 0) = -1 := by
        simp [cubicSign, show n % 3 = 2 by omega]
      rw [hcs]; simp
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) f h3, mul_zero, neg_zero]
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hge, mul_zero, neg_zero]

private lemma omegaDiff_zero_neg (f : R⟦X⟧) : omegaDiff 0 (-f) = -omegaDiff 0 f := by
  ext n; simp

private lemma rescale_qPochhammerInf (a : R) (u q : R⟦X⟧) :
    PowerSeries.rescale a (qPochhammerInf u q) =
      qPochhammerInf (PowerSeries.rescale a u) (PowerSeries.rescale a q) := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_qPochhammerInf, coeff_qPochhammerInf,
    ← PowerSeries.coeff_rescale, map_qPochhammer]

private lemma rescale_X_pow (a : R) (k : ℕ) :
    PowerSeries.rescale a ((X : R⟦X⟧) ^ k) = (a ^ k) • (X : R⟦X⟧) ^ k := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

private lemma rescale_expand_eq (a : R) (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.rescale a (f.expand k hk) = (PowerSeries.rescale (a ^ k) f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_rescale, pow_mul]
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv,
      PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, mul_zero]

end Helpers

/-- **3-Dissection of Ramanujan's `ψ(q)`** over any commutative ring `R`:
`ψ(q) = (dissect 3 0 ψ)(q³) + q ψ(q⁹)`. -/
theorem ramanujanPsi_dissect_three (R : Type*) [CommRing R] :
    ramanujanPsi R =
      (dissect 3 0 (ramanujanPsi R)).expand 3 (by decide) +
        X * (ramanujanPsi R).expand 9 (by decide) := by
  classical
  have hsum := sum_dissect_expand (m := 3) (by decide) (ramanujanPsi R)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul,
    pow_one] at hsum
  have hd2 : dissect 3 2 (ramanujanPsi R) = 0 := by
    ext n
    rw [coeff_dissect, coeff_ramanujanPsi, map_zero, ite_eq_right]
    rintro ⟨k, hk⟩
    have h2 := two_mul_triNat k
    have hmod : (k * (k + 1)) % 3 = 0 ∨ (k * (k + 1)) % 3 = 2 := by
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h | h
      · left; simp [Nat.mul_mod, h]
      · right; simp [Nat.mul_mod, Nat.add_mod, h]
      · left; simp [Nat.mul_mod, Nat.add_mod, h]
    omega
  have hd1 : dissect 3 1 (ramanujanPsi R) = (ramanujanPsi R).expand 3 (by decide) := by
    ext n
    rw [coeff_dissect, coeff_ramanujanPsi]
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
      have hiff : (∃ k : ℕ, triNat k = 3 * (3 * m) + 1) ↔ (∃ j : ℕ, triNat j = m) := by
        constructor
        · rintro ⟨k, hk⟩
          have h2 := two_mul_triNat k
          have hk1 : k % 3 = 1 := by
            have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
            rcases this with h | h | h
            · exfalso; have : (k * (k + 1)) % 3 = 0 := by simp [Nat.mul_mod, h]
              omega
            · exact h
            · exfalso; have : (k * (k + 1)) % 3 = 0 := by simp [Nat.mul_mod, Nat.add_mod, h]
              omega
          refine ⟨k / 3, ?_⟩
          have hkj := two_mul_triNat (k / 3)
          have hkdef : k = 3 * (k / 3) + 1 := by omega
          rw [hkdef] at h2 hk
          nlinarith
        · rintro ⟨j, hj⟩
          refine ⟨3 * j + 1, ?_⟩
          have h1 := two_mul_triNat (3 * j + 1)
          have h2 := two_mul_triNat j
          nlinarith
      by_cases h : ∃ j : ℕ, triNat j = m
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3, ite_eq_right]
      rintro ⟨k, hk⟩
      have h2 := two_mul_triNat k
      have hk1 : k % 3 = 1 := by
        have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases this with h | h | h
        · exfalso; have : (k * (k + 1)) % 3 = 0 := by simp [Nat.mul_mod, h]
          omega
        · exact h
        · exfalso; have : (k * (k + 1)) % 3 = 0 := by simp [Nat.mul_mod, Nat.add_mod, h]
          omega
      set j := k / 3
      have hkdef : k = 3 * j + 1 := by omega
      have hkj := two_mul_triNat j
      rw [hkdef] at h2 hk
      have hdiv : 3 ∣ n := ⟨triNat j, by nlinarith⟩
      exact h3 hdiv
  rw [hd1, hd2, map_zero, mul_zero, add_zero,
    ← PowerSeries.expand_mul 3 (by decide) 3 (by decide)] at hsum
  exact hsum

/-- Cubic norm of Euler's product over `ℂ` at a primitive cube root of unity `w` (`w² + w + 1 = 0`):
`f(-q) · f(-ωq) · f(-ω²q) · f(-q⁹) = f(-q³)⁴`. -/
private theorem eulerProd_cubic_norm {w : ℂ} (hw : w ^ 2 + w + 1 = 0) :
    eulerProd ℂ * PowerSeries.rescale w (eulerProd ℂ) *
        PowerSeries.rescale (w ^ 2) (eulerProd ℂ) * eulerProdPow ℂ 9 =
      (eulerProdPow ℂ 3) ^ 4 := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hfac_not3 : ∀ (c : ℂ) (y : ℂ⟦X⟧), c ^ 2 + c + 1 = 0 →
      (1 - y) * (1 - c • y) * (1 - (c ^ 2) • y) = 1 - y ^ 3 := by
    intro c y hc
    have hc3 : c ^ 3 = 1 := by linear_combination (c - 1) * hc
    have hC1 : c • y = PowerSeries.C c * y := by
      ext n; rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]
    have hC2 : (c ^ 2) • y = PowerSeries.C (c ^ 2) * y := by
      ext n; rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]
    rw [hC1, hC2]
    have hs : PowerSeries.C c + PowerSeries.C (c ^ 2) = -1 := by
      rw [← map_add, show c + c ^ 2 = -1 by linear_combination hc, map_neg, map_one]
    have hp : PowerSeries.C c * PowerSeries.C (c ^ 2) = 1 := by
      rw [← map_mul, show c * c ^ 2 = 1 by linear_combination hc3, map_one]
    calc (1 - y) * (1 - PowerSeries.C c * y) * (1 - PowerSeries.C (c ^ 2) * y)
        = (1 - y) * (1 - (PowerSeries.C c + PowerSeries.C (c ^ 2)) * y +
            (PowerSeries.C c * PowerSeries.C (c ^ 2)) * y ^ 2) := by ring
      _ = (1 - y) * (1 - (-1) * y + 1 * y ^ 2) := by rw [hs, hp]
      _ = 1 - y ^ 3 := by ring
  have hfin : ∀ N : ℕ,
      qPochhammer (X : ℂ⟦X⟧) X (3 * N) *
        PowerSeries.rescale w (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
        PowerSeries.rescale (w ^ 2) (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
        qPochhammer ((X : ℂ⟦X⟧) ^ 9) (X ^ 9) N =
      qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) (3 * N) *
        qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) N ^ 3 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h3 : 3 * (N + 1) = 3 * N + 3 := by ring
      rw [h3, qPochhammer_succ (X : ℂ⟦X⟧) X (3 * N + 2),
        qPochhammer_succ (X : ℂ⟦X⟧) X (3 * N + 1),
        qPochhammer_succ (X : ℂ⟦X⟧) X (3 * N),
        map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        qPochhammer_succ ((X : ℂ⟦X⟧) ^ 9) (X ^ 9) N,
        qPochhammer_succ ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) (3 * N + 2),
        qPochhammer_succ ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) (3 * N + 1),
        qPochhammer_succ ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) (3 * N),
        qPochhammer_succ ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) N]
      have hstep : ∀ (m : ℕ),
          (1 - (X : ℂ⟦X⟧) * X ^ m) * PowerSeries.rescale w (1 - (X : ℂ⟦X⟧) * X ^ m) *
            PowerSeries.rescale (w ^ 2) (1 - (X : ℂ⟦X⟧) * X ^ m) =
          if 3 ∣ m + 1 then (1 - (X : ℂ⟦X⟧) ^ (m + 1)) ^ 3
          else 1 - (X : ℂ⟦X⟧) ^ (3 * (m + 1)) := by
        intro m
        rw [← pow_succ', map_sub, map_one, map_sub, map_one, rescale_X_pow, rescale_X_pow]
        have hpow_mod : ∀ t : ℕ, w ^ (m + 1) = w ^ ((m + 1) % 3) ∧
            (w ^ 2) ^ (m + 1) = (w ^ ((m + 1) % 3)) ^ 2 := fun _ ↦ by
          have hdiv := (Nat.div_add_mod (m + 1) 3).symm
          have ha : w ^ (m + 1) = w ^ ((m + 1) % 3) := by
            conv_lhs => rw [hdiv, pow_add, pow_mul, hw3, one_pow, one_mul]
          refine ⟨ha, ?_⟩
          rw [← pow_mul, mul_comm 2, pow_mul, ha]
        rcases hpow_mod 0 with ⟨ha, hb⟩
        rw [ha, hb]
        have hrem : (m + 1) % 3 = 0 ∨ (m + 1) % 3 = 1 ∨ (m + 1) % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero h0), h0]; simp; ring
        · rw [ite_eq_right (by omega : ¬ 3 ∣ m + 1), h1, pow_one]
          have h := hfac_not3 w ((X : ℂ⟦X⟧) ^ (m + 1)) hw
          rw [← pow_mul, mul_comm (m + 1) 3] at h
          exact h
        · rw [ite_eq_right (by omega : ¬ 3 ∣ m + 1), h2]
          have hw2_sq : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
            have h4 : (w ^ 2) ^ 2 = w := by
              rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hw3, one_mul, pow_one]
            rw [h4]; linear_combination hw
          have h := hfac_not3 (w ^ 2) ((X : ℂ⟦X⟧) ^ (m + 1)) hw2_sq
          rw [show ((X : ℂ⟦X⟧) ^ (m + 1)) ^ 3 = (X : ℂ⟦X⟧) ^ (3 * (m + 1)) by
            rw [← pow_mul, mul_comm]] at h
          exact h
      have hs0 := hstep (3 * N)
      have hs1 := hstep (3 * N + 1)
      have hs2 := hstep (3 * N + 2)
      rw [ite_eq_right (by omega : ¬ 3 ∣ 3 * N + 1)] at hs0
      rw [ite_eq_right (by omega : ¬ 3 ∣ 3 * N + 1 + 1)] at hs1
      have hdvd2 : 3 ∣ 3 * N + 2 + 1 := ⟨N + 1, by ring⟩
      rw [ite_eq_left hdvd2] at hs2
      have he1 : (X : ℂ⟦X⟧) ^ 3 * (X ^ 3) ^ (3 * N) = X ^ (3 * (3 * N + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have he2 : (X : ℂ⟦X⟧) ^ 3 * (X ^ 3) ^ (3 * N + 1) = X ^ (3 * (3 * N + 1 + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have he3 : (X : ℂ⟦X⟧) ^ 3 * (X ^ 3) ^ (3 * N + 2) = X ^ 9 * (X ^ 9) ^ N := by
        rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
      have he4 : (X : ℂ⟦X⟧) ^ 3 * (X ^ 3) ^ N = X ^ (3 * N + 2 + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      calc (qPochhammer (X : ℂ⟦X⟧) X (3 * N) * (1 - X * X ^ (3 * N)) *
              (1 - X * X ^ (3 * N + 1)) * (1 - X * X ^ (3 * N + 2))) *
            (PowerSeries.rescale w (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
              PowerSeries.rescale w (1 - X * X ^ (3 * N)) *
              PowerSeries.rescale w (1 - X * X ^ (3 * N + 1)) *
              PowerSeries.rescale w (1 - X * X ^ (3 * N + 2))) *
            (PowerSeries.rescale (w ^ 2) (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
              PowerSeries.rescale (w ^ 2) (1 - X * X ^ (3 * N)) *
              PowerSeries.rescale (w ^ 2) (1 - X * X ^ (3 * N + 1)) *
              PowerSeries.rescale (w ^ 2) (1 - X * X ^ (3 * N + 2))) *
            (qPochhammer ((X : ℂ⟦X⟧) ^ 9) (X ^ 9) N * (1 - X ^ 9 * (X ^ 9) ^ N))
          = (qPochhammer (X : ℂ⟦X⟧) X (3 * N) *
              PowerSeries.rescale w (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
              PowerSeries.rescale (w ^ 2) (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
              qPochhammer ((X : ℂ⟦X⟧) ^ 9) (X ^ 9) N) *
            ((1 - X * X ^ (3 * N)) * PowerSeries.rescale w (1 - X * X ^ (3 * N)) *
              PowerSeries.rescale (w ^ 2) (1 - X * X ^ (3 * N))) *
            ((1 - X * X ^ (3 * N + 1)) * PowerSeries.rescale w (1 - X * X ^ (3 * N + 1)) *
              PowerSeries.rescale (w ^ 2) (1 - X * X ^ (3 * N + 1))) *
            ((1 - X * X ^ (3 * N + 2)) * PowerSeries.rescale w (1 - X * X ^ (3 * N + 2)) *
              PowerSeries.rescale (w ^ 2) (1 - X * X ^ (3 * N + 2))) *
            (1 - X ^ 9 * (X ^ 9) ^ N) := by ring
        _ = (qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) (3 * N) *
              qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) N ^ 3) *
            (1 - X ^ (3 * (3 * N + 1))) * (1 - X ^ (3 * (3 * N + 1 + 1))) *
            (1 - X ^ (3 * N + 2 + 1)) ^ 3 * (1 - X ^ 9 * (X ^ 9) ^ N) := by
              rw [ih, hs0, hs1, hs2]
        _ = qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) (3 * N) *
              (1 - X ^ 3 * (X ^ 3) ^ (3 * N)) *
              (1 - X ^ 3 * (X ^ 3) ^ (3 * N + 1)) *
              (1 - X ^ 3 * (X ^ 3) ^ (3 * N + 2)) *
              (qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) N * (1 - X ^ 3 * (X ^ 3) ^ N)) ^ 3 := by
              rw [he1, he2, he3, he4]; ring
  ext d
  set N := d + 1
  have h1 : (eulerProd ℂ * PowerSeries.rescale w (eulerProd ℂ) *
        PowerSeries.rescale (w ^ 2) (eulerProd ℂ) * eulerProdPow ℂ 9).coeff d =
      (qPochhammer (X : ℂ⟦X⟧) X (3 * N) *
        PowerSeries.rescale w (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
        PowerSeries.rescale (w ^ 2) (qPochhammer (X : ℂ⟦X⟧) X (3 * N)) *
        qPochhammer ((X : ℂ⟦X⟧) ^ 9) (X ^ 9) N).coeff d := by
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X
            (by omega)).symm)
          (fun t ht ↦ by
            rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
              coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)]
            rfl))
        (fun s hs ↦ by
          rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
            coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)]
          rfl))
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf (by simp) (by omega)).symm)
  have h2 : ((eulerProdPow ℂ 3) ^ 4).coeff d =
      (qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) (3 * N) *
        qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) N ^ 3).coeff d := by
    have hpow4 : (eulerProdPow ℂ 3) ^ 4 = eulerProdPow ℂ 3 * (eulerProdPow ℂ 3) ^ 3 := by ring
    rw [hpow4]
    have hq3 : ((X : ℂ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
    refine coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)).symm)
      (fun j hj ↦ ?_)
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun s hs ↦ coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)).symm)
        (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)).symm))
      (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq3 (by omega)).symm)
  rw [h1, h2, hfin N]

/-- **Cubic norm identity for Ramanujan's `ψ(q)`** over any commutative ring `R`:
`((dissect 3 0 ψ)(q³)³ + q³ ψ(q⁹)³) · ψ(q⁹) = ψ(q³)⁴`. -/
theorem ramanujanPsi_cubic_norm (R : Type*) [CommRing R] :
    (((dissect 3 0 (ramanujanPsi R)).expand 3 (by decide)) ^ 3 +
        (X * (ramanujanPsi R).expand 9 (by decide)) ^ 3) *
      (ramanujanPsi R).expand 9 (by decide) =
    ((ramanujanPsi R).expand 3 (by decide)) ^ 4 := by
  suffices hZ : (((dissect 3 0 (ramanujanPsi ℤ)).expand 3 (by decide)) ^ 3 +
        (X * (ramanujanPsi ℤ).expand 9 (by decide)) ^ 3) *
      (ramanujanPsi ℤ).expand 9 (by decide) =
    ((ramanujanPsi ℤ).expand 3 (by decide)) ^ 4 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_add, map_pow, PowerSeries.map_expand, map_dissect, map_ramanujanPsi] using h
  suffices hC : (((dissect 3 0 (ramanujanPsi ℂ)).expand 3 (by decide)) ^ 3 +
        (X * (ramanujanPsi ℂ).expand 9 (by decide)) ^ 3) *
      (ramanujanPsi ℂ).expand 9 (by decide) =
    ((ramanujanPsi ℂ).expand 3 (by decide)) ^ 4 by
    ext d
    apply Int.cast_injective (α := ℂ)
    have hmap : PowerSeries.map (Int.castRingHom ℂ)
        ((((dissect 3 0 (ramanujanPsi ℤ)).expand 3 (by decide)) ^ 3 +
          (X * (ramanujanPsi ℤ).expand 9 (by decide)) ^ 3) *
        (ramanujanPsi ℤ).expand 9 (by decide)) =
      PowerSeries.map (Int.castRingHom ℂ) (((ramanujanPsi ℤ).expand 3 (by decide)) ^ 4) := by
      simpa [map_mul, map_add, map_pow, PowerSeries.map_expand, map_dissect, map_ramanujanPsi] using hC
    have hd' := congrArg (PowerSeries.coeff d) hmap
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd'
    exact hd'
  -- Work over `ℂ` with `w = -1/2 + (√3 / 2) * I`
  let w : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hw : w ^ 2 + w + 1 = 0 := by
    apply Complex.ext
    · simp only [w, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    · simp only [w, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hnorm1 := eulerProd_cubic_norm hw
  have hnorm2 : eulerProdPow ℂ 2 * PowerSeries.rescale w (eulerProdPow ℂ 2) *
        PowerSeries.rescale (w ^ 2) (eulerProdPow ℂ 2) * eulerProdPow ℂ 18 =
      (eulerProdPow ℂ 6) ^ 4 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hnorm1
    have hw4 : (w ^ 2) ^ 2 = w := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hw3, one_mul, pow_one]
    have he1 : (eulerProd ℂ).expand 2 (by decide) = eulerProdPow ℂ 2 := by
      rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 2 (by decide) PowerSeries.constantCoeff_X]
      simp
    have he3 : (eulerProdPow ℂ 3).expand 2 (by decide) = eulerProdPow ℂ 6 := by
      rw [eulerProdPow, eulerProdPow, expand_qPochhammerInf' 2 (by decide) (by simp)]
      simp [map_pow, ← pow_mul]
    have he9 : (eulerProdPow ℂ 9).expand 2 (by decide) = eulerProdPow ℂ 18 := by
      rw [eulerProdPow, eulerProdPow, expand_qPochhammerInf' 2 (by decide) (by simp)]
      simp [map_pow, ← pow_mul]
    have hr1 : (PowerSeries.rescale w (eulerProd ℂ)).expand 2 (by decide) =
        PowerSeries.rescale (w ^ 2) (eulerProdPow ℂ 2) := by
      rw [← he1, rescale_expand_eq (w ^ 2) 2 (by decide), hw4]
    have hr2 : (PowerSeries.rescale (w ^ 2) (eulerProd ℂ)).expand 2 (by decide) =
        PowerSeries.rescale w (eulerProdPow ℂ 2) := by
      rw [← he1, rescale_expand_eq w 2 (by decide)]
    simp only [map_mul, map_pow, he1, he3, he9, hr1, hr2] at h
    linear_combination h
  have hpsi_rel : ramanujanPsi ℂ * eulerProd ℂ = (eulerProdPow ℂ 2) ^ 2 := by
    rw [mul_comm]; exact ramanujanPsi_mul_eulerProd ℂ
  have hpsi_rel3 : (ramanujanPsi ℂ).expand 3 (by decide) * eulerProdPow ℂ 3 =
      (eulerProdPow ℂ 6) ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hpsi_rel
    have he1 : (eulerProd ℂ).expand 3 (by decide) = eulerProdPow ℂ 3 := by
      rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 3 (by decide) PowerSeries.constantCoeff_X]
      simp
    have he2 : (eulerProdPow ℂ 2).expand 3 (by decide) = eulerProdPow ℂ 6 := by
      rw [eulerProdPow, eulerProdPow, expand_qPochhammerInf' 3 (by decide) (by simp)]
      simp [map_pow, ← pow_mul]
    simpa [map_mul, map_pow, he1, he2] using h
  have hpsi_rel9 : (ramanujanPsi ℂ).expand 9 (by decide) * eulerProdPow ℂ 9 =
      (eulerProdPow ℂ 18) ^ 2 := by
    have h := congrArg (PowerSeries.expand 9 (by decide)) hpsi_rel
    have he1 : (eulerProd ℂ).expand 9 (by decide) = eulerProdPow ℂ 9 := by
      rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 9 (by decide) PowerSeries.constantCoeff_X]
      simp
    have he2 : (eulerProdPow ℂ 2).expand 9 (by decide) = eulerProdPow ℂ 18 := by
      rw [eulerProdPow, eulerProdPow, expand_qPochhammerInf' 9 (by decide) (by simp)]
      simp [map_pow, ← pow_mul]
    simpa [map_mul, map_pow, he1, he2] using h
  have hpsi_w : PowerSeries.rescale w (ramanujanPsi ℂ) * PowerSeries.rescale w (eulerProd ℂ) =
      (PowerSeries.rescale w (eulerProdPow ℂ 2)) ^ 2 := by
    simpa [map_mul, map_pow] using congrArg (PowerSeries.rescale w) hpsi_rel
  have hpsi_w2 : PowerSeries.rescale (w ^ 2) (ramanujanPsi ℂ) *
        PowerSeries.rescale (w ^ 2) (eulerProd ℂ) =
      (PowerSeries.rescale (w ^ 2) (eulerProdPow ℂ 2)) ^ 2 := by
    simpa [map_mul, map_pow] using congrArg (PowerSeries.rescale (w ^ 2)) hpsi_rel
  -- Combine product of rescaled `ψ` with `hnorm1`, `hnorm2`, `hpsi_rel3`, `hpsi_rel9`
  have hprod_psi :
      (ramanujanPsi ℂ * PowerSeries.rescale w (ramanujanPsi ℂ) *
        PowerSeries.rescale (w ^ 2) (ramanujanPsi ℂ) *
        (ramanujanPsi ℂ).expand 9 (by decide)) *
      ((eulerProdPow ℂ 3) ^ 4 * (eulerProdPow ℂ 18) ^ 2) =
      ((ramanujanPsi ℂ).expand 3 (by decide)) ^ 4 *
      ((eulerProdPow ℂ 3) ^ 4 * (eulerProdPow ℂ 18) ^ 2) := by
    calc (ramanujanPsi ℂ * PowerSeries.rescale w (ramanujanPsi ℂ) *
            PowerSeries.rescale (w ^ 2) (ramanujanPsi ℂ) *
            (ramanujanPsi ℂ).expand 9 (by decide)) *
          ((eulerProdPow ℂ 3) ^ 4 * (eulerProdPow ℂ 18) ^ 2)
        = (ramanujanPsi ℂ * eulerProd ℂ) *
          (PowerSeries.rescale w (ramanujanPsi ℂ) * PowerSeries.rescale w (eulerProd ℂ)) *
          (PowerSeries.rescale (w ^ 2) (ramanujanPsi ℂ) * PowerSeries.rescale (w ^ 2) (eulerProd ℂ)) *
          ((ramanujanPsi ℂ).expand 9 (by decide) * eulerProdPow ℂ 9) *
          (eulerProdPow ℂ 18) ^ 2 := by
            rw [← hnorm1]; ring
      _ = ((eulerProdPow ℂ 2) ^ 2 * (PowerSeries.rescale w (eulerProdPow ℂ 2)) ^ 2 *
            (PowerSeries.rescale (w ^ 2) (eulerProdPow ℂ 2)) ^ 2 * (eulerProdPow ℂ 18) ^ 2) *
          (eulerProdPow ℂ 18) ^ 2 := by
            rw [hpsi_rel, hpsi_w, hpsi_w2, hpsi_rel9]
      _ = (eulerProdPow ℂ 2 * PowerSeries.rescale w (eulerProdPow ℂ 2) *
            PowerSeries.rescale (w ^ 2) (eulerProdPow ℂ 2) * eulerProdPow ℂ 18) ^ 2 *
          (eulerProdPow ℂ 18) ^ 2 := by ring
      _ = ((eulerProdPow ℂ 6) ^ 2) ^ 4 * (eulerProdPow ℂ 18) ^ 2 := by
            rw [hnorm2]; ring
      _ = ((ramanujanPsi ℂ).expand 3 (by decide) * eulerProdPow ℂ 3) ^ 4 *
          (eulerProdPow ℂ 18) ^ 2 := by
            rw [← hpsi_rel3]
      _ = ((ramanujanPsi ℂ).expand 3 (by decide)) ^ 4 *
          ((eulerProdPow ℂ 3) ^ 4 * (eulerProdPow ℂ 18) ^ 2) := by ring
  have hunit : IsUnit ((eulerProdPow ℂ 3) ^ 4 * (eulerProdPow ℂ 18) ^ 2) :=
    ((isUnit_eulerProdPow ℂ (by decide)).pow 4).mul ((isUnit_eulerProdPow ℂ (by decide)).pow 2)
  have hpsi_norm := hunit.mul_right_cancel hprod_psi
  -- Express `ψ(q) ψ(wq) ψ(w²q) = A³ + B³` using the 3-dissection `ψ(q) = A + B`
  set A : ℂ⟦X⟧ := (dissect 3 0 (ramanujanPsi ℂ)).expand 3 (by decide)
  set B : ℂ⟦X⟧ := X * (ramanujanPsi ℂ).expand 9 (by decide)
  have hdis := ramanujanPsi_dissect_three ℂ
  have hAw : PowerSeries.rescale w A = A := by
    simp only [A, rescale_expand_eq w 3 (by decide), hw3]
    ext n; simp
  have hAw2 : PowerSeries.rescale (w ^ 2) A = A := by
    have hw6 : (w ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm 2 3, pow_mul, hw3, one_pow]
    simp only [A, rescale_expand_eq (w ^ 2) 3 (by decide), hw6]
    ext n; simp
  have hBw : PowerSeries.rescale w B = PowerSeries.C w * B := by
    have hw9 : w ^ 9 = 1 := by rw [show 9 = 3 * 3 by rfl, pow_mul, hw3, one_pow]
    simp only [B, map_mul, rescale_expand_eq w 9 (by decide), hw9]
    have hX : PowerSeries.rescale w (X : ℂ⟦X⟧) = PowerSeries.C w * X := by
      ext n; cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]
        cases m <;> simp [PowerSeries.coeff_X]
    have h1 : PowerSeries.rescale (1 : ℂ) (ramanujanPsi ℂ) = ramanujanPsi ℂ := by ext n; simp
    rw [hX, h1, mul_assoc]
  have hBw2 : PowerSeries.rescale (w ^ 2) B = PowerSeries.C (w ^ 2) * B := by
    have hw18 : (w ^ 2) ^ 9 = 1 := by rw [← pow_mul, show 2 * 9 = 3 * 6 by rfl, pow_mul, hw3, one_pow]
    simp only [B, map_mul, rescale_expand_eq (w ^ 2) 9 (by decide), hw18]
    have hX : PowerSeries.rescale (w ^ 2) (X : ℂ⟦X⟧) = PowerSeries.C (w ^ 2) * X := by
      ext n; cases n with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]
        cases m <;> simp [PowerSeries.coeff_X]
    have h1 : PowerSeries.rescale (1 : ℂ) (ramanujanPsi ℂ) = ramanujanPsi ℂ := by ext n; simp
    rw [hX, h1, mul_assoc]
  have hcube : ramanujanPsi ℂ * PowerSeries.rescale w (ramanujanPsi ℂ) *
      PowerSeries.rescale (w ^ 2) (ramanujanPsi ℂ) = A ^ 3 + B ^ 3 := by
    rw [hdis, map_add, map_add, hAw, hAw2, hBw, hBw2]
    have hs : PowerSeries.C w + PowerSeries.C (w ^ 2) = -1 := by
      rw [← map_add, show w + w ^ 2 = -1 by linear_combination hw, map_neg, map_one]
    have hp : PowerSeries.C w * PowerSeries.C (w ^ 2) = 1 := by
      rw [← map_mul, show w * w ^ 2 = 1 by linear_combination hw3, map_one]
    calc (A + B) * (A + PowerSeries.C w * B) * (A + PowerSeries.C (w ^ 2) * B)
        = (A + B) * (A ^ 2 + (PowerSeries.C w + PowerSeries.C (w ^ 2)) * (A * B) +
            (PowerSeries.C w * PowerSeries.C (w ^ 2)) * B ^ 2) := by ring
      _ = (A + B) * (A ^ 2 + (-1) * (A * B) + 1 * B ^ 2) := by rw [hs, hp]
      _ = A ^ 3 + B ^ 3 := by ring
  rw [hcube] at hpsi_norm
  exact hpsi_norm

/-- Exact cube-root-of-unity difference of `1 / ψ(q)` over any commutative ring `R`:
`omegaDiff 0 (ψ(q)⁻¹) = -q · ψ(q) ψ(q⁹)² / ψ(q³)⁴`. -/
theorem omegaDiff_inv_ramanujanPsi (R : Type*) [CommRing R] :
    omegaDiff 0 (PowerSeries.invOfUnit (ramanujanPsi R) 1) =
      -(X * ramanujanPsi R * ((ramanujanPsi R).expand 9 (by decide)) ^ 2 *
        PowerSeries.invOfUnit (((ramanujanPsi R).expand 3 (by decide)) ^ 4) 1) := by
  set A0 : R⟦X⟧ := dissect 3 0 (ramanujanPsi R)
  set A : R⟦X⟧ := A0.expand 3 (by decide)
  set P9 : R⟦X⟧ := (ramanujanPsi R).expand 9 (by decide)
  set B : R⟦X⟧ := X * P9
  set P3 : R⟦X⟧ := (ramanujanPsi R).expand 3 (by decide)
  have hdis : ramanujanPsi R = A + B := ramanujanPsi_dissect_three R
  have hnorm : (A ^ 3 + B ^ 3) * P9 = P3 ^ 4 := ramanujanPsi_cubic_norm R
  have hcc_psi : (ramanujanPsi R).constantCoeff = 1 := constantCoeff_ramanujanPsi R
  have hcc_P3_4 : (P3 ^ 4).constantCoeff = 1 := by
    simp [P3, PowerSeries.constantCoeff_expand]
  have hinv_expr : PowerSeries.invOfUnit (ramanujanPsi R) 1 =
      (P9 * PowerSeries.invOfUnit (P3 ^ 4) 1) * (A ^ 2 - A * B + B ^ 2) := by
    apply (isUnit_of_constantCoeff_eq_one hcc_psi).mul_left_cancel
    rw [mul_invOfUnit_of_eq_one hcc_psi]
    have hmul : ramanujanPsi R * (A ^ 2 - A * B + B ^ 2) = A ^ 3 + B ^ 3 := by
      rw [hdis]; ring
    calc (1 : R⟦X⟧) = P3 ^ 4 * PowerSeries.invOfUnit (P3 ^ 4) 1 :=
            (mul_invOfUnit_of_eq_one hcc_P3_4).symm
      _ = ((A ^ 3 + B ^ 3) * P9) * PowerSeries.invOfUnit (P3 ^ 4) 1 := by rw [hnorm]
      _ = ramanujanPsi R * ((P9 * PowerSeries.invOfUnit (P3 ^ 4) 1) * (A ^ 2 - A * B + B ^ 2)) := by
            rw [← hmul]; ring
  -- `P9 * invOfUnit (P3^4) 1` is an `expand 3`
  have hP9_exp : P9 = ((ramanujanPsi R).expand 3 (by decide)).expand 3 (by decide) := by
    simp only [P9, ← PowerSeries.expand_mul 3 (by decide) 3 (by decide)]
  have hinv_P3_4 : PowerSeries.invOfUnit (P3 ^ 4) 1 =
      (PowerSeries.invOfUnit ((ramanujanPsi R) ^ 4) 1).expand 3 (by decide) := by
    have hcc4 : ((ramanujanPsi R) ^ 4).constantCoeff = 1 := by simp
    apply (isUnit_of_constantCoeff_eq_one hcc_P3_4).mul_left_cancel
    rw [mul_invOfUnit_of_eq_one hcc_P3_4]
    have hP3_4 : P3 ^ 4 = ((ramanujanPsi R) ^ 4).expand 3 (by decide) := by
      simp [P3, map_pow]
    rw [hP3_4, ← map_mul, mul_invOfUnit_of_eq_one hcc4, map_one]
  have hfac_exp : P9 * PowerSeries.invOfUnit (P3 ^ 4) 1 =
      ((ramanujanPsi R).expand 3 (by decide) *
        PowerSeries.invOfUnit ((ramanujanPsi R) ^ 4) 1).expand 3 (by decide) := by
    rw [map_mul, ← hP9_exp, ← hinv_P3_4]
  have hA2 : omegaDiff 0 (A ^ 2) = 0 := by
    have h : A ^ 2 = (A0 ^ 2).expand 3 (by decide) := by simp [A, map_pow]
    rw [h, omegaDiff_zero_expand_three]
  have hAB : omegaDiff 0 (A * B) = A * B := by
    have h : A * B = X * (A0 * (ramanujanPsi R).expand 3 (by decide)).expand 3 (by decide) := by
      rw [map_mul, ← hP9_exp]; change A * (X * P9) = X * (A * P9); ring
    rw [h, omegaDiff_zero_X_mul_expand_three]
  have hB2 : omegaDiff 0 (B ^ 2) = -(B ^ 2) := by
    have h : B ^ 2 = X ^ 2 * (((ramanujanPsi R).expand 3 (by decide)) ^ 2).expand 3 (by decide) := by
      rw [map_pow, ← hP9_exp]; change (X * P9) ^ 2 = X ^ 2 * P9 ^ 2; ring
    rw [h, omegaDiff_zero_X_sq_mul_expand_three]
  rw [hinv_expr, hfac_exp, omegaDiff_zero_expand_three_mul, ← hfac_exp,
    omegaDiff_add, omegaDiff_sub, hA2, hAB, hB2]
  have hsum : (0 : R⟦X⟧) - A * B + -(B ^ 2) = -(X * P9 * ramanujanPsi R) := by
    rw [hdis]; change 0 - A * (X * P9) + -((X * P9) ^ 2) = -(X * P9 * (A + X * P9)); ring
  rw [hsum]
  ring

/-- **Exact implication between Lost Notebook p. 13 cubic dissections** (`LN_p013_mt6_05 → LN_p013_mt6_06`):
over any commutative ring `R`, the first p. 13 cubic dissection for `φ₆, ψ₆` implies the second
`ω`-dissection identity via the 3-dissection and cubic norm of Ramanujan's `ψ(q)`. -/
theorem LN_p013_mt6_05_implies_06 (R : Type*) [CommRing R] :
    LN_p013_mt6_05_statement R → LN_p013_mt6_06_statement R := by
  intro h05
  unfold LN_p013_mt6_05_statement at h05
  unfold LN_p013_mt6_06_statement
  -- Factor `X^3` out of `psi6(q^9)` since `psi6(0) = 0` so `X ∣ psi6`
  have hpsi6_div : ∃ g : R⟦X⟧, psi6 R = X * g := by
    refine ⟨PowerSeries.mk fun n ↦ (psi6 R).coeff (n + 1), ?_⟩
    ext n
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul]
      simp [psi6, coeff_psSum]
    | succ m =>
      simp [PowerSeries.coeff_succ_X_mul]
  obtain ⟨g, hg⟩ := hpsi6_div
  have hpsi6_9 : (psi6 R).expand 9 (by decide) =
      X ^ 3 * (X ^ 2 * g.expand 3 (by decide)).expand 3 (by decide) := by
    rw [hg, map_mul, PowerSeries.expand_X, map_mul, map_pow, PowerSeries.expand_X,
      ← PowerSeries.expand_mul 3 (by decide) 3 (by decide)]
    ring
  have hphi6_9 : (phi6 R).expand 9 (by decide) =
      ((phi6 R).expand 3 (by decide)).expand 3 (by decide) := by
    rw [← PowerSeries.expand_mul 3 (by decide) 3 (by decide)]
  -- Cancel `X^3` from `h05` to isolate `psi6 R`
  have hcleared :
      X ^ 3 * (((phi6 R).expand 3 (by decide) - X ^ 2 * g.expand 3 (by decide)).expand 3 (by decide) -
          psi6 R) =
        X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2 *
          PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1) := by
    rw [map_sub, ← hphi6_9]
    rw [hpsi6_9] at h05
    linear_combination h05
  have hiso := X_pow_mul_left_cancel hcleared
  have hpsi6_eq : psi6 R =
      ((phi6 R).expand 3 (by decide) - X ^ 2 * g.expand 3 (by decide)).expand 3 (by decide) -
        ((ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2 *
          PowerSeries.invOfUnit ((ramanujanPsi R).expand 9 (by decide)) 1) *
        PowerSeries.invOfUnit (ramanujanPsi R) 1 := by
    have hcc1 : (ramanujanPsi R).constantCoeff = 1 := constantCoeff_ramanujanPsi R
    have hcc9 : ((ramanujanPsi R).expand 9 (by decide)).constantCoeff = 1 := by
      simp [PowerSeries.constantCoeff_expand]
    have hinv_split := (invOfUnit_mul_invOfUnit hcc1 hcc9).symm
    rw [hinv_split] at hiso
    linear_combination -hiso
  -- The prefactor `(ψ(q³) f(-q⁶)² / ψ(q⁹))` is an `expand 3`
  have hpref_exp : (ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2 *
      PowerSeries.invOfUnit ((ramanujanPsi R).expand 9 (by decide)) 1 =
      (ramanujanPsi R * ((eulerProd R).expand 2 (by decide)) ^ 2 *
        PowerSeries.invOfUnit ((ramanujanPsi R).expand 3 (by decide)) 1).expand 3 (by decide) := by
    have hcc3 : ((ramanujanPsi R).expand 3 (by decide)).constantCoeff = 1 := by
      simp [PowerSeries.constantCoeff_expand]
    have hcc9 : ((ramanujanPsi R).expand 9 (by decide)).constantCoeff = 1 := by
      simp [PowerSeries.constantCoeff_expand]
    have hinv9 : (PowerSeries.invOfUnit ((ramanujanPsi R).expand 3 (by decide)) 1).expand 3 (by decide) =
        PowerSeries.invOfUnit ((ramanujanPsi R).expand 9 (by decide)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc9).mul_left_cancel
      rw [mul_invOfUnit_of_eq_one hcc9,
        show (ramanujanPsi R).expand 9 (by decide) =
            ((ramanujanPsi R).expand 3 (by decide)).expand 3 (by decide) by
          rw [← PowerSeries.expand_mul 3 (by decide) 3 (by decide)],
        ← map_mul, mul_invOfUnit_of_eq_one hcc3, map_one]
    simp only [map_mul, map_pow, ← PowerSeries.expand_mul 3 (by decide) 2 (by decide), hinv9]
  -- Apply `omegaDiff 0` to `hpsi6_eq`
  have hom := congrArg (omegaDiff 0) hpsi6_eq
  rw [omegaDiff_sub, omegaDiff_zero_expand_three, zero_sub, hpref_exp,
    omegaDiff_zero_expand_three_mul, ← hpref_exp, omegaDiff_inv_ramanujanPsi,
    mul_neg, neg_neg] at hom
  -- Simplify the resulting theta product using `ψ(q³) * (q³; q⁶)_∞ = (q⁶; q⁶)_∞`
  have hpsi_poch3 : (ramanujanPsi R).expand 3 (by decide) *
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) = (eulerProd R).expand 6 (by decide) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
    have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    have hl : (qPochhammerInf (X : R⟦X⟧) (X ^ 2)).expand 3 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) := by
      rw [expand_qPochhammerInf' 3 (by decide) hq2]
      simp [map_pow, ← pow_mul]
    have hr : (eulerProdPow R 2).expand 3 (by decide) = (eulerProd R).expand 6 (by decide) := by
      rw [eulerProdPow, expand_qPochhammerInf' 3 (by decide) hq2, eulerProd,
        expand_qPochhammerInf' 6 (by decide) PowerSeries.constantCoeff_X]
      simp [map_pow, ← pow_mul]
    rw [map_mul, hl, hr] at h
    rw [mul_comm]
    exact h
  set P3 : R⟦X⟧ := (ramanujanPsi R).expand 3 (by decide)
  set P9 : R⟦X⟧ := (ramanujanPsi R).expand 9 (by decide)
  have hcc3 : P3.constantCoeff = 1 := by simp [P3, PowerSeries.constantCoeff_expand]
  have hcc3_4 : (P3 ^ 4).constantCoeff = 1 := by simp [hcc3]
  have hcc9 : P9.constantCoeff = 1 := by simp [P9, PowerSeries.constantCoeff_expand]
  have hinv_P9 := mul_invOfUnit_of_eq_one hcc9
  have hinv_P3 := mul_invOfUnit_of_eq_one hcc3
  have hinv_P3_4 := mul_invOfUnit_of_eq_one hcc3_4
  rw [hom]
  apply (isUnit_of_constantCoeff_eq_one hcc3_4).mul_right_cancel
  calc (P3 * ((eulerProd R).expand 6 (by decide)) ^ 2 * PowerSeries.invOfUnit P9 1) *
        (X * ramanujanPsi R * P9 ^ 2 * PowerSeries.invOfUnit (P3 ^ 4) 1) * P3 ^ 4
      = X * ramanujanPsi R * (P9 * PowerSeries.invOfUnit P9 1) * P9 *
          P3 * ((eulerProd R).expand 6 (by decide)) ^ 2 *
          (P3 ^ 4 * PowerSeries.invOfUnit (P3 ^ 4) 1) := by ring
    _ = X * ramanujanPsi R * P9 * P3 * (P3 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6)) ^ 2 := by
          rw [hinv_P9, hinv_P3_4, hpsi_poch3]; ring
    _ = X * ramanujanPsi R * P9 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 2 *
          (P3 * PowerSeries.invOfUnit P3 1) * P3 ^ 3 := by
          rw [hinv_P3]; ring
    _ = X * (ramanujanPsi R * P9 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 6) ^ 2 *
          PowerSeries.invOfUnit P3 1) * P3 ^ 4 := by ring

end CubicDissectionImplication


end LostNotebook.MockTheta.SixthOrder
