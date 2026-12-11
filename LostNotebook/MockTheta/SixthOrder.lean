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
# Sixth-Order Mock Theta Functions (Lost Notebook pp. 4, 6/16, 13, 17)

## Main results
* `LostNotebook.MockTheta.SixthOrder.LN_p004_mt6_01`: Appell–Lerch representation of `φ₆(q)`
  over any commutative ring `R`.
* `LostNotebook.MockTheta.SixthOrder.LN_p004_mt6_03`: Appell–Lerch representation of `ψ₆(q)`
  over any commutative ring `R`.
* Structural reductions: `gamma6_eq_cyclotomic_sum`, `eulerProd_mul_gamma6`,
  `LN_p013_mt6_05_implies_06`, `LN_p013_mt6_05_iff_hecke_d0`, `fTheta_X_X_sq_eq_bilat`.

## Shared infrastructure
* `LostNotebook.MockTheta.SixthOrder.cubicSign r`: the value `(ω^r - ω^{2r}) / (ω - ω²) ∈ {0, 1, -1}`.
* `LostNotebook.MockTheta.SixthOrder.omegaDiff s f`: the exact cube-root-of-unity difference
  `(ω^s f(ω q) - ω^{2s} f(ω² q)) / (ω - ω²)` computed coefficientwise (division-free over any
  commutative ring), with the bridge theorem `omegaDiff_spec` against `PowerSeries.rescale`.
* `LostNotebook.MockTheta.SixthOrder.fTheta a b`: Ramanujan's general theta function
  `f(a, b) = (-a; ab)_∞ (-b; ab)_∞ (ab; ab)_∞`.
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

private lemma X_pow_mul_left_cancel {k : ℕ} {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ k * f = (X : R⟦X⟧) ^ k * g) : f = g := by
  ext d
  have hd := congrArg (PowerSeries.coeff (d + k)) h
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left k d), ite_eq_left (Nat.le_add_left k d),
    Nat.add_sub_cancel] at hd
  exact hd

private lemma expand_qPochhammerInf' (k : ℕ) (hk : k ≠ 0) {a q : R⟦X⟧}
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

/-! ### Watson's 1-Parameter Bailey Pair and Appell–Lerch Representation of 6th-Order `γ₆(q)` -/

section Gamma6AppellLerch

section UniversalAtX

variable {R : Type*} [CommRing R]

private lemma univ_r0_kernel_X {z u : R⟦X⟧} (hzu : z * u = X) (n : ℕ) :
    1 + ∑ m ∈ Finset.range n,
        qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * (X : R⟦X⟧) ^ m *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 =
      qPochhammer (z * X) X n * qPochhammer u X n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n ^ 2) 1 := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  induction n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hu : IsUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) :=
      isUnit_of_constantCoeff_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one
      (u := qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hinv0 := invOfUnit_mul_of_eq_one
      (u := qPochhammer (X : R⟦X⟧) X n ^ 2) (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hpq : qPochhammer (X : R⟦X⟧) X (n + 1) = qPochhammer X X n * (1 - X ^ (n + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hpz1 : qPochhammer z X (n + 1) = (1 - z) * qPochhammer (z * X) X n :=
      qPochhammer_succ' z X n
    have hpz2 : qPochhammer (z * X) X (n + 1) = qPochhammer (z * X) X n * (1 - z * X ^ (n + 1)) := by
      rw [qPochhammer_succ, mul_assoc, ← pow_succ']
    have hpu : qPochhammer u X (n + 1) = qPochhammer u X n * (1 - u * X ^ n) :=
      qPochhammer_succ u X n
    have hbr : (1 - (X : R⟦X⟧) ^ (n + 1)) ^ 2 + (1 - z) * (X - u) * X ^ n =
        (1 - z * X ^ (n + 1)) * (1 - u * X ^ n) := by
      have hq1 : (X : R⟦X⟧) ^ (n + 1) = X * X ^ n := pow_succ' X n
      rw [hq1]
      linear_combination ((X : R⟦X⟧) ^ n - X * ((X : R⟦X⟧) ^ n) ^ 2) * hzu
    rw [add_mul]
    calc qPochhammer (z * X) X n * qPochhammer u X n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n ^ 2) 1 *
            qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2 +
          qPochhammer z X (n + 1) * (X - u) * qPochhammer u X n * X ^ n *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) 1 *
            qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2
        = qPochhammer (z * X) X n * qPochhammer u X n * (1 - X ^ (n + 1)) ^ 2 *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n ^ 2) 1 *
              qPochhammer (X : R⟦X⟧) X n ^ 2) +
          qPochhammer z X (n + 1) * (X - u) * qPochhammer u X n * X ^ n *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) 1 *
              qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) := by
            rw [hpq]; ring
      _ = qPochhammer (z * X) X n * qPochhammer u X n *
            ((1 - X ^ (n + 1)) ^ 2 + (1 - z) * (X - u) * X ^ n) := by
            rw [hinv0, hinv1, hpz1]; ring
      _ = qPochhammer (z * X) X (n + 1) * qPochhammer u X (n + 1) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) 1 *
              qPochhammer (X : R⟦X⟧) X (n + 1) ^ 2) := by
            rw [hinv1, mul_one, hbr, hpz2, hpu]; ring
      _ = _ := by ring

private noncomputable def univAlphaX (z u : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 =>
      (1 - z) * (X - u) * (-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((r + 1) * (r + 2) / 2 - 1) *
        (1 + X ^ (r + 1)) *
        PowerSeries.invOfUnit ((1 - z * X ^ (r + 1)) * (1 - u * X ^ r)) 1

private noncomputable def univBetaX (z u : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.invOfUnit (qPochhammer (z * X) X n * qPochhammer u X n) 1

private theorem univBaileyPairX {z u : R⟦X⟧}
    (hu : u.constantCoeff = 0) (hzu : z * u = X) :
    IsBaileyPair (1 : R⟦X⟧) (X : R⟦X⟧) (univAlphaX z u) (univBetaX z u) := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hunit := unitBaileyPair R
  intro n
  have hzq : (z * X).constantCoeff = 0 := by simp [hq]
  have hcc_den : (qPochhammer (z * X) X n * qPochhammer u X n).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hzq, constantCoeff_qPochhammer_eq_one hu]
  have h0_sum : ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (1 : R⟦X⟧)
       else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
      qPochhammer (X : R⟦X⟧) X (n - k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
      unitBaileyBeta R k = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [unitBaileyBeta, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq n)]
    · intro k _ hk0
      cases k with
      | zero => exact absurd rfl hk0
      | succ m => simp [unitBaileyBeta]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hsub : ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (1 : R⟦X⟧)
       else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
      qPochhammer (X : R⟦X⟧) X (n - k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
      unitBaileyBeta R k =
      ∑ r ∈ Finset.range (n + 1),
        unitBaileyAlpha R r *
          ∑ k ∈ Finset.Ico r (n + 1),
            (if k = 0 then (1 : R⟦X⟧)
             else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
            qPochhammer (X : R⟦X⟧) X (n - k) *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
                qPochhammer (X : R⟦X⟧) X (k + r)) 1 := by
    have hstep1 : ∑ k ∈ Finset.range (n + 1),
        (if k = 0 then (1 : R⟦X⟧)
         else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
        qPochhammer (X : R⟦X⟧) X (n - k) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
        unitBaileyBeta R k =
        ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          if r ≤ k then
            unitBaileyAlpha R r *
              ((if k = 0 then (1 : R⟦X⟧)
                else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
                qPochhammer (X : R⟦X⟧) X (n - k) *
                PowerSeries.invOfUnit
                  (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
                    qPochhammer (X : R⟦X⟧) X (k + r)) 1)
          else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hunit k, one_mul, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
        have hinv : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (k - r) * qPochhammer (X : R⟦X⟧) X (k + r)) 1 =
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
                qPochhammer (X : R⟦X⟧) X (k + r)) 1 := by
          rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [constantCoeff_qPochhammer_eq_one hq])]
          congr 1; ring
        rw [← hinv]; ring
      · intro r _ hnot
        rw [Finset.mem_range, not_lt] at hnot
        rw [ite_eq_right (by omega)]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h0_sum] at hsub
  have heval : ∀ r ∈ Finset.range (n + 1),
      unitBaileyAlpha R r *
        ∑ k ∈ Finset.Ico r (n + 1),
          (if k = 0 then (1 : R⟦X⟧)
           else qPochhammer z X k * (X - u) * qPochhammer u X (k - 1) * X ^ (k - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - k) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - k) * qPochhammer (X : R⟦X⟧) X (k - r) *
              qPochhammer (X : R⟦X⟧) X (k + r)) 1 =
      (qPochhammer (z * X) X n * qPochhammer u X n) *
        (univAlphaX z u r *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    cases r with
    | zero =>
      simp only [unitBaileyAlpha, univAlphaX, one_mul, Nat.sub_zero, add_zero, Nat.Ico_zero_eq_range]
      rw [Finset.sum_range_succ']
      have h0term : (if (0 : ℕ) = 0 then (1 : R⟦X⟧)
          else qPochhammer z X 0 * (X - u) * qPochhammer u X (0 - 1) * X ^ (0 - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - 0) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - 0) * qPochhammer (X : R⟦X⟧) X (0 - 0) *
              qPochhammer (X : R⟦X⟧) X (0 + 0)) 1 = 1 := by
        simp [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq n)]
      rw [h0term, add_comm]
      have hsucc : ∑ m ∈ Finset.range n,
          (if m + 1 = 0 then (1 : R⟦X⟧)
           else qPochhammer z X (m + 1) * (X - u) * qPochhammer u X (m + 1 - 1) * X ^ (m + 1 - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - (m + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - (m + 1)) * qPochhammer (X : R⟦X⟧) X (m + 1) *
              qPochhammer (X : R⟦X⟧) X (m + 1)) 1 =
          ∑ m ∈ Finset.range n,
            qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * X ^ m *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hinv : PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - (m + 1)) * qPochhammer (X : R⟦X⟧) X (m + 1) *
                qPochhammer (X : R⟦X⟧) X (m + 1)) 1 =
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - (m + 1))) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 := by
          rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [constantCoeff_qPochhammer_eq_one hq])]
          congr 1; ring
        rw [hinv]
        have hc := mul_invOfUnit_of_eq_one
          (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hq (n - (m + 1)))
        calc qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * X ^ m *
              qPochhammer (X : R⟦X⟧) X (n - (m + 1)) *
              (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - (m + 1))) 1 *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1)
            = qPochhammer z X (m + 1) * (X - u) * qPochhammer u X m * X ^ m *
                (qPochhammer (X : R⟦X⟧) X (n - (m + 1)) *
                  PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - (m + 1))) 1) *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) ^ 2) 1 := by ring
          _ = _ := by rw [hc, mul_one]
      rw [hsucc, univ_r0_kernel_X hzu n, sq]
    | succ s =>
      set r := s + 1
      rw [Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
      have hreind : ∑ m ∈ Finset.range (n - r + 1),
          (if r + m = 0 then (1 : R⟦X⟧)
           else qPochhammer z X (r + m) * (X - u) * qPochhammer u X (r + m - 1) * X ^ (r + m - 1)) *
          qPochhammer (X : R⟦X⟧) X (n - (r + m)) *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - (r + m)) * qPochhammer (X : R⟦X⟧) X (r + m - r) *
              qPochhammer (X : R⟦X⟧) X (r + m + r)) 1 =
          (qPochhammer z X r * (X - u) * qPochhammer u X s * X ^ s *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) *
          ∑ m ∈ Finset.range (n - r + 1),
            qPochhammer (z * X ^ r) X m * qPochhammer (u * X ^ s) X m *
              qPochhammer (X : R⟦X⟧) X (n - r - m) * X ^ m *
              PowerSeries.invOfUnit
                (qPochhammer (X : R⟦X⟧) X m * qPochhammer (X : R⟦X⟧) X (n - r - m) *
                  qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X m) 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hne0 : r + m ≠ 0 := by omega
        rw [ite_eq_right hne0]
        have h1 : r + m - 1 = s + m := by omega
        have h2 : n - (r + m) = n - r - m := by omega
        have h3 : r + m - r = m := by omega
        have h4 : r + m + r = 2 * r + m := by omega
        have hprod : (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * X ^ (2 * r) := by
          have hex : (X : R⟦X⟧) ^ r * X ^ s * X = X ^ (2 * r) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          calc (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * (z * u) * (X ^ r * X ^ s) := by ring
            _ = X * (X ^ r * X ^ s * X) := by rw [hzu]; ring
            _ = X * X ^ (2 * r) := by rw [hex]
        have hpoch_q : qPochhammer (X : R⟦X⟧) X (2 * r + m) =
            qPochhammer X X (2 * r) * qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X m := by
          rw [qPochhammer_add, hprod]
        have hinv : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1 *
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X m * qPochhammer (X : R⟦X⟧) X (n - r - m) *
                qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X m) 1 =
            PowerSeries.invOfUnit
              (qPochhammer (X : R⟦X⟧) X (n - r - m) * qPochhammer (X : R⟦X⟧) X m *
                qPochhammer (X : R⟦X⟧) X (2 * r + m)) 1 := by
          have hcc_prod : (qPochhammer ((X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s)) X m).constantCoeff = 1 := by
            rw [hprod]
            exact constantCoeff_qPochhammer_eq_one (by simp [hq]) m
          rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [constantCoeff_qPochhammer_eq_one hq, hcc_prod])]
          congr 1; rw [hpoch_q]; ring
        rw [h1, h2, h3, h4, qPochhammer_add z X r m, qPochhammer_add u X s m,
          pow_add (X : R⟦X⟧) s m, ← hinv]
        ring
      rw [hreind]
      have hpf := qPfaffSaalschutz (u := (X : R⟦X⟧)) (v := z * X ^ r) (d := u * X ^ s) (q := X)
        (by simp [hq]) (by simp [hu]) hq (n - r)
      rw [hpf]
      have hprod : (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * X ^ (2 * r) := by
        have hex : (X : R⟦X⟧) ^ r * X ^ s * X = X ^ (2 * r) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc (X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s) = X * (z * u) * (X ^ r * X ^ s) := by ring
          _ = X * (X ^ r * X ^ s * X) := by rw [hzu]; ring
          _ = X * X ^ (2 * r) := by rw [hex]
      have hpoch_q : qPochhammer (X : R⟦X⟧) X (n + r) =
          qPochhammer X X (2 * r) * qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X (n - r) := by
        have hadd : n + r = 2 * r + (n - r) := by omega
        rw [hadd, qPochhammer_add, hprod]
      have hinv_q : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1 *
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - r) *
              qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X (n - r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1 := by
        have hcc_prod : (qPochhammer ((X : R⟦X⟧) * (z * X ^ r) * (u * X ^ s)) X (n - r)).constantCoeff = 1 := by
          rw [hprod]
          exact constantCoeff_qPochhammer_eq_one (by simp [hq]) (n - r)
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq, hcc_prod])]
        congr 1; rw [hpoch_q]; ring
      have hpoch_z_n : qPochhammer (z * X) X n =
          qPochhammer (z * X) X r * qPochhammer (X * (z * X ^ r)) X (n - r) := by
        have hadd : n = r + (n - r) := by omega
        conv_lhs => rw [hadd, qPochhammer_add]
        congr 2; ring
      have hpoch_u_n : qPochhammer u X n =
          qPochhammer u X r * qPochhammer (u * X ^ s * X) X (n - r) := by
        have hadd : n = r + (n - r) := by omega
        conv_lhs => rw [hadd, qPochhammer_add]
        congr 2; rw [pow_succ]; ring
      have hpoch_z_r : qPochhammer (z * X) X r * (1 - z) =
          qPochhammer z X r * (1 - z * X ^ r) := by
        conv_rhs => rw [← qPochhammer_succ, qPochhammer_succ']
        ring
      have hpoch_u_r : qPochhammer u X r = qPochhammer u X s * (1 - u * X ^ s) :=
        qPochhammer_succ u X s
      have hcc_fac : ((1 - z * X ^ r) * (1 - u * X ^ s)).constantCoeff = 1 := by
        simp [hq, hu, map_pow]
      have hinv_fac := mul_invOfUnit_of_eq_one hcc_fac
      have hexp : (s + 1) * s / 2 + s = (s + 1) * (s + 2) / 2 - 1 := by
        have h2a : 2 ∣ (s + 1) * s := by simpa [mul_comm] using (Nat.even_mul_succ_self s).two_dvd
        have h2b : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
        have hmul : (s + 1) * (s + 2) = (s + 1) * s + 2 * (s + 1) := by ring
        omega
      dsimp only [unitBaileyAlpha, univAlphaX]
      have hqpow : (X : R⟦X⟧) ^ (r * s / 2) * X ^ s = X ^ (r * (s + 2) / 2 - 1) := by
        rw [← pow_add, hexp]
      set I1 := PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1
      set I2 := PowerSeries.invOfUnit
        (qPochhammer (X : R⟦X⟧) X (n - r) *
          qPochhammer (X * (z * X ^ r) * (u * X ^ s)) X (n - r)) 1
      set I3 := PowerSeries.invOfUnit
        (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1
      set Ifac := PowerSeries.invOfUnit ((1 - z * X ^ r) * (1 - u * X ^ s)) 1
      have hI12 : I1 * I2 = I3 := hinv_q
      have hfac1 : (1 - z * X ^ r) * (1 - u * X ^ s) * Ifac = 1 := hinv_fac
      set Pz1 := qPochhammer z X r
      set Pz2 := qPochhammer (z * X) X r
      set Pz3 := qPochhammer (X * (z * X ^ r)) X (n - r)
      set Pu1 := qPochhammer u X s
      set Pu2 := qPochhammer u X r
      set Pu3 := qPochhammer (u * X ^ s * X) X (n - r)
      rw [hpoch_z_n, hpoch_u_n]
      have hstep : Pz1 * (1 - z * X ^ r) * (Pu1 * (1 - u * X ^ s)) = Pz2 * (1 - z) * Pu2 := by
        rw [← hpoch_z_r, ← hpoch_u_r]
      calc (-1 : R⟦X⟧) ^ r * X ^ (r * s / 2) * (1 + X ^ r) *
            (Pz1 * (X - u) * Pu1 * X ^ s * I1 * (Pu3 * Pz3 * I2))
          = ((1 - z * X ^ r) * (1 - u * X ^ s) * Ifac) *
              ((-1 : R⟦X⟧) ^ r * (X ^ (r * s / 2) * X ^ s) * (1 + X ^ r) * (X - u) *
                Pz1 * Pu1 * Pu3 * Pz3 * (I1 * I2)) := by
              rw [hfac1, one_mul]; ring
        _ = (Pz1 * (1 - z * X ^ r) * (Pu1 * (1 - u * X ^ s))) *
              ((-1 : R⟦X⟧) ^ r * X ^ (r * (s + 2) / 2 - 1) * (1 + X ^ r) * (X - u) *
                Ifac * Pu3 * Pz3 * I3) := by
              rw [hqpow, hI12]; ring
        _ = (Pz2 * (1 - z) * Pu2) *
              ((-1 : R⟦X⟧) ^ r * X ^ (r * (s + 2) / 2 - 1) * (1 + X ^ r) * (X - u) *
                Ifac * Pu3 * Pz3 * I3) := by rw [hstep]
        _ = (Pz2 * Pz3 * (Pu2 * Pu3)) *
              ((1 - z) * (X - u) * (-1 : R⟦X⟧) ^ r * X ^ (r * (s + 2) / 2 - 1) * (1 + X ^ r) *
                Ifac * I3) := by ring
  rw [Finset.sum_congr rfl heval, ← Finset.mul_sum] at hsub
  have h1 : univBetaX z u n * (qPochhammer (z * X) X n * qPochhammer u X n) = 1 :=
    invOfUnit_mul_of_eq_one hcc_den
  apply (isUnit_of_constantCoeff_eq_one hcc_den).mul_left_cancel
  rw [mul_comm (qPochhammer (z * X) X n * qPochhammer u X n), h1, one_mul]
  simpa [one_mul] using hsub

end UniversalAtX

variable (R : Type*) [CommRing R]

/-- The `α`-sequence of the 6th-order `γ₆` Bailey pair relative to `(1, q)`:
`α₀ = 1`, `α_r = 3 (-1)^r q^{r(r+1)/2} (1 + q^r) / (1 + q^r + q^{2r})` (`r ≥ 1`). -/
noncomputable def gamma6BaileyAlpha : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 =>
      3 * (-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((r + 1) * (r + 2) / 2) *
        (1 + X ^ (r + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (r + 1) + X ^ (2 * (r + 1))) 1

/-- The `β`-sequence of the 6th-order `γ₆` Bailey pair relative to `(1, q)`:
`β_n = (q; q)_n / (q³; q³)_n`. -/
noncomputable def gamma6BaileyBeta (n : ℕ) : R⟦X⟧ :=
  qPochhammer (X : R⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 3) n) 1

private lemma map_gamma6BaileyAlpha {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ) :
    PowerSeries.map φ (gamma6BaileyAlpha R r) = gamma6BaileyAlpha S r := by
  cases r with
  | zero => simp [gamma6BaileyAlpha]
  | succ m =>
    have hcc : (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))).constantCoeff = 1 := by
      have h2 : 2 * (m + 1) ≠ 0 := by omega
      simp [map_pow, zero_pow h2]
    simp [gamma6BaileyAlpha, map_invOfUnit_of_eq_one φ hcc, map_ofNat]

private lemma map_gamma6BaileyBeta {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    PowerSeries.map φ (gamma6BaileyBeta R n) = gamma6BaileyBeta S n := by
  have hcc : (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 3) n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  simp [gamma6BaileyBeta, map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

/-- **6th-Order `γ₆` Bailey Pair** relative to `(1, q)` over any commutative ring `R`:
`β_n = (q; q)_n / (q³; q³)_n`,
`α₀ = 1`, `α_r = 3 (-1)^r q^{r(r+1)/2} (1 + q^r) / (1 + q^r + q^{2r})`. -/
theorem gamma6_bailey_pair :
    IsBaileyPair (1 : R⟦X⟧) (X : R⟦X⟧) (gamma6BaileyAlpha R) (gamma6BaileyBeta R) := by
  suffices hZ : IsBaileyPair (1 : ℤ⟦X⟧) (X : ℤ⟦X⟧) (gamma6BaileyAlpha ℤ) (gamma6BaileyBeta ℤ) by
    intro n
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) (hZ n)
    rw [map_gamma6BaileyBeta, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcc : (qPochhammer (X : ℤ⟦X⟧) X (n - r) *
        qPochhammer ((1 : ℤ⟦X⟧) * X) X (n + r)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
    rw [map_mul, map_gamma6BaileyAlpha, map_invOfUnit_of_eq_one _ hcc, map_mul, map_qPochhammer,
      map_qPochhammer, map_mul, map_one, PowerSeries.map_X]
  suffices hC : IsBaileyPair (1 : ℂ⟦X⟧) (X : ℂ⟦X⟧) (gamma6BaileyAlpha ℂ) (gamma6BaileyBeta ℂ) by
    intro n
    ext d
    apply Int.cast_injective (α := ℂ)
    have hmap : PowerSeries.map (Int.castRingHom ℂ) (gamma6BaileyBeta ℤ n) =
        PowerSeries.map (Int.castRingHom ℂ)
          (∑ r ∈ Finset.range (n + 1),
            gamma6BaileyAlpha ℤ r *
              PowerSeries.invOfUnit
                (qPochhammer (X : ℤ⟦X⟧) X (n - r) * qPochhammer ((1 : ℤ⟦X⟧) * X) X (n + r)) 1) := by
      rw [map_gamma6BaileyBeta, map_sum, hC n]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcc : (qPochhammer (X : ℤ⟦X⟧) X (n - r) *
          qPochhammer ((1 : ℤ⟦X⟧) * X) X (n + r)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
      rw [map_mul, map_gamma6BaileyAlpha, map_invOfUnit_of_eq_one _ hcc, map_mul, map_qPochhammer,
      map_qPochhammer, map_mul, map_one, PowerSeries.map_X]
    have hd := congrArg (PowerSeries.coeff d) hmap
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hd
    exact hd
  -- Specialize `univBaileyPairX` over `ℂ` at `z = C w`, `u = C (w^2) * X`
  let w : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hw : w ^ 2 + w + 1 = 0 := by
    apply Complex.ext
    · simp only [w, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    · simp only [w, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  set z : ℂ⟦X⟧ := PowerSeries.C w
  set u : ℂ⟦X⟧ := PowerSeries.C (w ^ 2) * X
  have hu : u.constantCoeff = 0 := by simp [u]
  have hzu : z * u = X := by
    simp only [z, u, ← mul_assoc, ← map_mul, show w * w ^ 2 = 1 by linear_combination hw3,
      map_one, one_mul]
  have hpair := univBaileyPairX hu hzu
  have hsum_w : z + PowerSeries.C (w ^ 2) = -1 := by
    rw [show z = PowerSeries.C w from rfl, ← map_add,
      show w + w ^ 2 = -1 by linear_combination hw, map_neg, map_one]
  have hprod_w : z * PowerSeries.C (w ^ 2) = 1 := by
    rw [show z = PowerSeries.C w from rfl, ← map_mul,
      show w * w ^ 2 = 1 by linear_combination hw3, map_one]
  have hprod3 : (1 - z) * (1 - PowerSeries.C (w ^ 2)) = 3 := by
    calc (1 - z) * (1 - PowerSeries.C (w ^ 2))
        = 1 - (z + PowerSeries.C (w ^ 2)) + z * PowerSeries.C (w ^ 2) := by ring
      _ = 1 - (-1) + 1 := by rw [hsum_w, hprod_w]
      _ = 3 := by ring
  have hcyc : ∀ y : ℂ⟦X⟧, (1 - z * y) * (1 - PowerSeries.C (w ^ 2) * y) = 1 + y + y ^ 2 := by
    intro y
    calc (1 - z * y) * (1 - PowerSeries.C (w ^ 2) * y)
        = 1 - (z + PowerSeries.C (w ^ 2)) * y + (z * PowerSeries.C (w ^ 2)) * y ^ 2 := by ring
      _ = 1 - (-1) * y + 1 * y ^ 2 := by rw [hsum_w, hprod_w]
      _ = 1 + y + y ^ 2 := by ring
  have halpha_eq : ∀ r : ℕ, univAlphaX z u r = gamma6BaileyAlpha ℂ r := by
    intro r
    cases r with
    | zero => rfl
    | succ m =>
      simp only [univAlphaX, gamma6BaileyAlpha]
      have hXu : (X : ℂ⟦X⟧) - u = X * (1 - PowerSeries.C (w ^ 2)) := by simp [u]; ring
      have hden : (1 - z * (X : ℂ⟦X⟧) ^ (m + 1)) * (1 - u * X ^ m) =
          1 + X ^ (m + 1) + X ^ (2 * (m + 1)) := by
        have huX : u * (X : ℂ⟦X⟧) ^ m = PowerSeries.C (w ^ 2) * X ^ (m + 1) := by
          simp only [u, mul_assoc, ← pow_succ']
        rw [huX, hcyc, ← pow_mul, mul_comm (m + 1) 2]
      have hexp : (m + 1) * (m + 2) / 2 - 1 + 1 = (m + 1) * (m + 2) / 2 := by
        have hpos : 1 ≤ (m + 1) * (m + 2) / 2 := by
          have : 2 ≤ (m + 1) * (m + 2) := by nlinarith
          omega
        omega
      rw [hXu, hden]
      calc (1 - z) * (X * (1 - PowerSeries.C (w ^ 2))) * (-1 : ℂ⟦X⟧) ^ (m + 1) *
              X ^ ((m + 1) * (m + 2) / 2 - 1) * (1 + X ^ (m + 1)) *
              PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1
          = ((1 - z) * (1 - PowerSeries.C (w ^ 2))) * (-1 : ℂ⟦X⟧) ^ (m + 1) *
              (X ^ ((m + 1) * (m + 2) / 2 - 1) * X) * (1 + X ^ (m + 1)) *
              PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1 := by ring
        _ = 3 * (-1 : ℂ⟦X⟧) ^ (m + 1) * X ^ ((m + 1) * (m + 2) / 2) * (1 + X ^ (m + 1)) *
              PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1 := by
              rw [hprod3, ← pow_succ, hexp]
  have hbeta_eq : ∀ n : ℕ, univBetaX z u n = gamma6BaileyBeta ℂ n := by
    intro n
    have hpoch_eq : qPochhammer ((X : ℂ⟦X⟧) ^ 3) (X ^ 3) n =
        qPochhammer (X : ℂ⟦X⟧) X n * (qPochhammer (z * X) X n * qPochhammer u X n) := by
      unfold qPochhammer
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h1 : (X : ℂ⟦X⟧) ^ 3 * (X ^ 3) ^ k = (X ^ (k + 1)) ^ 3 := by
        rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      have h2 : (X : ℂ⟦X⟧) * X ^ k = X ^ (k + 1) := (pow_succ' _ _).symm
      have h3 : z * X * (X : ℂ⟦X⟧) ^ k = z * X ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
      have h4 : u * (X : ℂ⟦X⟧) ^ k = PowerSeries.C (w ^ 2) * X ^ (k + 1) := by
        simp only [u, mul_assoc, ← pow_succ']
      rw [h1, h2, h3, h4, hcyc]
      ring
    have hcc1 : (qPochhammer (X : ℂ⟦X⟧) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n
    have hcc2 : (qPochhammer (z * X) X n * qPochhammer u X n).constantCoeff = 1 := by
      have hzx : (z * X).constantCoeff = 0 := by rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
      rw [map_mul, constantCoeff_qPochhammer_eq_one hzx n, constantCoeff_qPochhammer_eq_one hu n,
        mul_one]
    unfold univBetaX gamma6BaileyBeta
    rw [hpoch_eq, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hcancel := mul_invOfUnit_of_eq_one hcc1
    calc PowerSeries.invOfUnit (qPochhammer (z * X) X n * qPochhammer u X n) 1
        = (qPochhammer (X : ℂ⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (X : ℂ⟦X⟧) X n) 1) *
            PowerSeries.invOfUnit (qPochhammer (z * X) X n * qPochhammer u X n) 1 := by
            rw [hcancel, one_mul]
      _ = _ := by ring
  intro n
  simpa only [halpha_eq, hbeta_eq] using hpair n

/-- **Appell–Lerch / Lambert Series Representation of 6th-Order `γ₆(q)`** over any commutative ring `R`:
$$(q; q)_\infty \gamma_6(q) = 1 + 3 \sum_{r=1}^{\infty} (-1)^r q^{r(3r+1)/2} \frac{1 + q^r}{1 + q^r + q^{2r}}.$$ -/
theorem eulerProd_mul_gamma6 :
    eulerProd R * gamma6 R =
      1 + 3 * psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) *
        (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
        (1 + X ^ (m + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1 := by
  have hlim := bailey_pair_limit PowerSeries.constantCoeff_X (gamma6_bailey_pair R)
  simp only [one_mul, one_pow] at hlim
  have hLHS : psSum (fun k ↦ (X : R⟦X⟧) ^ (k * k) * gamma6BaileyBeta R k) = gamma6 R := by
    unfold gamma6 gamma6BaileyBeta
    refine psSum_congr fun k ↦ ?_
    ring
  have hord_r : ∀ r d, d < r → ((X : R⟦X⟧) ^ (r * r) * gamma6BaileyAlpha R r).coeff d = 0 := by
    intro r d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hord_m : ∀ m d, d < m →
      ((-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
        (1 + X ^ (m + 1)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (3 * (m + 1) + 1) / 2) *
          (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1 =
        ((-1 : R⟦X⟧) ^ (m + 1) * (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (m + 1) + X ^ (2 * (m + 1))) 1) *
          X ^ ((m + 1) * (3 * (m + 1) + 1) / 2) := by ring
    rw [hre]
    have hlt : d < (m + 1) * (3 * (m + 1) + 1) / 2 := by
      have : 2 * (m + 1) ≤ (m + 1) * (3 * (m + 1) + 1) := by nlinarith
      omega
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
  rw [hLHS] at hlim
  change eulerProd R * gamma6 R = _ at hlim
  rw [hlim, psSum_succ hord_r]
  have h0 : (X : R⟦X⟧) ^ (0 * 0) * gamma6BaileyAlpha R 0 = 1 := by simp [gamma6BaileyAlpha]
  rw [h0, ← psSum_mul_left (3 : R⟦X⟧) hord_m]
  congr 1
  refine psSum_congr fun m ↦ ?_
  dsimp only [gamma6BaileyAlpha]
  have hexp : (m + 1) * (m + 1) + (m + 1) * (m + 2) / 2 =
      (m + 1) * (3 * (m + 1) + 1) / 2 := by
    have h2a : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h2b : 2 ∣ (m + 1) * (3 * (m + 1) + 1) := by
      rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have hmul : 2 * ((m + 1) * (m + 1)) + (m + 1) * (m + 2) = (m + 1) * (3 * (m + 1) + 1) := by ring
    omega
  calc (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
        (3 * (-1 : R⟦X⟧) ^ (m + 1) * X ^ ((m + 1) * (m + 2) / 2) * (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1)
      = 3 * ((-1 : R⟦X⟧) ^ (m + 1) *
          (X ^ ((m + 1) * (m + 1)) * X ^ ((m + 1) * (m + 2) / 2)) * (1 + X ^ (m + 1)) *
          PowerSeries.invOfUnit (1 + X ^ (m + 1) + X ^ (2 * (m + 1))) 1) := by ring
    _ = _ := by rw [← pow_add, hexp]

end Gamma6AppellLerch

/-! ### Lambert Series & Prefactor Bridges for `LN_p006_mt6_01` (Book pp. 6 & 16) -/

section LambertBridge

variable (R : Type*) [CommRing R]

/-- **Lambert-to-divisor-sum bridge** over any commutative ring `R`:
`legendreLambert3 R = ∑_{n ≥ 1} (n/3) · q^n / (1 - q^n)`.
Confirms that `legendreLambert3` matches Ramanujan's Legendre–Lambert series on Lost Notebook
pp. 6 and 16 identically. -/
theorem legendreLambert3_eq_lambert_psSum :
    legendreLambert3 R =
      psSum fun k ↦ (cubicSign (k + 1) : R) •
        ((X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1) := by
  have hgeom : ∀ (k : ℕ) (m : ℕ),
      ((X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff m =
        if k + 1 ∣ m ∧ m ≠ 0 then (1 : R) else 0 := by
    intro k m
    have hcc : (1 - (X : R⟦X⟧) ^ (k + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero k)]
    have hmul := mul_invOfUnit_of_eq_one hcc
    have hinv_coeff : ∀ t : ℕ,
        (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff t =
          if k + 1 ∣ t then (1 : R) else 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        have hstep := congrArg (PowerSeries.coeff t) hmul
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at hstep
        by_cases hlt : t < k + 1
        · rw [ite_eq_right (not_le.mpr hlt), sub_zero] at hstep
          rw [hstep]
          cases t with
          | zero => simp
          | succ s =>
            rw [ite_eq_right (Nat.succ_ne_zero s), ite_eq_right]
            intro hdvd
            have hle := Nat.le_of_dvd (Nat.succ_pos s) hdvd
            omega
        · push Not at hlt
          rw [ite_eq_left hlt, ite_eq_right (by omega : t ≠ 0)] at hstep
          have heq : (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff t =
              (PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1).coeff (t - (k + 1)) :=
            sub_eq_zero.mp hstep
          rw [heq, ih (t - (k + 1)) (by omega)]
          have hiff : k + 1 ∣ t - (k + 1) ↔ k + 1 ∣ t := by
            have hsub := Nat.sub_add_cancel hlt
            constructor
            · rintro ⟨c, hc⟩; exact ⟨c + 1, by rw [← hsub, hc]; ring⟩
            · rintro ⟨c, hc⟩
              cases c with
              | zero => omega
              | succ c' =>
                refine ⟨c', ?_⟩
                have hmul : (k + 1) * (c' + 1) = (k + 1) * c' + (k + 1) := by ring
                omega
          by_cases hd : k + 1 ∣ t
          · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
          · rw [ite_eq_right (fun h ↦ hd (hiff.mp h)), ite_eq_right hd]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hle : k + 1 ≤ m
    · rw [ite_eq_left hle, hinv_coeff (m - (k + 1))]
      have hiff : k + 1 ∣ m - (k + 1) ↔ k + 1 ∣ m ∧ m ≠ 0 := by
        have hsub := Nat.sub_add_cancel hle
        constructor
        · rintro ⟨c, hc⟩; exact ⟨⟨c + 1, by rw [← hsub, hc]; ring⟩, by omega⟩
        · rintro ⟨⟨c, hc⟩, hm0⟩
          cases c with
          | zero => omega
          | succ c' =>
            refine ⟨c', ?_⟩
            have hmul : (k + 1) * (c' + 1) = (k + 1) * c' + (k + 1) := by ring
            omega
      by_cases h : k + 1 ∣ m ∧ m ≠ 0
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]
    · rw [ite_eq_right hle, ite_eq_right]
      rintro ⟨hdvd, hm0⟩
      exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)
  ext m
  rw [legendreLambert3, PowerSeries.coeff_mk, coeff_psSum, map_sum]
  simp_rw [PowerSeries.coeff_smul, smul_eq_mul, hgeom]
  cases m with
  | zero => simp
  | succ m' =>
    have hdiv_eq : (m' + 1).divisors =
        ((Finset.range (m' + 1 + 1)).filter (fun k ↦ k + 1 ∣ m' + 1)).image (fun k ↦ k + 1) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hd, _⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos m')
        have hdle : d ≤ m' + 1 := Nat.le_of_dvd (Nat.succ_pos m') hd
        exact ⟨d - 1, ⟨by omega, by rwa [Nat.sub_add_cancel hdpos]⟩, Nat.sub_add_cancel hdpos⟩
      · rintro ⟨k, ⟨_, hdvd⟩, rfl⟩
        exact ⟨hdvd, Nat.succ_ne_zero m'⟩
    rw [hdiv_eq, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

/-- **Prefactor equivalence between Lost Notebook p. 6 and p. 16**:
`(-q; q²)_∞ / φ(-q²) = 1 / (q; q)_∞` (cleared form: `(-q; q²)_∞ · (q; q)_∞ = φ(-q²)`). -/
theorem ramanujanChi_mul_eulerProd_eq_phiNeg_expand_two :
    ramanujanChi R * eulerProd R = (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
  have hphi := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_eq_prod R)
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hL : (eulerProd R).expand 2 (by decide) = eulerProdPow R 2 := by
    rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 2 (by decide) PowerSeries.constantCoeff_X]
    simp
  have hR : (qPochhammerInf (X : R⟦X⟧) (X ^ 2)).expand 2 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    rw [expand_qPochhammerInf' 2 (by decide) hq2]
    simp [map_pow, ← pow_mul]
  rw [map_mul, hL, hR] at hphi
  rw [hphi, eulerProd_split_even_odd R, ← ramanujanChi_mul_negSubst R, negSubst_ramanujanChi R]
  ring

end LambertBridge

/-! ### Hecke Double-Sum 3-Dissection and Exact Reduction of `LN_p013_mt6_05` -/

section HeckeDissections

variable (R : Type*) [CommRing R]

private lemma dissect_three_one_heckePsi6Term (r : ℕ) :
    dissect 3 1 ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r) =
      (-1 : R⟦X⟧) ^ r * ((X : R⟦X⟧) ^ (r * r + r) +
        2 * ∑ m ∈ Finset.range (r / 3),
          (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) := by
  have hS := heckeSPoly_eq_sum (X : R⟦X⟧) r
  have hexp_term : (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r =
      (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1) +
        2 * ∑ j ∈ Finset.range r,
          (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) := by
    rw [hS, mul_add, mul_assoc ((-1 : R⟦X⟧) ^ r), ← pow_add,
      show 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 by ring]
    congr 1
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
        (2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
        2 * (((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1)) *
          ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
    have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
    have hpow : 2 * r * r + 3 * r + 1 + (r * r - (j + 1) * (j + 1)) =
        3 * (r * r + r) + 1 - (j + 1) * (j + 1) := by
      have : 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 := by ring
      omega
    calc (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
          ((-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1)))
        = ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ (j + 1)) *
            ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) := by ring
      _ = (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) := by
            rw [← pow_add, ← pow_add, hpow, show r + (j + 1) = r + j + 1 by omega]
  have hneg_pow : ∀ (k : ℕ) (f : R⟦X⟧) (d : ℕ), ((-1 : R⟦X⟧) ^ k * f).coeff d = (-1 : R) ^ k * f.coeff d := by
    intro k f d
    have h1 : (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) := by rw [map_pow, map_neg, map_one]
    rw [h1, PowerSeries.coeff_C_mul]
  have htwo_mul : ∀ (f : R⟦X⟧) (d : ℕ), ((2 : R⟦X⟧) * f).coeff d = 2 * f.coeff d := by
    intro f d
    have h2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat (PowerSeries.C (R := R)) 2).symm
    rw [h2, PowerSeries.coeff_C_mul]
  ext n
  rw [coeff_dissect, hexp_term, map_add, hneg_pow, PowerSeries.coeff_X_pow, htwo_mul, map_sum]
  conv_rhs => rw [mul_add, map_add, hneg_pow, PowerSeries.coeff_X_pow]
  have h0 : (if 3 * n + 1 = 3 * (r * r + r) + 1 then (1 : R) else 0) =
      if n = r * r + r then 1 else 0 := by
    congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [h0]
  congr 1
  rw [show (-1 : R⟦X⟧) ^ r * (2 * ∑ m ∈ Finset.range (r / 3),
      (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) =
      2 * ∑ m ∈ Finset.range (r / 3),
        (-1 : R⟦X⟧) ^ (r + m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1)) by
    rw [show (-1 : R⟦X⟧) ^ r * (2 * ∑ m ∈ Finset.range (r / 3),
        (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) =
        2 * ((-1 : R⟦X⟧) ^ r * ∑ m ∈ Finset.range (r / 3),
          (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (r * r + r - 3 * (m + 1) * (m + 1))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, ← pow_add, show r + (m + 1) = r + m + 1 by omega]]
  rw [htwo_mul, map_sum]
  congr 1
  have hsum_filter : ∑ j ∈ Finset.range r,
      ((-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1))).coeff (3 * n + 1) =
      ∑ j ∈ (Finset.range r).filter (fun j ↦ 3 ∣ j + 1),
        ((-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1))).coeff (3 * n + 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hjlt : j < r := Finset.mem_range.mp hj
    have hndvd : ¬ 3 ∣ j + 1 := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hj, hd⟩)
    rw [hneg_pow, PowerSeries.coeff_X_pow]
    have hsq_le : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjlt hjlt
    have hmod : ((j + 1) * (j + 1)) % 3 = 1 := by
      have hm : (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2 := by omega
      rcases hm with hm | hm
      · rw [Nat.mul_mod, hm]
      · rw [Nat.mul_mod, hm]
    have hne : 3 * n + 1 ≠ 3 * (r * r + r) + 1 - (j + 1) * (j + 1) := by omega
    rw [ite_eq_right hne, mul_zero]
  rw [hsum_filter]
  have himg : (Finset.range r).filter (fun j ↦ 3 ∣ j + 1) =
      (Finset.range (r / 3)).image (fun m ↦ 3 * m + 2) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjr, ⟨t, ht⟩⟩
      cases t with
      | zero => omega
      | succ m => exact ⟨m, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨by omega, ⟨m + 1, by omega⟩⟩
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmlt : m < r / 3 := Finset.mem_range.mp hm
  have h3m_le : 3 * (m + 1) ≤ r := by omega
  have hsq_le : 3 * (m + 1) * (m + 1) ≤ r * r + r := by nlinarith
  rw [hneg_pow, hneg_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have hsign : (-1 : R) ^ (r + (3 * m + 2) + 1) = (-1 : R) ^ (r + m + 1) := by
    have hadd : r + (3 * m + 2) + 1 = (r + m + 1) + 2 * (m + 1) := by ring
    rw [hadd, pow_add, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow, mul_one]
  have hexp : 3 * (r * r + r) + 1 - (3 * m + 2 + 1) * (3 * m + 2 + 1) =
      3 * (r * r + r - 3 * (m + 1) * (m + 1)) + 1 := by
    have h9 : (3 * m + 2 + 1) * (3 * m + 2 + 1) = 3 * (3 * (m + 1) * (m + 1)) := by ring
    omega
  rw [hsign, hexp]
  congr 1
  congr 1
  exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma ramanujanPsi_mul_phi6_eq_hecke_S :
    ramanujanPsi R * phi6 R =
      psSum fun a ↦ (-1 : R⟦X⟧) ^ a *
        ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) * heckeSPoly (X : R⟦X⟧) a := by
  rw [ramanujanPsi_mul_phi6_eq_hecke R]
  have h1 : psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
      (heckeCPoly (X : R⟦X⟧) r - if r = 0 then 0 else X ^ (2 * r - 1) * heckeCPoly X (r - 1))) =
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) * heckeCPoly (X : R⟦X⟧) r) -
      psSum (fun r ↦ (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly X (r - 1))) := by
    rw [← psSum_sub]
    refine psSum_congr fun r ↦ ?_
    ring
  rw [h1]
  have hord2 : ∀ r d, d < r →
      ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly (X : R⟦X⟧) (r - 1))).coeff d = 0 := by
    intro r d hd
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (r * r) *
        (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly (X : R⟦X⟧) (r - 1)) =
        ((-1 : R⟦X⟧) ^ r * (if r = 0 then 0 else (X : R⟦X⟧) ^ (2 * r - 1) * heckeCPoly X (r - 1))) *
        X ^ (r * r) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [psSum_succ hord2]
  simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel]
  rw [← psSum_sub]
  refine psSum_congr fun a ↦ ?_
  unfold heckeCPoly
  have hexp1 : a * a + a * (a + 1) = 2 * a * a + a := by ring
  have hexp2 : (a + 1) * (a + 1) + (2 * (a + 1) - 1) + a * (a + 1) = 2 * a * a + 5 * a + 2 := by
    have : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
    rw [this]; ring
  calc (-1 : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (a * a) * (X ^ (a * (a + 1)) * heckeSPoly X a) -
        (-1 : R⟦X⟧) ^ (a + 1) * X ^ ((a + 1) * (a + 1)) *
          (X ^ (2 * (a + 1) - 1) * (X ^ (a * (a + 1)) * heckeSPoly X a))
      = (-1 : R⟦X⟧) ^ a * (X ^ (a * a) * X ^ (a * (a + 1))) * heckeSPoly X a +
        (-1 : R⟦X⟧) ^ a * (X ^ ((a + 1) * (a + 1)) * X ^ (2 * (a + 1) - 1) * X ^ (a * (a + 1))) *
          heckeSPoly X a := by rw [pow_succ]; ring
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, hexp1, hexp2]; ring

/-- **3-Dissection Vanishing of `ψ(q) ψ₆(q)`** over any commutative ring `R`:
all coefficients of `q^{3n+2}` in `ψ(q) ψ₆(q)` vanish identically. -/
theorem dissect_three_two_ramanujanPsi_mul_psi6 :
    dissect 3 2 (ramanujanPsi R * psi6 R) = 0 := by
  rw [ramanujanPsi_mul_psi6_eq_hecke R]
  have hneg_pow : ∀ (k : ℕ) (f : R⟦X⟧) (d : ℕ), ((-1 : R⟦X⟧) ^ k * f).coeff d = (-1 : R) ^ k * f.coeff d := by
    intro k f d
    have h1 : (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) := by rw [map_pow, map_neg, map_one]
    rw [h1, PowerSeries.coeff_C_mul]
  have htwo_mul : ∀ (f : R⟦X⟧) (d : ℕ), ((2 : R⟦X⟧) * f).coeff d = 2 * f.coeff d := by
    intro f d
    have h2 : (2 : R⟦X⟧) = PowerSeries.C (2 : R) := (map_ofNat (PowerSeries.C (R := R)) 2).symm
    rw [h2, PowerSeries.coeff_C_mul]
  ext n
  rw [coeff_dissect, map_zero, coeff_psSum, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [heckeSPoly_eq_sum, mul_add, mul_assoc ((-1 : R⟦X⟧) ^ r), ← pow_add,
    show 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 by ring, map_add, hneg_pow,
    PowerSeries.coeff_X_pow, ite_eq_right (by omega : 3 * n + 2 ≠ 3 * (r * r + r) + 1), mul_zero,
    zero_add]
  rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
      (2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
      2 * ∑ j ∈ Finset.range r,
        (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) by
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
        (2 * ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
        2 * (((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1)) *
          ∑ j ∈ Finset.range r, (-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
    have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
    have hpow : 2 * r * r + 3 * r + 1 + (r * r - (j + 1) * (j + 1)) =
        3 * (r * r + r) + 1 - (j + 1) * (j + 1) := by
      have : 2 * r * r + 3 * r + 1 + r * r = 3 * (r * r + r) + 1 := by ring
      omega
    calc (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) *
          ((-1 : R⟦X⟧) ^ (j + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1)))
        = ((-1 : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ (j + 1)) *
            ((X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * (X : R⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) := by ring
      _ = (-1 : R⟦X⟧) ^ (r + j + 1) * (X : R⟦X⟧) ^ (3 * (r * r + r) + 1 - (j + 1) * (j + 1)) := by
            rw [← pow_add, ← pow_add, hpow, show r + (j + 1) = r + j + 1 by omega]]
  rw [htwo_mul, map_sum]
  convert mul_zero (2 : R)
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
  have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
  have hmod : ((j + 1) * (j + 1)) % 3 = 0 ∨ ((j + 1) * (j + 1)) % 3 = 1 := by
    have hm : (j + 1) % 3 = 0 ∨ (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · left; rw [Nat.mul_mod, hm]
    · right; rw [Nat.mul_mod, hm]
    · right; rw [Nat.mul_mod, hm]
  rw [hneg_pow, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- **Exact `q^{3n+1}` 3-Dissection Identity for `ψ(q) ψ₆(q)`** over any commutative ring `R`:
$$q \cdot \operatorname{dissect}_{3,1}\bigl(\psi(q)\,\psi_6(q)\bigr)
  = q\,\psi(q^3)\,\phi_6(q^3) - \psi(q^3)\,\psi_6(q^3).$$
Proved purely algebraically by grouping `r = 3a, 3a+1, 3a+2` in the Hecke double sums of `ψ₆` and `φ₆`. -/
theorem X_mul_dissect_three_one_ramanujanPsi_mul_psi6 :
    (X : R⟦X⟧) * dissect 3 1 (ramanujanPsi R * psi6 R) =
      X * (ramanujanPsi R * phi6 R).expand 3 (by decide) -
        (ramanujanPsi R * psi6 R).expand 3 (by decide) := by
  let T : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r
  let U : ℕ → R⟦X⟧ := fun a ↦
    (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
      heckeSPoly (X : R⟦X⟧) a
  have hT_ord : ∀ r d, d < r → (T r).coeff d = 0 := by
    intro r d hd
    dsimp only [T]
    rw [show (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * r * r + 3 * r + 1) * heckeSPoly (X : R⟦X⟧) r =
        ((-1 : R⟦X⟧) ^ r * heckeSPoly (X : R⟦X⟧) r) * X ^ (2 * r * r + 3 * r + 1) by ring]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hU_ord : ∀ a d, d < a → (U a).coeff d = 0 := by
    intro a d hd
    dsimp only [U]
    have hre : (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
          heckeSPoly (X : R⟦X⟧) a =
        ((-1 : R⟦X⟧) ^ a * (1 + X ^ (4 * a + 2)) * heckeSPoly (X : R⟦X⟧) a) *
          X ^ (2 * a * a + a) := by
      have hexp : (X : R⟦X⟧) ^ (2 * a * a + 5 * a + 2) = X ^ (4 * a + 2) * X ^ (2 * a * a + a) := by
        rw [← pow_add]; congr 1; ring
      rw [hexp]; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hgroup : ∀ a : ℕ,
      (X : R⟦X⟧) * (dissect 3 1 (T (3 * a)) + dissect 3 1 (T (3 * a + 1)) +
        dissect 3 1 (T (3 * a + 2))) =
      X * (U a).expand 3 (by decide) - (T a).expand 3 (by decide) := by
    intro a
    dsimp only [T, U]
    rw [dissect_three_one_heckePsi6Term R (3 * a),
      dissect_three_one_heckePsi6Term R (3 * a + 1),
      dissect_three_one_heckePsi6Term R (3 * a + 2)]
    have hd0 : (3 * a) / 3 = a := by omega
    have hd1 : (3 * a + 1) / 3 = a := by omega
    have hd2 : (3 * a + 2) / 3 = a := by omega
    have hs0 : (-1 : R⟦X⟧) ^ (3 * a) = (-1 : R⟦X⟧) ^ a := by
      rw [show 3 * a = a + 2 * a by ring, pow_add, pow_mul, show (-1 : R⟦X⟧) ^ 2 = 1 by ring,
        one_pow, mul_one]
    have hs1 : (-1 : R⟦X⟧) ^ (3 * a + 1) = -(-1 : R⟦X⟧) ^ a := by
      rw [pow_succ, hs0]; ring
    have hs2 : (-1 : R⟦X⟧) ^ (3 * a + 2) = (-1 : R⟦X⟧) ^ a := by
      rw [pow_succ, hs1]; ring
    rw [hd0, hd1, hd2, hs0, hs1, hs2]
    have hRHS_expand :
        (X : R⟦X⟧) * (((-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) -
          (((-1 : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (2 * a * a + 3 * a + 1) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
        (-1 : R⟦X⟧) ^ a * (X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + a)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + a) - 3 * (m + 1) * (m + 1))) +
          X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2) - 3 * (m + 1) * (m + 1))) -
          ((X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1) - 3 * (m + 1) * (m + 1)))) := by
      have hterm_exp : ∀ (E : ℕ),
          (((X : R⟦X⟧) ^ E * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
            (X : R⟦X⟧) ^ (3 * (E + a * a)) +
              2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
                (X : R⟦X⟧) ^ (3 * (E + a * a) - 3 * (m + 1) * (m + 1)) := by
        intro E
        rw [heckeSPoly_eq_sum, mul_add, ← pow_add, map_add, map_pow, PowerSeries.expand_X,
          ← pow_mul]
        congr 1
        rw [show (X : R⟦X⟧) ^ E * (2 * ∑ m ∈ Finset.range a,
              (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (a * a - (m + 1) * (m + 1))) =
            2 * ∑ m ∈ Finset.range a,
              (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (E + a * a - (m + 1) * (m + 1)) by
          rw [show (X : R⟦X⟧) ^ E * (2 * ∑ m ∈ Finset.range a,
                (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (a * a - (m + 1) * (m + 1))) =
              2 * ((X : R⟦X⟧) ^ E * ∑ m ∈ Finset.range a,
                (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ (a * a - (m + 1) * (m + 1))) by ring]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hle : m + 1 ≤ a := Finset.mem_range.mp hm
          have hsq : (m + 1) * (m + 1) ≤ a * a := Nat.mul_le_mul hle hle
          rw [mul_left_comm, ← pow_add, show E + (a * a - (m + 1) * (m + 1)) =
            E + a * a - (m + 1) * (m + 1) by omega]]
        rw [map_mul, map_ofNat, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hle : m + 1 ≤ a := Finset.mem_range.mp hm
        have hsq : (m + 1) * (m + 1) ≤ a * a := Nat.mul_le_mul hle hle
        rw [map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
          show 3 * (E + a * a - (m + 1) * (m + 1)) =
            3 * (E + a * a) - 3 * (m + 1) * (m + 1) by
              have : 3 * (m + 1) * (m + 1) = 3 * ((m + 1) * (m + 1)) := by ring
              omega]
      have hL1 : (((-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
          (-1 : R⟦X⟧) ^ a * (((X : R⟦X⟧) ^ (2 * a * a + a) * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide) +
            ((X : R⟦X⟧) ^ (2 * a * a + 5 * a + 2) * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) := by
        rw [show (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (2 * a * a + a) + X ^ (2 * a * a + 5 * a + 2)) *
              heckeSPoly (X : R⟦X⟧) a =
            (-1 : R⟦X⟧) ^ a * ((X ^ (2 * a * a + a) * heckeSPoly X a) +
              (X ^ (2 * a * a + 5 * a + 2) * heckeSPoly X a)) by ring,
          map_mul, map_pow, map_neg, map_one, map_add]
      have hL2 : (((-1 : R⟦X⟧) ^ a * (X : R⟦X⟧) ^ (2 * a * a + 3 * a + 1) *
            heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) =
          (-1 : R⟦X⟧) ^ a * (((X : R⟦X⟧) ^ (2 * a * a + 3 * a + 1) * heckeSPoly (X : R⟦X⟧) a).expand 3 (by decide)) := by
        rw [mul_assoc, map_mul, map_pow, map_neg, map_one]
      rw [hL1, hL2, hterm_exp (2 * a * a + a), hterm_exp (2 * a * a + 5 * a + 2),
        hterm_exp (2 * a * a + 3 * a + 1)]
      have he1 : 2 * a * a + a + a * a = 3 * a * a + a := by ring
      have he2 : 2 * a * a + 5 * a + 2 + a * a = 3 * a * a + 5 * a + 2 := by ring
      have he3 : 2 * a * a + 3 * a + 1 + a * a = 3 * a * a + 3 * a + 1 := by ring
      rw [he1, he2, he3]
      ring
    rw [hRHS_expand]
    have h0_eq : 3 * a * (3 * a) + 3 * a = 3 * (3 * a * a + a) := by ring
    have h1_eq : (3 * a + 1) * (3 * a + 1) + (3 * a + 1) + 1 = 3 * (3 * a * a + 3 * a + 1) := by ring
    have h2_eq : (3 * a + 2) * (3 * a + 2) + (3 * a + 2) = 3 * (3 * a * a + 5 * a + 2) := by ring
    have hmid_X : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1)) +
        2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
          (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) =
        (X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1)) +
          2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
            (X : R⟦X⟧) ^ (3 * (3 * a * a + 3 * a + 1) - 3 * (m + 1) * (m + 1)) := by
      rw [mul_add, ← pow_succ', h1_eq]
      congr 1
      rw [show (X : R⟦X⟧) * (2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
            (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) =
          2 * ((X : R⟦X⟧) * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
            (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) by ring]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m + 1 ≤ a := Finset.mem_range.mp hm
      have hsq : 3 * (m + 1) * (m + 1) ≤ (3 * a + 1) * (3 * a + 1) + (3 * a + 1) := by nlinarith
      rw [mul_left_comm, ← pow_succ']
      congr 2; omega
    rw [h0_eq, h2_eq]
    calc (X : R⟦X⟧) * ((-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (3 * (3 * a * a + a)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + a) - 3 * (m + 1) * (m + 1))) +
          -(-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1))) +
          (-1 : R⟦X⟧) ^ a * ((X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2) - 3 * (m + 1) * (m + 1))))
        = (-1 : R⟦X⟧) ^ a * (X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + a)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + a) - 3 * (m + 1) * (m + 1))) +
          X * ((X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ (3 * (3 * a * a + 5 * a + 2) - 3 * (m + 1) * (m + 1))) -
          X * ((X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1)) +
            2 * ∑ m ∈ Finset.range a, (-1 : R⟦X⟧) ^ (m + 1) *
              (X : R⟦X⟧) ^ ((3 * a + 1) * (3 * a + 1) + (3 * a + 1) - 3 * (m + 1) * (m + 1)))) := by ring
      _ = _ := by rw [hmid_X]
  have hsum3 : ∀ (M : ℕ) (f : ℕ → R⟦X⟧),
      ∑ r ∈ Finset.range (3 * M), f r =
        ∑ a ∈ Finset.range M, (f (3 * a) + f (3 * a + 1) + f (3 * a + 2)) := by
    intro M f
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring
  ext d
  set M := d + 1
  have hLHS : ((X : R⟦X⟧) * dissect 3 1 (ramanujanPsi R * psi6 R)).coeff d =
      ((X : R⟦X⟧) * ∑ a ∈ Finset.range M,
        (dissect 3 1 (T (3 * a)) + dissect 3 1 (T (3 * a + 1)) + dissect 3 1 (T (3 * a + 2)))).coeff d := by
    rw [← hsum3 M (fun r ↦ dissect 3 1 (T r)), ← dissect_sum, ramanujanPsi_mul_psi6_eq_hecke R]
    cases d with
    | zero => simp
    | succ d' =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_dissect, coeff_dissect]
      have hN : 3 * d' + 1 < 3 * (d' + 1 + 1) := by omega
      exact coeff_psSum_eq_sum hT_ord hN
  have hRHS : ((X : R⟦X⟧) * (ramanujanPsi R * phi6 R).expand 3 (by decide) -
      (ramanujanPsi R * psi6 R).expand 3 (by decide)).coeff d =
      (∑ a ∈ Finset.range M, ((X : R⟦X⟧) * (U a).expand 3 (by decide) - (T a).expand 3 (by decide))).coeff d := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, ← map_sum, map_sub, map_sub]
    congr 1
    · rw [ramanujanPsi_mul_phi6_eq_hecke_S R]
      cases d with
      | zero => simp
      | succ d' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        by_cases h3 : 3 ∣ d'
        · obtain ⟨k, rfl⟩ := h3
          rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
          exact coeff_psSum_eq_sum hU_ord (by omega)
        · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
            PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    · rw [ramanujanPsi_mul_psi6_eq_hecke R]
      by_cases h3 : 3 ∣ d
      · obtain ⟨k, rfl⟩ := h3
        rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
        exact coeff_psSum_eq_sum hT_ord (by omega)
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3,
          PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
  rw [hLHS, hRHS, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ hgroup a

theorem expand_expand_eq {R : Type*} [CommRing R] (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (f : R⟦X⟧) :
    (f.expand m hm).expand n hn = f.expand (m * n) (mul_ne_zero hm hn) := by
  ext d
  by_cases hmn : m * n ∣ d
  · obtain ⟨k, rfl⟩ := hmn
    rw [PowerSeries.coeff_expand_mul, show m * n * k = n * (m * k) by ring,
      PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (m * n) (mul_ne_zero hm hn) f hmn]
    by_cases hn' : n ∣ d
    · obtain ⟨t, rfl⟩ := hn'
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_of_not_dvd m hm f]
      intro ⟨k, hk⟩
      exact hmn ⟨k, by rw [hk]; ring⟩
    · exact PowerSeries.coeff_expand_of_not_dvd n hn _ hn'

/-- **Complete Algebraic Reduction of `LN_p013_mt6_05`** over any commutative ring `R`:
using the 3-dissection of `ψ(q)` (`ramanujanPsi_dissect_three`) and the Hecke-sum 3-dissection of
`ψ(q) ψ₆(q)` (`dissect_three_two_ramanujanPsi_mul_psi6`, `X_mul_dissect_three_one_ramanujanPsi_mul_psi6`),
`LN_p013_mt6_05` is equivalent to the single `q^{3n}` Hecke-theta identity
`dissect 3 0 (ψ(q)) · dissect 3 1 (ψ(q) ψ₆(q)) - ψ(q³) · dissect 3 0 (ψ(q) ψ₆(q)) = ψ(q) · f(-q²)²`. -/
theorem LN_p013_mt6_05_iff_hecke_d0 :
    LN_p013_mt6_05_statement R ↔
      dissect 3 0 (ramanujanPsi R) * dissect 3 1 (ramanujanPsi R * psi6 R) -
        (ramanujanPsi R).expand 3 (by decide) * dissect 3 0 (ramanujanPsi R * psi6 R) =
      ramanujanPsi R * ((eulerProd R).expand 2 (by decide)) ^ 2 := by
  have hpsi_cc : (ramanujanPsi R).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ramanujanPsi]
    exact ite_eq_left ⟨0, rfl⟩
  have hpsi9_cc : ((ramanujanPsi R).expand 9 (by decide)).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, hpsi_cc]
  have hden_cc : (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)).constantCoeff = 1 := by
    rw [map_mul, hpsi_cc, hpsi9_cc, mul_one]
  have hpsi_split : ramanujanPsi R =
      (dissect 3 0 (ramanujanPsi R)).expand 3 (by decide) +
        X * (ramanujanPsi R).expand 9 (by decide) := ramanujanPsi_dissect_three R
  have hprod_split : ramanujanPsi R * psi6 R =
      (dissect 3 0 (ramanujanPsi R * psi6 R)).expand 3 (by decide) +
        X * (dissect 3 1 (ramanujanPsi R * psi6 R)).expand 3 (by decide) := by
    have hsum := sum_dissect_expand (m := 3) (by decide) (ramanujanPsi R * psi6 R)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      dissect_three_two_ramanujanPsi_mul_psi6 R, map_zero, mul_zero, add_zero, pow_zero, one_mul,
      pow_one] at hsum
    exact hsum
  have hd1_exp : (X : R⟦X⟧) ^ 3 * (dissect 3 1 (ramanujanPsi R * psi6 R)).expand 3 (by decide) =
      X ^ 3 * ((ramanujanPsi R).expand 9 (by decide) * (phi6 R).expand 9 (by decide)) -
        (ramanujanPsi R).expand 9 (by decide) * (psi6 R).expand 9 (by decide) := by
    have hex := congrArg (PowerSeries.expand 3 (by decide))
      (X_mul_dissect_three_one_ramanujanPsi_mul_psi6 R)
    simp only [map_mul, map_sub, PowerSeries.expand_X, expand_expand_eq] at hex
    exact hex
  have hLHS_id : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
      (X ^ 3 * (phi6 R).expand 9 (by decide) - X ^ 3 * psi6 R - (psi6 R).expand 9 (by decide)) =
      X ^ 3 * ((dissect 3 0 (ramanujanPsi R) * dissect 3 1 (ramanujanPsi R * psi6 R) -
        (ramanujanPsi R).expand 3 (by decide) * dissect 3 0 (ramanujanPsi R * psi6 R)).expand 3
          (by decide)) := by
    have hre : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
        (X ^ 3 * (phi6 R).expand 9 (by decide) - X ^ 3 * psi6 R - (psi6 R).expand 9 (by decide)) =
        ramanujanPsi R * (X ^ 3 * ((ramanujanPsi R).expand 9 (by decide) * (phi6 R).expand 9 (by decide)) -
          (ramanujanPsi R).expand 9 (by decide) * (psi6 R).expand 9 (by decide)) -
        X ^ 3 * (ramanujanPsi R).expand 9 (by decide) * (ramanujanPsi R * psi6 R) := by ring
    rw [hre, ← hd1_exp]
    conv_lhs => arg 2; arg 2; rw [hprod_split]
    conv_lhs => arg 1; arg 1; rw [hpsi_split]
    simp only [map_sub, map_mul, expand_expand_eq]
    ring
  have hRHS_id : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
      (X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2 *
        PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1)) =
      X ^ 3 * ((ramanujanPsi R * ((eulerProd R).expand 2 (by decide)) ^ 2).expand 3 (by decide)) := by
    have hcancel : ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
        PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1 = 1 :=
      mul_invOfUnit_of_eq_one hden_cc
    calc _ = (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) *
              PowerSeries.invOfUnit (ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide)) 1) *
              (X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) *
                ((eulerProd R).expand 6 (by decide)) ^ 2)) := by ring
      _ = X ^ 3 * ((ramanujanPsi R).expand 3 (by decide) * ((eulerProd R).expand 6 (by decide)) ^ 2) := by
            rw [hcancel, one_mul]
      _ = _ := by
            simp only [map_mul, map_pow, expand_expand_eq]
  unfold LN_p013_mt6_05_statement
  constructor
  · intro h
    have hm := congrArg (fun f ↦ ramanujanPsi R * (ramanujanPsi R).expand 9 (by decide) * f) h
    rw [hLHS_id, hRHS_id] at hm
    have h3 := X_pow_mul_left_cancel hm
    ext n
    have hn := congrArg (PowerSeries.coeff (3 * n)) h3
    simpa only [PowerSeries.coeff_expand_mul] using hn
  · intro h
    apply (isUnit_of_constantCoeff_eq_one hden_cc).mul_left_cancel
    rw [hLHS_id, hRHS_id, h]

/-- **Theta Product Prefactor Identity for `LN_p013_mt6_01` and `LN_p013_mt6_02`**:
`(-q; q²)²_∞ · φ(-q) · ψ(q²) = (q²; q²)²_∞`. -/
theorem ramanujanChi_sq_mul_negSubst_ramanujanPhi_mul_psi_expand_two :
    ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R) * (ramanujanPsi R).expand 2 (by decide) =
      ((eulerProd R).expand 2 (by decide)) ^ 2 := by
  have h1 := ramanujanChi_mul_eulerProd_eq_phiNeg_expand_two R
  have h2 := negSubst_ramanujanPhi_eq_prod R
  have h3 := ramanujanPsi_mul_qPochhammerInf R
  have hpsi2 : (ramanujanPsi R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) =
      eulerProdPow R 4 := by
    have hex := congrArg (PowerSeries.expand 2 (by decide)) h3
    have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    unfold eulerProdPow at hex ⊢
    rw [map_mul, expand_qPochhammerInf' 2 (by decide) hq2,
      expand_qPochhammerInf' 2 (by decide) hq2] at hex
    simpa [map_pow, ← pow_mul, mul_comm] using hex
  have he2 : (eulerProd R).expand 2 (by decide) = eulerProdPow R 2 := by
    rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 2 (by decide) PowerSeries.constantCoeff_X]
    simp
  have hsplit2 : eulerProdPow R 2 = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 := by
    have hex := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_split_even_odd R)
    have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    rw [map_mul, he2] at hex
    unfold eulerProdPow at hex ⊢
    rw [expand_qPochhammerInf' 2 (by decide) hq2,
      expand_qPochhammerInf' 2 (by decide) hq2] at hex
    simpa [map_pow, ← pow_mul] using hex
  have hunit : IsUnit (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))
  apply hunit.mul_right_cancel
  rw [he2]
  have hchi_sq : ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
    have hne : ramanujanChi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
      rw [← ramanujanChi_mul_negSubst R, negSubst_ramanujanChi R]
    calc ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R)
        = (ramanujanChi R * qPochhammerInf (X : R⟦X⟧) (X ^ 2)) *
            (ramanujanChi R * eulerProd R) := by rw [h2]; ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
            rw [hne, h1]
  have hphi2 : (negSubst R (ramanujanPhi R)).expand 2 (by decide) =
      eulerProdPow R 2 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have hex := congrArg (PowerSeries.expand 2 (by decide)) h2
    have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
    rw [map_mul, he2, expand_qPochhammerInf' 2 (by decide) hq2] at hex
    simpa [map_pow, ← pow_mul] using hex
  calc ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R) * (ramanujanPsi R).expand 2 (by decide) *
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)
      = (ramanujanChi R ^ 2 * negSubst R (ramanujanPhi R)) *
          ((ramanujanPsi R).expand 2 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4)) := by ring
    _ = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (eulerProdPow R 2 *
          qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4))) * eulerProdPow R 4 := by
            rw [hchi_sq, hphi2, hpsi2]
    _ = eulerProdPow R 2 * (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4) *
          qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by ring
    _ = eulerProdPow R 2 ^ 2 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
            rw [← hsplit2]; ring

end HeckeDissections

/-! ### Appell–Lerch Representations of `φ₆(q)` and `ψ₆(q)` (Lost Notebook p. 4) -/

section AppellLerchSixthOrder

/-- Generalized pentagonal exponent `k(3k + 1)/2` on `ℤ`. -/
def pentInt (k : ℤ) : ℤ := k * (3 * k + 1) / 2

private lemma two_mul_pentInt (k : ℤ) : 2 * pentInt k = k * (3 * k + 1) := by
  unfold pentInt
  have hev : 2 ∣ k * (3 * k + 1) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  exact Int.mul_ediv_cancel' hev

private lemma pentInt_nonneg (k : ℤ) : 0 ≤ pentInt k := by
  have h := two_mul_pentInt k
  rcases le_or_gt 0 k with hk | hk
  · nlinarith
  · have : k ≤ -1 := by omega
    nlinarith

private lemma natAbs_le_pentInt (k : ℤ) : (k.natAbs : ℤ) ≤ pentInt k := by
  have h := two_mul_pentInt k
  rcases le_or_gt 0 k with hk | hk
  · have ha : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [ha]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [pentInt]
    · have : 1 ≤ k := by omega
      nlinarith
  · have ha : (k.natAbs : ℤ) = -k := by omega
    have : k ≤ -1 := by omega
    rw [ha]; nlinarith

private lemma two_mul_hecke121ExpL' (d u s : ℤ) :
    2 * hecke121ExpL d u s = 3 * d * d - d + u * u + u - 2 * (3 * d + 1) * s := by
  unfold hecke121ExpL
  have hev : 2 ∣ (3 * d * d - d + u * u + u) := by
    have h1 : 2 ∣ (d * d - d) := by
      rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k - k, by ring⟩
      · exact ⟨2 * k * k + k, by ring⟩
    have h2 : 2 ∣ (u * u + u) := by
      rcases Int.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k + k, by ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by ring⟩
    have h3 : 3 * d * d - d + u * u + u = 2 * (d * d) + (d * d - d) + (u * u + u) := by ring
    rw [h3]
    exact dvd_add (dvd_add (dvd_mul_right 2 _) h1) h2
  have hdiv := Int.mul_ediv_cancel' hev
  linarith

private lemma two_mul_hecke121ExpR' (d u s : ℤ) :
    2 * hecke121ExpR d u s = d * d - d + u * u + u + 2 * u * d - 2 * (3 * d + 1) * s := by
  unfold hecke121ExpR
  have hev : 2 ∣ (d * d - d + u * u + u) := by
    have h1 : 2 ∣ (d * d - d) := by
      rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k - k, by ring⟩
      · exact ⟨2 * k * k + k, by ring⟩
    have h2 : 2 ∣ (u * u + u) := by
      rcases Int.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k * k + k, by ring⟩
      · exact ⟨2 * k * k + 3 * k + 1, by ring⟩
    rw [add_assoc]
    exact dvd_add h1 h2
  have hdiv := Int.mul_ediv_cancel' hev
  linarith

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by
  have huS : (PowerSeries.map φ u).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hu, map_one]
  apply (isUnit_of_constantCoeff_eq_one huS).mul_left_cancel
  rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one huS]

private lemma two_mul_triInt_z (k : ℤ) : 2 * (triInt k : ℤ) = k * (k + 1) := by
  unfold triInt
  have hev : 2 ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hdiv := Int.mul_ediv_cancel' hev
  have hnn : 0 ≤ k * (k + 1) / 2 := by
    rcases le_or_gt 0 k with hk | hk
    · nlinarith
    · have hk' : k ≤ -1 := by omega
      nlinarith
  omega

private lemma triInt_abs (k : ℤ) : (k.natAbs : ℤ) ≤ (triInt k : ℤ) + 1 := by
  have := two_mul_triInt_z k
  rcases le_or_gt 0 k with hk | hk
  · have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [this]; nlinarith
  · have : (k.natAbs : ℤ) = -k := by omega
    have hk' : k ≤ -1 := by omega
    rw [this]; nlinarith

private lemma psi_bilat_coeff (N x : ℕ) (hx : x ≤ N) :
    2 * (ramanujanPsi ℤ).coeff x =
      ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        if triInt k = x then (1 : ℤ) else 0 := by
  classical
  rw [coeff_ramanujanPsi]
  have hsplit : Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ) =
      (Finset.range (N + 3)).image (fun t : ℕ ↦ (t : ℤ)) ∪
        (Finset.range (N + 2)).image (fun t : ℕ ↦ -((t + 1 : ℕ) : ℤ)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : 0 ≤ k
      · left; exact ⟨k.toNat, by omega, by omega⟩
      · right; exact ⟨(-k - 1).toNat, by omega, by omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (N + 3)).image (fun t : ℕ ↦ (t : ℤ)))
      ((Finset.range (N + 2)).image (fun t : ℕ ↦ -((t + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    rcases h1 with ⟨t1, _, rfl⟩; rcases h2 with ⟨t2, _, h⟩; omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hpos_s : ∑ t ∈ Finset.range (N + 3),
      (if triInt (t : ℤ) = x then (1 : ℤ) else 0) =
      if ∃ k, triNat k = x then 1 else 0 := by
    have htri_nat : ∀ t : ℕ, triInt (t : ℤ) = triNat t := by
      intro t; have h1 := two_mul_triInt_z (t : ℤ); have h2 := two_mul_triNat t
      have h2z : (2 * (triNat t : ℤ)) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast h2
      omega
    simp_rw [htri_nat]
    by_cases he : ∃ k, triNat k = x
    · obtain ⟨k, rfl⟩ := he
      rw [ite_eq_left ⟨k, rfl⟩, Finset.sum_eq_single k]
      · simp
      · intro t _ hne
        rw [ite_eq_right]; intro heq
        have h1 := two_mul_triNat t; have h2 := two_mul_triNat k
        exact hne (by nlinarith)
      · intro hnot
        have h2 := two_mul_triNat k
        exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [ite_eq_right]; intro ht; exact he ⟨t, ht⟩
  have hneg_s : ∑ t ∈ Finset.range (N + 2),
      (if triInt (-((t + 1 : ℕ) : ℤ)) = x then (1 : ℤ) else 0) =
      if ∃ k, triNat k = x then 1 else 0 := by
    have htri_neg : ∀ t : ℕ, triInt (-((t + 1 : ℕ) : ℤ)) = triNat t := by
      intro t; have h1 := two_mul_triInt_z (-((t + 1 : ℕ) : ℤ)); have h2 := two_mul_triNat t
      have h2z : (2 * (triNat t : ℤ)) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast h2
      have : (-((t + 1 : ℕ) : ℤ)) * (-((t + 1 : ℕ) : ℤ) + 1) = (t : ℤ) * ((t : ℤ) + 1) := by
        push_cast; ring
      omega
    simp_rw [htri_neg]
    by_cases he : ∃ k, triNat k = x
    · obtain ⟨k, rfl⟩ := he
      rw [ite_eq_left ⟨k, rfl⟩, Finset.sum_eq_single k]
      · simp
      · intro t _ hne
        rw [ite_eq_right]; intro heq
        have h1 := two_mul_triNat t; have h2 := two_mul_triNat k
        exact hne (by nlinarith)
      · intro hnot
        have h2 := two_mul_triNat k
        exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [ite_eq_right]; intro ht; exact he ⟨t, ht⟩
  rw [hpos_s, hneg_s]; ring

private lemma psi_even_coeff (N : ℕ) :
    (ramanujanPsi ℤ).coeff N =
      ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        if k % 2 = 0 ∧ triInt k = N then (1 : ℤ) else 0 := by
  rw [coeff_ramanujanPsi]
  have htri_nat : ∀ t : ℕ, triInt (t : ℤ) = triNat t := by
    intro t; have h1 := two_mul_triInt_z (t : ℤ); have h2 := two_mul_triNat t
    have h2z : (2 * (triNat t : ℤ)) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast h2
    omega
  have htri_neg : ∀ t : ℕ, triInt (-((t + 1 : ℕ) : ℤ)) = triNat t := by
    intro t; have h1 := two_mul_triInt_z (-((t + 1 : ℕ) : ℤ)); have h2 := two_mul_triNat t
    have h2z : (2 * (triNat t : ℤ)) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast h2
    have : (-((t + 1 : ℕ) : ℤ)) * (-((t + 1 : ℕ) : ℤ) + 1) = (t : ℤ) * ((t : ℤ) + 1) := by
      push_cast; ring
    omega
  by_cases he : ∃ t, triNat t = N
  · obtain ⟨t, rfl⟩ := he
    rw [ite_eq_left ⟨t, rfl⟩]
    have ht_le : t ≤ triNat t + 1 := by have := two_mul_triNat t; nlinarith
    set k0 : ℤ := if t % 2 = 0 then (t : ℤ) else -((t + 1 : ℕ) : ℤ)
    have hk0_mem : k0 ∈ Finset.Icc (-(triNat t + 2 : ℤ)) (triNat t + 2 : ℤ) := by
      rw [Finset.mem_Icc]; dsimp only [k0]; split_ifs <;> omega
    have hk0_ev : k0 % 2 = 0 := by dsimp only [k0]; split_ifs <;> omega
    have hk0_tri : triInt k0 = triNat t := by
      dsimp only [k0]; split_ifs
      · exact htri_nat t
      · exact htri_neg t
    symm
    rw [Finset.sum_eq_single k0]
    · exact ite_eq_left ⟨hk0_ev, hk0_tri⟩
    · intro k _ hne
      rw [ite_eq_right]; rintro ⟨hkev, hktri⟩
      have h1 := two_mul_triInt_z k; have h2 := two_mul_triNat t
      have h2z : (2 * (triNat t : ℤ)) = (t : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast h2
      have hsq : (2 * k + 1) ^ 2 = (2 * (t : ℤ) + 1) ^ 2 := by nlinarith
      have hcases : 2 * k + 1 = 2 * (t : ℤ) + 1 ∨ 2 * k + 1 = -(2 * (t : ℤ) + 1) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hcases with hpos | hneg
      · have hk_eq : k = (t : ℤ) := by omega
        have ht_ev : t % 2 = 0 := by omega
        exact hne (by dsimp only [k0]; rw [ite_eq_left ht_ev, hk_eq])
      · have hk_eq : k = -((t + 1 : ℕ) : ℤ) := by omega
        have ht_odd : t % 2 ≠ 0 := by omega
        exact hne (by dsimp only [k0]; rw [ite_eq_right ht_odd, hk_eq])
    · intro hnot; exact absurd hk0_mem hnot
  · rw [ite_eq_right he]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]; rintro ⟨_, hktri⟩
    by_cases hk : 0 ≤ k
    · exact he ⟨k.toNat, by rw [← htri_nat k.toNat, Int.toNat_of_nonneg hk]; exact hktri⟩
    · exact he ⟨(-k - 1).toNat, by
        rw [← htri_neg (-k - 1).toNat, show -(((-k - 1).toNat + 1 : ℕ) : ℤ) = k by omega]; exact hktri⟩

/-- Bilateral theta series `∑_{k ∈ ℤ} q^{k(3k+1)/2}`. -/
noncomputable def fTheta12Series (R : Type*) [CommRing R] : R⟦X⟧ :=
  psBilateralSum fun k : ℤ ↦ (X : R⟦X⟧) ^ (pentInt k).toNat

private lemma coeff_fTheta12Series_eq_Icc (R : Type*) [CommRing R] (N : ℕ) {K : ℕ} (hK : N < K) :
    (fTheta12Series R).coeff N =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), if (pentInt k).toNat = N then (1 : R) else 0 := by
  unfold fTheta12Series
  have hord : ∀ (m : ℤ) (d : ℕ), d < m.natAbs →
      ((X : R⟦X⟧) ^ (pentInt m).toNat).coeff d = 0 := by
    intro m d hd
    have hle := natAbs_le_pentInt m
    have hnn := pentInt_nonneg m
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
  rw [coeff_psBilateralSum_eq_Icc hord hK, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  congr 1; exact propext ⟨Eq.symm, Eq.symm⟩

private lemma qPochhammerInf_neg_mul {R : Type*} [CommRing R] {a q : R⟦X⟧}
    (hq : q.constantCoeff = 0) :
    qPochhammerInf (-a) q * qPochhammerInf a q = qPochhammerInf (a ^ 2) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  ext d
  have hfin : ∀ n : ℕ, qPochhammer (-a) q n * qPochhammer a q n = qPochhammer (a ^ 2) (q ^ 2) n := by
    intro n
    unfold qPochhammer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
  rw [coeff_mul_eq_of_forall_coeff_eq
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega : s < d + 1)).symm)
        (fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega : s < d + 1)).symm),
      hfin (d + 1), coeff_qPochhammer_eq_coeff_qPochhammerInf hq2 (Nat.lt_succ_self d)]

private lemma eulerProd_eq_mod_three_prod (R : Type*) [CommRing R] :
    eulerProd R = qPochhammerInf (X : R⟦X⟧) (X ^ 3) *
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 3) * eulerProdPow R 3 := by
  have hfin : ∀ n : ℕ, qPochhammer (X : R⟦X⟧) X (3 * n) =
      qPochhammer (X : R⟦X⟧) (X ^ 3) n * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 3) n *
        qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 3) n := by
    intro n
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring,
        qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, ih,
        qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
      have h1 : (X : R⟦X⟧) * X ^ (3 * n) = X * (X ^ 3) ^ n := by rw [← pow_mul]
      have h2 : (X : R⟦X⟧) * X ^ (3 * n + 1) = X ^ 2 * (X ^ 3) ^ n := by
        rw [← pow_mul, ← pow_succ', ← pow_add, show 2 + 3 * n = 3 * n + 1 + 1 by ring]
      have h3 : (X : R⟦X⟧) * X ^ (3 * n + 1 + 1) = X ^ 3 * (X ^ 3) ^ n := by
        rw [← pow_mul, ← pow_succ', ← pow_add, show 3 + 3 * n = 3 * n + 1 + 1 + 1 by ring]
      rw [h1, h2, h3]; ring
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX3 : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  ext d
  rw [eulerProd, ← coeff_qPochhammer_eq_coeff_qPochhammerInf hX (by omega : d < 3 * (d + 1)),
    hfin (d + 1)]
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun s hs ↦ coeff_mul_eq_of_forall_coeff_eq
      (fun t ht ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hX3 (by omega))
      (fun t ht ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hX3 (by omega)))
    (fun s hs ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hX3 (by omega))

private lemma eulerProd_eq_jtpPowSeries_three_one (R : Type*) [CommRing R] :
    eulerProd R = jtpPowSeries R 3 1 := by
  rw [eulerProd_eq_mod_three_prod R, ← jacobi_triple_product_pow R (k := 3) (r := 1) (by decide) (by decide)]
  simp only [show 3 - 1 = 2 by decide, pow_one]
  ring

private lemma fTheta_X_X_sq_mul_eulerProd :
    fTheta (X : ℤ⟦X⟧) (X ^ 2) * eulerProd ℤ =
      (eulerProd ℤ).expand 2 (by decide) * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) := by
    have hX3 : ((X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
    have hL : fTheta (X : ℤ⟦X⟧) (X ^ 2) * eulerProd ℤ =
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 6) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 6) *
          eulerProdPow ℤ 3 ^ 2 := by
      rw [eulerProd_eq_mod_three_prod ℤ]
      unfold fTheta eulerProdPow
      have hmul1 : qPochhammerInf (-(X : ℤ⟦X⟧)) (X ^ 3) * qPochhammerInf (X : ℤ⟦X⟧) (X ^ 3) =
          qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 6) := by
        have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧)) (q := X ^ 3) hX3
        rw [← pow_mul] at h
        exact h
      have hmul2 : qPochhammerInf (-((X : ℤ⟦X⟧) ^ 2)) (X ^ 3) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 3) =
          qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 6) := by
        have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 2) (q := X ^ 3) hX3
        rw [← pow_mul, ← pow_mul] at h
        exact h
      have hmul3 : (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 := by ring
      rw [hmul3]
      calc qPochhammerInf (-X) (X ^ 3) * qPochhammerInf (-(X ^ 2)) (X ^ 3) * qPochhammerInf (X ^ 3) (X ^ 3) *
            (qPochhammerInf X (X ^ 3) * qPochhammerInf (X ^ 2) (X ^ 3) * qPochhammerInf (X ^ 3) (X ^ 3))
          = (qPochhammerInf (-X) (X ^ 3) * qPochhammerInf X (X ^ 3)) *
              (qPochhammerInf (-(X ^ 2)) (X ^ 3) * qPochhammerInf (X ^ 2) (X ^ 3)) *
              qPochhammerInf (X ^ 3) (X ^ 3) ^ 2 := by ring
        _ = _ := by rw [hmul1, hmul2]
    have hphi_sq : negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 = eulerProd ℤ ^ 2 := by
      have h1 := negSubst_ramanujanPhi_eq_prod ℤ
      have h2 := eulerProd_split_even_odd ℤ
      calc negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2
          = eulerProd ℤ * (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 2) * eulerProdPow ℤ 2) := by rw [h1]; ring
        _ = eulerProd ℤ ^ 2 := by rw [← h2]; ring
    have hphi_exp3 : (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6 =
        eulerProdPow ℤ 3 ^ 2 := by
      have hex := congrArg (PowerSeries.expand 3 (by decide)) hphi_sq
      have hX2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
      have hX : (X : ℤ⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
      rw [map_mul, map_pow] at hex
      have he1 : (eulerProd ℤ).expand 3 (by decide) = eulerProdPow ℤ 3 := by
        rw [eulerProd, eulerProdPow, expand_qPochhammerInf' 3 (by decide) hX]; simp
      have he2 : (eulerProdPow ℤ 2).expand 3 (by decide) = eulerProdPow ℤ 6 := by
        unfold eulerProdPow
        rw [expand_qPochhammerInf' 3 (by decide) hX2, map_pow, PowerSeries.expand_X, ← pow_mul]
      rw [he1, he2] at hex; exact hex
    have heul2 : (eulerProd ℤ).expand 2 (by decide) =
        qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 6) * qPochhammerInf ((X : ℤ⟦X⟧) ^ 4) (X ^ 6) *
          eulerProdPow ℤ 6 := by
      have hex := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_eq_mod_three_prod ℤ)
      unfold eulerProdPow at hex ⊢
      rw [map_mul, map_mul, expand_qPochhammerInf' 2 (by decide) hX3,
        expand_qPochhammerInf' 2 (by decide) hX3,
        expand_qPochhammerInf' 2 (by decide) hX3] at hex
      simp only [map_pow, PowerSeries.expand_X, ← pow_mul] at hex
      exact hex
    have hunit : IsUnit (eulerProdPow ℤ 6) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp))
    apply hunit.mul_right_cancel
    rw [hL, heul2]
    calc qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 6) * qPochhammerInf (X ^ 4) (X ^ 6) *
          eulerProdPow ℤ 3 ^ 2 * eulerProdPow ℤ 6
        = qPochhammerInf ((X : ℤ⟦X⟧) ^ 2) (X ^ 6) * qPochhammerInf (X ^ 4) (X ^ 6) *
            eulerProdPow ℤ 6 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) * eulerProdPow ℤ 6) := by
            rw [hphi_exp3]; ring
      _ = _ := by ring
private lemma fTheta12Series_mul_eulerProd :
    fTheta12Series ℤ * eulerProd ℤ =
      (eulerProd ℤ).expand 2 (by decide) * (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) := by
    rw [eulerProd_eq_jtpPowSeries_three_one ℤ]
    have hjtp_coeff : ∀ (d K : ℕ), d < K →
        (jtpPowSeries ℤ 3 1).coeff d =
          ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            if (pentInt k).toNat = d then (k.negOnePow : ℤ) else 0 := by
      intro d K hK
      have hbilat := jtpPowSeries_eq_psBilateralSum ℤ (k := 3) (r := 1) (by decide) (by decide)
      have hexp : ∀ k : ℤ, jtpPowExp 3 1 k = (pentInt k).toNat := by
        intro k
        have h1 := jtpPowExp_cast (k := 3) (r := 1) (by decide) (by decide) k
        have h2 := two_mul_pentInt k
        have h3 := pentInt_nonneg k
        have h4 := two_mul_triInt_z k
        have hlin : 3 * (triInt k : ℤ) - k = pentInt k := by nlinarith
        omega
      have hord : ∀ (m : ℤ) (j : ℕ), j < m.natAbs →
          ((m.negOnePow : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ jtpPowExp 3 1 m).coeff j = 0 := by
        intro m j hj
        rw [hexp m]
        have hle := natAbs_le_pentInt m
        have hnn := pentInt_nonneg m
        have hcast : (m.negOnePow : ℤ⟦X⟧) = PowerSeries.C (m.negOnePow : ℤ) :=
          (map_intCast (PowerSeries.C (R := ℤ)) (m.negOnePow : ℤ)).symm
        rw [hcast, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]
      rw [hbilat, coeff_psBilateralSum_eq_Icc hord hK, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcast : (k.negOnePow : ℤ⟦X⟧) = PowerSeries.C (k.negOnePow : ℤ) :=
        (map_intCast (PowerSeries.C (R := ℤ)) (k.negOnePow : ℤ)).symm
      rw [hcast, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hexp k]
      by_cases h : (pentInt k).toNat = d
      · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    have hphi_coeff : ∀ (d K : ℕ), d < K →
        (negSubst ℤ (ramanujanPhi ℤ)).coeff d =
          ∑ b ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            if b.natAbs * b.natAbs = d then (b.negOnePow : ℤ) else 0 := by
      intro d K hK
      have hbilat := ramanujanPhi_eq_psBilateralSum ℤ
      have hord : ∀ (b : ℤ) (j : ℕ), j < b.natAbs →
          ((X : ℤ⟦X⟧) ^ (b.natAbs * b.natAbs)).coeff j = 0 := by
        intro b j hj
        rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]
      rw [coeff_negSubst, hbilat, coeff_psBilateralSum_eq_Icc hord hK, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [PowerSeries.coeff_X_pow]
      by_cases h : b.natAbs * b.natAbs = d
      · rw [ite_eq_left h.symm, ite_eq_left h, mul_one, ← h]
        have hs : (-1 : ℤ) ^ (b.natAbs * b.natAbs) = (b.negOnePow : ℤ) := by
          rw [← Int.coe_negOnePow_natCast]
          rcases Int.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hev1 : Even (((m + m).natAbs * (m + m).natAbs : ℕ) : ℤ) := by
              have h2 : 2 ∣ (m + m).natAbs := by omega
              obtain ⟨t, ht⟩ := h2
              exact ⟨2 * (t : ℤ) * (t : ℤ), by rw [ht]; push_cast; ring⟩
            rw [Int.negOnePow_even _ hev1, Int.negOnePow_even _ ⟨m, rfl⟩]
          · have hodd1 : Odd (((2 * m + 1).natAbs * (2 * m + 1).natAbs : ℕ) : ℤ) := by
              have h2 : (2 * m + 1).natAbs % 2 = 1 := by omega
              have hmod : ((2 * m + 1).natAbs * (2 * m + 1).natAbs) % 2 = 1 := by
                rw [Nat.mul_mod, h2]
              exact Int.odd_iff.mpr (by omega)
            rw [Int.negOnePow_odd _ hodd1, Int.negOnePow_odd _ ⟨m, rfl⟩]
        exact hs
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    ext N
    set K := 2 * N + 4
    have hLHS : (fTheta12Series ℤ * jtpPowSeries ℤ 3 1).coeff N =
        ∑ p ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ),
          if (pentInt p.1).toNat + (pentInt p.2).toNat = N then (p.2.negOnePow : ℤ) else 0 := by
      rw [PowerSeries.coeff_mul, Finset.sum_product]
      trans ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
          ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              (if (pentInt m).toNat = x.1 then (1 : ℤ) else 0) *
                (if (pentInt k).toNat = x.2 then (k.negOnePow : ℤ) else 0)
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : x.1 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_right x.1 x.2
        have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
        rw [coeff_fTheta12Series_eq_Icc ℤ x.1 (K := K) (by omega), hjtp_coeff x.2 K (by omega),
          Finset.sum_mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : (pentInt m).toNat + (pentInt k).toNat = N
        · rw [ite_eq_left h]
          rw [Finset.sum_eq_single ((pentInt m).toNat, (pentInt k).toNat)]
          · simp
          · intro x _ hne
            have : ¬ ((pentInt m).toNat = x.1 ∧ (pentInt k).toNat = x.2) := by
              rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
            split_ifs <;> simp_all
          · intro hnot
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hnot
        · rw [ite_eq_right h]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          split_ifs with h1 h2
          · exact absurd (by omega) h
          · simp
          · simp
          · simp
    have hRHS : ((jtpPowSeries ℤ 3 1).expand 2 (by decide) *
          (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).coeff N =
        ∑ p ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ) ×ˢ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
          if 2 * (pentInt p.1).toNat + 3 * (p.2.natAbs * p.2.natAbs) = N then
            (p.1.negOnePow : ℤ) * (p.2.negOnePow : ℤ) else 0 := by
      rw [PowerSeries.coeff_mul, Finset.sum_product]
      trans ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
          ∑ a ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
            ∑ b ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
              (if 2 * (pentInt a).toNat = x.1 then (a.negOnePow : ℤ) else 0) *
                (if 3 * (b.natAbs * b.natAbs) = x.2 then (b.negOnePow : ℤ) else 0)
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : x.1 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_right x.1 x.2
        have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
        have h1 : ((jtpPowSeries ℤ 3 1).expand 2 (by decide)).coeff x.1 =
            ∑ a ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
              if 2 * (pentInt a).toNat = x.1 then (a.negOnePow : ℤ) else 0 := by
          by_cases h2 : 2 ∣ x.1
          · obtain ⟨t, ht⟩ := h2
            rw [ht, PowerSeries.coeff_expand_mul, hjtp_coeff t (N + 2) (by omega)]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          · rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ h2]
            symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
            rw [ite_eq_right (fun h ↦ h2 ⟨_, h.symm⟩)]
        have h2 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide)).coeff x.2 =
            ∑ b ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
              if 3 * (b.natAbs * b.natAbs) = x.2 then (b.negOnePow : ℤ) else 0 := by
          by_cases h3 : 3 ∣ x.2
          · obtain ⟨t, ht⟩ := h3
            rw [ht, PowerSeries.coeff_expand_mul, hphi_coeff t (N + 2) (by omega)]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
            symm; refine Finset.sum_eq_zero fun b _ ↦ ?_
            rw [ite_eq_right (fun h ↦ h3 ⟨_, h.symm⟩)]
        rw [h1, h2, Finset.sum_mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases h : 2 * (pentInt a).toNat + 3 * (b.natAbs * b.natAbs) = N
        · rw [ite_eq_left h]
          rw [Finset.sum_eq_single (2 * (pentInt a).toNat, 3 * (b.natAbs * b.natAbs))]
          · simp
          · intro x _ hne
            split_ifs with h1 h2
            · exact absurd (Prod.ext h1.symm h2.symm) hne
            · simp
            · simp
            · simp
          · intro hnot
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hnot
        · rw [ite_eq_right h]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          split_ifs with h1 h2
          · exact absurd (by omega) h
          · simp
          · simp
          · simp
    rw [hLHS, hRHS]
    -- Split LHS into even (p.1 + p.2) and odd (p.1 + p.2):
    let S := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ (p.1 + p.2) % 2 = 0)]
    have hodd_zero : ∑ p ∈ S.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
        (if (pentInt p.1).toNat + (pentInt p.2).toNat = N then (p.2.negOnePow : ℤ) else 0) = 0 := by
      have hneg : (∑ p ∈ S.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
          (if (pentInt p.1).toNat + (pentInt p.2).toNat = N then (p.2.negOnePow : ℤ) else 0)) =
          -(∑ p ∈ S.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
          (if (pentInt p.1).toNat + (pentInt p.2).toNat = N then (p.2.negOnePow : ℤ) else 0)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
          omega
        · intro p1 _ p2 _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
          omega
        · intro p hp
          simp only [Finset.mem_filter] at hp
          have hsign : (p.2.negOnePow : ℤ) = -(p.1.negOnePow : ℤ) := by
            rcases Int.even_or_odd p.1 with h1 | h1 <;> rcases Int.even_or_odd p.2 with h2 | h2
            · rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
            · rw [Int.negOnePow_even _ h1, Int.negOnePow_odd _ h2]; simp
            · rw [Int.negOnePow_odd _ h1, Int.negOnePow_even _ h2]; simp
            · rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
          rw [add_comm (pentInt p.2).toNat, hsign]
          split_ifs <;> ring
      omega
    rw [hodd_zero, add_zero]
    -- Bijection on even sum: (a, b) ↦ (a + b, a - b)!
    have heven_eq :
        ∑ p ∈ S.filter (fun p ↦ (p.1 + p.2) % 2 = 0),
          (if (pentInt p.1).toNat + (pentInt p.2).toNat = N then (p.2.negOnePow : ℤ) else 0) =
        ∑ p ∈ (Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ) ×ˢ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ)).filter
            (fun p ↦ 2 * (pentInt p.1).toNat + 3 * (p.2.natAbs * p.2.natAbs) = N),
          ((p.1.negOnePow : ℤ) * (p.2.negOnePow : ℤ)) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ ↦ (p.1 + p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hp ⊢
        have hpa := two_mul_pentInt p.1
        have hpa_nn := pentInt_nonneg p.1
        have hp1 := two_mul_pentInt (p.1 + p.2)
        have hp2 := two_mul_pentInt (p.1 - p.2)
        have hp1_nn := pentInt_nonneg (p.1 + p.2)
        have hp2_nn := pentInt_nonneg (p.1 - p.2)
        have hsq : ((p.2.natAbs * p.2.natAbs : ℕ) : ℤ) = p.2 * p.2 := Int.natAbs_mul_self
        have hsum_pent : pentInt (p.1 + p.2) + pentInt (p.1 - p.2) =
            2 * pentInt p.1 + 3 * (p.2 * p.2) := by
          have : (p.1 + p.2) * (3 * (p.1 + p.2) + 1) + (p.1 - p.2) * (3 * (p.1 - p.2) + 1) =
              2 * (p.1 * (3 * p.1 + 1)) + 6 * (p.2 * p.2) := by ring
          linarith
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
      · intro p1 _ p2 _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S] at hq
        obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hev⟩, hsum⟩ := hq
        set a := (q.1 + q.2) / 2
        set b := (q.1 - q.2) / 2
        have hq1 : a + b = q.1 := by omega
        have hq2 : a - b = q.2 := by omega
        have hpa := two_mul_pentInt a
        have hpa_nn := pentInt_nonneg a
        have hp1 := two_mul_pentInt q.1
        have hp2 := two_mul_pentInt q.2
        have hp1_nn := pentInt_nonneg q.1
        have hp2_nn := pentInt_nonneg q.2
        have hsq : ((b.natAbs * b.natAbs : ℕ) : ℤ) = b * b := Int.natAbs_mul_self
        have hsum_pent : pentInt q.1 + pentInt q.2 = 2 * pentInt a + 3 * (b * b) := by
          have : (a + b) * (3 * (a + b) + 1) + (a - b) * (3 * (a - b) + 1) =
              2 * (a * (3 * a + 1)) + 6 * (b * b) := by ring
          rw [hq1, hq2] at this; linarith
        have ha_le := natAbs_le_pentInt a
        have hb_le : (b.natAbs : ℤ) ≤ b * b := by
          rw [← hsq]; exact_mod_cast Nat.le_mul_self b.natAbs
        refine ⟨(a, b), ?_, Prod.ext hq1 hq2⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · intro p _
        rw [Int.negOnePow_sub, Units.val_mul]
    rw [heven_eq, Finset.sum_filter]

/-- **Theta Series Expansion of `f(q, q²)`** over any commutative ring `R`:
$$f(q, q^2) = (-q; q^3)_\infty (-q^2; q^3)_\infty (q^3; q^3)_\infty = \sum_{k \in \mathbb{Z}} q^{k(3k+1)/2}.$$ -/
theorem fTheta_X_X_sq_eq_bilat (R : Type*) [CommRing R] :
    fTheta (X : R⟦X⟧) (X ^ 2) = fTheta12Series R := by
  suffices hZ : fTheta (X : ℤ⟦X⟧) (X ^ 2) = fTheta12Series ℤ by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hL : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) =
        fTheta (X : R⟦X⟧) (X ^ 2) := by
      unfold fTheta
      simp [map_mul, map_neg, map_pow, map_qPochhammerInf]
    have hR : PowerSeries.map (Int.castRingHom R) (fTheta12Series ℤ) = fTheta12Series R := by
      unfold fTheta12Series
      rw [map_psBilateralSum]
      refine psBilateralSum_congr fun k ↦ by simp
    rw [hL, hR] at h
    exact h
  have hunit : IsUnit (eulerProd ℤ) :=
    isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammerInf_eq_one PowerSeries.constantCoeff_X)
  exact hunit.mul_right_cancel (fTheta_X_X_sq_mul_eulerProd.trans fTheta12Series_mul_eulerProd.symm)

/-- Rewrite `(heckeSlicePS ℤ E d).coeff M` as a sum over the two nonnegative quadrants
`(a, b) ∈ ℕ × ℕ` corresponding to `u = 2a + b ≥ 0, s = a` and `u = -(2a + b + 3) ≤ -3, s = -(a + 1)`. -/
private lemma coeff_heckeSlicePS_eq_quadrants (E : ℤ → ℤ → ℤ) (d : ℤ) (M : ℕ) :
    (heckeSlicePS ℤ E d).coeff M =
      (∑ a ∈ Finset.range (2 * M + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * M + 3 * d.natAbs + 7 - 2 * a),
          (-1 : ℤ) ^ b *
            if (E (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = M then 1 else 0) +
      (∑ a ∈ Finset.range (2 * M + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * M + 3 * d.natAbs + 6 - 2 * (a + 1)),
          (-1 : ℤ) ^ b *
            if (E (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat = M
              then 1 else 0) := by
  set B : ℕ := 2 * M + 3 * d.natAbs + 6
  unfold heckeSlicePS
  rw [PowerSeries.coeff_mk]
  have hsplit : Finset.Icc (-(B : ℤ)) (B : ℤ) =
      (Finset.range (B + 1)).image (fun u : ℕ ↦ (u : ℤ)) ∪
        ((Finset.range (B - 2)).image (fun t : ℕ ↦ -((t + 3 : ℕ) : ℤ)) ∪ {-1, -2}) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hu0 : 0 ≤ u
      · left; exact ⟨u.toNat, by omega, by omega⟩
      · right
        by_cases hu3 : u ≤ -3
        · left; exact ⟨(-u - 3).toNat, by omega, by omega⟩
        · right; omega
    · rintro (⟨n, hn, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl) <;> omega
  have hdisj1 : Disjoint ((Finset.range (B + 1)).image (fun u : ℕ ↦ (u : ℤ)))
      ((Finset.range (B - 2)).image (fun t : ℕ ↦ -((t + 3 : ℕ) : ℤ)) ∪ {-1, -2}) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hu1 hu2
    rcases hu1 with ⟨n, _, rfl⟩
    rcases hu2 with ⟨t, _, ht⟩ | h1 | h2 <;> omega
  have hdisj2 : Disjoint ((Finset.range (B - 2)).image (fun t : ℕ ↦ -((t + 3 : ℕ) : ℤ)))
      ({-1, -2} : Finset ℤ) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with ⟨t, _, rfl⟩
    rcases hu2 with h1 | h2 <;> omega
  have hmid_zero : ∑ u ∈ ({-1, -2} : Finset ℤ),
      ((u.negOnePow : ℤ⟦X⟧) * heckeConeSum ℤ (E u) u).coeff M = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [heckeConeSum]
  have hBcast : (2 * (M : ℤ) + 3 * (d.natAbs : ℤ) + 6) = (B : ℤ) := by
    dsimp only [B]; push_cast; ring
  rw [hBcast, hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hmid_zero, add_zero,
    Finset.sum_image (fun x _ y _ h ↦ by omega),
    Finset.sum_image (fun x _ y _ h ↦ by omega)]
  have hcast_mul : ∀ (z : ℤ) (f : ℤ⟦X⟧), ((z.negOnePow : ℤ⟦X⟧) * f).coeff M = (z.negOnePow : ℤ) * f.coeff M := by
    intro z f
    have h1 : (z.negOnePow : ℤ⟦X⟧) = PowerSeries.C (z.negOnePow : ℤ) :=
      (map_intCast (PowerSeries.C (R := ℤ)) (z.negOnePow : ℤ)).symm
    rw [h1, PowerSeries.coeff_C_mul]
  congr 1
  · -- Positive quadrant u = 2a + b
    have h1 : ∑ u ∈ Finset.range (B + 1),
        ((((u : ℤ).negOnePow : ℤ⟦X⟧) * heckeConeSum ℤ (E (u : ℤ)) (u : ℤ)).coeff M) =
        ∑ u ∈ Finset.range (B + 1), ∑ a ∈ Finset.range (u / 2 + 1),
          ((-1 : ℤ) ^ u * if (E (u : ℤ) (a : ℤ)).toNat = M then 1 else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hcast_mul, heckeConeSum, ite_eq_left (Int.natCast_nonneg u), Int.toNat_natCast,
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Int.coe_negOnePow_natCast, PowerSeries.coeff_X_pow]
      congr 1; congr 1; exact propext ⟨Eq.symm, Eq.symm⟩
    rw [h1]
    -- Re-index Σ_{u ≤ B} Σ_{a ≤ u/2} to Σ_{a ≤ B} Σ_{b ≤ B - 2a} via u = 2a + b
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - 2 * p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
      have h2 : p1.2 = p2.2 := congrArg Sigma.fst h
      have h1' : p1.1 - 2 * p1.2 = p2.1 - 2 * p2.2 := by
        simpa [h2] using congrArg Sigma.snd h
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨2 * q.1 + q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hu : p.1 = 2 * p.2 + (p.1 - 2 * p.2) := by omega
      have hsign : (-1 : ℤ) ^ p.1 = (-1 : ℤ) ^ (p.1 - 2 * p.2) := by
        conv_lhs => rw [hu]
        rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_mul]
      have hcast : (p.1 : ℤ) = 2 * (p.2 : ℤ) + ((p.1 - 2 * p.2 : ℕ) : ℤ) := by
        exact_mod_cast hu
      rw [hsign, hcast]
  · -- Negative quadrant u = -(t + 3) = -(2(a+1) + (b+1))
    have h2 : ∑ t ∈ Finset.range (B - 2),
        ((((-((t + 3 : ℕ) : ℤ)).negOnePow : ℤ⟦X⟧) *
          heckeConeSum ℤ (E (-((t + 3 : ℕ) : ℤ))) (-((t + 3 : ℕ) : ℤ))).coeff M) =
        ∑ t ∈ Finset.range (B - 2), ∑ a ∈ Finset.range (t / 2 + 1),
          ((-1 : ℤ) ^ t * if (E (-((t + 3 : ℕ) : ℤ)) (-((a + 1 : ℕ) : ℤ))).toNat = M then 1 else 0) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hcast_mul, heckeConeSum, ite_eq_right (by omega), ite_eq_left (by omega),
        map_neg, map_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      have hlen : (-(-((t + 3 : ℕ) : ℤ)) - 1).toNat / 2 = t / 2 + 1 := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Int.negOnePow_neg, Int.coe_negOnePow_natCast, PowerSeries.coeff_X_pow]
      have hs : -((-1 : ℤ) ^ (t + 3)) = (-1 : ℤ) ^ t := by
        rw [pow_add, show (-1 : ℤ) ^ 3 = -1 by ring]; ring
      rw [← neg_mul, hs]
      congr 1; congr 1; exact propext ⟨Eq.symm, Eq.symm⟩
    rw [h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - 2 * p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
      have h2' : p1.2 = p2.2 := congrArg Sigma.fst h
      have h1' : p1.1 - 2 * p1.2 = p2.1 - 2 * p2.2 := by
        simpa [h2'] using congrArg Sigma.snd h
      exact Sigma.ext (by omega) (heq_of_eq h2')
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨2 * q.1 + q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have ht : p.1 = 2 * p.2 + (p.1 - 2 * p.2) := by omega
      have hsign : (-1 : ℤ) ^ p.1 = (-1 : ℤ) ^ (p.1 - 2 * p.2) := by
        conv_lhs => rw [ht]
        rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_mul]
      have hcast : -((p.1 + 3 : ℕ) : ℤ) = -(2 * ((p.2 + 1 : ℕ) : ℤ) + ((p.1 - 2 * p.2 + 1 : ℕ) : ℤ)) := by
        omega
      rw [hsign, hcast]

private lemma invOfUnit_one_add_X_pow_coeff (R : Type*) [CommRing R] {p : ℕ} (hp : 0 < p) (d : ℕ) :
    (PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ p) 1).coeff d =
      if p ∣ d then (-1 : R) ^ (d / p) else 0 := by
  have hcc : (1 + (X : R⟦X⟧) ^ p).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.ne_of_gt hp)]
  have hmul := mul_invOfUnit_of_eq_one hcc
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hstep := congrArg (PowerSeries.coeff d) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at hstep
    by_cases hlt : d < p
    · rw [ite_eq_right (not_le.mpr hlt), add_zero] at hstep
      rw [hstep]
      cases d with
      | zero => simp
      | succ d' =>
        rw [ite_eq_right (Nat.succ_ne_zero d'), ite_eq_right]
        intro hdvd; have := Nat.le_of_dvd (Nat.succ_pos d') hdvd; omega
    · push Not at hlt
      rw [ite_eq_left hlt, ite_eq_right (by omega : d ≠ 0)] at hstep
      have heq : (PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ p) 1).coeff d =
          -(PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ p) 1).coeff (d - p) :=
        eq_neg_of_add_eq_zero_left hstep
      rw [heq, ih (d - p) (by omega)]
      have hiff : p ∣ d - p ↔ p ∣ d := by
        have hsub := Nat.sub_add_cancel hlt
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c + 1, by rw [← hsub, hc]; ring⟩
        · rintro ⟨c, hc⟩
          cases c with
          | zero => omega
          | succ c' =>
            have h1 : p * (c' + 1) = p * c' + p := by ring
            exact ⟨c', by omega⟩
      by_cases hd : p ∣ d
      · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
        have hdiv : d / p = (d - p) / p + 1 := by
          obtain ⟨c, rfl⟩ := hd
          cases c with
          | zero => omega
          | succ c' =>
            have h1 : p * (c' + 1) - p = p * c' := by
              have : p * (c' + 1) = p * c' + p := by ring
              omega
            rw [h1, Nat.mul_div_right (c' + 1) hp, Nat.mul_div_right c' hp]
        rw [hdiv, pow_succ]; ring
      · rw [ite_eq_right (fun h ↦ hd (hiff.mp h)), ite_eq_right hd, neg_zero]

private def hecke121E1 (a b : ℕ) : ℕ :=
  (a * (a + 1) + 4 * a * b + b * (b + 1)) / 2

private def hecke121E2 (a b : ℕ) : ℕ :=
  (a * (a + 1) + 4 * (a + 1) * (b + 1) + b * (b + 1)) / 2

private lemma two_mul_hecke121E1 (a b : ℕ) :
    2 * hecke121E1 a b = a * (a + 1) + 4 * a * b + b * (b + 1) := by
  unfold hecke121E1
  have h1 : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
  have h2 : 2 ∣ b * (b + 1) := (Nat.even_mul_succ_self b).two_dvd
  have h3 : 2 ∣ 4 * a * b := ⟨2 * a * b, by ring⟩
  exact Nat.mul_div_cancel' (dvd_add (dvd_add h1 h3) h2)

private lemma two_mul_hecke121E2 (a b : ℕ) :
    2 * hecke121E2 a b = a * (a + 1) + 4 * (a + 1) * (b + 1) + b * (b + 1) := by
  unfold hecke121E2
  have h1 : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
  have h2 : 2 ∣ b * (b + 1) := (Nat.even_mul_succ_self b).two_dvd
  have h3 : 2 ∣ 4 * (a + 1) * (b + 1) := ⟨2 * (a + 1) * (b + 1), by ring⟩
  exact Nat.mul_div_cancel' (dvd_add (dvd_add h1 h3) h2)

private lemma hecke121_quad_symm (M : ℕ) (E : ℕ → ℕ → ℕ) (hsym : ∀ a b, E a b = E b a)
    (hbound : ∀ a b, E a b = M → a + b ≤ M) :
    (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      (-1 : ℤ) ^ b * if E a b = M then 1 else 0) =
    ∑ r ∈ Finset.range (M + 1),
      (-1 : ℤ) ^ r * ((if E r r = M then 1 else 0) +
        2 * ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
          if E (r + j + 1) (r - (j + 1)) = M then 1 else 0) := by
      rw [← Finset.sum_product']
      let P := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
      rw [← Finset.sum_filter_add_sum_filter_not P (fun p ↦ (p.1 + p.2) % 2 = 0)]
      have hodd : ∑ p ∈ P.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
          ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0) = 0 := by
        have hneg : (∑ p ∈ P.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
            ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0)) =
            -(∑ p ∈ P.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 0),
            ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
          · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro p hp
            refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
          · intro p hp
            simp only [Finset.mem_filter] at hp
            have hsign : (-1 : ℤ) ^ p.2 = -((-1 : ℤ) ^ p.1) := by
              rcases Nat.even_or_odd p.1 with ⟨k1, h1⟩ | ⟨k1, h1⟩ <;>
                rcases Nat.even_or_odd p.2 with ⟨k2, h2⟩ | ⟨k2, h2⟩
              · omega
              · rw [h1, h2, show k1 + k1 = 2 * k1 by ring, pow_mul, pow_succ, pow_mul,
                  show (-1 : ℤ) ^ 2 = 1 by ring, one_pow]; ring
              · rw [h1, h2, show k2 + k2 = 2 * k2 by ring, pow_succ, pow_mul, pow_mul,
                  show (-1 : ℤ) ^ 2 = 1 by ring, one_pow]; ring
              · omega
            rw [hsym p.2 p.1, hsign]; ring
        omega
      rw [hodd, add_zero]
      -- Split even P into p.1 = p.2, p.1 > p.2, p.1 < p.2
      let Pe := P.filter (fun p ↦ (p.1 + p.2) % 2 = 0)
      rw [← Finset.sum_filter_add_sum_filter_not Pe (fun p ↦ p.1 = p.2)]
      rw [← Finset.sum_filter_add_sum_filter_not (Pe.filter (fun p ↦ ¬ p.1 = p.2)) (fun p ↦ p.2 < p.1)]
      have hdiag : ∑ p ∈ Pe.filter (fun p ↦ p.1 = p.2),
          ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0) =
          ∑ r ∈ Finset.range (M + 1), (-1 : ℤ) ^ r * if E r r = M then 1 else 0 := by
        symm
        refine Finset.sum_bij (fun r _ ↦ (r, r)) ?_ ?_ ?_ ?_
        · intro r hr
          dsimp only [Pe, P]
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr ⊢
          exact ⟨⟨⟨hr, hr⟩, by omega⟩, trivial⟩
        · intro r1 _ r2 _ h; exact congrArg Prod.fst h
        · intro p hp
          dsimp only [Pe, P] at hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact ⟨p.1, Finset.mem_range.mpr hp.1.1.1, Prod.ext rfl hp.2⟩
        · intro r _; rfl
      have hswap_lt : ∑ p ∈ (Pe.filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ ¬ p.2 < p.1),
          ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0) =
          ∑ p ∈ (Pe.filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ p.2 < p.1),
          ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0) := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Pe, P, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
        · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Pe, P, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
        · intro p hp
          simp only [Finset.mem_filter, Pe] at hp
          have hsign : (-1 : ℤ) ^ p.2 = (-1 : ℤ) ^ p.1 := by
            rcases Nat.even_or_odd p.1 with ⟨k1, h1⟩ | ⟨k1, h1⟩ <;>
              rcases Nat.even_or_odd p.2 with ⟨k2, h2⟩ | ⟨k2, h2⟩
            · rw [h1, h2, show k1 + k1 = 2 * k1 by ring, show k2 + k2 = 2 * k2 by ring,
                pow_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
            · omega
            · omega
            · rw [h1, h2, pow_succ, pow_succ, pow_mul, pow_mul,
                show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
          rw [hsym p.2 p.1, hsign]
      have hgt : ∑ p ∈ (Pe.filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ p.2 < p.1),
          ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0) =
          ∑ r ∈ Finset.range (M + 1),
            (-1 : ℤ) ^ r * ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
              if E (r + j + 1) (r - (j + 1)) = M then 1 else 0 := by
        -- Filter both sides by E = M so r = (p.1 + p.2)/2 ≤ M/2 ≤ M!
        have hL : ∑ p ∈ (Pe.filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ p.2 < p.1),
            ((-1 : ℤ) ^ p.2 * if E p.1 p.2 = M then 1 else 0) =
            ∑ p ∈ ((Pe.filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ p.2 < p.1)).filter (fun p ↦ E p.1 p.2 = M),
              (-1 : ℤ) ^ p.2 := by
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> ring
        have hR : ∑ r ∈ Finset.range (M + 1),
            (-1 : ℤ) ^ r * ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
              (if E (r + j + 1) (r - (j + 1)) = M then 1 else 0) =
            ∑ x ∈ ((Finset.range (M + 1)).sigma (fun r ↦ Finset.range r)).filter
                (fun x ↦ E (x.1 + x.2 + 1) (x.1 - (x.2 + 1)) = M),
              (-1 : ℤ) ^ (x.1 + x.2 + 1) := by
          have h1 : ∀ r, (-1 : ℤ) ^ r * ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
              (if E (r + j + 1) (r - (j + 1)) = M then 1 else 0) =
              ∑ j ∈ Finset.range r,
                if E (r + j + 1) (r - (j + 1)) = M then (-1 : ℤ) ^ (r + j + 1) else 0 := by
            intro r; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs
            · rw [mul_one, ← pow_add, show r + (j + 1) = r + j + 1 by omega]
            · simp
          simp_rw [h1]
          rw [Finset.sum_sigma', Finset.sum_filter]
        rw [hL, hR]
        refine Finset.sum_bij (fun p _ ↦ ⟨(p.1 + p.2) / 2, (p.1 - p.2) / 2 - 1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          dsimp only [Pe, P] at hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma] at hp ⊢
          have hle := hbound p.1 p.2 hp.2
          have hp1 : (p.1 + p.2) / 2 + ((p.1 - p.2) / 2 - 1) + 1 = p.1 := by omega
          have hp2 : (p.1 + p.2) / 2 - ((p.1 - p.2) / 2 - 1 + 1) = p.2 := by omega
          rw [hp1, hp2]
          exact ⟨⟨by omega, by omega⟩, hp.2⟩
        · intro p1 hp1 p2 hp2 h
          dsimp only [Pe, P] at hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
          have hf : (p1.1 + p1.2) / 2 = (p2.1 + p2.2) / 2 := congrArg Sigma.fst h
          have hs : (p1.1 - p1.2) / 2 - 1 = (p2.1 - p2.2) / 2 - 1 := by
            simpa [hf] using congrArg Sigma.snd h
          exact Prod.ext (by omega) (by omega)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
          have hle := hbound (x.1 + x.2 + 1) (x.1 - (x.2 + 1)) hx.2
          refine ⟨(x.1 + x.2 + 1, x.1 - (x.2 + 1)), ?_, ?_⟩
          · dsimp only [Pe, P]
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, hx.2⟩
          · exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
        · intro p hp
          dsimp only [Pe, P] at hp
          simp only [Finset.mem_filter] at hp
          have h1 : (p.1 + p.2) / 2 + ((p.1 - p.2) / 2 - 1) + 1 = p.1 := by omega
          rw [h1]
          rcases Nat.even_or_odd p.1 with ⟨k1, hk1⟩ | ⟨k1, hk1⟩ <;>
            rcases Nat.even_or_odd p.2 with ⟨k2, hk2⟩ | ⟨k2, hk2⟩
          · rw [hk1, hk2, show k1 + k1 = 2 * k1 by ring, show k2 + k2 = 2 * k2 by ring,
              pow_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
          · omega
          · omega
          · rw [hk1, hk2, pow_succ, pow_succ, pow_mul, pow_mul,
              show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
      rw [hdiag, hswap_lt, hgt, ← two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; ring

private lemma hecke121_phi6_coeff (M : ℕ) :
    (ramanujanPsi ℤ * phi6 ℤ).coeff M =
      (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ b * if hecke121E1 a b = M then 1 else 0) +
      (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ b * if hecke121E2 a b = M then 1 else 0) := by
      rw [hecke121_quad_symm M hecke121E1 (fun a b ↦ by unfold hecke121E1; congr 1; ring)
            (fun a b h ↦ by have := two_mul_hecke121E1 a b; nlinarith),
          hecke121_quad_symm M hecke121E2 (fun a b ↦ by unfold hecke121E2; congr 1; ring)
            (fun a b h ↦ by have := two_mul_hecke121E2 a b; nlinarith),
          ramanujanPsi_mul_phi6_eq_hecke_S ℤ, coeff_psSum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hneg_c : ∀ (k : ℕ) (f : ℤ⟦X⟧), ((-1 : ℤ⟦X⟧) ^ k * f).coeff M = (-1 : ℤ) ^ k * f.coeff M := by
        intro k f
        have h1 : (-1 : ℤ⟦X⟧) ^ k = PowerSeries.C ((-1 : ℤ) ^ k) := by rw [map_pow, map_neg, map_one]
        rw [h1, PowerSeries.coeff_C_mul]
      have htwo_c : ∀ (f : ℤ⟦X⟧), ((2 : ℤ⟦X⟧) * f).coeff M = 2 * f.coeff M := by
        intro f
        have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) := (map_ofNat (PowerSeries.C (R := ℤ)) 2).symm
        rw [h2, PowerSeries.coeff_C_mul]
      rw [mul_assoc, hneg_c, add_mul, map_add]
      have hterm_S : ∀ (base : ℕ),
          ((X : ℤ⟦X⟧) ^ base * heckeSPoly (X : ℤ⟦X⟧) r).coeff M =
            (if base + r * r = M then (1 : ℤ) else 0) +
              2 * ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
                if base + r * r - (j + 1) * (j + 1) = M then 1 else 0 := by
        intro base
        rw [heckeSPoly_eq_sum, mul_add, ← pow_add, map_add, PowerSeries.coeff_X_pow]
        congr 1
        · congr 1; exact propext ⟨Eq.symm, Eq.symm⟩
        · rw [show (X : ℤ⟦X⟧) ^ base * (2 * ∑ j ∈ Finset.range r,
                (-1 : ℤ⟦X⟧) ^ (j + 1) * (X : ℤ⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
              2 * ((X : ℤ⟦X⟧) ^ base * ∑ j ∈ Finset.range r,
                (-1 : ℤ⟦X⟧) ^ (j + 1) * (X : ℤ⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) by ring,
            htwo_c, Finset.mul_sum, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
          have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
          rw [mul_left_comm, hneg_c, ← pow_add, PowerSeries.coeff_X_pow,
            show base + (r * r - (j + 1) * (j + 1)) = base + r * r - (j + 1) * (j + 1) by omega]
          congr 1; congr 1; exact propext ⟨Eq.symm, Eq.symm⟩
      rw [hterm_S (2 * r * r + r), hterm_S (2 * r * r + 5 * r + 2)]
      have hE1_diag : hecke121E1 r r = 2 * r * r + r + r * r := by
        have := two_mul_hecke121E1 r r; nlinarith
      have hE2_diag : hecke121E2 r r = 2 * r * r + 5 * r + 2 + r * r := by
        have := two_mul_hecke121E2 r r; nlinarith
      have hE1_off : ∀ j ∈ Finset.range r,
          hecke121E1 (r + j + 1) (r - (j + 1)) = 2 * r * r + r + r * r - (j + 1) * (j + 1) := by
        intro j hj; have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
        have hsq : (j + 1) * (j + 1) ≤ 2 * r * r + r + r * r := by nlinarith
        have h := two_mul_hecke121E1 (r + j + 1) (r - (j + 1))
        have h2 : 2 * hecke121E1 (r + j + 1) (r - (j + 1)) =
            2 * (2 * r * r + r + r * r - (j + 1) * (j + 1)) := by
          rw [h]; zify [hjle, hsq]; ring
        omega
      have hE2_off : ∀ j ∈ Finset.range r,
          hecke121E2 (r + j + 1) (r - (j + 1)) = 2 * r * r + 5 * r + 2 + r * r - (j + 1) * (j + 1) := by
        intro j hj; have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
        have hsq : (j + 1) * (j + 1) ≤ 2 * r * r + 5 * r + 2 + r * r := by nlinarith
        have h := two_mul_hecke121E2 (r + j + 1) (r - (j + 1))
        have h2 : 2 * hecke121E2 (r + j + 1) (r - (j + 1)) =
            2 * (2 * r * r + 5 * r + 2 + r * r - (j + 1) * (j + 1)) := by
          rw [h]; zify [hjle, hsq]; ring
        omega
      have hs1 : ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
          (if hecke121E1 (r + j + 1) (r - (j + 1)) = M then 1 else 0) =
          ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
            if 2 * r * r + r + r * r - (j + 1) * (j + 1) = M then 1 else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hE1_off j hj]
      have hs2 : ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
          (if hecke121E2 (r + j + 1) (r - (j + 1)) = M then 1 else 0) =
          ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
            if 2 * r * r + 5 * r + 2 + r * r - (j + 1) * (j + 1) = M then 1 else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hE2_off j hj]
      rw [hE1_diag, hE2_diag, hs1, hs2]
      ring

private lemma hecke121ExpL_pos_ge0 (d : ℤ) (a b : ℕ) :
    0 ≤ hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ) := by
  have ht := two_mul_hecke121ExpL' d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)
  have hsq1 : 0 ≤ 3 * (d - (a : ℤ)) * (d - (a : ℤ)) - (d - (a : ℤ)) := by
    rcases le_or_gt (d - (a : ℤ)) 0 with h' | h'
    · nlinarith
    · have : 1 ≤ d - (a : ℤ) := by omega
      nlinarith
  have hsq2 : 0 ≤ (a : ℤ) * (a : ℤ) - (a : ℤ) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have : 1 ≤ (a : ℤ) := by omega
      nlinarith
  have halg : 3 * d * d - d + (2 * (a : ℤ) + (b : ℤ)) * (2 * (a : ℤ) + (b : ℤ)) +
        (2 * (a : ℤ) + (b : ℤ)) - 2 * (3 * d + 1) * (a : ℤ) =
      (3 * (d - (a : ℤ)) * (d - (a : ℤ)) - (d - (a : ℤ))) +
        ((a : ℤ) * (a : ℤ) - (a : ℤ)) +
        4 * (a : ℤ) * (b : ℤ) + (b : ℤ) * (b : ℤ) + (b : ℤ) := by ring
  nlinarith

private lemma hecke121ExpL_neg_ge0 (d : ℤ) (a b : ℕ) :
    0 ≤ hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ)) := by
  have ht := two_mul_hecke121ExpL' d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))
  have hsq1 : 0 ≤ 3 * (d + ((a + 1 : ℕ) : ℤ)) * (d + ((a + 1 : ℕ) : ℤ)) - (d + ((a + 1 : ℕ) : ℤ)) := by
    rcases le_or_gt (d + ((a + 1 : ℕ) : ℤ)) 0 with h' | h'
    · nlinarith
    · have : 1 ≤ d + ((a + 1 : ℕ) : ℤ) := by omega
      nlinarith
  have halg : 3 * d * d - d +
        (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) * (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) +
        (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) - 2 * (3 * d + 1) * (-((a + 1 : ℕ) : ℤ)) =
      (3 * (d + ((a + 1 : ℕ) : ℤ)) * (d + ((a + 1 : ℕ) : ℤ)) - (d + ((a + 1 : ℕ) : ℤ))) +
        ((a : ℤ) * (a : ℤ) + 4 * (a : ℤ) * (b : ℤ) + (b : ℤ) * (b : ℤ) + 7 * (a : ℤ) + 5 * (b : ℤ) + 6) := by
    push_cast; ring
  nlinarith

private lemma hecke121_y_eq_q_LHS_pos (N : ℕ) :
    (∑ d ∈ (Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
      ∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * a),
          (-1 : ℤ) ^ b *
            if (hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = ((N : ℤ) - d).toNat then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121E1 a b = N then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hExpL_pos : ∀ (d : ℤ) (a b : ℕ),
      hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ) + d =
        pentInt (d - (a : ℤ)) + (hecke121E1 a b : ℤ) := by
    intro d a b
    have h1 := two_mul_hecke121ExpL' d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)
    have h2 := two_mul_pentInt (d - (a : ℤ))
    have h3 : (2 * (hecke121E1 a b : ℤ)) =
        (a : ℤ) * ((a : ℤ) + 1) + 4 * (a : ℤ) * (b : ℤ) + (b : ℤ) * ((b : ℤ) + 1) := by
      exact_mod_cast two_mul_hecke121E1 a b
    linarith
  have h1 : ∀ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
      (∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * a),
          (-1 : ℤ) ^ b *
            if (hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = ((N : ℤ) - d).toNat then 1 else 0) =
      ∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * a),
          if (pentInt (d - (a : ℤ))).toNat + hecke121E1 a b = N then (-1 : ℤ) ^ b else 0 := by
    intro d hd
    have hdle : d ≤ (N : ℤ) := (Finset.mem_filter.mp hd).2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hEL := hExpL_pos d a b
    have hnn := pentInt_nonneg (d - (a : ℤ))
    have hge0 := hecke121ExpL_pos_ge0 d a b
    have hiff : (hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = ((N : ℤ) - d).toNat ↔
        (pentInt (d - (a : ℤ))).toNat + hecke121E1 a b = N := by omega
    by_cases hcond : (pentInt (d - (a : ℤ))).toNat + hecke121E1 a b = N
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]
    · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, mul_zero]
  rw [Finset.sum_congr rfl h1]
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have hR_filt :
      (∑ x ∈ ((Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).sigma fun k ↦
          Finset.range (N + 1)).sigma (fun ka ↦ Finset.range (N + 1)),
        (-1 : ℤ) ^ x.2 * if (pentInt x.1.1).toNat + hecke121E1 x.1.2 x.2 = N then 1 else 0) =
      ∑ x ∈ (((Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).sigma fun k ↦
          Finset.range (N + 1)).sigma (fun ka ↦ Finset.range (N + 1))).filter
          (fun x ↦ (pentInt x.1.1).toNat + hecke121E1 x.1.2 x.2 = N), (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
  rw [hR_filt]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨x.1.1 - (x.1.2 : ℤ), x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, hEq⟩ := hx
    have hpk := natAbs_le_pentInt (x.1.1 - (x.1.2 : ℤ))
    have hpk_nn := pentInt_nonneg (x.1.1 - (x.1.2 : ℤ))
    have hE1 := two_mul_hecke121E1 x.1.2 x.2
    exact ⟨⟨⟨⟨by omega, by omega⟩, by nlinarith⟩, by nlinarith⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : x1.1.1 - (x1.1.2 : ℤ) = x2.1.1 - (x2.1.2 : ℤ) := congrArg (fun z ↦ z.1.1) h
    have hd : x1.1.1 = x2.1.1 := by omega
    exact Sigma.ext (Sigma.ext hd (heq_of_eq h12)) (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hEq⟩ := hy
    set d : ℤ := y.1.1 + (y.1.2 : ℤ)
    have hpk := natAbs_le_pentInt y.1.1
    have hpk_nn := pentInt_nonneg y.1.1
    have hE1 := two_mul_hecke121E1 y.1.2 y.2
    have hEL := hExpL_pos d y.1.2 y.2
    have hge0 := hecke121ExpL_pos_ge0 d y.1.2 y.2
    have hd_sub : d - (y.1.2 : ℤ) = y.1.1 := by dsimp only [d]; omega
    rw [hd_sub] at hEL
    have h2a_b : 2 * y.1.2 + y.2 ≤ 2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 := by
      have hab : y.1.2 + y.2 ≤ hecke121E1 y.1.2 y.2 := by nlinarith
      have hNd : d ≤ (N : ℤ) := by omega
      omega
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      have hd_lo : -(D : ℤ) ≤ d := by dsimp only [D, d]; omega
      have hd_hi : d ≤ (D : ℤ) := by dsimp only [D, d]; omega
      have hd_leN : d ≤ (N : ℤ) := by omega
      exact ⟨⟨⟨⟨hd_lo, hd_hi⟩, hd_leN⟩, by omega⟩, ⟨by omega, by rw [hd_sub]; exact hEq⟩⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y_eq_q_LHS_neg (N : ℕ) :
    (∑ d ∈ (Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
      ∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 - 2 * (a + 1)),
          (-1 : ℤ) ^ b *
            if (hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat =
                ((N : ℤ) - d).toNat then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121E2 a b = N then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hExpL_neg : ∀ (d : ℤ) (a b : ℕ),
      hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ)) + d =
        pentInt (d + ((a + 1 : ℕ) : ℤ)) + (hecke121E2 a b : ℤ) := by
    intro d a b
    have h1 := two_mul_hecke121ExpL' d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))
    have h2 := two_mul_pentInt (d + ((a + 1 : ℕ) : ℤ))
    have h3 : (2 * (hecke121E2 a b : ℤ)) =
        (a : ℤ) * ((a : ℤ) + 1) + 4 * ((a : ℤ) + 1) * ((b : ℤ) + 1) + (b : ℤ) * ((b : ℤ) + 1) := by
      exact_mod_cast two_mul_hecke121E2 a b
    push_cast at h1 h2 ⊢
    linarith
  have h2 : ∀ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
      (∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 - 2 * (a + 1)),
          (-1 : ℤ) ^ b *
            if (hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat =
                ((N : ℤ) - d).toNat then 1 else 0) =
      ∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 - 2 * (a + 1)),
          if (pentInt (d + ((a + 1 : ℕ) : ℤ))).toNat + hecke121E2 a b = N then (-1 : ℤ) ^ b else 0 := by
    intro d hd
    have hdle : d ≤ (N : ℤ) := (Finset.mem_filter.mp hd).2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hEL := hExpL_neg d a b
    have hnn := pentInt_nonneg (d + ((a + 1 : ℕ) : ℤ))
    have hge0 := hecke121ExpL_neg_ge0 d a b
    have hiff : (hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat =
        ((N : ℤ) - d).toNat ↔ (pentInt (d + ((a + 1 : ℕ) : ℤ))).toNat + hecke121E2 a b = N := by omega
    by_cases hcond : (pentInt (d + ((a + 1 : ℕ) : ℤ))).toNat + hecke121E2 a b = N
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]
    · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, mul_zero]
  rw [Finset.sum_congr rfl h2]
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have hR_filt :
      (∑ x ∈ ((Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).sigma fun k ↦
          Finset.range (N + 1)).sigma (fun ka ↦ Finset.range (N + 1)),
        (-1 : ℤ) ^ x.2 * if (pentInt x.1.1).toNat + hecke121E2 x.1.2 x.2 = N then 1 else 0) =
      ∑ x ∈ (((Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).sigma fun k ↦
          Finset.range (N + 1)).sigma (fun ka ↦ Finset.range (N + 1))).filter
          (fun x ↦ (pentInt x.1.1).toNat + hecke121E2 x.1.2 x.2 = N), (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
  rw [hR_filt]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ), x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, hEq⟩ := hx
    have hpk := natAbs_le_pentInt (x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ))
    have hpk_nn := pentInt_nonneg (x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ))
    have hE2 := two_mul_hecke121E2 x.1.2 x.2
    exact ⟨⟨⟨⟨by omega, by omega⟩, by nlinarith⟩, by nlinarith⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2' : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : x1.1.1 + ((x1.1.2 + 1 : ℕ) : ℤ) = x2.1.1 + ((x2.1.2 + 1 : ℕ) : ℤ) :=
      congrArg (fun z ↦ z.1.1) h
    exact Sigma.ext (Sigma.ext (by omega) (heq_of_eq h12)) (heq_of_eq h2')
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hEq⟩ := hy
    set d : ℤ := y.1.1 - ((y.1.2 + 1 : ℕ) : ℤ)
    have hpk := natAbs_le_pentInt y.1.1
    have hpk_nn := pentInt_nonneg y.1.1
    have hE2 := two_mul_hecke121E2 y.1.2 y.2
    have hEL := hExpL_neg d y.1.2 y.2
    have hd_add : d + ((y.1.2 + 1 : ℕ) : ℤ) = y.1.1 := by dsimp only [d]; omega
    have hab : 2 * (y.1.2 + 1) + (y.2 + 1) ≤ 2 * hecke121E2 y.1.2 y.2 := by nlinarith
    have hd_le : d ≤ (N : ℤ) := by omega
    have hbound_u : 2 * (y.1.2 + 1) + y.2 < 2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 := by omega
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      have hd_lo : -(D : ℤ) ≤ d := by dsimp only [D, d]; omega
      have hd_hi : d ≤ (D : ℤ) := by dsimp only [D, d]; omega
      exact ⟨⟨⟨⟨hd_lo, hd_hi⟩, hd_le⟩, by omega⟩, ⟨by omega, by rw [hd_add]; exact hEq⟩⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y_eq_q_LHS (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      if d ≤ (N : ℤ) then (heckeSlicePS ℤ (hecke121ExpL d) d).coeff ((N : ℤ) - d).toNat else 0) =
    (fTheta (X : ℤ⟦X⟧) (X ^ 2) * (ramanujanPsi ℤ * phi6 ℤ)).coeff N := by
  set D : ℕ := 2 * N + 10
  have hTarget : (fTheta (X : ℤ⟦X⟧) (X ^ 2) * (ramanujanPsi ℤ * phi6 ℤ)).coeff N =
      (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121E1 a b = N then 1 else 0) +
      (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121E2 a b = N then 1 else 0) := by
    rw [fTheta_X_X_sq_eq_bilat ℤ, PowerSeries.coeff_mul]
    have hsplit_sum : ∀ (x : ℕ × ℕ), x ∈ Finset.HasAntidiagonal.antidiagonal N →
        (fTheta12Series ℤ).coeff x.1 * (ramanujanPsi ℤ * phi6 ℤ).coeff x.2 =
          (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
            ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
              (if (pentInt k).toNat = x.1 then (1 : ℤ) else 0) *
                ((-1 : ℤ) ^ b * if hecke121E1 a b = x.2 then 1 else 0)) +
          (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
            ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
              (if (pentInt k).toNat = x.1 then (1 : ℤ) else 0) *
                ((-1 : ℤ) ^ b * if hecke121E2 a b = x.2 then 1 else 0)) := by
      intro x hx
      have hx1 : x.1 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_right x.1 x.2
      have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
      rw [coeff_fTheta12Series_eq_Icc ℤ x.1 (by omega : x.1 < N + 1), hecke121_phi6_coeff x.2]
      have hpad : ∀ (E : ℕ → ℕ → ℕ), (∀ a b, E a b = x.2 → a ≤ x.2 ∧ b ≤ x.2) →
          (∑ a ∈ Finset.range (x.2 + 1), ∑ b ∈ Finset.range (x.2 + 1),
            (-1 : ℤ) ^ b * if E a b = x.2 then 1 else 0) =
          ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ b * if E a b = x.2 then 1 else 0 := by
        intro E hEb
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun a _ ha ↦ ?_) |>.trans
          (Finset.sum_congr rfl fun a _ ↦
            Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb ↦ ?_)
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [Finset.mem_range, not_lt] at ha
          rw [ite_eq_right (fun h ↦ by have := (hEb a b h).1; omega), mul_zero]
        · rw [Finset.mem_range, not_lt] at hb
          rw [ite_eq_right (fun h ↦ by have := (hEb a b h).2; omega), mul_zero]
      rw [hpad hecke121E1 (fun a b h ↦ by have := two_mul_hecke121E1 a b; constructor <;> nlinarith),
          hpad hecke121E2 (fun a b h ↦ by have := two_mul_hecke121E2 a b; constructor <;> nlinarith),
          mul_add, Finset.sum_mul_sum, Finset.sum_mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
        refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hsplit_sum, Finset.sum_add_distrib]
    have hcoll : ∀ (E : ℕ → ℕ → ℕ),
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
          ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
            ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
              (if (pentInt k).toNat = x.1 then (1 : ℤ) else 0) *
                ((-1 : ℤ) ^ b * if E a b = x.2 then 1 else 0)) =
        ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
          ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ b * if (pentInt k).toNat + E a b = N then 1 else 0 := by
      intro E
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : (pentInt k).toNat + E a b = N
      · rw [ite_eq_left h, Finset.sum_eq_single ((pentInt k).toNat, E a b)]
        · simp
        · intro x _ hne
          split_ifs with h1 h2
          · exact absurd (Prod.ext h1.symm h2.symm) hne
          · simp
          · simp
          · simp
        · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hnot
      · rw [ite_eq_right h, mul_zero]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        split_ifs with h1 h2
        · exact absurd (by omega) h
        · simp
        · simp
        · simp
    rw [hcoll hecke121E1, hcoll hecke121E2]
  rw [hTarget, ← Finset.sum_filter]
  have hsplit_d :
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        (heckeSlicePS ℤ (hecke121ExpL d) d).coeff ((N : ℤ) - d).toNat) =
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * a),
            (-1 : ℤ) ^ b *
              if (hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = ((N : ℤ) - d).toNat then 1 else 0) +
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ a ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 - 2 * (a + 1)),
            (-1 : ℤ) ^ b *
              if (hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat =
                  ((N : ℤ) - d).toNat then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact coeff_heckeSlicePS_eq_quadrants (hecke121ExpL d) d ((N : ℤ) - d).toNat
  rw [hsplit_d, hecke121_y_eq_q_LHS_pos N, hecke121_y_eq_q_LHS_neg N]

private lemma hecke121_y_eq_q_RHS_piece1 (N : ℕ) :
    (∑ d ∈ (Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
      ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        (-1 : ℤ) ^ b * if triInt (d + (b : ℤ)) = N then 1 else 0) =
    (ramanujanPsi ℤ).coeff N := by
  set D : ℕ := 2 * N + 10
  rw [psi_even_coeff N]
  have halt_sum : ∀ K : ℕ, ∑ b ∈ Finset.range (K + 1), (-1 : ℤ) ^ b =
      if K % 2 = 0 then 1 else 0 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd K with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [ite_eq_left (by omega), ite_eq_right (by omega),
          show t + t + 1 = 2 * t + 1 by ring, pow_succ, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by ring, one_pow]; ring
      · rw [ite_eq_right (by omega), ite_eq_left (by omega),
          show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, zero_add]
  have hL_f :
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
          (-1 : ℤ) ^ b * if triInt (d + (b : ℤ)) = N then 1 else 0) =
      ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        if triInt k = N then
          ∑ b ∈ Finset.range ((k + (D : ℤ)).toNat + 1), (-1 : ℤ) ^ b
        else 0 := by
    have hrewrite :
        (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
          ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
            (-1 : ℤ) ^ b * if triInt (d + (b : ℤ)) = N then 1 else 0) =
        ∑ x ∈ (((Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ))).sigma
          (fun d ↦ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7))).filter
          (fun x ↦ triInt (x.1 + (x.2 : ℤ)) = N), (-1 : ℤ) ^ x.2 := by
      rw [Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
    have hrewriteR :
        (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
          if triInt k = N then
            ∑ b ∈ Finset.range ((k + (D : ℤ)).toNat + 1), (-1 : ℤ) ^ b
          else 0) =
        ∑ y ∈ ((Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ)).filter (fun k ↦ triInt k = N)).sigma
          (fun k ↦ Finset.range ((k + (D : ℤ)).toNat + 1)), (-1 : ℤ) ^ y.2 := by
      rw [← Finset.sum_filter, Finset.sum_sigma']
    rw [hrewrite, hrewriteR]
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1 + (x.2 : ℤ), x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, htri⟩ := hx
      have ha := triInt_abs (x.1 + (x.2 : ℤ))
      exact ⟨⟨⟨by omega, by omega⟩, htri⟩, by omega⟩
    · intro x1 _ x2 _ h
      have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
      have h1 : x1.1 + (x1.2 : ℤ) = x2.1 + (x2.2 : ℤ) := congrArg Sigma.fst h
      exact Sigma.ext (by omega) (heq_of_eq h2)
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hy
      obtain ⟨⟨⟨_, _⟩, htri⟩, hb⟩ := hy
      set d : ℤ := y.1 - (y.2 : ℤ)
      have ha := triInt_abs y.1
      have h1 := two_mul_triInt_z y.1
      have hy_le : y.1 ≤ (N : ℤ) := by
        rcases le_or_gt y.1 0 with h' | h'
        · omega
        · have : y.1 * (y.1 + 1) = 2 * (N : ℤ) := by omega
          nlinarith
      have hd_le : d ≤ (N : ℤ) := by dsimp only [d]; omega
      have hb_bound : y.2 < 2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 := by dsimp only [d]; omega
      refine ⟨⟨d, y.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        have hadd : d + (y.2 : ℤ) = y.1 := by dsimp only [d]; omega
        exact ⟨⟨⟨⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩, hd_le⟩, hb_bound⟩,
          by rw [hadd]; exact htri⟩
      · exact Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)
    · intro x _; rfl
  rw [hL_f]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  by_cases htri : triInt k = N
  · rw [ite_eq_left htri, halt_sum]
    have hmod : (k + (D : ℤ)).toNat % 2 = 0 ↔ k % 2 = 0 := by
      have hD : (D : ℤ) = 2 * ((N + 5 : ℕ) : ℤ) := by dsimp only [D]; omega
      have hnn : 0 ≤ k + (D : ℤ) := by dsimp only [D]; omega
      omega
    by_cases hk2 : k % 2 = 0
    · rw [ite_eq_left (hmod.mpr hk2), ite_eq_left ⟨hk2, htri⟩]
    · rw [ite_eq_right (fun h ↦ hk2 (hmod.mp h)), ite_eq_right (fun h ↦ hk2 h.1)]
  · rw [ite_eq_right htri, ite_eq_right (fun h ↦ htri h.2)]

private lemma hecke121_y_eq_q_RHS_piece2 (N : ℕ) :
    (∑ d ∈ (Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
      ∑ m ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * (m + 1)),
          (-1 : ℤ) ^ b *
            if triInt (d + (b : ℤ) - ((m + 1 : ℕ) : ℤ)) +
                ((m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b) = N then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
      ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ b *
          if triInt k + ((m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b) = N then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hL_f :
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ m ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6),
          ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * (m + 1)),
            (-1 : ℤ) ^ b *
              if triInt (d + (b : ℤ) - ((m + 1 : ℕ) : ℤ)) +
                  ((m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b) = N then 1 else 0) =
      ∑ x ∈ ((((Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ))).sigma
        fun d ↦ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6)).sigma
        fun dm ↦ Finset.range (2 * ((N : ℤ) - dm.1).toNat + 3 * dm.1.natAbs + 7 - 2 * (dm.2 + 1))).filter
        (fun x ↦ triInt (x.1.1 + (x.2 : ℤ) - ((x.1.2 + 1 : ℕ) : ℤ)) +
            ((x.1.2 + 1) * (3 * x.1.2 + 4) / 2 + 3 * (x.1.2 + 1) * x.2) = N),
        (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
  have hR_f :
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b *
            if triInt k + ((m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b) = N then 1 else 0) =
      ∑ y ∈ (((Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ)).sigma fun k ↦ Finset.range (N + 1)).sigma
        fun km ↦ Finset.range (N + 1)).filter
        (fun y ↦ triInt y.1.1 + ((y.1.2 + 1) * (3 * y.1.2 + 4) / 2 + 3 * (y.1.2 + 1) * y.2) = N),
        (-1 : ℤ) ^ y.2 := by
    rw [Finset.sum_filter, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
  rw [hL_f, hR_f]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨x.1.1 + (x.2 : ℤ) - ((x.1.2 + 1 : ℕ) : ℤ), x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨_, hEq⟩ := hx
    have ha := triInt_abs (x.1.1 + (x.2 : ℤ) - ((x.1.2 + 1 : ℕ) : ℤ))
    have hm : 2 * (x.1.2 + 1) ≤ (x.1.2 + 1) * (3 * x.1.2 + 4) := by nlinarith
    have hb : 3 * x.2 ≤ 3 * (x.1.2 + 1) * x.2 := by nlinarith
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : x1.1.1 + (x1.2 : ℤ) - ((x1.1.2 + 1 : ℕ) : ℤ) =
        x2.1.1 + (x2.2 : ℤ) - ((x2.1.2 + 1 : ℕ) : ℤ) := congrArg (fun z ↦ z.1.1) h
    exact Sigma.ext (Sigma.ext (by omega) (heq_of_eq h12)) (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨_, hEq⟩ := hy
    set d : ℤ := y.1.1 + ((y.1.2 + 1 : ℕ) : ℤ) - (y.2 : ℤ)
    have ha := triInt_abs y.1.1
    have h2m : 4 * (y.1.2 + 1) ≤ (y.1.2 + 1) * (3 * y.1.2 + 4) := by nlinarith
    have h3b : 3 * y.2 ≤ 3 * (y.1.2 + 1) * y.2 := by nlinarith
    have hd_le : d ≤ (N : ℤ) := by
      have h1 := two_mul_triInt_z y.1.1
      have hy_le : y.1.1 ≤ (triInt y.1.1 : ℤ) := by
        rcases le_or_gt y.1.1 0 with h' | h'
        · omega
        · nlinarith
      dsimp only [d]; omega
    have hbound_u : 2 * (y.1.2 + 1) + y.2 < 2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 := by
      dsimp only [d]; omega
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      have hback : d + (y.2 : ℤ) - ((y.1.2 + 1 : ℕ) : ℤ) = y.1.1 := by dsimp only [d]; omega
      exact ⟨⟨⟨⟨⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩, hd_le⟩, by omega⟩, by omega⟩,
        by rw [hback]; exact hEq⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y_eq_q_RHS_piece3 (N : ℕ) :
    (∑ d ∈ (Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
      ∑ m ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
        ∑ j ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 - 2 * (m + 1)),
          (-1 : ℤ) ^ j *
            if triInt (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) +
                ((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j) = N then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
      ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ j *
          if triInt k + ((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j) = N
            then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hL_f :
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ m ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
          ∑ j ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 - 2 * (m + 1)),
            (-1 : ℤ) ^ j *
              if triInt (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) +
                  ((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j) = N then 1 else 0) =
      ∑ x ∈ ((((Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ))).sigma
        fun d ↦ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7)).sigma
        fun dm ↦ Finset.range (2 * ((N : ℤ) - dm.1).toNat + 3 * dm.1.natAbs + 6 - 2 * (dm.2 + 1))).filter
        (fun x ↦ triInt (x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ) - ((x.2 + 1 : ℕ) : ℤ)) +
            ((x.1.2 + 1) * (3 * x.1.2 + 4) / 2 + 2 * (x.1.2 + 1) + 3 * (x.1.2 + 1) * x.2) = N),
        (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
  have hR_f :
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ j *
            if triInt k + ((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j) = N
              then 1 else 0) =
      ∑ y ∈ (((Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ)).sigma fun k ↦ Finset.range (N + 1)).sigma
        fun km ↦ Finset.range (N + 1)).filter
        (fun y ↦ triInt y.1.1 +
            ((y.1.2 + 1) * (3 * y.1.2 + 4) / 2 + 2 * (y.1.2 + 1) + 3 * (y.1.2 + 1) * y.2) = N),
        (-1 : ℤ) ^ y.2 := by
    rw [Finset.sum_filter, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
  rw [hL_f, hR_f]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ) - ((x.2 + 1 : ℕ) : ℤ), x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨_, hEq⟩ := hx
    have ha := triInt_abs (x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ) - ((x.2 + 1 : ℕ) : ℤ))
    have hm : 2 * (x.1.2 + 1) ≤ (x.1.2 + 1) * (3 * x.1.2 + 4) := by nlinarith
    have hj : 3 * x.2 ≤ 3 * (x.1.2 + 1) * x.2 := by nlinarith
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : x1.1.1 + ((x1.1.2 + 1 : ℕ) : ℤ) - ((x1.2 + 1 : ℕ) : ℤ) =
        x2.1.1 + ((x2.1.2 + 1 : ℕ) : ℤ) - ((x2.2 + 1 : ℕ) : ℤ) := congrArg (fun z ↦ z.1.1) h
    exact Sigma.ext (Sigma.ext (by omega) (heq_of_eq h12)) (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨_, hEq⟩ := hy
    set d : ℤ := y.1.1 + ((y.2 + 1 : ℕ) : ℤ) - ((y.1.2 + 1 : ℕ) : ℤ)
    have ha := triInt_abs y.1.1
    have h2m : 4 * (y.1.2 + 1) ≤ (y.1.2 + 1) * (3 * y.1.2 + 4) := by nlinarith
    have h3j : 3 * y.2 ≤ 3 * (y.1.2 + 1) * y.2 := by nlinarith
    have hd_le : d ≤ (N : ℤ) := by
      have h1 := two_mul_triInt_z y.1.1
      have hy_le : y.1.1 ≤ (triInt y.1.1 : ℤ) := by
        rcases le_or_gt y.1.1 0 with h' | h'
        · omega
        · nlinarith
      dsimp only [d]; omega
    have hbound_u : 2 * (y.1.2 + 1) + y.2 < 2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 := by
      dsimp only [d]; omega
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      have hback : d + ((y.1.2 + 1 : ℕ) : ℤ) - ((y.2 + 1 : ℕ) : ℤ) = y.1.1 := by dsimp only [d]; omega
      exact ⟨⟨⟨⟨⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩, hd_le⟩, by omega⟩, by omega⟩,
        by rw [hback]; exact hEq⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y_eq_q_RHS (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      if d ≤ (N : ℤ) then (heckeSlicePS ℤ (hecke121ExpR d) d).coeff ((N : ℤ) - d).toNat else 0) =
    (ramanujanPsi ℤ * (1 + 2 * psSum fun m ↦ (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
      (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1)).coeff N := by
  set D : ℕ := 2 * N + 10
  have hExpR_pos : ∀ (d : ℤ) (a b : ℕ),
      hecke121ExpR d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ) + d =
        (triInt (d + (b : ℤ) - (a : ℤ)) : ℤ) + (((a * (3 * a + 1) / 2 + 3 * a * b : ℕ)) : ℤ) := by
    intro d a b
    have h1 := two_mul_hecke121ExpR' d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)
    have h2 := two_mul_triInt_z (d + (b : ℤ) - (a : ℤ))
    have h3 : 2 * (a * (3 * a + 1) / 2) = a * (3 * a + 1) := by
      have hev : 2 ∣ a * (3 * a + 1) := by
        rcases Nat.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (3 * (t + t) + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      exact Nat.mul_div_cancel' hev
    have h3z : (2 * ((a * (3 * a + 1) / 2 : ℕ) : ℤ)) = (a : ℤ) * (3 * (a : ℤ) + 1) := by
      exact_mod_cast h3
    push_cast; linarith
  have hExpR_neg : ∀ (d : ℤ) (m j : ℕ),
      hecke121ExpR d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ)) + d =
        (triInt (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) : ℤ) +
          ((((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j : ℕ)) : ℤ) := by
    intro d m j
    have h1 := two_mul_hecke121ExpR' d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ))
    have h2 := two_mul_triInt_z (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))
    have h3 : 2 * ((m + 1) * (3 * m + 4) / 2) = (m + 1) * (3 * m + 4) := by
      have hev : 2 ∣ (m + 1) * (3 * m + 4) := by
        rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact ⟨t * (3 * m + 4), by ring⟩
        · have h3m : 3 * m + 4 = 2 * (3 * t + 2) := by omega
          exact ⟨(m + 1) * (3 * t + 2), by rw [h3m]; ring⟩
      exact Nat.mul_div_cancel' hev
    have h3z : (2 * (((m + 1) * (3 * m + 4) / 2 : ℕ) : ℤ)) = ((m : ℤ) + 1) * (3 * (m : ℤ) + 4) := by
      exact_mod_cast h3
    push_cast at h1 h2 ⊢; linarith
  have hExpR_pos_ge0 : ∀ (d : ℤ) (a b : ℕ),
      0 ≤ hecke121ExpR d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ) := by
    intro d a b
    have h1 := two_mul_hecke121ExpR' d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)
    have hsq : 0 ≤ (d + (b : ℤ) - (a : ℤ)) * (d + (b : ℤ) - (a : ℤ)) - (d + (b : ℤ) - (a : ℤ)) := by
      rcases le_or_gt (d + (b : ℤ) - (a : ℤ)) 0 with h' | h'
      · nlinarith
      · have : 1 ≤ d + (b : ℤ) - (a : ℤ) := by omega
        nlinarith
    have ha_sq : 0 ≤ 3 * (a : ℤ) * (a : ℤ) - (a : ℤ) := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · have : 1 ≤ (a : ℤ) := by omega
        nlinarith
    have halg : d * d - d + (2 * (a : ℤ) + (b : ℤ)) * (2 * (a : ℤ) + (b : ℤ)) +
          (2 * (a : ℤ) + (b : ℤ)) + 2 * (2 * (a : ℤ) + (b : ℤ)) * d - 2 * (3 * d + 1) * (a : ℤ) =
        ((d + (b : ℤ) - (a : ℤ)) * (d + (b : ℤ) - (a : ℤ)) - (d + (b : ℤ) - (a : ℤ))) +
          (3 * (a : ℤ) * (a : ℤ) - (a : ℤ)) + 6 * (a : ℤ) * (b : ℤ) + 2 * (b : ℤ) := by ring
    nlinarith
  have hExpR_neg_ge0 : ∀ (d : ℤ) (m j : ℕ),
      0 ≤ hecke121ExpR d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ)) := by
    intro d m j
    have h1 := two_mul_hecke121ExpR' d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ))
    have hsq : 0 ≤ (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) *
        (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) - (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) := by
      rcases le_or_gt (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) 0 with h' | h'
      · nlinarith
      · have : 1 ≤ d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) := by omega
        nlinarith
    have halg : d * d - d + (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) *
          (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) +
          (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) +
          2 * (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) * d -
          2 * (3 * d + 1) * (-((m + 1 : ℕ) : ℤ)) =
        ((d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) *
          (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) -
          (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))) +
          (3 * ((m : ℤ) + 1) * ((m : ℤ) + 1) + 7 * ((m : ℤ) + 1) + 6 * ((m : ℤ) + 1) * (j : ℤ) - 2 * ((j : ℤ) + 1)) := by
      push_cast; ring
    nlinarith
  have hRHS_expand :
      (ramanujanPsi ℤ * (1 + 2 * psSum fun m ↦ (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
        (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1)).coeff N =
      (ramanujanPsi ℤ).coeff N +
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b *
            if triInt k + ((m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b) = N then 1 else 0) +
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ j *
            if triInt k + ((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j) = N
              then 1 else 0) := by
    have htwo_c : ∀ (f : ℤ⟦X⟧) (d : ℕ), ((2 : ℤ⟦X⟧) * f).coeff d = 2 * f.coeff d := fun f d ↦ by
      have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) := (map_ofNat (PowerSeries.C (R := ℤ)) 2).symm
      rw [h2, PowerSeries.coeff_C_mul]
    rw [mul_add, mul_one, map_add, ← mul_assoc, mul_comm (ramanujanPsi ℤ) 2, mul_assoc, htwo_c]
    rw [add_assoc]; congr 1
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    have hterm_coeff : ∀ (x : ℕ × ℕ), x ∈ Finset.HasAntidiagonal.antidiagonal N →
        2 * ((ramanujanPsi ℤ).coeff x.1 *
          (psSum fun m ↦ (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
            (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1).coeff x.2) =
        (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
          ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
            (if triInt k = x.1 then (1 : ℤ) else 0) *
              ((-1 : ℤ) ^ b * if (m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b = x.2 then 1 else 0)) +
        (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
          ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (if triInt k = x.1 then (1 : ℤ) else 0) *
              ((-1 : ℤ) ^ j *
                if (m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j = x.2 then 1 else 0)) := by
      intro x hx
      have hx1 : x.1 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_right x.1 x.2
      have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
      rw [← mul_assoc, psi_bilat_coeff N x.1 hx1]
      have hord : ∀ m d, d < m →
          ((X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
            (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1).coeff d = 0 := by
        intro m d hd
        rw [show (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) * (1 + X ^ (2 * (m + 1))) *
            PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1 =
          ((1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1) *
            X ^ ((m + 1) * (3 * m + 4) / 2) by ring]
        have hlt : d < (m + 1) * (3 * m + 4) / 2 := by
          have : 2 * (m + 1) ≤ (m + 1) * (3 * m + 4) := by nlinarith
          omega
        exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
      rw [coeff_psSum_eq_sum hord (by omega : x.2 < N + 1), map_sum]
      have hterm_m : ∀ m ∈ Finset.range (N + 1),
          ((X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
            (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1).coeff x.2 =
          (∑ b ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ b * if (m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b = x.2 then 1 else 0) +
          (∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j *
              if (m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j = x.2 then 1 else 0) := by
        intro m _
        have hgeom : ∀ (base : ℕ),
            ((X : ℤ⟦X⟧) ^ base * PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (3 * (m + 1))) 1).coeff x.2 =
            ∑ b ∈ Finset.range (N + 1),
              (-1 : ℤ) ^ b * if base + 3 * (m + 1) * b = x.2 then 1 else 0 := by
          intro base
          rw [PowerSeries.coeff_X_pow_mul']
          by_cases hle : base ≤ x.2
          · rw [ite_eq_left hle, invOfUnit_one_add_X_pow_coeff ℤ (by omega : 0 < 3 * (m + 1))]
            by_cases hdvd : 3 * (m + 1) ∣ x.2 - base
            · rw [ite_eq_left hdvd]
              obtain ⟨b0, hb0⟩ := hdvd
              have hb0_eq : (x.2 - base) / (3 * (m + 1)) = b0 := by
                rw [hb0, Nat.mul_div_right _ (by omega)]
              rw [hb0_eq]; symm
              rw [Finset.sum_eq_single b0]
              · rw [ite_eq_left (by omega), mul_one]
              · intro b _ hne
                have hne_mul : 3 * (m + 1) * b ≠ 3 * (m + 1) * b0 :=
                  fun h ↦ hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 * (m + 1)) h)
                rw [ite_eq_right (by omega), mul_zero]
              · intro hnot
                have hb0_le : b0 ≤ 3 * (m + 1) * b0 := Nat.le_mul_of_pos_left b0 (by omega)
                exact absurd (Finset.mem_range.mpr (by omega)) hnot
            · rw [ite_eq_right hdvd]; symm
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              rw [ite_eq_right (fun h ↦ hdvd ⟨b, by omega⟩), mul_zero]
          · rw [ite_eq_right hle]; symm
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            rw [ite_eq_right (by omega), mul_zero]
        have hre : (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) * (1 + X ^ (2 * (m + 1))) *
            PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1 =
            (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
              PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1 +
            (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1)) *
              PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1 := by
          rw [pow_add]; ring
        rw [hre, map_add, hgeom, hgeom]
      rw [Finset.sum_congr rfl hterm_m, Finset.sum_add_distrib, mul_add,
        Finset.sum_mul_sum, Finset.sum_mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
        refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm_coeff, Finset.sum_add_distrib]
    have hcoll : ∀ (F : ℕ → ℕ → ℕ),
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
          ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
            ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
              (if triInt k = x.1 then (1 : ℤ) else 0) *
                ((-1 : ℤ) ^ b * if F m b = x.2 then 1 else 0)) =
        ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
          ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ b * if triInt k + F m b = N then 1 else 0 := by
      intro F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h : triInt k + F m b = N
      · rw [ite_eq_left h, Finset.sum_eq_single (triInt k, F m b)]
        · simp
        · intro x _ hne
          split_ifs with h1 h2
          · exact absurd (Prod.ext h1.symm h2.symm) hne
          · simp
          · simp
          · simp
        · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hnot
      · rw [ite_eq_right h, mul_zero]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        split_ifs with h1 h2
        · exact absurd (by omega) h
        · simp
        · simp
        · simp
    rw [hcoll, hcoll]
  rw [hRHS_expand]
  have hsplit_d :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        if d ≤ (N : ℤ) then (heckeSlicePS ℤ (hecke121ExpR d) d).coeff ((N : ℤ) - d).toNat else 0) =
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
          (-1 : ℤ) ^ b * if triInt (d + (b : ℤ)) = N then 1 else 0) +
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ m ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6),
          ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * (m + 1)),
            (-1 : ℤ) ^ b *
              if triInt (d + (b : ℤ) - ((m + 1 : ℕ) : ℤ)) +
                  ((m + 1) * (3 * m + 4) / 2 + 3 * (m + 1) * b) = N then 1 else 0) +
      (∑ d ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).filter (fun d ↦ d ≤ (N : ℤ)),
        ∑ m ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7),
          ∑ j ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 6 - 2 * (m + 1)),
            (-1 : ℤ) ^ j *
              if triInt (d + ((m + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) +
                  ((m + 1) * (3 * m + 4) / 2 + 2 * (m + 1) + 3 * (m + 1) * j) = N then 1 else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdle : d ≤ (N : ℤ) := (Finset.mem_filter.mp hd).2
    rw [coeff_heckeSlicePS_eq_quadrants (hecke121ExpR d) d ((N : ℤ) - d).toNat,
      Finset.sum_range_succ' (fun a ↦ ∑ b ∈ Finset.range (2 * ((N : ℤ) - d).toNat + 3 * d.natAbs + 7 - 2 * a),
        (-1 : ℤ) ^ b * if (hecke121ExpR d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = ((N : ℤ) - d).toNat then 1 else 0)]
    rw [add_comm (∑ m ∈ Finset.range _, _)]
    congr 1
    · congr 1
      · simp only [Nat.mul_zero, Nat.sub_zero, Nat.cast_zero]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hE := hExpR_pos d 0 b
        have hge0 := hExpR_pos_ge0 d 0 b
        simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.zero_div, add_zero, zero_add, sub_zero] at hE hge0 ⊢
        congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hE := hExpR_pos d (m + 1) b
        have hge0 := hExpR_pos_ge0 d (m + 1) b
        have hmul : 3 * (m + 1) + 1 = 3 * m + 4 := by ring
        rw [hmul] at hE
        congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hE := hExpR_neg d m j
      have hge0 := hExpR_neg_ge0 d m j
      congr 1; congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hsplit_d, hecke121_y_eq_q_RHS_piece1 N, hecke121_y_eq_q_RHS_piece2 N,
    hecke121_y_eq_q_RHS_piece3 N]

/-- Catalog ID: LN_p004_mt6_01

**Appell–Lerch Representation of 6th-Order `φ₆(q)`** (Lost Notebook p. 4; Andrews–Hickerson 1991)
over any commutative ring `R`:
$$f(q, q^2)\,\phi_6(q) = 1 + 2 \sum_{n=1}^{\infty} \frac{q^{n(3n+1)/2}\,(1 + q^{2n})}{1 + q^{3n}}.$$
Proved purely algebraically by summing `hecke121_slice_eq` with weight `y = q` (`d ↦ q^d`) and
cancelling the unit `ψ(q)`. -/
theorem LN_p004_mt6_01 (R : Type*) [CommRing R] : LN_p004_mt6_01_statement R := by
  suffices hZ : LN_p004_mt6_01_statement ℤ by
    unfold LN_p004_mt6_01_statement at hZ ⊢
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hL : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2) * phi6 ℤ) =
        fTheta (X : R⟦X⟧) (X ^ 2) * phi6 R := by
      have hf : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) =
          fTheta (X : R⟦X⟧) (X ^ 2) := by
        unfold fTheta; simp [map_mul, map_neg, map_pow, map_qPochhammerInf]
      have hp : PowerSeries.map (Int.castRingHom R) (phi6 ℤ) = phi6 R := by
        unfold phi6; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
        have hcc : (qPochhammer (-(X : ℤ⟦X⟧)) X (2 * n)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) (2 * n)
        rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
          map_qPochhammer, map_invOfUnit_one _ hcc, map_qPochhammer]
        simp
      rw [map_mul, hf, hp]
    have hR : PowerSeries.map (Int.castRingHom R)
        (1 + 2 * psSum fun m ↦ (X : ℤ⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
          (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1) =
        1 + 2 * psSum fun m ↦ (X : R⟦X⟧) ^ ((m + 1) * (3 * m + 4) / 2) *
          (1 + X ^ (2 * (m + 1))) * PowerSeries.invOfUnit (1 + X ^ (3 * (m + 1))) 1 := by
      rw [map_add, map_one, map_mul, map_ofNat, map_psSum]
      congr 2; refine psSum_congr fun m ↦ ?_
      have hcc : (1 + (X : ℤ⟦X⟧) ^ (3 * (m + 1))).constantCoeff = 1 := by
        simp [map_pow, zero_pow (by omega : 3 * (m + 1) ≠ 0)]
      rw [map_mul, map_mul, map_pow, map_add, map_one, map_pow, PowerSeries.map_X,
        map_invOfUnit_one _ hcc, map_add, map_one, map_pow, PowerSeries.map_X]
    rw [hL, hR] at h; exact h
  unfold LN_p004_mt6_01_statement
  have hpsi_cc : (ramanujanPsi ℤ).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ramanujanPsi]
    exact ite_eq_left ⟨0, rfl⟩
  apply (isUnit_of_constantCoeff_eq_one hpsi_cc).mul_left_cancel
  ext N
  have hslice_sum :
      (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
        if d ≤ (N : ℤ) then (heckeSlicePS ℤ (hecke121ExpL d) d).coeff ((N : ℤ) - d).toNat else 0) =
      ∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
        if d ≤ (N : ℤ) then (heckeSlicePS ℤ (hecke121ExpR d) d).coeff ((N : ℤ) - d).toNat else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hecke121_slice_eq ℤ d]
  rw [mul_left_comm, ← hecke121_y_eq_q_LHS N, hslice_sum, hecke121_y_eq_q_RHS N]

/-! #### Appell–Lerch identity `LN_p004_mt6_03` for `ψ₆(q)` (`y = 1` specialization of `hecke121_slice_eq`) -/

private def hecke121F1 (a b : ℕ) : ℕ :=
  (a * (a - 1) + 4 * a * b + b * (b + 1)) / 2

private lemma two_mul_hecke121F1 (a b : ℕ) :
    2 * hecke121F1 a b = a * (a - 1) + 4 * a * b + b * (b + 1) := by
  unfold hecke121F1
  have h1 : 2 ∣ a * (a - 1) := by
    cases a with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, mul_comm]
      exact (Nat.even_mul_succ_self n).two_dvd
  have h2 : 2 ∣ b * (b + 1) := (Nat.even_mul_succ_self b).two_dvd
  have h3 : 2 ∣ 4 * a * b := ⟨2 * a * b, by ring⟩
  exact Nat.mul_div_cancel' (dvd_add (dvd_add h1 h3) h2)

private lemma hecke121F1_int_interior (M : ℕ) :
    (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      ((-1 : ℤ) ^ a - (-1 : ℤ) ^ b) * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0) =
    -2 * (∑ r ∈ Finset.range M, (-1 : ℤ) ^ (r + 1) *
      ((if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 = M then (1 : ℤ) else 0) +
       (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (j + 1) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) +
       (∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0))) := by
  let P := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  have hsumP :
      (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        ((-1 : ℤ) ^ a - (-1 : ℤ) ^ b) * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0) =
      ∑ p ∈ P.filter (fun p ↦ (p.1 + p.2) % 2 = 1),
        (-2 : ℤ) * (-1 : ℤ) ^ p.2 * if hecke121F1 (p.1 + 1) (p.2 + 1) = M then 1 else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not P (fun p ↦ (p.1 + p.2) % 2 = 1)]
    have hev : ∑ p ∈ P.filter (fun p ↦ ¬ (p.1 + p.2) % 2 = 1),
        ((-1 : ℤ) ^ p.1 - (-1 : ℤ) ^ p.2) * (if hecke121F1 (p.1 + 1) (p.2 + 1) = M then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter] at hp
      have hsame : (-1 : ℤ) ^ p.1 = (-1 : ℤ) ^ p.2 := by
        rcases Nat.even_or_odd p.1 with ⟨k1, h1⟩ | ⟨k1, h1⟩ <;>
          rcases Nat.even_or_odd p.2 with ⟨k2, h2⟩ | ⟨k2, h2⟩
        · rw [h1, h2, show k1 + k1 = 2 * k1 by ring, show k2 + k2 = 2 * k2 by ring,
            pow_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
        · omega
        · omega
        · rw [h1, h2, pow_succ, pow_succ, pow_mul, pow_mul,
            show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
      rw [hsame, sub_self, zero_mul]
    rw [hev, add_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter] at hp
    have hopp : (-1 : ℤ) ^ p.1 = -((-1 : ℤ) ^ p.2) := by
      rcases Nat.even_or_odd p.1 with ⟨k1, h1⟩ | ⟨k1, h1⟩ <;>
        rcases Nat.even_or_odd p.2 with ⟨k2, h2⟩ | ⟨k2, h2⟩
      · omega
      · rw [h1, h2, show k1 + k1 = 2 * k1 by ring, pow_succ (-1 : ℤ) (2 * k2), pow_mul, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]; ring
      · rw [h1, h2, show k2 + k2 = 2 * k2 by ring, pow_succ (-1 : ℤ) (2 * k1), pow_mul, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]; ring
      · omega
    rw [hopp]; ring
  rw [hsumP]
  let Po := P.filter (fun p ↦ (p.1 + p.2) % 2 = 1)
  have hF_diag : ∀ r : ℕ, hecke121F1 (r + 1) (r + 2) = 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 := by
    intro r
    have h := two_mul_hecke121F1 (r + 1) (r + 2)
    rw [Nat.add_sub_cancel] at h
    nlinarith
  have hF_pos : ∀ r j : ℕ, j < r + 1 →
      hecke121F1 (r + j + 2) (r + 1 - j) =
        3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) := by
    intro r j hj
    have h := two_mul_hecke121F1 (r + j + 2) (r + 1 - j)
    have hsub : r + j + 2 - 1 = r + j + 1 := by omega
    have hjle : j ≤ r + 1 := by omega
    rw [hsub] at h
    have hsq : (j + 1) * (j + 1) ≤ 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 := by nlinarith
    have h2 : 2 * hecke121F1 (r + j + 2) (r + 1 - j) =
        2 * (3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1)) := by
      rw [h]; zify [hjle, hsq]; ring
    omega
  have hF_neg : ∀ r j : ℕ, j < r →
      hecke121F1 (r - j) (r + j + 3) =
        3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) := by
    intro r j hj
    have h := two_mul_hecke121F1 (r - j) (r + j + 3)
    have hle1 : 1 ≤ r - j := by omega
    have hsq : (j + 1) * (j + 1) ≤ 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 := by nlinarith
    have h2 : 2 * hecke121F1 (r - j) (r + j + 3) =
        2 * (3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1)) := by
      rw [h]; zify [hle1, Nat.le_of_lt hj, hsq]; ring
    omega
  -- Split Po into p.2 = p.1 + 1, p.2 ≤ p.1, and p.1 + 2 ≤ p.2
  rw [← Finset.sum_filter_add_sum_filter_not Po (fun p ↦ p.2 = p.1 + 1)]
  rw [← Finset.sum_filter_add_sum_filter_not (Po.filter (fun p ↦ ¬ p.2 = p.1 + 1)) (fun p ↦ p.2 ≤ p.1)]
  have hfactor :
      -2 * (∑ r ∈ Finset.range M, (-1 : ℤ) ^ (r + 1) *
        ((if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 = M then (1 : ℤ) else 0) +
         (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (j + 1) *
            if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) +
         (∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
            if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0))) =
      (∑ r ∈ Finset.range M,
        (-2 : ℤ) * (-1 : ℤ) ^ (r + 1) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 = M then 1 else 0) +
      ((∑ r ∈ Finset.range M, ∑ j ∈ Finset.range (r + 1),
        (-2 : ℤ) * (-1 : ℤ) ^ (r + j + 2) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) +
       (∑ r ∈ Finset.range M, ∑ j ∈ Finset.range r,
        (-2 : ℤ) * (-1 : ℤ) ^ (r + j + 2) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_add, mul_add, mul_add, mul_add]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ j, (-2 : ℤ) * ((-1 : ℤ) ^ (r + 1) * ((-1 : ℤ) ^ (j + 1) *
        if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0)) =
        (-2 : ℤ) * (-1 : ℤ) ^ (r + j + 2) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0 := fun j ↦ by
      rw [← mul_assoc (-2 : ℤ), ← mul_assoc ((-2 : ℤ) * _), mul_assoc (-2 : ℤ), ← pow_add,
        show r + 1 + (j + 1) = r + j + 2 by omega]
    simp_rw [hterm]; ring
  rw [hfactor]
  congr 1
  · -- Case 1: p.2 = p.1 + 1 ↔ r = p.1
    have hL : ∑ p ∈ Po.filter (fun p ↦ p.2 = p.1 + 1),
        (-2 : ℤ) * (-1 : ℤ) ^ p.2 * (if hecke121F1 (p.1 + 1) (p.2 + 1) = M then 1 else 0) =
        ∑ p ∈ (Po.filter (fun p ↦ p.2 = p.1 + 1)).filter (fun p ↦ hecke121F1 (p.1 + 1) (p.2 + 1) = M),
          (-2 : ℤ) * (-1 : ℤ) ^ p.2 := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
    have hR : ∑ r ∈ Finset.range M,
        (-2 : ℤ) * (-1 : ℤ) ^ (r + 1) *
          (if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 = M then 1 else 0) =
        ∑ r ∈ (Finset.range M).filter (fun r ↦ 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 = M),
          (-2 : ℤ) * (-1 : ℤ) ^ (r + 1) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      dsimp only [Po, P] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, hp2⟩, hEq⟩ := hp
      rw [hp2, hF_diag p.1] at hEq
      exact ⟨by nlinarith, hEq⟩
    · intro p1 hp1 p2 hp2 h
      dsimp only [Po, P] at hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact Prod.ext h (by omega)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨(r, r + 1), ?_, rfl⟩
      dsimp only [Po, P]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨⟨by omega, by nlinarith⟩, by omega⟩, trivial⟩, by rw [hF_diag r]; exact hr.2⟩
    · intro p hp
      dsimp only [Po, P] at hp
      simp only [Finset.mem_filter] at hp
      rw [hp.1.2]
  · congr 1
    · -- Case 2: p.2 ≤ p.1 ↔ r = (p.1 + p.2 - 1) / 2, j = (p.1 - p.2 - 1) / 2
      have hL : ∑ p ∈ (Po.filter (fun p ↦ ¬ p.2 = p.1 + 1)).filter (fun p ↦ p.2 ≤ p.1),
          (-2 : ℤ) * (-1 : ℤ) ^ p.2 * (if hecke121F1 (p.1 + 1) (p.2 + 1) = M then 1 else 0) =
          ∑ p ∈ ((Po.filter (fun p ↦ ¬ p.2 = p.1 + 1)).filter (fun p ↦ p.2 ≤ p.1)).filter
              (fun p ↦ hecke121F1 (p.1 + 1) (p.2 + 1) = M),
            (-2 : ℤ) * (-1 : ℤ) ^ p.2 := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
      have hR : ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range (r + 1),
          (-2 : ℤ) * (-1 : ℤ) ^ (r + j + 2) *
            (if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) =
          ∑ x ∈ ((Finset.range M).sigma (fun r ↦ Finset.range (r + 1))).filter
              (fun x ↦ 3 * (x.1 + 1) * (x.1 + 1) + 3 * (x.1 + 1) + 1 - (x.2 + 1) * (x.2 + 1) = M),
            (-2 : ℤ) * (-1 : ℤ) ^ (x.1 + x.2 + 2) := by
        rw [Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ ↦ ⟨(p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        dsimp only [Po, P] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hp ⊢
        obtain ⟨⟨⟨⟨⟨_, _⟩, hodd⟩, _⟩, hle⟩, hEq⟩ := hp
        set r := (p.1 + p.2 - 1) / 2
        set j := (p.1 - p.2 - 1) / 2
        have hp1 : p.1 + 1 = r + j + 2 := by omega
        have hp2 : p.2 + 1 = r + 1 - j := by omega
        have hjlt : j < r + 1 := by omega
        rw [hp1, hp2, hF_pos r j hjlt] at hEq
        have hsq : (j + 1) * (j + 1) ≤ (r + 1) * (r + 1) := Nat.mul_le_mul hjlt hjlt
        exact ⟨⟨by nlinarith, hjlt⟩, hEq⟩
      · intro p1 hp1 p2 hp2 h
        dsimp only [Po, P] at hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        have hf : (p1.1 + p1.2 - 1) / 2 = (p2.1 + p2.2 - 1) / 2 := congrArg Sigma.fst h
        have hs : (p1.1 - p1.2 - 1) / 2 = (p2.1 - p2.2 - 1) / 2 := by
          simpa [hf] using congrArg Sigma.snd h
        exact Prod.ext (by omega) (by omega)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
        obtain ⟨⟨hr, hj⟩, hEq⟩ := hx
        have h1 : hecke121F1 (x.1 + x.2 + 2) (x.1 + 1 - x.2) = M := by rw [hF_pos x.1 x.2 hj]; exact hEq
        have h2 := two_mul_hecke121F1 (x.1 + x.2 + 2) (x.1 + 1 - x.2)
        have hsub : x.1 + x.2 + 2 - 1 = x.1 + x.2 + 1 := by omega
        have hpos : 1 ≤ x.1 + 1 - x.2 := by omega
        rw [hsub, h1] at h2
        refine ⟨(x.1 + x.2 + 1, x.1 - x.2), ?_, ?_⟩
        · dsimp only [Po, P]
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          have ha : x.1 + x.2 + 1 < M + 1 := by nlinarith
          have hb : x.1 - x.2 < M + 1 := by omega
          have hadd1 : x.1 + x.2 + 1 + 1 = x.1 + x.2 + 2 := by omega
          have hadd2 : x.1 - x.2 + 1 = x.1 + 1 - x.2 := by omega
          exact ⟨⟨⟨⟨⟨ha, hb⟩, by omega⟩, by omega⟩, by omega⟩, by rw [hadd1, hadd2]; exact h1⟩
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
      · intro p hp
        dsimp only [Po, P] at hp
        simp only [Finset.mem_filter] at hp
        have hsum : (p.1 + p.2 - 1) / 2 + (p.1 - p.2 - 1) / 2 + 2 = p.1 + 1 := by omega
        rw [hsum]
        have hsame : (-1 : ℤ) ^ p.2 = (-1 : ℤ) ^ (p.1 + 1) := by
          rcases Nat.even_or_odd p.1 with ⟨k1, h1⟩ | ⟨k1, h1⟩ <;>
            rcases Nat.even_or_odd p.2 with ⟨k2, h2⟩ | ⟨k2, h2⟩
          · omega
          · rw [h1, h2, show k1 + k1 = 2 * k1 by ring, pow_succ, pow_succ, pow_mul, pow_mul,
              show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
          · rw [h1, h2, show k2 + k2 = 2 * k2 by ring, show 2 * k1 + 1 + 1 = 2 * (k1 + 1) by ring,
              pow_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_pow]
          · omega
        rw [hsame]
    · -- Case 3: p.1 + 2 ≤ p.2 ↔ r = (p.1 + p.2 - 1) / 2, j = (p.2 - p.1 - 3) / 2
      have hL : ∑ p ∈ (Po.filter (fun p ↦ ¬ p.2 = p.1 + 1)).filter (fun p ↦ ¬ p.2 ≤ p.1),
          (-2 : ℤ) * (-1 : ℤ) ^ p.2 * (if hecke121F1 (p.1 + 1) (p.2 + 1) = M then 1 else 0) =
          ∑ p ∈ ((Po.filter (fun p ↦ ¬ p.2 = p.1 + 1)).filter (fun p ↦ ¬ p.2 ≤ p.1)).filter
              (fun p ↦ hecke121F1 (p.1 + 1) (p.2 + 1) = M),
            (-2 : ℤ) * (-1 : ℤ) ^ p.2 := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
      have hR : ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range r,
          (-2 : ℤ) * (-1 : ℤ) ^ (r + j + 2) *
            (if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) =
          ∑ x ∈ ((Finset.range M).sigma (fun r ↦ Finset.range r)).filter
              (fun x ↦ 3 * (x.1 + 1) * (x.1 + 1) + 3 * (x.1 + 1) + 1 - (x.2 + 1) * (x.2 + 1) = M),
            (-2 : ℤ) * (-1 : ℤ) ^ (x.1 + x.2 + 2) := by
        rw [Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ ↦ ⟨(p.1 + p.2 - 1) / 2, (p.2 - p.1 - 3) / 2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        dsimp only [Po, P] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hp ⊢
        obtain ⟨⟨⟨⟨⟨_, _⟩, hodd⟩, hne⟩, hnle⟩, hEq⟩ := hp
        set r := (p.1 + p.2 - 1) / 2
        set j := (p.2 - p.1 - 3) / 2
        have hp1 : p.1 + 1 = r - j := by omega
        have hp2 : p.2 + 1 = r + j + 3 := by omega
        have hjlt : j < r := by omega
        rw [hp1, hp2, hF_neg r j hjlt] at hEq
        have hsq : (j + 1) * (j + 1) ≤ (r + 1) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
        exact ⟨⟨by nlinarith, hjlt⟩, hEq⟩
      · intro p1 hp1 p2 hp2 h
        dsimp only [Po, P] at hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        have hf : (p1.1 + p1.2 - 1) / 2 = (p2.1 + p2.2 - 1) / 2 := congrArg Sigma.fst h
        have hs : (p1.2 - p1.1 - 3) / 2 = (p2.2 - p2.1 - 3) / 2 := by
          simpa [hf] using congrArg Sigma.snd h
        exact Prod.ext (by omega) (by omega)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
        obtain ⟨⟨hr, hj⟩, hEq⟩ := hx
        have h1 : hecke121F1 (x.1 - x.2) (x.1 + x.2 + 3) = M := by rw [hF_neg x.1 x.2 hj]; exact hEq
        have h2 := two_mul_hecke121F1 (x.1 - x.2) (x.1 + x.2 + 3)
        have hpos : 1 ≤ x.1 - x.2 := by omega
        rw [h1] at h2
        refine ⟨(x.1 - x.2 - 1, x.1 + x.2 + 2), ?_, ?_⟩
        · dsimp only [Po, P]
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          have hb : x.1 + x.2 + 2 < M + 1 := by nlinarith
          have ha : x.1 - x.2 - 1 < M + 1 := by omega
          have hadd1 : x.1 - x.2 - 1 + 1 = x.1 - x.2 := by omega
          have hadd2 : x.1 + x.2 + 2 + 1 = x.1 + x.2 + 3 := by omega
          exact ⟨⟨⟨⟨⟨ha, hb⟩, by omega⟩, by omega⟩, by omega⟩, by rw [hadd1, hadd2]; exact h1⟩
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
      · intro p hp
        dsimp only [Po, P] at hp
        simp only [Finset.mem_filter] at hp
        have hsum : (p.1 + p.2 - 1) / 2 + (p.2 - p.1 - 3) / 2 + 2 = p.2 := by omega
        rw [hsum]

private lemma hecke121_y1_psi6_coeff (M : ℕ) :
    (∑ a ∈ Finset.range (M + 2), ∑ b ∈ Finset.range (M + 2),
      (-1 : ℤ) ^ b * if hecke121F1 a b = M then 1 else 0) +
    (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      (-1 : ℤ) ^ b * if hecke121F1 (b + 1) (a + 1) = M then 1 else 0) =
    2 * ((ramanujanPsi ℤ).coeff M - (ramanujanPsi ℤ * psi6 ℤ).coeff M) := by
  -- Peel a = 0 and b = 0 off the first sum!
  have hpeel :
      (∑ a ∈ Finset.range (M + 2), ∑ b ∈ Finset.range (M + 2),
        (-1 : ℤ) ^ b * if hecke121F1 a b = M then 1 else 0) =
      (∑ b ∈ Finset.range (M + 2), (-1 : ℤ) ^ b * if triNat b = M then 1 else 0) +
      (∑ a ∈ Finset.range (M + 1), if triNat a = M then (1 : ℤ) else 0) +
      (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ (b + 1) * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0) := by
    rw [Finset.sum_range_succ' (fun a ↦ ∑ b ∈ Finset.range (M + 2),
      (-1 : ℤ) ^ b * if hecke121F1 a b = M then 1 else 0)]
    have ha0 : ∀ b, hecke121F1 0 b = triNat b := fun b ↦ by
      have h1 := two_mul_hecke121F1 0 b; have h2 := two_mul_triNat b; omega
    have hb0 : ∀ a, hecke121F1 (a + 1) 0 = triNat a := fun a ↦ by
      have h1 := two_mul_hecke121F1 (a + 1) 0; have h2 := two_mul_triNat a
      rw [Nat.add_sub_cancel] at h1; nlinarith
    simp_rw [ha0]
    have hsplit_b : ∀ a, (∑ b ∈ Finset.range (M + 2),
        (-1 : ℤ) ^ b * if hecke121F1 (a + 1) b = M then 1 else 0) =
        (if triNat a = M then (1 : ℤ) else 0) +
        ∑ b ∈ Finset.range (M + 1), (-1 : ℤ) ^ (b + 1) * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0 := by
      intro a
      rw [Finset.sum_range_succ' (fun b ↦ (-1 : ℤ) ^ b * if hecke121F1 (a + 1) b = M then 1 else 0),
        hb0 a, pow_zero, one_mul, add_comm]
    simp_rw [hsplit_b]
    rw [Finset.sum_add_distrib]
    ring
  rw [hpeel]
  -- Swap a ↔ b in the second sum and merge with interior!
  have hswap_neg :
      (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ b * if hecke121F1 (b + 1) (a + 1) = M then 1 else 0) =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ a * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0 := by
    rw [Finset.sum_comm]
  rw [hswap_neg]
  have hmerge :
      (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ (b + 1) * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0) +
      (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ a * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0) =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        ((-1 : ℤ) ^ a - (-1 : ℤ) ^ b) * if hecke121F1 (a + 1) (b + 1) = M then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pow_succ]; ring
  rw [add_assoc, hmerge, hecke121F1_int_interior M]
  -- Evaluate the two triNat boundary sums!
  have hpsi_range : ∀ K, M < K →
      (∑ a ∈ Finset.range K, if triNat a = M then (1 : ℤ) else 0) = (ramanujanPsi ℤ).coeff M := by
    intro K hK
    rw [coeff_ramanujanPsi]
    by_cases he : ∃ k, triNat k = M
    · obtain ⟨k, rfl⟩ := he
      rw [ite_eq_left ⟨k, rfl⟩, Finset.sum_eq_single k]
      · simp
      · intro t _ hne
        rw [ite_eq_right]; intro heq
        have h1 := two_mul_triNat t; have h2 := two_mul_triNat k
        exact hne (by nlinarith)
      · intro hnot
        have h2 := two_mul_triNat k
        have hkle : k ≤ triNat k + 1 := by nlinarith
        -- Wait: if k = 1, triNat 1 = 1, K ≥ 2 > 1; if k = 0, K ≥ 1 > 0; if k ≥ 2, k ≤ triNat k < K!
        have hklt : k < K := by
          rcases lt_or_ge k 2 with hk2 | hk2
          · interval_cases k
            · omega
            · have : triNat 1 = 1 := rfl; omega
          · nlinarith
        exact absurd (Finset.mem_range.mpr hklt) hnot
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [ite_eq_right]; intro ht; exact he ⟨t, ht⟩
  have htri_alt :
      (∑ b ∈ Finset.range (M + 2), (-1 : ℤ) ^ b * if triNat b = M then 1 else 0) =
      (ramanujanPsi ℤ).coeff M -
        2 * ∑ r ∈ Finset.range (M + 1), if triNat (2 * r + 1) = M then (1 : ℤ) else 0 := by
    have h1 : ∀ b : ℕ, (-1 : ℤ) ^ b * (if triNat b = M then 1 else 0) =
        (if triNat b = M then (1 : ℤ) else 0) -
          (if b % 2 = 1 then 2 * if triNat b = M then (1 : ℤ) else 0 else 0) := by
      intro b
      rcases Nat.even_or_odd b with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hmod : ¬ (t + t) % 2 = 1 := by omega
        rw [ite_eq_right hmod, show t + t = 2 * t by ring, pow_mul,
          show (-1 : ℤ) ^ 2 = 1 by ring, one_pow, one_mul, sub_zero]
      · have hmod : (2 * t + 1) % 2 = 1 := by omega
        rw [ite_eq_left hmod, pow_succ, pow_mul, show (-1 : ℤ) ^ 2 = 1 by ring, one_pow]
        ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, hpsi_range (M + 2) (by omega)]
    congr 1
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hL_f :
        (∑ b ∈ (Finset.range (M + 2)).filter (fun b ↦ b % 2 = 1),
          2 * if triNat b = M then (1 : ℤ) else 0) =
        ∑ b ∈ ((Finset.range (M + 2)).filter (fun b ↦ b % 2 = 1)).filter (fun b ↦ triNat b = M),
          (2 : ℤ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> ring
    have hR_f :
        (∑ r ∈ Finset.range (M + 1), 2 * if triNat (2 * r + 1) = M then (1 : ℤ) else 0) =
        ∑ r ∈ (Finset.range (M + 1)).filter (fun r ↦ triNat (2 * r + 1) = M), (2 : ℤ) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
    rw [hL_f, hR_f]
    refine Finset.sum_bij (fun b _ ↦ b / 2) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      have h2b : 2 * (b / 2) + 1 = b := by omega
      exact ⟨by omega, by rw [h2b]; exact hb.2⟩
    · intro b1 hb1 b2 hb2 h
      simp only [Finset.mem_filter] at hb1 hb2; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have h2t := two_mul_triNat (2 * r + 1)
      rw [hr.2] at h2t
      refine ⟨2 * r + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by nlinarith, by omega⟩, hr.2⟩
    · intro _ _; rfl
  rw [htri_alt, hpsi_range (M + 1) (by omega)]
  -- Evaluate (ramanujanPsi ℤ * psi6 ℤ).coeff M!
  have hpsi6_c : (ramanujanPsi ℤ * psi6 ℤ).coeff M =
      ∑ r ∈ Finset.range (M + 1), (-1 : ℤ) ^ r *
        ((if 3 * r * r + 3 * r + 1 = M then (1 : ℤ) else 0) +
          2 * ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
            if 3 * r * r + 3 * r + 1 - (j + 1) * (j + 1) = M then 1 else 0) := by
    rw [ramanujanPsi_mul_psi6_eq_hecke ℤ, coeff_psSum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hneg_c : ∀ (k : ℕ) (f : ℤ⟦X⟧), ((-1 : ℤ⟦X⟧) ^ k * f).coeff M = (-1 : ℤ) ^ k * f.coeff M := by
      intro k f
      have h1 : (-1 : ℤ⟦X⟧) ^ k = PowerSeries.C ((-1 : ℤ) ^ k) := by rw [map_pow, map_neg, map_one]
      rw [h1, PowerSeries.coeff_C_mul]
    have htwo_c : ∀ (f : ℤ⟦X⟧), ((2 : ℤ⟦X⟧) * f).coeff M = 2 * f.coeff M := by
      intro f
      have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) := (map_ofNat (PowerSeries.C (R := ℤ)) 2).symm
      rw [h2, PowerSeries.coeff_C_mul]
    rw [mul_assoc, hneg_c, heckeSPoly_eq_sum, mul_add, ← pow_add,
      show 2 * r * r + 3 * r + 1 + r * r = 3 * r * r + 3 * r + 1 by ring, map_add,
      PowerSeries.coeff_X_pow]
    congr 1
    congr 1
    · congr 1; exact propext ⟨Eq.symm, Eq.symm⟩
    · rw [show (X : ℤ⟦X⟧) ^ (2 * r * r + 3 * r + 1) * (2 * ∑ j ∈ Finset.range r,
            (-1 : ℤ⟦X⟧) ^ (j + 1) * (X : ℤ⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) =
          2 * ((X : ℤ⟦X⟧) ^ (2 * r * r + 3 * r + 1) * ∑ j ∈ Finset.range r,
            (-1 : ℤ⟦X⟧) ^ (j + 1) * (X : ℤ⟦X⟧) ^ (r * r - (j + 1) * (j + 1))) by ring,
        htwo_c, Finset.mul_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j + 1 ≤ r := Finset.mem_range.mp hj
      have hsq : (j + 1) * (j + 1) ≤ r * r := Nat.mul_le_mul hjle hjle
      rw [mul_left_comm, hneg_c, ← pow_add, PowerSeries.coeff_X_pow,
        show 2 * r * r + 3 * r + 1 + (r * r - (j + 1) * (j + 1)) =
          3 * r * r + 3 * r + 1 - (j + 1) * (j + 1) by
            zify [hsq, (by nlinarith : (j + 1) * (j + 1) ≤ 3 * r * r + 3 * r + 1)]; ring]
      congr 1; congr 1; exact propext ⟨Eq.symm, Eq.symm⟩
  rw [hpsi6_c]
  -- Combine r = 0 and r = r' + 1 on both sides!
  rw [Finset.sum_range_succ' (fun r ↦ if triNat (2 * r + 1) = M then (1 : ℤ) else 0),
      Finset.sum_range_succ' (fun r ↦ (-1 : ℤ) ^ r *
        ((if 3 * r * r + 3 * r + 1 = M then (1 : ℤ) else 0) +
          2 * ∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
            if 3 * r * r + 3 * r + 1 - (j + 1) * (j + 1) = M then 1 else 0))]
  have htri1 : triNat 1 = 1 := rfl
  simp only [mul_zero, zero_add, htri1, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
    add_zero]
  have hcomb :
      (∑ r ∈ Finset.range M, if triNat (2 * (r + 1) + 1) = M then (1 : ℤ) else 0) +
      (∑ r ∈ Finset.range M, (-1 : ℤ) ^ (r + 1) *
        ((if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 = M then (1 : ℤ) else 0) +
         (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (j + 1) *
            if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) +
         (∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
            if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0))) =
      ∑ r ∈ Finset.range M, (-1 : ℤ) ^ (r + 1) *
        ((if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 = M then (1 : ℤ) else 0) +
          2 * ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (j + 1) *
            if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlast :
        (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (j + 1) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) =
        (∑ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
          if 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (j + 1) * (j + 1) = M then 1 else 0) +
        (-1 : ℤ) ^ (r + 1) * if triNat (2 * (r + 1) + 1) = M then 1 else 0 := by
      rw [Finset.sum_range_succ]
      congr 1; congr 1
      have htri_eq : 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (r + 1) * (r + 1) =
          triNat (2 * (r + 1) + 1) := by
        have ht := two_mul_triNat (2 * (r + 1) + 1)
        have hle : (r + 1) * (r + 1) ≤ 3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 := by nlinarith
        have h2 : 2 * (3 * (r + 1) * (r + 1) + 3 * (r + 1) + 1 - (r + 1) * (r + 1)) =
            2 * triNat (2 * (r + 1) + 1) := by
          rw [ht]; zify [hle]; ring
        omega
      rw [htri_eq]
    have hsq1 : (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ (r + 1) = 1 := by
      rw [← pow_add, show r + 1 + (r + 1) = 2 * (r + 1) by ring, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 by ring, one_pow]
    linear_combination -(if triNat (2 * (r + 1) + 1) = M then (1 : ℤ) else 0) * hsq1 -
      (-1 : ℤ) ^ (r + 1) * hlast
  linear_combination -2 * hcomb

private lemma hecke121_y1_LHS_pos (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 7 - 2 * a),
          (-1 : ℤ) ^ b * if (hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = N then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
      ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
        (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121F1 a b = N then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hExp : ∀ (d : ℤ) (a b : ℕ),
      hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ) =
        pentInt ((a : ℤ) - d) + (hecke121F1 a b : ℤ) := by
    intro d a b
    have h1 := two_mul_hecke121ExpL' d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)
    have h2 := two_mul_pentInt ((a : ℤ) - d)
    have h3 : (2 * (hecke121F1 a b : ℤ)) =
        (a : ℤ) * ((a : ℤ) - 1) + 4 * (a : ℤ) * (b : ℤ) + (b : ℤ) * ((b : ℤ) + 1) := by
      have ht := two_mul_hecke121F1 a b
      cases a with
      | zero => simp at ht ⊢; exact_mod_cast ht
      | succ n =>
        rw [Nat.add_sub_cancel] at ht
        have htz : (2 * (hecke121F1 (n + 1) b : ℤ)) =
            ((n : ℤ) + 1) * (n : ℤ) + 4 * ((n : ℤ) + 1) * (b : ℤ) + (b : ℤ) * ((b : ℤ) + 1) := by
          exact_mod_cast ht
        push_cast; linarith
    linarith
  have hrew :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 7 - 2 * a),
            (-1 : ℤ) ^ b * if (hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = N then 1 else 0) =
      ∑ x ∈ (((Finset.Icc (-(D : ℤ)) (D : ℤ)).sigma fun d ↦
          Finset.range (2 * N + 3 * d.natAbs + 7)).sigma
          fun da ↦ Finset.range (2 * N + 3 * da.1.natAbs + 7 - 2 * da.2)).filter
          (fun x ↦ (pentInt ((x.1.2 : ℤ) - x.1.1)).toNat + hecke121F1 x.1.2 x.2 = N),
        (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hE := hExp x.1.1 x.1.2 x.2
    have hnn := pentInt_nonneg ((x.1.2 : ℤ) - x.1.1)
    have hiff : (hecke121ExpL x.1.1 (2 * (x.1.2 : ℤ) + (x.2 : ℤ)) (x.1.2 : ℤ)).toNat = N ↔
        (pentInt ((x.1.2 : ℤ) - x.1.1)).toNat + hecke121F1 x.1.2 x.2 = N := by omega
    by_cases hcond : (pentInt ((x.1.2 : ℤ) - x.1.1)).toNat + hecke121F1 x.1.2 x.2 = N
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]
    · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, mul_zero]
  have hR_f :
      (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121F1 a b = N then 1 else 0) =
      ∑ y ∈ (((Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).sigma fun k ↦ Finset.range (N + 2)).sigma
          fun ka ↦ Finset.range (N + 2)).filter
          (fun y ↦ (pentInt y.1.1).toNat + hecke121F1 y.1.2 y.2 = N),
        (-1 : ℤ) ^ y.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
  rw [hrew, hR_f]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨(x.1.2 : ℤ) - x.1.1, x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨_, hEq⟩ := hx
    have hpk := natAbs_le_pentInt ((x.1.2 : ℤ) - x.1.1)
    have hpk_nn := pentInt_nonneg ((x.1.2 : ℤ) - x.1.1)
    have hF := two_mul_hecke121F1 x.1.2 x.2
    have ha_bd : x.1.2 < N + 2 := by
      cases h : x.1.2 with
      | zero => omega
      | succ n =>
        rw [h] at hEq
        rw [h, Nat.add_sub_cancel] at hF
        rcases lt_or_ge n 2 with hn | hn
        · interval_cases n <;> nlinarith
        · nlinarith
    exact ⟨⟨⟨⟨by omega, by omega⟩, ha_bd⟩, by nlinarith⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : (x1.1.2 : ℤ) - x1.1.1 = (x2.1.2 : ℤ) - x2.1.1 := congrArg (fun z ↦ z.1.1) h
    exact Sigma.ext (Sigma.ext (by omega) (heq_of_eq h12)) (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨_, hEq⟩ := hy
    set d : ℤ := (y.1.2 : ℤ) - y.1.1
    have hpk := natAbs_le_pentInt y.1.1
    have hpk_nn := pentInt_nonneg y.1.1
    have hF := two_mul_hecke121F1 y.1.2 y.2
    have h2ab : 2 * y.1.2 + y.2 ≤ 2 * hecke121F1 y.1.2 y.2 + 2 := by
      cases h : y.1.2 with
      | zero => rw [h] at hF; simp at hF; nlinarith
      | succ n =>
        rw [h, Nat.add_sub_cancel] at hF
        have hsq : 0 ≤ ((n : ℤ) - 1) ^ 2 := sq_nonneg _
        have hFz : (2 * (hecke121F1 (n + 1) y.2 : ℤ)) =
            ((n : ℤ) + 1) * (n : ℤ) + 4 * ((n : ℤ) + 1) * (y.2 : ℤ) + (y.2 : ℤ) * ((y.2 : ℤ) + 1) := by
          exact_mod_cast hF
        zify; nlinarith
    have ha_le : y.1.2 ≤ N + 1 := by
      cases h : y.1.2 with
      | zero => omega
      | succ n =>
        rw [h] at hEq
        rw [h, Nat.add_sub_cancel] at hF
        rcases lt_or_ge n 2 with hn | hn
        · interval_cases n <;> nlinarith
        · nlinarith
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      have hback : (y.1.2 : ℤ) - d = y.1.1 := by dsimp only [d]; omega
      exact ⟨⟨⟨⟨by dsimp only [D, d]; omega, by dsimp only [D, d]; omega⟩, by omega⟩, by omega⟩,
        by rw [hback]; exact hEq⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y1_LHS_neg (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 6 - 2 * (a + 1)),
          (-1 : ℤ) ^ b *
            if (hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat = N
              then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121F1 (b + 1) (a + 1) = N then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hExp : ∀ (d : ℤ) (a b : ℕ),
      hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ)) =
        pentInt (-(d + ((a + 1 : ℕ) : ℤ))) + (hecke121F1 (b + 1) (a + 1) : ℤ) := by
    intro d a b
    have h1 := two_mul_hecke121ExpL' d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))
    have h2 := two_mul_pentInt (-(d + ((a + 1 : ℕ) : ℤ)))
    have h3 : (2 * (hecke121F1 (b + 1) (a + 1) : ℤ)) =
        ((b : ℤ) + 1) * (b : ℤ) + 4 * ((b : ℤ) + 1) * ((a : ℤ) + 1) + ((a : ℤ) + 1) * ((a : ℤ) + 2) := by
      have ht := two_mul_hecke121F1 (b + 1) (a + 1)
      rw [Nat.add_sub_cancel] at ht
      exact_mod_cast ht
    push_cast at h1 h2 ⊢; linarith
  have hrew :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 6 - 2 * (a + 1)),
            (-1 : ℤ) ^ b *
              if (hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat = N
                then 1 else 0) =
      ∑ x ∈ (((Finset.Icc (-(D : ℤ)) (D : ℤ)).sigma fun d ↦
          Finset.range (2 * N + 3 * d.natAbs + 7)).sigma
          fun da ↦ Finset.range (2 * N + 3 * da.1.natAbs + 6 - 2 * (da.2 + 1))).filter
          (fun x ↦ (pentInt (-(x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ)))).toNat + hecke121F1 (x.2 + 1) (x.1.2 + 1) = N),
        (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hE := hExp x.1.1 x.1.2 x.2
    have hnn := pentInt_nonneg (-(x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ)))
    have hiff : (hecke121ExpL x.1.1 (-(2 * ((x.1.2 + 1 : ℕ) : ℤ) + ((x.2 + 1 : ℕ) : ℤ)))
        (-((x.1.2 + 1 : ℕ) : ℤ))).toNat = N ↔
        (pentInt (-(x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ)))).toNat + hecke121F1 (x.2 + 1) (x.1.2 + 1) = N := by omega
    by_cases hcond : (pentInt (-(x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ)))).toNat + hecke121F1 (x.2 + 1) (x.1.2 + 1) = N
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]
    · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, mul_zero]
  have hR_f :
      (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b * if (pentInt k).toNat + hecke121F1 (b + 1) (a + 1) = N then 1 else 0) =
      ∑ y ∈ (((Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).sigma fun k ↦ Finset.range (N + 1)).sigma
          fun ka ↦ Finset.range (N + 1)).filter
          (fun y ↦ (pentInt y.1.1).toNat + hecke121F1 (y.2 + 1) (y.1.2 + 1) = N),
        (-1 : ℤ) ^ y.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
  rw [hrew, hR_f]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨-(x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ)), x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨_, hEq⟩ := hx
    have hpk := natAbs_le_pentInt (-(x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ)))
    have hpk_nn := pentInt_nonneg (-(x.1.1 + ((x.1.2 + 1 : ℕ) : ℤ)))
    have hF := two_mul_hecke121F1 (x.2 + 1) (x.1.2 + 1)
    rw [Nat.add_sub_cancel] at hF
    exact ⟨⟨⟨⟨by omega, by omega⟩, by nlinarith⟩, by nlinarith⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : -(x1.1.1 + ((x1.1.2 + 1 : ℕ) : ℤ)) = -(x2.1.1 + ((x2.1.2 + 1 : ℕ) : ℤ)) :=
      congrArg (fun z ↦ z.1.1) h
    exact Sigma.ext (Sigma.ext (by omega) (heq_of_eq h12)) (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨_, hEq⟩ := hy
    set d : ℤ := -y.1.1 - ((y.1.2 + 1 : ℕ) : ℤ)
    have hpk := natAbs_le_pentInt y.1.1
    have hpk_nn := pentInt_nonneg y.1.1
    have hF := two_mul_hecke121F1 (y.2 + 1) (y.1.2 + 1)
    rw [Nat.add_sub_cancel] at hF
    have h2ab : 2 * (y.1.2 + 1) + y.2 < 2 * hecke121F1 (y.2 + 1) (y.1.2 + 1) + 1 := by nlinarith
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      have hback : -(d + ((y.1.2 + 1 : ℕ) : ℤ)) = y.1.1 := by dsimp only [d]; omega
      exact ⟨⟨⟨⟨by dsimp only [D, d]; omega, by dsimp only [D, d]; omega⟩, by omega⟩, by omega⟩,
        by rw [hback]; exact hEq⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y1_LHS (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      (heckeSlicePS ℤ (hecke121ExpL d) d).coeff N) =
    2 * (fTheta (X : ℤ⟦X⟧) (X ^ 2) * (ramanujanPsi ℤ - ramanujanPsi ℤ * psi6 ℤ)).coeff N := by
  set D : ℕ := 2 * N + 10
  have hsplit :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), (heckeSlicePS ℤ (hecke121ExpL d) d).coeff N) =
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 7 - 2 * a),
            (-1 : ℤ) ^ b * if (hecke121ExpL d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = N then 1 else 0) +
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 6 - 2 * (a + 1)),
            (-1 : ℤ) ^ b *
              if (hecke121ExpL d (-(2 * ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ))) (-((a + 1 : ℕ) : ℤ))).toNat = N
                then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ coeff_heckeSlicePS_eq_quadrants (hecke121ExpL d) d N
  rw [hsplit, hecke121_y1_LHS_pos N, hecke121_y1_LHS_neg N, fTheta_X_X_sq_eq_bilat ℤ,
    PowerSeries.coeff_mul, Finset.mul_sum]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal N,
      2 * ((fTheta12Series ℤ).coeff x.1 * (ramanujanPsi ℤ - ramanujanPsi ℤ * psi6 ℤ).coeff x.2) =
      (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          (if (pentInt k).toNat = x.1 then (1 : ℤ) else 0) *
            ((-1 : ℤ) ^ b * if hecke121F1 a b = x.2 then 1 else 0)) +
      (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (if (pentInt k).toNat = x.1 then (1 : ℤ) else 0) *
            ((-1 : ℤ) ^ b * if hecke121F1 (b + 1) (a + 1) = x.2 then 1 else 0)) := by
    intro x hx
    have hx1 : x.1 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_right x.1 x.2
    have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
    rw [mul_left_comm, map_sub, ← hecke121_y1_psi6_coeff x.2,
      coeff_fTheta12Series_eq_Icc ℤ x.1 (by omega : x.1 < N + 1)]
    have hpad1 :
        (∑ a ∈ Finset.range (x.2 + 2), ∑ b ∈ Finset.range (x.2 + 2),
          (-1 : ℤ) ^ b * if hecke121F1 a b = x.2 then 1 else 0) =
        ∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          (-1 : ℤ) ^ b * if hecke121F1 a b = x.2 then 1 else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) (fun a _ ha ↦ ?_) |>.trans
        (Finset.sum_congr rfl fun a _ ↦
          Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb ↦ ?_)
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [Finset.mem_range, not_lt] at ha
        rw [ite_eq_right (fun h ↦ by
          have hF := two_mul_hecke121F1 a b
          cases a with
          | zero => omega
          | succ n => rw [Nat.add_sub_cancel] at hF; nlinarith), mul_zero]
      · rw [Finset.mem_range, not_lt] at hb
        rw [ite_eq_right (fun h ↦ by have hF := two_mul_hecke121F1 a b; nlinarith), mul_zero]
    have hpad2 :
        (∑ a ∈ Finset.range (x.2 + 1), ∑ b ∈ Finset.range (x.2 + 1),
          (-1 : ℤ) ^ b * if hecke121F1 (b + 1) (a + 1) = x.2 then 1 else 0) =
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b * if hecke121F1 (b + 1) (a + 1) = x.2 then 1 else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) (fun a _ ha ↦ ?_) |>.trans
        (Finset.sum_congr rfl fun a _ ↦
          Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb ↦ ?_)
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [Finset.mem_range, not_lt] at ha
        rw [ite_eq_right (fun h ↦ by
          have hF := two_mul_hecke121F1 (b + 1) (a + 1); rw [Nat.add_sub_cancel] at hF; nlinarith), mul_zero]
      · rw [Finset.mem_range, not_lt] at hb
        rw [ite_eq_right (fun h ↦ by
          have hF := two_mul_hecke121F1 (b + 1) (a + 1); rw [Nat.add_sub_cancel] at hF; nlinarith), mul_zero]
    rw [hpad1, hpad2, mul_add, Finset.sum_mul_sum, Finset.sum_mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
      refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hcoll : ∀ (A B : ℕ) (F : ℕ → ℕ → ℕ),
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
        ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
          ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
            (if (pentInt k).toNat = x.1 then (1 : ℤ) else 0) *
              ((-1 : ℤ) ^ b * if F a b = x.2 then 1 else 0)) =
      ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
          (-1 : ℤ) ^ b * if (pentInt k).toNat + F a b = N then 1 else 0 := by
    intro A B F
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : (pentInt k).toNat + F a b = N
    · rw [ite_eq_left h, Finset.sum_eq_single ((pentInt k).toNat, F a b)]
      · simp
      · intro x _ hne
        split_ifs with h1 h2
        · exact absurd (Prod.ext h1.symm h2.symm) hne
        · simp
        · simp
        · simp
      · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hnot
    · rw [ite_eq_right h, mul_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      split_ifs with h1 h2
      · exact absurd (by omega) h
      · simp
      · simp
      · simp
  rw [hcoll, hcoll]

private lemma hecke121_y1_RHS_pos (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
        ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 7 - 2 * a),
          (-1 : ℤ) ^ b * if (hecke121ExpR d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = N then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ b * if triInt k + ((pentInt (-(a : ℤ))).toNat + (3 * a + 1) * b) = N then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hExp : ∀ (d : ℤ) (a b : ℕ),
      hecke121ExpR d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ) =
        (triInt (d + (b : ℤ) - (a : ℤ) - 1) : ℤ) + pentInt (-(a : ℤ)) + ((3 * a + 1) * b : ℕ) := by
    intro d a b
    have h1 := two_mul_hecke121ExpR' d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)
    have h2 := two_mul_triInt_z (d + (b : ℤ) - (a : ℤ) - 1)
    have h3 := two_mul_pentInt (-(a : ℤ))
    push_cast; linarith
  have hrew :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 7 - 2 * a),
            (-1 : ℤ) ^ b * if (hecke121ExpR d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = N then 1 else 0) =
      ∑ x ∈ (((Finset.Icc (-(D : ℤ)) (D : ℤ)).sigma fun d ↦
          Finset.range (2 * N + 3 * d.natAbs + 7)).sigma
          fun da ↦ Finset.range (2 * N + 3 * da.1.natAbs + 7 - 2 * da.2)).filter
          (fun x ↦ triInt (x.1.1 + (x.2 : ℤ) - (x.1.2 : ℤ) - 1) +
            ((pentInt (-(x.1.2 : ℤ))).toNat + (3 * x.1.2 + 1) * x.2) = N),
        (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hE := hExp x.1.1 x.1.2 x.2
    have hnn := pentInt_nonneg (-(x.1.2 : ℤ))
    have hiff : (hecke121ExpR x.1.1 (2 * (x.1.2 : ℤ) + (x.2 : ℤ)) (x.1.2 : ℤ)).toNat = N ↔
        triInt (x.1.1 + (x.2 : ℤ) - (x.1.2 : ℤ) - 1) +
          ((pentInt (-(x.1.2 : ℤ))).toNat + (3 * x.1.2 + 1) * x.2) = N := by omega
    by_cases hcond : triInt (x.1.1 + (x.2 : ℤ) - (x.1.2 : ℤ) - 1) +
        ((pentInt (-(x.1.2 : ℤ))).toNat + (3 * x.1.2 + 1) * x.2) = N
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]
    · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, mul_zero]
  have hR_f :
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b * if triInt k + ((pentInt (-(a : ℤ))).toNat + (3 * a + 1) * b) = N then 1 else 0) =
      ∑ y ∈ (((Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ)).sigma fun k ↦ Finset.range (N + 1)).sigma
          fun ka ↦ Finset.range (N + 1)).filter
          (fun y ↦ triInt y.1.1 + ((pentInt (-(y.1.2 : ℤ))).toNat + (3 * y.1.2 + 1) * y.2) = N),
        (-1 : ℤ) ^ y.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
  rw [hrew, hR_f]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨x.1.1 + (x.2 : ℤ) - (x.1.2 : ℤ) - 1, x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨_, hEq⟩ := hx
    have hta := triInt_abs (x.1.1 + (x.2 : ℤ) - (x.1.2 : ℤ) - 1)
    have hpa := natAbs_le_pentInt (-(x.1.2 : ℤ))
    have hpa_nn := pentInt_nonneg (-(x.1.2 : ℤ))
    have hb_le : x.2 ≤ (3 * x.1.2 + 1) * x.2 := Nat.le_mul_of_pos_left x.2 (by omega)
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : x1.1.1 + (x1.2 : ℤ) - (x1.1.2 : ℤ) - 1 = x2.1.1 + (x2.2 : ℤ) - (x2.1.2 : ℤ) - 1 :=
      congrArg (fun z ↦ z.1.1) h
    exact Sigma.ext (Sigma.ext (by omega) (heq_of_eq h12)) (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨_, hEq⟩ := hy
    set d : ℤ := y.1.1 + (y.1.2 : ℤ) + 1 - (y.2 : ℤ)
    have hta := triInt_abs y.1.1
    have hpa := natAbs_le_pentInt (-(y.1.2 : ℤ))
    have hpa_nn := pentInt_nonneg (-(y.1.2 : ℤ))
    have hb_le : y.2 ≤ (3 * y.1.2 + 1) * y.2 := Nat.le_mul_of_pos_left y.2 (by omega)
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      have hback : d + (y.2 : ℤ) - (y.1.2 : ℤ) - 1 = y.1.1 := by dsimp only [d]; omega
      exact ⟨⟨⟨⟨by dsimp only [D, d]; omega, by dsimp only [D, d]; omega⟩, by omega⟩, by omega⟩,
        by rw [hback]; exact hEq⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y1_RHS_neg (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      ∑ m ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
        ∑ j ∈ Finset.range (2 * N + 3 * d.natAbs + 6 - 2 * (m + 1)),
          (-1 : ℤ) ^ j *
            if (hecke121ExpR d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ))).toNat = N
              then 1 else 0) =
    ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
      ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ j *
          if triInt k + ((pentInt ((m + 1 : ℕ) : ℤ)).toNat + (3 * m + 2) * (j + 1)) = N then 1 else 0 := by
  set D : ℕ := 2 * N + 10
  have hExp : ∀ (d : ℤ) (m j : ℕ),
      hecke121ExpR d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ)) =
        (triInt (d + (m : ℤ) - (j : ℤ) - 1) : ℤ) +
          pentInt ((m + 1 : ℕ) : ℤ) + ((3 * m + 2) * (j + 1) : ℕ) := by
    intro d m j
    have h1 := two_mul_hecke121ExpR' d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ))
    have h2 := two_mul_triInt_z (d + (m : ℤ) - (j : ℤ) - 1)
    have h3 := two_mul_pentInt ((m + 1 : ℕ) : ℤ)
    push_cast at h1 h2 h3 ⊢; linarith
  have hrew :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ m ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ j ∈ Finset.range (2 * N + 3 * d.natAbs + 6 - 2 * (m + 1)),
            (-1 : ℤ) ^ j *
              if (hecke121ExpR d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ))).toNat = N
                then 1 else 0) =
      ∑ x ∈ (((Finset.Icc (-(D : ℤ)) (D : ℤ)).sigma fun d ↦
          Finset.range (2 * N + 3 * d.natAbs + 7)).sigma
          fun dm ↦ Finset.range (2 * N + 3 * dm.1.natAbs + 6 - 2 * (dm.2 + 1))).filter
          (fun x ↦ triInt (x.1.1 + (x.1.2 : ℤ) - (x.2 : ℤ) - 1) +
            ((pentInt ((x.1.2 + 1 : ℕ) : ℤ)).toNat + (3 * x.1.2 + 2) * (x.2 + 1)) = N),
        (-1 : ℤ) ^ x.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hE := hExp x.1.1 x.1.2 x.2
    have hnn := pentInt_nonneg ((x.1.2 + 1 : ℕ) : ℤ)
    have hiff : (hecke121ExpR x.1.1 (-(2 * ((x.1.2 + 1 : ℕ) : ℤ) + ((x.2 + 1 : ℕ) : ℤ)))
        (-((x.1.2 + 1 : ℕ) : ℤ))).toNat = N ↔
        triInt (x.1.1 + (x.1.2 : ℤ) - (x.2 : ℤ) - 1) +
          ((pentInt ((x.1.2 + 1 : ℕ) : ℤ)).toNat + (3 * x.1.2 + 2) * (x.2 + 1)) = N := by omega
    by_cases hcond : triInt (x.1.1 + (x.1.2 : ℤ) - (x.2 : ℤ) - 1) +
        ((pentInt ((x.1.2 + 1 : ℕ) : ℤ)).toNat + (3 * x.1.2 + 2) * (x.2 + 1)) = N
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]
    · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond, mul_zero]
  have hR_f :
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ j *
            if triInt k + ((pentInt ((m + 1 : ℕ) : ℤ)).toNat + (3 * m + 2) * (j + 1)) = N then 1 else 0) =
      ∑ y ∈ (((Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ)).sigma fun k ↦ Finset.range (N + 1)).sigma
          fun km ↦ Finset.range (N + 1)).filter
          (fun y ↦ triInt y.1.1 + ((pentInt ((y.1.2 + 1 : ℕ) : ℤ)).toNat + (3 * y.1.2 + 2) * (y.2 + 1)) = N),
        (-1 : ℤ) ^ y.2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
  rw [hrew, hR_f]
  refine Finset.sum_bij (fun x _ ↦ ⟨⟨x.1.1 + (x.1.2 : ℤ) - (x.2 : ℤ) - 1, x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨_, hEq⟩ := hx
    have hta := triInt_abs (x.1.1 + (x.1.2 : ℤ) - (x.2 : ℤ) - 1)
    have hpm := natAbs_le_pentInt ((x.1.2 + 1 : ℕ) : ℤ)
    have hpm_nn := pentInt_nonneg ((x.1.2 + 1 : ℕ) : ℤ)
    have hj_le : x.2 + 1 ≤ (3 * x.1.2 + 2) * (x.2 + 1) := Nat.le_mul_of_pos_left (x.2 + 1) (by omega)
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hEq⟩
  · intro x1 _ x2 _ h
    have h2 : x1.2 = x2.2 := congrArg Sigma.snd h
    have h12 : x1.1.2 = x2.1.2 := congrArg (fun z ↦ z.1.2) h
    have h11 : x1.1.1 + (x1.1.2 : ℤ) - (x1.2 : ℤ) - 1 = x2.1.1 + (x2.1.2 : ℤ) - (x2.2 : ℤ) - 1 :=
      congrArg (fun z ↦ z.1.1) h
    exact Sigma.ext (Sigma.ext (by omega) (heq_of_eq h12)) (heq_of_eq h2)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
    obtain ⟨_, hEq⟩ := hy
    set d : ℤ := y.1.1 + (y.2 : ℤ) + 1 - (y.1.2 : ℤ)
    have hta := triInt_abs y.1.1
    have hpm := natAbs_le_pentInt ((y.1.2 + 1 : ℕ) : ℤ)
    have hpm_nn := pentInt_nonneg ((y.1.2 + 1 : ℕ) : ℤ)
    have hj_le : y.2 + 1 ≤ (3 * y.1.2 + 2) * (y.2 + 1) := Nat.le_mul_of_pos_left (y.2 + 1) (by omega)
    refine ⟨⟨⟨d, y.1.2⟩, y.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      have hback : d + (y.1.2 : ℤ) - (y.2 : ℤ) - 1 = y.1.1 := by dsimp only [d]; omega
      exact ⟨⟨⟨⟨by dsimp only [D, d]; omega, by dsimp only [D, d]; omega⟩, by omega⟩, by omega⟩,
        by rw [hback]; exact hEq⟩
    · exact Sigma.ext (Sigma.ext (by dsimp only [d]; omega) (heq_of_eq rfl)) (heq_of_eq rfl)
  · intro x _; rfl

private lemma hecke121_y1_RHS (N : ℕ) :
    (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
      (heckeSlicePS ℤ (hecke121ExpR d) d).coeff N) =
    2 * (ramanujanPsi ℤ * (fTheta (X : ℤ⟦X⟧) (X ^ 2) -
      psSum fun n ↦ (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) *
          PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
        (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1)).coeff N := by
  set D : ℕ := 2 * N + 10
  have hsplit :
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), (heckeSlicePS ℤ (hecke121ExpR d) d).coeff N) =
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ a ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ b ∈ Finset.range (2 * N + 3 * d.natAbs + 7 - 2 * a),
            (-1 : ℤ) ^ b * if (hecke121ExpR d (2 * (a : ℤ) + (b : ℤ)) (a : ℤ)).toNat = N then 1 else 0) +
      (∑ d ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
        ∑ m ∈ Finset.range (2 * N + 3 * d.natAbs + 7),
          ∑ j ∈ Finset.range (2 * N + 3 * d.natAbs + 6 - 2 * (m + 1)),
            (-1 : ℤ) ^ j *
              if (hecke121ExpR d (-(2 * ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ))) (-((m + 1 : ℕ) : ℤ))).toNat = N
                then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ coeff_heckeSlicePS_eq_quadrants (hecke121ExpR d) d N
  rw [hsplit, hecke121_y1_RHS_pos N, hecke121_y1_RHS_neg N]
  -- Rewrite f(q, q²) - RHS_004_03 as psSum of the two geometric pieces!
  have hdiff_ps :
      fTheta (X : ℤ⟦X⟧) (X ^ 2) -
        psSum (fun n ↦ (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
          (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1) =
      psSum (fun n ↦ (X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
          (X : ℤ⟦X⟧) ^ ((pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2)) *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1) := by
    have hf_split : fTheta (X : ℤ⟦X⟧) (X ^ 2) =
        psSum fun n ↦ (X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat +
          (X : ℤ⟦X⟧) ^ (pentInt ((n + 1 : ℕ) : ℤ)).toNat := by
      rw [fTheta_X_X_sq_eq_bilat ℤ]
      ext d
      rw [coeff_fTheta12Series_eq_Icc ℤ d (K := d + 1) (by omega)]
      have hord : ∀ (n j : ℕ), j < n →
          ((X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat +
            (X : ℤ⟦X⟧) ^ (pentInt ((n + 1 : ℕ) : ℤ)).toNat).coeff j = 0 := by
        intro n j hj
        have h1 := natAbs_le_pentInt (-(n : ℤ)); have h1n := pentInt_nonneg (-(n : ℤ))
        have h2 := natAbs_le_pentInt ((n + 1 : ℕ) : ℤ); have h2n := pentInt_nonneg ((n + 1 : ℕ) : ℤ)
        rw [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      rw [coeff_psSum_eq_sum hord (by omega : d < d + 1), map_sum]
      have hIcc : Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) =
          (Finset.range (d + 2)).image (fun n : ℕ ↦ -(n : ℤ)) ∪
            (Finset.range (d + 1)).image (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hk : k ≤ 0
          · left; exact ⟨(-k).toNat, by omega, by omega⟩
          · right; exact ⟨(k - 1).toNat, by omega, by omega⟩
        · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.range (d + 2)).image (fun n : ℕ ↦ -(n : ℤ)))
          ((Finset.range (d + 1)).image (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ))) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_image] at h1 h2
        rcases h1 with ⟨n1, _, rfl⟩; rcases h2 with ⟨n2, _, h⟩; omega
      rw [hIcc, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h ↦ by omega),
        Finset.sum_image (fun a _ b _ h ↦ by omega),
        Finset.sum_range_succ (fun n ↦ if (pentInt (-(n : ℤ))).toNat = d then (1 : ℤ) else 0)]
      have hlast0 : (if (pentInt (-((d + 1 : ℕ) : ℤ))).toNat = d then (1 : ℤ) else 0) = 0 := by
        have h1 := natAbs_le_pentInt (-((d + 1 : ℕ) : ℤ))
        have h1n := pentInt_nonneg (-((d + 1 : ℕ) : ℤ))
        exact ite_eq_right (by omega)
      rw [hlast0, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      congr 1 <;> (congr 1; exact propext ⟨Eq.symm, Eq.symm⟩)
    rw [hf_split, ← psSum_sub]
    refine psSum_congr fun n ↦ ?_
    have h1 : (X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat -
        (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 =
        (X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat * PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 := by
      have hcc : (1 + (X : ℤ⟦X⟧) ^ (3 * n + 1)).constantCoeff = 1 := by simp
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
      have hmul := mul_invOfUnit_of_eq_one hcc
      have hinv : PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (3 * n + 1)) 1 * (1 + X ^ (3 * n + 1)) = 1 := by
        rw [mul_comm, hmul]
      have hexp : (pentInt (-(n : ℤ))).toNat + (3 * n + 1) = (n + 1) * (3 * n + 2) / 2 := by
        have hp := two_mul_pentInt (-(n : ℤ)); have hpn := pentInt_nonneg (-(n : ℤ))
        have hdiv : 2 * ((n + 1) * (3 * n + 2) / 2) = (n + 1) * (3 * n + 2) := by
          have hev : 2 ∣ (n + 1) * (3 * n + 2) := by
            rcases Nat.even_or_odd (n + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
            · rw [ht]; exact ⟨t * (3 * n + 2), by ring⟩
            · have h3n : 3 * n + 2 = 2 * (3 * t + 1) := by omega
              exact ⟨(n + 1) * (3 * t + 1), by rw [h3n]; ring⟩
          exact Nat.mul_div_cancel' hev
        have hdivz : (2 * (((n + 1) * (3 * n + 2) / 2 : ℕ) : ℤ)) = ((n : ℤ) + 1) * (3 * (n : ℤ) + 2) := by
          exact_mod_cast hdiv
        have h2z : 2 * (((pentInt (-(n : ℤ))).toNat : ℤ) + (3 * (n : ℤ) + 1)) =
            2 * (((n + 1) * (3 * n + 2) / 2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hpn]; linear_combination hp - hdivz
        omega
      calc ((X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat -
              X ^ ((n + 1) * (3 * n + 2) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1) *
              (1 + X ^ (3 * n + 1))
          = X ^ (pentInt (-(n : ℤ))).toNat + X ^ (pentInt (-(n : ℤ))).toNat * X ^ (3 * n + 1) -
              X ^ ((n + 1) * (3 * n + 2) / 2) *
                (PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 * (1 + X ^ (3 * n + 1))) := by ring
        _ = X ^ (pentInt (-(n : ℤ))).toNat := by rw [← pow_add, hexp, hinv]; ring
        _ = X ^ (pentInt (-(n : ℤ))).toNat *
              (PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 * (1 + X ^ (3 * n + 1))) := by rw [hinv, mul_one]
        _ = _ := by ring
    have h2 : (X : ℤ⟦X⟧) ^ (pentInt ((n + 1 : ℕ) : ℤ)).toNat -
        (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1 =
        (X : ℤ⟦X⟧) ^ ((pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2)) *
          PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1 := by
      have hcc : (1 + (X : ℤ⟦X⟧) ^ (3 * n + 2)).constantCoeff = 1 := by simp
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
      have hmul := mul_invOfUnit_of_eq_one hcc
      have hinv : PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (3 * n + 2)) 1 * (1 + X ^ (3 * n + 2)) = 1 := by
        rw [mul_comm, hmul]
      have hexp : (pentInt ((n + 1 : ℕ) : ℤ)).toNat = (n + 1) * (3 * n + 4) / 2 := by
        have hp := two_mul_pentInt ((n + 1 : ℕ) : ℤ); have hpn := pentInt_nonneg ((n + 1 : ℕ) : ℤ)
        have hdiv : 2 * ((n + 1) * (3 * n + 4) / 2) = (n + 1) * (3 * n + 4) := by
          have hev : 2 ∣ (n + 1) * (3 * n + 4) := by
            rcases Nat.even_or_odd (n + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
            · rw [ht]; exact ⟨t * (3 * n + 4), by ring⟩
            · have h3n : 3 * n + 4 = 2 * (3 * t + 2) := by omega
              exact ⟨(n + 1) * (3 * t + 2), by rw [h3n]; ring⟩
          exact Nat.mul_div_cancel' hev
        have hdivz : (2 * (((n + 1) * (3 * n + 4) / 2 : ℕ) : ℤ)) = ((n : ℤ) + 1) * (3 * (n : ℤ) + 4) := by
          exact_mod_cast hdiv
        have h2z : 2 * ((pentInt ((n + 1 : ℕ) : ℤ)).toNat : ℤ) =
            2 * (((n + 1) * (3 * n + 4) / 2 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hpn, hp, hdivz]; push_cast; ring
        omega
      calc ((X : ℤ⟦X⟧) ^ (pentInt ((n + 1 : ℕ) : ℤ)).toNat -
              X ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1) *
              (1 + X ^ (3 * n + 2))
          = X ^ (pentInt ((n + 1 : ℕ) : ℤ)).toNat +
              X ^ (pentInt ((n + 1 : ℕ) : ℤ)).toNat * X ^ (3 * n + 2) -
              X ^ ((n + 1) * (3 * n + 4) / 2) *
                (PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1 * (1 + X ^ (3 * n + 2))) := by ring
        _ = X ^ ((pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2)) := by rw [← pow_add, hexp, hinv]; ring
        _ = X ^ ((pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2)) *
              (PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1 * (1 + X ^ (3 * n + 2))) := by rw [hinv, mul_one]
        _ = _ := by ring
    linear_combination h1 + h2
  rw [hdiff_ps, PowerSeries.coeff_mul, Finset.mul_sum]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal N,
      2 * ((ramanujanPsi ℤ).coeff x.1 *
        (psSum fun n ↦ (X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
          (X : ℤ⟦X⟧) ^ ((pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2)) *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1).coeff x.2) =
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (if triInt k = x.1 then (1 : ℤ) else 0) *
            ((-1 : ℤ) ^ b * if (pentInt (-(a : ℤ))).toNat + (3 * a + 1) * b = x.2 then 1 else 0)) +
      (∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (if triInt k = x.1 then (1 : ℤ) else 0) *
            ((-1 : ℤ) ^ j *
              if (pentInt ((m + 1 : ℕ) : ℤ)).toNat + (3 * m + 2) * (j + 1) = x.2 then 1 else 0)) := by
    intro x hx
    have hx1 : x.1 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_right x.1 x.2
    have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
    rw [← mul_assoc, psi_bilat_coeff N x.1 hx1]
    have hord : ∀ (n d : ℕ), d < n →
        ((X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat * PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
          (X : ℤ⟦X⟧) ^ ((pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2)) *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1).coeff d = 0 := by
      intro n d hd
      have h1 := natAbs_le_pentInt (-(n : ℤ)); have h1n := pentInt_nonneg (-(n : ℤ))
      have h2 := natAbs_le_pentInt ((n + 1 : ℕ) : ℤ); have h2n := pentInt_nonneg ((n + 1 : ℕ) : ℤ)
      rw [map_add, mul_comm ((X : ℤ⟦X⟧) ^ _), mul_comm ((X : ℤ⟦X⟧) ^ _),
        coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega),
        coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega), add_zero]
    rw [coeff_psSum_eq_sum hord (by omega : x.2 < N + 1), map_sum]
    have hgeom : ∀ (base step : ℕ), 0 < step →
        ((X : ℤ⟦X⟧) ^ base * PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ step) 1).coeff x.2 =
        ∑ b ∈ Finset.range (N + 1), (-1 : ℤ) ^ b * if base + step * b = x.2 then 1 else 0 := by
      intro base step hstep
      rw [PowerSeries.coeff_X_pow_mul']
      by_cases hle : base ≤ x.2
      · rw [ite_eq_left hle, invOfUnit_one_add_X_pow_coeff ℤ hstep]
        by_cases hdvd : step ∣ x.2 - base
        · rw [ite_eq_left hdvd]
          obtain ⟨b0, hb0⟩ := hdvd
          have hb0_eq : (x.2 - base) / step = b0 := by rw [hb0, Nat.mul_div_right _ hstep]
          rw [hb0_eq]; symm
          rw [Finset.sum_eq_single b0]
          · rw [ite_eq_left (by omega), mul_one]
          · intro b _ hne
            have hne_mul : step * b ≠ step * b0 := fun h ↦ hne (Nat.eq_of_mul_eq_mul_left hstep h)
            rw [ite_eq_right (by omega), mul_zero]
          · intro hnot
            have hb0_le : b0 ≤ step * b0 := Nat.le_mul_of_pos_left b0 hstep
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hdvd]; symm
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [ite_eq_right (fun h ↦ hdvd ⟨b, by omega⟩), mul_zero]
      · rw [ite_eq_right hle]; symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right (by omega), mul_zero]
    have hterm_n : ∀ n ∈ Finset.range (N + 1),
        ((X : ℤ⟦X⟧) ^ (pentInt (-(n : ℤ))).toNat * PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
          (X : ℤ⟦X⟧) ^ ((pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2)) *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1).coeff x.2 =
        (∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b * if (pentInt (-(n : ℤ))).toNat + (3 * n + 1) * b = x.2 then 1 else 0) +
        (∑ j ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ j *
            if (pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2) * (j + 1) = x.2 then 1 else 0) := by
      intro n _
      rw [map_add, hgeom _ _ (by omega), hgeom _ _ (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2) + (3 * n + 2) * j =
          (pentInt ((n + 1 : ℕ) : ℤ)).toNat + (3 * n + 2) * (j + 1) := by ring
      rw [heq]
    rw [Finset.sum_congr rfl hterm_n, Finset.sum_add_distrib, mul_add,
      Finset.sum_mul_sum, Finset.sum_mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
      refine Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hcoll : ∀ (F : ℕ → ℕ → ℕ),
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
        ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
          ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
            (if triInt k = x.1 then (1 : ℤ) else 0) *
              ((-1 : ℤ) ^ b * if F m b = x.2 then 1 else 0)) =
      ∑ k ∈ Finset.Icc (-(N + 2 : ℤ)) (N + 2 : ℤ),
        ∑ m ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ b * if triInt k + F m b = N then 1 else 0 := by
    intro F
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : triInt k + F m b = N
    · rw [ite_eq_left h, Finset.sum_eq_single (triInt k, F m b)]
      · simp
      · intro x _ hne
        split_ifs with h1 h2
        · exact absurd (Prod.ext h1.symm h2.symm) hne
        · simp
        · simp
        · simp
      · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hnot
    · rw [ite_eq_right h, mul_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      split_ifs with h1 h2
      · exact absurd (by omega) h
      · simp
      · simp
      · simp
  rw [hcoll, hcoll]

/-- Catalog ID: LN_p004_mt6_03

**Appell–Lerch Representation of 6th-Order `ψ₆(q)`** (Lost Notebook p. 4; Andrews–Hickerson 1991)
over any commutative ring `R`:
$$f(q, q^2)\,\psi_6(q) = \sum_{n=0}^{\infty} \left(
  \frac{q^{(n+1)(3n+2)/2}}{1 + q^{3n+1}} + \frac{q^{(n+1)(3n+4)/2}}{1 + q^{3n+2}}\right).$$
Proved purely algebraically by summing `hecke121_slice_eq` at `y = 1` (`d ↦ 1`), cancelling the
factor `2` over `ℤ` and the unit `ψ(q)`, and lifting to any commutative ring `R`. -/
theorem LN_p004_mt6_03 (R : Type*) [CommRing R] : LN_p004_mt6_03_statement R := by
  suffices hZ : LN_p004_mt6_03_statement ℤ by
    unfold LN_p004_mt6_03_statement at hZ ⊢
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hL : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2) * psi6 ℤ) =
        fTheta (X : R⟦X⟧) (X ^ 2) * psi6 R := by
      have hf : PowerSeries.map (Int.castRingHom R) (fTheta (X : ℤ⟦X⟧) (X ^ 2)) =
          fTheta (X : R⟦X⟧) (X ^ 2) := by
        unfold fTheta; simp [map_mul, map_neg, map_pow, map_qPochhammerInf]
      have hp : PowerSeries.map (Int.castRingHom R) (psi6 ℤ) = psi6 R := by
        unfold psi6; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
        have hcc : (qPochhammer (-(X : ℤ⟦X⟧)) X (2 * n + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one (by simp) (2 * n + 1)
        rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
          map_qPochhammer, map_invOfUnit_one _ hcc, map_qPochhammer]
        simp
      rw [map_mul, hf, hp]
    have hR : PowerSeries.map (Int.castRingHom R)
        (psSum fun n ↦ (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
          (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1) =
        psSum fun n ↦ (X : R⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) *
            PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
          (X : R⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1 := by
      rw [map_psSum]; refine psSum_congr fun n ↦ ?_
      have hcc1 : (1 + (X : ℤ⟦X⟧) ^ (3 * n + 1)).constantCoeff = 1 := by simp
      have hcc2 : (1 + (X : ℤ⟦X⟧) ^ (3 * n + 2)).constantCoeff = 1 := by simp
      rw [map_add, map_mul, map_mul, map_pow, map_pow, PowerSeries.map_X,
        map_invOfUnit_one _ hcc1, map_invOfUnit_one _ hcc2,
        map_add, map_one, map_pow, map_add, map_one, map_pow, PowerSeries.map_X]
    rw [hL, hR] at h; exact h
  unfold LN_p004_mt6_03_statement
  let rhs := psSum fun n ↦ (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 2) / 2) *
      PowerSeries.invOfUnit (1 + X ^ (3 * n + 1)) 1 +
    (X : ℤ⟦X⟧) ^ ((n + 1) * (3 * n + 4) / 2) * PowerSeries.invOfUnit (1 + X ^ (3 * n + 2)) 1
  have hmain : ramanujanPsi ℤ * (fTheta (X : ℤ⟦X⟧) (X ^ 2) - fTheta (X : ℤ⟦X⟧) (X ^ 2) * psi6 ℤ) =
      ramanujanPsi ℤ * (fTheta (X : ℤ⟦X⟧) (X ^ 2) - rhs) := by
    ext N
    have hslice_sum :
        (∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
          (heckeSlicePS ℤ (hecke121ExpL d) d).coeff N) =
        ∑ d ∈ Finset.Icc (-((2 * N + 10 : ℕ) : ℤ)) ((2 * N + 10 : ℕ) : ℤ),
          (heckeSlicePS ℤ (hecke121ExpR d) d).coeff N :=
      Finset.sum_congr rfl fun d _ ↦ by rw [hecke121_slice_eq ℤ d]
    have h2eq :
        2 * (fTheta (X : ℤ⟦X⟧) (X ^ 2) * (ramanujanPsi ℤ - ramanujanPsi ℤ * psi6 ℤ)).coeff N =
        2 * (ramanujanPsi ℤ * (fTheta (X : ℤ⟦X⟧) (X ^ 2) - rhs)).coeff N := by
      rw [← hecke121_y1_LHS N, hslice_sum, hecke121_y1_RHS N]
    have hring : fTheta (X : ℤ⟦X⟧) (X ^ 2) * (ramanujanPsi ℤ - ramanujanPsi ℤ * psi6 ℤ) =
        ramanujanPsi ℤ * (fTheta (X : ℤ⟦X⟧) (X ^ 2) - fTheta (X : ℤ⟦X⟧) (X ^ 2) * psi6 ℤ) := by
      ring
    rw [hring] at h2eq
    omega
  have hpsi_cc : (ramanujanPsi ℤ).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ramanujanPsi]
    exact ite_eq_left ⟨0, rfl⟩
  have hsub := (isUnit_of_constantCoeff_eq_one hpsi_cc).mul_left_cancel hmain
  exact sub_right_inj.mp hsub

end AppellLerchSixthOrder

end LostNotebook.MockTheta.SixthOrder
