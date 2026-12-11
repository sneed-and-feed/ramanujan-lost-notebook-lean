/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.QContinuedFraction
public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.FortyIdentities.ThetaDissection

/-!
# Rogers–Ramanujan Continued Fraction Identities from Ramanujan's Lost Notebook

This module formalizes all 26 formalizable catalog entries (22 `CAS_PASS` identities + 4 genuine
`RAMANUJAN_SLIP` entries with both formal disproofs and corrected theorems) for the
Rogers–Ramanujan continued fraction `rogersCF R` (`R̃(q) = H(q) / G(q)`, so `R(q) = q^{1/5} R̃(q)`)
from `catalog/pages/q_continued_fractions.json`:

* **Cluster `rr_cf_core`** (6 entries):
  - `LN_p044_qcf_iii`: `R̃(q) = H(q) / G(q)`.
  - `LN_p364_eq7a`: `1/R(q) - 1 - R(q) = f(-q^{1/5}) / (q^{1/5} f(-q⁵))` (cleared `q ↦ q⁵` form)
    + **formal disproof** of Ramanujan's p. 364 manuscript slip (`f(-q)` in denominator).
  - `LN_p364_eq7b`: `1/R(q)⁵ - 11 - R(q)⁵ = (f(-q)/f(-q⁵))⁶ / q`.
  - `LN_p364_eq8a`: golden-ratio radical identity for `R(q⁵)` (p. 364, eq. (8)).
  - `LN_p364_eq6`: level-5 Eisenstein–Lambert identity `q (R(q)⁻⁵ + R(q)⁵) f(-q⁵)⁵ / f(-q) = (5 P(q⁵) - P(q))/4`.
  - `LN_p363_eq5`: `q (R(q⁵) + R(q⁵)⁻¹) f(-q⁵)⁵ / f(-q) = (25 P(q²⁵) - P(q))/24`.
* **Cluster `rr_cf_modular`** (11 entries):
  - `LN_p365_eq14`, `LN_p365_eq10a`, `LN_p365_eq10b`, `LN_p365_eq10c`, `LN_p205_qcf02`,
    `LN_p365_eq12`, `LN_p205_qcf01`, `LN_p365_eq13`, `LN_p056_qcf01`, `LN_p053_qcf01`, `LN_p365_eq11`.
* **Cluster `rr_cf_dissection_finite`** (9 entries):
  - `LN_p050_top01`, `LN_p050_top02`, `LN_p050_dissect5_u0`, `LN_p050_dissect2_u0`,
    `LN_p050_dissect2_u1` (corrected + slip disproof), `LN_p050_dissect2_v0`,
    `LN_p050_dissect2_v1` (corrected + slip disproof), `LN_p057_finite_cf4`,
    `LN_p057_rec_slip` (corrected + slip disproof).

Note: The 3 analytic singular-modulus entries (`LN_p364_eq9`, `LN_p366_eval_sqrt10`,
`LN_p210_eval_s5`) are classified `TIER3_ISOLATED` (requiring Dedekind eta modular inversion /
class invariants) and are intentionally left outside formalization.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped ArithmeticFunction.sigma Polynomial

namespace LostNotebook

/-! ### Part 1: Shared Helpers for `rogersCF`, Contraction, Roots, and `qDeriv` -/

section Helpers

variable {R : Type*} [CommRing R]

lemma eq_one_of_eq_expand {k : ℕ} (hk : 2 ≤ k) {f : R⟦X⟧}
    (hf0 : f.constantCoeff = 1) (heq : f = f.expand k (by omega)) : f = 1 := by
  have hcoeff : ∀ n : ℕ, f.coeff n = (1 : R⟦X⟧).coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0
      · rw [PowerSeries.coeff_one, ite_eq_right hn0, heq]
        by_cases hdiv : k ∣ n
        · obtain ⟨m, rfl⟩ := hdiv
          have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [h])
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hlt : m < k * m := by nlinarith
          rw [PowerSeries.coeff_expand_mul, ih m hlt, PowerSeries.coeff_one, ite_eq_right hm0]
        · exact PowerSeries.coeff_expand_of_not_dvd k (by omega) f hdiv
  ext n
  exact hcoeff n

lemma eq_of_pow_eq_of_constantCoeff_eq_one {m : ℕ} (hm : m ≠ 0) {f g : ℤ⟦X⟧}
    (hf : f.constantCoeff = 1) (hg : g.constantCoeff = 1) (hpow : f ^ m = g ^ m) :
    f = g := by
  have hsum : (f - g) * (∑ j ∈ Finset.range m, f ^ j * g ^ (m - 1 - j)) = 0 := by
    have hgeom : (f - g) * (∑ j ∈ Finset.range m, f ^ j * g ^ (m - 1 - j)) = f ^ m - g ^ m := by
      have h1 := geom_sum₂_mul f g m
      simpa [mul_comm] using h1
    rw [hgeom, hpow, sub_self]
  set S : ℤ⟦X⟧ := ∑ j ∈ Finset.range m, f ^ j * g ^ (m - 1 - j)
  have hS0 : S.constantCoeff = (m : ℤ) := by
    simp [S, map_sum, hf, hg]
  have hdiff : ∀ n : ℕ, (f - g).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hn := congrArg (PowerSeries.coeff n) hsum
      rw [map_zero, PowerSeries.coeff_mul] at hn
      have hsingle : ∑ p ∈ HasAntidiagonal.antidiagonal n, (f - g).coeff p.1 * S.coeff p.2 =
          (f - g).coeff n * S.coeff 0 := by
        rw [Finset.sum_eq_single (n, 0)]
        · intro p hp hne
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          have hlt : p.1 < n := by
            have : p.1 ≠ n := fun h ↦ hne (Prod.ext h (by omega))
            omega
          rw [ih p.1 hlt, zero_mul]
        · intro hnot
          exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) hnot
      rw [hsingle, PowerSeries.coeff_zero_eq_constantCoeff, hS0] at hn
      exact (mul_eq_zero.mp hn).resolve_right (Int.natCast_ne_zero.mpr hm)
  ext n
  exact sub_eq_zero.mp (by simpa using hdiff n)

lemma mul_X_pow_cancel {k : ℕ} {f g : R⟦X⟧} (h : (X : R⟦X⟧) ^ k * f = X ^ k * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + k)) h
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    ite_eq_left (Nat.le_add_left k n), ite_eq_left (Nat.le_add_left k n),
    Nat.add_sub_cancel] at hn
  exact hn

lemma mul_X_cancel {f g : R⟦X⟧} (h : (X : R⟦X⟧) * f = X * g) : f = g := by
  simpa [pow_one] using mul_X_pow_cancel (k := 1) (by simpa [pow_one] using h)

lemma mul_intCast_cancel {c : ℤ} (hc : c ≠ 0) {f g : ℤ⟦X⟧}
    (h : (c : ℤ⟦X⟧) * f = (c : ℤ⟦X⟧) * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  have hc' : (c : ℤ⟦X⟧) = PowerSeries.C c := by simp
  rw [hc', PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hn
  exact Int.eq_of_mul_eq_mul_left hc hn

lemma expand_injective {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) {f g : R⟦X⟧}
    (h : f.expand k hk = g.expand k hk) : f = g := by
  ext n
  have := congrArg (PowerSeries.coeff (k * n)) h
  simpa [PowerSeries.coeff_expand_mul] using this

lemma mul_left_cancel_of_constantCoeff_ne_zero {a b c : ℤ⟦X⟧} (ha : a.constantCoeff ≠ 0)
    (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  suffices b - c = 0 from sub_eq_zero.mp this
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrArg (PowerSeries.coeff n) hsub
    rw [map_zero, PowerSeries.coeff_mul] at hn
    have hsum : ∑ p ∈ HasAntidiagonal.antidiagonal n, a.coeff p.1 * (b - c).coeff p.2 =
        a.coeff 0 * (b - c).coeff n := by
      rw [Finset.sum_eq_single (0, n)]
      · intro p hp hne
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        have hlt : p.2 < n := by
          have : p.2 ≠ n := fun h2 ↦ hne (Prod.ext (by omega) h2)
          omega
        rw [ih p.2 hlt, map_zero, mul_zero]
      · intro hnot; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) hnot
    rw [hsum, PowerSeries.coeff_zero_eq_constantCoeff] at hn
    exact (mul_eq_zero.mp hn).resolve_left ha

lemma map_eisensteinP_hom {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eisensteinP R) = eisensteinP S := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [eisensteinP, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_smul, coeff_sigmaGen,
    smul_eq_mul]
  split_ifs <;> simp [map_ofNat]

private lemma qDeriv_ofNat_mul {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] (f : R⟦X⟧) :
    qDeriv ((OfNat.ofNat n : R⟦X⟧) * f) = OfNat.ofNat n * qDeriv f := by
  ext m
  have hC : (OfNat.ofNat n : R⟦X⟧) = PowerSeries.C (OfNat.ofNat n : R) :=
    (map_ofNat PowerSeries.C n).symm
  rw [coeff_qDeriv, hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_qDeriv]
  ring

lemma qDeriv_X (R : Type*) [CommRing R] : qDeriv (X : R⟦X⟧) = X := by
  ext n
  rw [coeff_qDeriv, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

lemma qDeriv_X_pow (R : Type*) [CommRing R] (k : ℕ) :
    qDeriv ((X : R⟦X⟧) ^ k) = (k : R) • (X : R⟦X⟧) ^ k := by
  ext n
  rw [coeff_qDeriv, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp

lemma qDeriv_one_sub_X_pow (R : Type*) [CommRing R] (k : ℕ) :
    qDeriv ((1 : R⟦X⟧) - X ^ k) = -((k : R) • (X : R⟦X⟧) ^ k) := by
  rw [qDeriv_sub, qDeriv_one, qDeriv_X_pow, zero_sub]

/-- Logarithmic `qDeriv` of a finite `qPochhammer (X : R⟦X⟧) X N`:
`qDeriv (qPochhammer X X N) = -(qPochhammer X X N) * ∑_{k=1}^N k X^k / (1 - X^k)`. -/
private lemma qDeriv_qPochhammer_XX (R : Type*) [CommRing R] (N : ℕ) :
    qDeriv (qPochhammer (X : R⟦X⟧) X N) =
      -(qPochhammer (X : R⟦X⟧) X N *
        ∑ k ∈ Finset.range N,
          ((k + 1 : ℕ) : R) • ((X : R⟦X⟧) ^ (k + 1) *
            PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ (k + 1)) 1)) := by
  induction N with
  | zero => simp [qPochhammer]
  | succ N ih =>
    rw [qPochhammer_succ, ← pow_succ', qDeriv_mul, ih, qDeriv_one_sub_X_pow, Finset.sum_range_succ]
    have hinv : PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ (N + 1)) 1 * ((1 : R⟦X⟧) - X ^ (N + 1)) = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp)
    have hlast : qPochhammer (X : R⟦X⟧) X N *
        (-(((N + 1 : ℕ) : R) • (X : R⟦X⟧) ^ (N + 1))) =
        -(qPochhammer (X : R⟦X⟧) X N * ((1 : R⟦X⟧) - X ^ (N + 1)) *
          (((N + 1 : ℕ) : R) • ((X : R⟦X⟧) ^ (N + 1) *
            PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ (N + 1)) 1))) := by
      simp only [Algebra.smul_def, PowerSeries.algebraMap_eq]
      calc qPochhammer (X : R⟦X⟧) X N *
            -(PowerSeries.C ((N + 1 : ℕ) : R) * (X : R⟦X⟧) ^ (N + 1))
          = -(qPochhammer (X : R⟦X⟧) X N * PowerSeries.C ((N + 1 : ℕ) : R) *
              (X : R⟦X⟧) ^ (N + 1) *
              (PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ (N + 1)) 1 * ((1 : R⟦X⟧) - X ^ (N + 1)))) := by
              rw [hinv, mul_one]; ring
        _ = _ := by ring
    rw [hlast]
    ring

private lemma coeff_invOfUnit_one_sub_X_pow (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ k) 1).coeff n = if k ∣ n then 1 else 0 := by
  set u : R⟦X⟧ := PowerSeries.mk fun m ↦ if k ∣ m then (1 : R) else 0
  have hu : u * ((1 : R⟦X⟧) - X ^ k) = 1 := by
    ext m
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mul_X_pow']
    simp only [u, PowerSeries.coeff_mk]
    rcases eq_or_ne m 0 with rfl | hm0
    · have hlt : ¬ k ≤ 0 := by omega
      simp [hlt]
    · rw [ite_eq_right hm0]
      by_cases hle : k ≤ m
      · rw [ite_eq_left hle]
        have hdvd : k ∣ m ↔ k ∣ (m - k) := by
          constructor
          · rintro ⟨t, ht⟩
            refine ⟨t - 1, ?_⟩
            have ht1 : 1 ≤ t := by
              by_contra ht0
              have : t = 0 := by omega
              simp [this] at ht
              omega
            zify [hle, ht1] at ht ⊢
            linarith
          · rintro ⟨t, ht⟩
            refine ⟨t + 1, ?_⟩
            rw [Nat.mul_succ]; omega
        by_cases h : k ∣ m
        · rw [ite_eq_left h, ite_eq_left (hdvd.mp h), sub_self]
        · rw [ite_eq_right h, ite_eq_right (mt hdvd.mpr h), sub_self]
      · rw [ite_eq_right hle]
        have hnd : ¬ k ∣ m := by
          rintro ⟨t, ht⟩
          have ht1 : 1 ≤ t := by
            by_contra ht0
            have : t = 0 := by omega
            simp [this] at ht
            omega
          have : k * 1 ≤ k * t := Nat.mul_le_mul_left k ht1
          omega
        simp [hnd]
  have hinv : PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ k) 1 * ((1 : R⟦X⟧) - X ^ k) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp [hk.ne'])
  have hunit : IsUnit ((1 : R⟦X⟧) - X ^ k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hk.ne']
  have heq : PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ k) 1 = u :=
    hunit.mul_right_cancel (hinv.trans hu.symm)
  rw [heq]
  simp [u]

/-- **Logarithmic Derivative of Euler's Product**:
`qDeriv (f(-q)) = -f(-q) * ∑_{n ≥ 1} σ₁(n) q^n` over any commutative ring `R`. -/
theorem qDeriv_eulerProd (R : Type*) [CommRing R] :
    qDeriv (eulerProd R) = -(eulerProd R * sigmaGen R 1) := by
  ext d
  rw [coeff_qDeriv, map_neg]
  set N := d + 1
  have hqX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hL : (d : R) * (eulerProd R).coeff d = (qDeriv (qPochhammer (X : R⟦X⟧) X N)).coeff d := by
    rw [coeff_qDeriv, coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)]
    rfl
  rw [hL, qDeriv_qPochhammer_XX, map_neg]
  congr 1
  refine coeff_mul_eq_of_forall_coeff_eq
    (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hqX (by omega)) fun j hj ↦ ?_
  rw [map_sum, coeff_sigmaGen]
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [ite_eq_left rfl]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  · rw [ite_eq_right hj0]
    have hterm : ∀ k ∈ Finset.range N,
        (((k + 1 : ℕ) : R) • ((X : R⟦X⟧) ^ (k + 1) *
          PowerSeries.invOfUnit ((1 : R⟦X⟧) - X ^ (k + 1)) 1)).coeff j =
        if k + 1 ∣ j then ((k + 1 : ℕ) : R) else 0 := fun k _ ↦ by
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]
      by_cases hle : k + 1 ≤ j
      · rw [ite_eq_left hle, coeff_invOfUnit_one_sub_X_pow R (Nat.succ_pos k)]
        have hdvd : k + 1 ∣ (j - (k + 1)) ↔ k + 1 ∣ j := by
          constructor
          · rintro ⟨t, ht⟩; exact ⟨t + 1, by rw [Nat.mul_succ]; omega⟩
          · rintro ⟨t, ht⟩
            have ht1 : 1 ≤ t := by
              by_contra ht0
              have htzero : t = 0 := by omega
              rw [htzero, mul_zero] at ht
              exact hj0 ht
            refine ⟨t - 1, ?_⟩; zify [hle, ht1] at ht ⊢; linarith
        by_cases h : k + 1 ∣ j
        · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h, mul_one]
        · rw [ite_eq_right (mt hdvd.mp h), ite_eq_right h, mul_zero]
      · rw [ite_eq_right hle, mul_zero]
        have hnd : ¬ k + 1 ∣ j := by
          intro h; exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h)
        rw [ite_eq_right hnd]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ArithmeticFunction.sigma_apply,
      Nat.cast_sum]
    refine Finset.sum_nbij' (fun k ↦ k + 1) (fun m ↦ m - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact Nat.mem_divisors.mpr ⟨hk.2, hj0⟩
    · intro m hm
      rw [Nat.mem_divisors] at hm
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm.1 (Nat.pos_of_ne_zero hj0)
      have hmle : m ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hm.1
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [Nat.sub_add_cancel hmpos]; exact hm.1⟩
    · intro k _; omega
    · intro m hm
      rw [Nat.mem_divisors] at hm
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm.1 (Nat.pos_of_ne_zero hj0)
      omega
    · intro k _; simp

/-- `24 * qDeriv (f(-q)) = f(-q) * (P(q) - 1)` over any commutative ring `R`. -/
theorem twentyFour_mul_qDeriv_eulerProd (R : Type*) [CommRing R] :
    (24 : R⟦X⟧) * qDeriv (eulerProd R) = eulerProd R * (eisensteinP R - 1) := by
  rw [qDeriv_eulerProd, eisensteinP]
  have h24 : (24 : R) • sigmaGen R 1 = (24 : R⟦X⟧) * sigmaGen R 1 := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat]
  rw [h24]
  ring

/-- `24 * qDeriv (f(-q^k)) = k * f(-q^k) * (P(q^k) - 1)` for `k ≠ 0`. -/
theorem twentyFour_mul_qDeriv_eulerProdPow (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    (24 : R⟦X⟧) * qDeriv (eulerProdPow R k) =
      (k : R⟦X⟧) * eulerProdPow R k * ((eisensteinP R).expand k hk - 1) := by
  rw [eulerProdPow_eq_expand R hk, qDeriv_expand hk]
  have hksmul : (k : R) • (qDeriv (eulerProd R)).expand k hk =
      (k : R⟦X⟧) * (qDeriv (eulerProd R)).expand k hk := by
    rw [Algebra.smul_def]; simp
  rw [hksmul]
  have h := congrArg (PowerSeries.expand k hk) (twentyFour_mul_qDeriv_eulerProd R)
  rw [map_mul, map_ofNat, map_mul, map_sub, map_one] at h
  calc (24 : R⟦X⟧) * ((k : R⟦X⟧) * (qDeriv (eulerProd R)).expand k hk)
      = (k : R⟦X⟧) * ((24 : R⟦X⟧) * (qDeriv (eulerProd R)).expand k hk) := by ring
    _ = (k : R⟦X⟧) * ((eulerProd R).expand k hk * ((eisensteinP R).expand k hk - 1)) := by rw [h]
    _ = (k : R⟦X⟧) * (eulerProd R).expand k hk * ((eisensteinP R).expand k hk - 1) := by ring

end Helpers

/-! ### Part 2: Core Rogers–Ramanujan Continued Fraction Identities (`rr_cf_core` + `LN_p365_eq14`) -/

section RRCore

variable (R : Type*) [CommRing R]

/-- Catalog ID: LN_p044_qcf_iii
**Rogers–Ramanujan Continued Fraction Product Identity** (Book p. 44, Order 5 Case (iii)):
`R̃(q) * G(q) = H(q)` over any commutative ring `R`. -/
theorem LN_p044_qcf_iii_cleared :
    rogersCF R * rogersG R = rogersH R :=
  rogersCF_eq_rogersH_div_rogersG R

/-- Catalog ID: LN_p044_qcf_iii
**Rogers–Ramanujan Continued Fraction Product Identity** over any field `K`:
`R̃(q) = H(q) / G(q)`. -/
theorem LN_p044_qcf_iii {K : Type*} [Field K] :
    rogersCF K = rogersH K * (rogersG K)⁻¹ :=
  rogersCF_eq_div

/-- Catalog ID: LN_p364_eq7a
**Corrected Rogers–Ramanujan Level-5 Reciprocal Identity** (Book p. 364, eq. (7), cleared under
`q ↦ q⁵`, so `R(q⁵) = X * R̃(q⁵)`):
`f(-q) * R̃(q⁵) = f(-q²⁵) * (1 - q R̃(q⁵) - q² R̃(q⁵)²)`, equivalently
`1/R(q⁵) - 1 - R(q⁵) = f(-q) / (q f(-q²⁵))` over any commutative ring `R`. -/
theorem LN_p364_eq7a_corrected_cleared :
    eulerProd R * (rogersCF R).expand 5 (by decide) =
      eulerProdPow R 25 *
        (1 - X * (rogersCF R).expand 5 (by decide) -
          X ^ 2 * ((rogersCF R).expand 5 (by decide)) ^ 2) := by
  set G5 := (rogersG R).expand 5 (by decide)
  set H5 := (rogersH R).expand 5 (by decide)
  set R5 := (rogersCF R).expand 5 (by decide)
  have hRG : R5 * G5 = H5 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (rogersCF_eq_rogersH_div_rogersG R)
    simpa [map_mul, R5, G5, H5] using h
  have h5 := eulerProd_dissect_five R
  have hG5u : IsUnit (G5 ^ 2) := ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersG R)).pow 2
  apply hG5u.mul_right_cancel
  calc eulerProd R * R5 * G5 ^ 2
      = eulerProd R * G5 * (R5 * G5) := by ring
    _ = eulerProd R * G5 * H5 := by rw [hRG]
    _ = eulerProdPow R 25 * (G5 ^ 2 - X * G5 * H5 - X ^ 2 * H5 ^ 2) := h5
    _ = eulerProdPow R 25 * (G5 ^ 2 - X * G5 * (R5 * G5) - X ^ 2 * (R5 * G5) ^ 2) := by rw [hRG]
    _ = eulerProdPow R 25 * (1 - X * R5 - X ^ 2 * R5 ^ 2) * G5 ^ 2 := by ring

/-- Catalog ID: LN_p364_eq7a
Corrected field-division form of Book p. 364, eq. (7) (after `q ↦ q⁵` and multiplying by `q`):
`(1 - q R̃(q⁵) - q² R̃(q⁵)²) / R̃(q⁵) = f(-q) / f(-q²⁵)`. -/
theorem LN_p364_eq7a_corrected {K : Type*} [Field K] :
    (1 - X * (rogersCF K).expand 5 (by decide) -
        X ^ 2 * ((rogersCF K).expand 5 (by decide)) ^ 2) *
      ((rogersCF K).expand 5 (by decide))⁻¹ =
      eulerProd K * (eulerProdPow K 25)⁻¹ := by
  have hR5 : IsUnit ((rogersCF K).expand 5 (by decide)) :=
    (isUnit_expand_iff K (by decide)).mpr (isUnit_rogersCF K)
  have hf25 : IsUnit (eulerProdPow K 25) := isUnit_eulerProdPow K (by decide)
  have hinvR : (rogersCF K).expand 5 (by decide) * ((rogersCF K).expand 5 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hR5; exact hR5.ne_zero)
  have hinv25 : eulerProdPow K 25 * (eulerProdPow K 25)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hf25; exact hf25.ne_zero)
  have h := LN_p364_eq7a_corrected_cleared K
  calc (1 - X * (rogersCF K).expand 5 (by decide) -
          X ^ 2 * ((rogersCF K).expand 5 (by decide)) ^ 2) *
        ((rogersCF K).expand 5 (by decide))⁻¹
      = (eulerProdPow K 25 *
          (1 - X * (rogersCF K).expand 5 (by decide) -
            X ^ 2 * ((rogersCF K).expand 5 (by decide)) ^ 2)) *
        ((rogersCF K).expand 5 (by decide))⁻¹ * (eulerProdPow K 25)⁻¹ := by
          calc _ = (1 - X * (rogersCF K).expand 5 (by decide) -
                      X ^ 2 * ((rogersCF K).expand 5 (by decide)) ^ 2) *
                    ((rogersCF K).expand 5 (by decide))⁻¹ *
                    (eulerProdPow K 25 * (eulerProdPow K 25)⁻¹) := by rw [hinv25, mul_one]
            _ = _ := by ring
    _ = (eulerProd K * (rogersCF K).expand 5 (by decide)) *
          ((rogersCF K).expand 5 (by decide))⁻¹ * (eulerProdPow K 25)⁻¹ := by rw [← h]
    _ = eulerProd K * ((rogersCF K).expand 5 (by decide) *
          ((rogersCF K).expand 5 (by decide))⁻¹) * (eulerProdPow K 25)⁻¹ := by ring
    _ = eulerProd K * (eulerProdPow K 25)⁻¹ := by rw [hinvR, mul_one]

/-- LHS of `LN_p364_eq7a` under `q ↦ q⁵` (multiplied by `q` so it lies in `R⟦X⟧`):
`(1 - q R̃(q⁵) - q² R̃(q⁵)²) / R̃(q⁵)`. -/
noncomputable def ln_p364_eq7a_lhs : R⟦X⟧ :=
  (1 - X * (rogersCF R).expand 5 (by decide) -
      X ^ 2 * ((rogersCF R).expand 5 (by decide)) ^ 2) *
    PowerSeries.invOfUnit ((rogersCF R).expand 5 (by decide)) 1

/-- Manuscript-slip RHS of `LN_p364_eq7a` under `q ↦ q⁵` (multiplied by `q`):
`f(-q) / f(-q⁵)` (Ramanujan wrote `(1-x)(1-x²)...` instead of `(1-x⁵)(1-x¹⁰)...`). -/
noncomputable def ln_p364_eq7a_rhs_slip : R⟦X⟧ :=
  eulerProd R * PowerSeries.invOfUnit (eulerProdPow R 5) 1

private lemma ln_p364_eq7a_lhs_eq :
    ln_p364_eq7a_lhs R = eulerProd R * PowerSeries.invOfUnit (eulerProdPow R 25) 1 := by
  have hR5 : PowerSeries.invOfUnit ((rogersCF R).expand 5 (by decide)) 1 *
      (rogersCF R).expand 5 (by decide) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp)
  have hf25 : PowerSeries.invOfUnit (eulerProdPow R 25) 1 * eulerProdPow R 25 = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp)
  have h := LN_p364_eq7a_corrected_cleared R
  unfold ln_p364_eq7a_lhs
  calc (1 - X * (rogersCF R).expand 5 (by decide) -
          X ^ 2 * ((rogersCF R).expand 5 (by decide)) ^ 2) *
        PowerSeries.invOfUnit ((rogersCF R).expand 5 (by decide)) 1
      = (eulerProdPow R 25 *
          (1 - X * (rogersCF R).expand 5 (by decide) -
            X ^ 2 * ((rogersCF R).expand 5 (by decide)) ^ 2)) *
        PowerSeries.invOfUnit ((rogersCF R).expand 5 (by decide)) 1 *
        PowerSeries.invOfUnit (eulerProdPow R 25) 1 := by
          calc _ = (1 - X * (rogersCF R).expand 5 (by decide) -
                      X ^ 2 * ((rogersCF R).expand 5 (by decide)) ^ 2) *
                    PowerSeries.invOfUnit ((rogersCF R).expand 5 (by decide)) 1 *
                    (PowerSeries.invOfUnit (eulerProdPow R 25) 1 * eulerProdPow R 25) := by
                      rw [hf25, mul_one]
            _ = _ := by ring
    _ = (eulerProd R * (rogersCF R).expand 5 (by decide)) *
          PowerSeries.invOfUnit ((rogersCF R).expand 5 (by decide)) 1 *
          PowerSeries.invOfUnit (eulerProdPow R 25) 1 := by rw [← h]
    _ = eulerProd R * (PowerSeries.invOfUnit ((rogersCF R).expand 5 (by decide)) 1 *
          (rogersCF R).expand 5 (by decide)) *
          PowerSeries.invOfUnit (eulerProdPow R 25) 1 := by ring
    _ = eulerProd R * PowerSeries.invOfUnit (eulerProdPow R 25) 1 := by rw [hR5, mul_one]

/-- Catalog ID: LN_p364_eq7a
Exact leading discrepancy of Ramanujan's manuscript slip on Book p. 364, eq. (7) (writing `f(-x)`
instead of `f(-x⁵)` in the denominator): under `x ↦ q⁵` (multiplied by `q`), `LHS - RHS_slip`
vanishes for degrees `< 5` and has exact discrepancy **`-1`** at `q⁵` (corresponding to `q^{4/5}`
in the original variable). -/
theorem LN_p364_eq7a_slip_discrepancy :
    (∀ k < 5, (ln_p364_eq7a_lhs R - ln_p364_eq7a_rhs_slip R).coeff k = 0) ∧
      (ln_p364_eq7a_lhs R - ln_p364_eq7a_rhs_slip R).coeff 5 = -1 := by
  have hmul : (ln_p364_eq7a_lhs R - ln_p364_eq7a_rhs_slip R) *
      (eulerProdPow R 25 * eulerProdPow R 5) =
      eulerProd R * (eulerProdPow R 5 - eulerProdPow R 25) := by
    rw [ln_p364_eq7a_lhs_eq, ln_p364_eq7a_rhs_slip]
    have h25 : PowerSeries.invOfUnit (eulerProdPow R 25) 1 * eulerProdPow R 25 = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp)
    have h5 : PowerSeries.invOfUnit (eulerProdPow R 5) 1 * eulerProdPow R 5 = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp)
    calc (eulerProd R * PowerSeries.invOfUnit (eulerProdPow R 25) 1 -
            eulerProd R * PowerSeries.invOfUnit (eulerProdPow R 5) 1) *
          (eulerProdPow R 25 * eulerProdPow R 5)
        = eulerProd R * (PowerSeries.invOfUnit (eulerProdPow R 25) 1 * eulerProdPow R 25) *
            eulerProdPow R 5 -
          eulerProd R * (PowerSeries.invOfUnit (eulerProdPow R 5) 1 * eulerProdPow R 5) *
            eulerProdPow R 25 := by ring
      _ = eulerProd R * (eulerProdPow R 5 - eulerProdPow R 25) := by rw [h25, h5]; ring
  set Δ := ln_p364_eq7a_lhs R - ln_p364_eq7a_rhs_slip R
  set U := eulerProdPow R 25 * eulerProdPow R 5
  have hU0 : U.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [U]
  have hf5 : ∀ k ≤ 5, (eulerProdPow R 5).coeff k =
      if k = 0 then 1 else if k = 5 then -1 else 0 := by
    intro k hk
    rw [eulerProdPow_eq_expand R (by decide)]
    by_cases h5 : 5 ∣ k
    · obtain ⟨m, rfl⟩ := h5
      rw [PowerSeries.coeff_expand_mul]
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl
      · simp
      · have h1 : (eulerProd R).coeff 1 = -1 := by
          rw [show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl,
            ← coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by decide : 1 < 2)]
          simp [qPochhammer, Finset.prod_range_succ, sub_mul, mul_sub]
        simpa using h1
    · rw [PowerSeries.coeff_expand_of_not_dvd 5 (by decide) _ h5]
      have hne0 : k ≠ 0 := fun h ↦ h5 (h ▸ dvd_zero 5)
      have hne5 : k ≠ 5 := fun h ↦ h5 (by rw [h])
      simp [hne0, hne5]
  have hf25 : ∀ k ≤ 5, (eulerProdPow R 25).coeff k = if k = 0 then 1 else 0 := by
    intro k hk
    rw [eulerProdPow_eq_expand R (by decide)]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
        constantCoeff_eulerProd]
      simp
    · rw [PowerSeries.coeff_expand_of_not_dvd 25 (by decide) _ (by
        intro h; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h; omega), ite_eq_right hk0]
  have hdiff_lt : ∀ k < 5, (eulerProdPow R 5 - eulerProdPow R 25).coeff k = 0 := by
    intro k hk
    rw [map_sub, hf5 k (by omega), hf25 k (by omega)]
    have hk5 : k ≠ 5 := by omega
    split_ifs <;> simp_all
  have hdiff_5 : (eulerProdPow R 5 - eulerProdPow R 25).coeff 5 = -1 := by
    rw [map_sub, hf5 5 (le_refl 5), hf25 5 (le_refl 5)]
    simp
  have hΔ_lt : ∀ k < 5, Δ.coeff k = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hmk := congrArg (PowerSeries.coeff k) hmul
      change (Δ * U).coeff k = (eulerProd R * (eulerProdPow R 5 - eulerProdPow R 25)).coeff k at hmk
      have hR0 : (eulerProd R * (eulerProdPow R 5 - eulerProdPow R 25)).coeff k = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp2 : p.2 < 5 := by rw [HasAntidiagonal.mem_antidiagonal] at hp; omega
        rw [hdiff_lt p.2 hp2, mul_zero]
      rw [hR0, PowerSeries.coeff_mul] at hmk
      have hL : ∑ p ∈ HasAntidiagonal.antidiagonal k, Δ.coeff p.1 * U.coeff p.2 =
          Δ.coeff k * U.coeff 0 := by
        rw [Finset.sum_eq_single (k, 0)]
        · intro p hp hne
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          have hlt : p.1 < k := by
            have : p.1 ≠ k := fun h ↦ hne (Prod.ext h (by omega))
            omega
          rw [ih p.1 hlt (by omega), zero_mul]
        · intro hnot; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)) hnot
      rw [hL, hU0, mul_one] at hmk
      exact hmk
  refine ⟨hΔ_lt, ?_⟩
  have hm5 := congrArg (PowerSeries.coeff 5) hmul
  change (Δ * U).coeff 5 = (eulerProd R * (eulerProdPow R 5 - eulerProdPow R 25)).coeff 5 at hm5
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hm5
  have hL5 : ∑ p ∈ HasAntidiagonal.antidiagonal 5, Δ.coeff p.1 * U.coeff p.2 =
      Δ.coeff 5 * U.coeff 0 := by
    rw [Finset.sum_eq_single (5, 0)]
    · intro p hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have hlt : p.1 < 5 := by
        have : p.1 ≠ 5 := fun h ↦ hne (Prod.ext h (by omega))
        omega
      rw [hΔ_lt p.1 hlt, zero_mul]
    · intro hnot; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero 5)) hnot
  have hR5 : ∑ p ∈ HasAntidiagonal.antidiagonal 5,
      (eulerProd R).coeff p.1 * (eulerProdPow R 5 - eulerProdPow R 25).coeff p.2 =
      (eulerProd R).coeff 0 * (eulerProdPow R 5 - eulerProdPow R 25).coeff 5 := by
    rw [Finset.sum_eq_single (0, 5)]
    · intro p hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have hlt : p.2 < 5 := by
        have : p.2 ≠ 5 := fun h ↦ hne (Prod.ext (by omega) h)
        omega
      rw [hdiff_lt p.2 hlt, mul_zero]
    · intro hnot; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (zero_add 5)) hnot
  rw [hL5, hR5, hU0, mul_one, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eulerProd,
    one_mul, hdiff_5] at hm5
  exact hm5

/-- Catalog ID: LN_p364_eq7a
**Formal Disproof of Ramanujan's Manuscript Slip** on Book p. 364, eq. (7) over any nontrivial
commutative ring `R`: writing `f(-x)` instead of `f(-x⁵)` in the denominator is false. -/
theorem LN_p364_eq7a_slip_disproof [Nontrivial R] :
    ln_p364_eq7a_lhs R ≠ ln_p364_eq7a_rhs_slip R := by
  intro heq
  have h5 := (LN_p364_eq7a_slip_discrepancy R).2
  rw [heq, sub_self, map_zero] at h5
  exact one_ne_zero (neg_eq_zero.mp h5.symm)

/-- Catalog ID: LN_p364_eq7b
**Celebrated Quintic Eta-Quotient Identity for the Rogers–Ramanujan Continued Fraction**
(Book p. 364, eq. (7), cleared form over any commutative ring `R`):
`(1 - 11 q R̃(q)⁵ - q² R̃(q)¹⁰) * f(-q⁵)⁶ = R̃(q)⁵ * f(-q)⁶`, equivalently
`1/R(q)⁵ - 11 - R(q)⁵ = (f(-q)/f(-q⁵))⁶ / q`. -/
theorem LN_p364_eq7b_cleared :
    (1 - 11 * X * (rogersCF R) ^ 5 - X ^ 2 * (rogersCF R) ^ 10) * (eulerProdPow R 5) ^ 6 =
      (rogersCF R) ^ 5 * (eulerProd R) ^ 6 := by
  have hRG : rogersCF R * rogersG R = rogersH R := rogersCF_eq_rogersH_div_rogersG R
  have hGHf : rogersG R * rogersH R * eulerProd R = eulerProdPow R 5 :=
    rogersG_mul_rogersH_mul_eulerProd R
  have hid01 := LN_p236_id01 R
  have h1 : (rogersG R) ^ 12 * rogersCF R *
      (1 - 11 * X * (rogersCF R) ^ 5 - X ^ 2 * (rogersCF R) ^ 10) = 1 := by
    have hcalc : (rogersG R) ^ 12 * rogersCF R *
        (1 - 11 * X * (rogersCF R) ^ 5 - X ^ 2 * (rogersCF R) ^ 10) =
        (rogersG R) ^ 11 * (rogersCF R * rogersG R) -
          X ^ 2 * rogersG R * (rogersCF R * rogersG R) ^ 11 -
          11 * X * (rogersG R * (rogersCF R * rogersG R)) ^ 6 := by ring
    rw [hcalc, hRG, hid01]
    ring
  calc (1 - 11 * X * (rogersCF R) ^ 5 - X ^ 2 * (rogersCF R) ^ 10) * (eulerProdPow R 5) ^ 6
      = (1 - 11 * X * (rogersCF R) ^ 5 - X ^ 2 * (rogersCF R) ^ 10) *
          (rogersG R * rogersH R * eulerProd R) ^ 6 := by rw [hGHf]
    _ = (1 - 11 * X * (rogersCF R) ^ 5 - X ^ 2 * (rogersCF R) ^ 10) *
          (rogersG R * (rogersCF R * rogersG R) * eulerProd R) ^ 6 := by rw [hRG]
    _ = ((rogersG R) ^ 12 * rogersCF R *
          (1 - 11 * X * (rogersCF R) ^ 5 - X ^ 2 * (rogersCF R) ^ 10)) *
          ((rogersCF R) ^ 5 * (eulerProd R) ^ 6) := by ring
    _ = (rogersCF R) ^ 5 * (eulerProd R) ^ 6 := by rw [h1, one_mul]

/-- Catalog ID: LN_p364_eq7b
Field-division form of `1/R(q)⁵ - 11 - R(q)⁵ = (f(-q)/f(-q⁵))⁶ / q` (multiplied by `q`):
`(1 - 11 q R̃(q)⁵ - q² R̃(q)¹⁰) / R̃(q)⁵ = (f(-q) / f(-q⁵))⁶`. -/
theorem LN_p364_eq7b {K : Type*} [Field K] :
    (1 - 11 * X * (rogersCF K) ^ 5 - X ^ 2 * (rogersCF K) ^ 10) * ((rogersCF K) ^ 5)⁻¹ =
      (eulerProd K) ^ 6 * ((eulerProdPow K 5) ^ 6)⁻¹ := by
  have hR5 : IsUnit ((rogersCF K) ^ 5) := (isUnit_rogersCF K).pow 5
  have hf5 : IsUnit ((eulerProdPow K 5) ^ 6) := (isUnit_eulerProdPow K (by decide)).pow 6
  have hinvR : (rogersCF K) ^ 5 * ((rogersCF K) ^ 5)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hR5; exact hR5.ne_zero)
  have hinv5 : (eulerProdPow K 5) ^ 6 * ((eulerProdPow K 5) ^ 6)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hf5; exact hf5.ne_zero)
  have h := LN_p364_eq7b_cleared K
  calc (1 - 11 * X * (rogersCF K) ^ 5 - X ^ 2 * (rogersCF K) ^ 10) * ((rogersCF K) ^ 5)⁻¹
      = ((1 - 11 * X * (rogersCF K) ^ 5 - X ^ 2 * (rogersCF K) ^ 10) * (eulerProdPow K 5) ^ 6) *
          ((rogersCF K) ^ 5)⁻¹ * ((eulerProdPow K 5) ^ 6)⁻¹ := by
          calc _ = (1 - 11 * X * (rogersCF K) ^ 5 - X ^ 2 * (rogersCF K) ^ 10) *
                    ((rogersCF K) ^ 5)⁻¹ * ((eulerProdPow K 5) ^ 6 * ((eulerProdPow K 5) ^ 6)⁻¹) := by
                      rw [hinv5, mul_one]
            _ = _ := by ring
    _ = ((rogersCF K) ^ 5 * (eulerProd K) ^ 6) *
          ((rogersCF K) ^ 5)⁻¹ * ((eulerProdPow K 5) ^ 6)⁻¹ := by rw [h]
    _ = ((rogersCF K) ^ 5 * ((rogersCF K) ^ 5)⁻¹) *
          (eulerProd K) ^ 6 * ((eulerProdPow K 5) ^ 6)⁻¹ := by ring
    _ = (eulerProd K) ^ 6 * ((eulerProdPow K 5) ^ 6)⁻¹ := by rw [hinvR, one_mul]

/-- Catalog ID: LN_p364_eq8a
**Dual Level-5 Golden-Ratio Radical Identity** (Book p. 364, eq. (8)) over `ℝ⟦X⟧`:
Let `2 v = 1 + 5 q f(-q²⁵) / f(-q)`. Then there is a unique formal power series `y ∈ ℝ⟦X⟧`
satisfying the radical equation `y² + 2 v y = 1` (i.e. `y = √(v² + 1) - v`) with constant term
`(√5 - 1)/2`, and it satisfies Ramanujan's identity
`√5 / (1 + ((√5 - 1)/2) * y) = (1 + √5)/2 + R(q⁵)` (where `R(q⁵) = q R̃(q⁵)`). -/
theorem LN_p364_eq8a :
    let v : ℝ⟦X⟧ := PowerSeries.C (1 / 2 : ℝ) *
      (1 + 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹)
    ∃! y : ℝ⟦X⟧,
      y ^ 2 + 2 * v * y = 1 ∧
      y.constantCoeff = (Real.sqrt 5 - 1) / 2 ∧
      PowerSeries.C (Real.sqrt 5) *
        (1 + PowerSeries.C ((Real.sqrt 5 - 1) / 2) * y)⁻¹ =
      PowerSeries.C ((1 + Real.sqrt 5) / 2) + X * (rogersCF ℝ).expand 5 (by decide) := by
  intro v
  set s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs2; norm_num at hs2
  set φ : ℝ := (1 + s) / 2
  have hφ2 : φ ^ 2 = φ + 1 := by dsimp [φ]; linear_combination hs2 / 4
  have hφne : φ ≠ 0 := by
    have hspos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    dsimp [φ]; linarith
  set r : ℝ⟦X⟧ := X * (rogersCF ℝ).expand 5 (by decide)
  have hr0 : r.constantCoeff = 0 := by simp [r]
  have hden0 : (PowerSeries.C φ + r).constantCoeff = φ := by simp [hr0]
  have hdenu : IsUnit (PowerSeries.C φ + r) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hden0]
    exact isUnit_iff_ne_zero.mpr hφne
  have hdeninv : (PowerSeries.C φ + r) * (PowerSeries.C φ + r)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hden0]; exact hφne)
  set y : ℝ⟦X⟧ := (1 - PowerSeries.C φ * r) * (PowerSeries.C φ + r)⁻¹
  have hy0 : y.constantCoeff = (s - 1) / 2 := by
    have hinv0 : ((PowerSeries.C φ + r)⁻¹).constantCoeff = φ⁻¹ := by
      have h := congrArg PowerSeries.constantCoeff hdeninv
      rw [map_mul, map_one, hden0] at h
      exact (eq_inv_of_mul_eq_one_right h)
    rw [show y.constantCoeff = (1 - PowerSeries.C φ * r).constantCoeff *
        ((PowerSeries.C φ + r)⁻¹).constantCoeff from map_mul _ _ _]
    simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, hr0, mul_zero, sub_zero,
      one_mul, hinv0]
    field_simp [hφne]
    dsimp [φ]
    linear_combination -hs2 / 2
  have heq7a : eulerProd ℝ * (rogersCF ℝ).expand 5 (by decide) =
      eulerProdPow ℝ 25 * (1 - r - r ^ 2) := by
    have h := LN_p364_eq7a_corrected_cleared ℝ
    simpa [r, mul_pow, mul_assoc] using h
  have hfe : eulerProd ℝ * (eulerProd ℝ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h2v : 2 * v = 1 + 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹ := by
    dsimp [v]
    have h2 : (2 : ℝ⟦X⟧) * PowerSeries.C (1 / 2 : ℝ) = 1 := by
      rw [← map_ofNat PowerSeries.C, ← map_mul]
      norm_num
    calc (2 : ℝ⟦X⟧) * (PowerSeries.C (1 / 2 : ℝ) *
            (1 + 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹))
        = (2 * PowerSeries.C (1 / 2 : ℝ)) *
            (1 + 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹) := by ring
      _ = 1 + 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹ := by rw [h2, one_mul]
  have h5r : 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹ * (1 - r - r ^ 2) = 5 * r := by
    have h1 : X * eulerProdPow ℝ 25 * (1 - r - r ^ 2) = r * eulerProd ℝ := by
      calc X * eulerProdPow ℝ 25 * (1 - r - r ^ 2)
          = X * (eulerProdPow ℝ 25 * (1 - r - r ^ 2)) := by ring
        _ = X * (eulerProd ℝ * (rogersCF ℝ).expand 5 (by decide)) := by rw [← heq7a]
        _ = r * eulerProd ℝ := by dsimp [r]; ring
    calc 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹ * (1 - r - r ^ 2)
        = 5 * (X * eulerProdPow ℝ 25 * (1 - r - r ^ 2)) * (eulerProd ℝ)⁻¹ := by ring
      _ = 5 * (r * eulerProd ℝ) * (eulerProd ℝ)⁻¹ := by rw [h1]
      _ = 5 * r * (eulerProd ℝ * (eulerProd ℝ)⁻¹) := by ring
      _ = 5 * r := by rw [hfe, mul_one]
  have hφC2 : (PowerSeries.C φ : ℝ⟦X⟧) ^ 2 = PowerSeries.C φ + 1 := by
    rw [← map_pow, hφ2, map_add, map_one]
  have hy_quad : y ^ 2 + 2 * v * y = 1 := by
    have h1 : (1 - PowerSeries.C φ * r) * (PowerSeries.C φ + r) =
        PowerSeries.C φ * (1 - r - r ^ 2) := by
      linear_combination -r * hφC2
    have h2 : (PowerSeries.C φ + r) ^ 2 - (1 - PowerSeries.C φ * r) ^ 2 -
        (PowerSeries.C φ + r) * (1 - PowerSeries.C φ * r) =
        5 * PowerSeries.C φ * r := by
      linear_combination (1 + r - r ^ 2) * hφC2
    have h3 : (y ^ 2 + 2 * v * y - 1) * (PowerSeries.C φ + r) ^ 2 = 0 := by
      have hy_mul : y * (PowerSeries.C φ + r) = 1 - PowerSeries.C φ * r := by
        dsimp [y]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hden0]; exact hφne), mul_one]
      have hstep : (y ^ 2 + 2 * v * y - 1) * (PowerSeries.C φ + r) ^ 2 =
          (y * (PowerSeries.C φ + r)) ^ 2 + (2 * v) * (y * (PowerSeries.C φ + r)) * (PowerSeries.C φ + r) -
            (PowerSeries.C φ + r) ^ 2 := by ring
      rw [hstep, hy_mul, h2v]
      calc (1 - PowerSeries.C φ * r) ^ 2 +
            (1 + 5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹) *
              (1 - PowerSeries.C φ * r) * (PowerSeries.C φ + r) -
            (PowerSeries.C φ + r) ^ 2
          = (5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹) *
              ((1 - PowerSeries.C φ * r) * (PowerSeries.C φ + r)) -
            ((PowerSeries.C φ + r) ^ 2 - (1 - PowerSeries.C φ * r) ^ 2 -
              (PowerSeries.C φ + r) * (1 - PowerSeries.C φ * r)) := by ring
        _ = (5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹) * (PowerSeries.C φ * (1 - r - r ^ 2)) -
              5 * PowerSeries.C φ * r := by rw [h1, h2]
        _ = PowerSeries.C φ *
              (5 * X * eulerProdPow ℝ 25 * (eulerProd ℝ)⁻¹ * (1 - r - r ^ 2)) -
              5 * PowerSeries.C φ * r := by ring
        _ = PowerSeries.C φ * (5 * r) - 5 * PowerSeries.C φ * r := by rw [h5r]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((hdenu.pow 2).mul_right_cancel (by simpa using h3))
  have hy_id : PowerSeries.C s * (1 + PowerSeries.C ((s - 1) / 2) * y)⁻¹ =
      PowerSeries.C φ + r := by
    have hmul : (1 + PowerSeries.C ((s - 1) / 2) * y) * (PowerSeries.C φ + r) = PowerSeries.C s := by
      have hy_mul : y * (PowerSeries.C φ + r) = 1 - PowerSeries.C φ * r := by
        dsimp [y]; rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hden0]; exact hφne), mul_one]
      have hcs1 : PowerSeries.C ((s - 1) / 2) * PowerSeries.C φ = (1 : ℝ⟦X⟧) := by
        rw [← map_mul]; dsimp [φ]
        have : (s - 1) / 2 * ((1 + s) / 2) = 1 := by linear_combination hs2 / 4
        rw [this, map_one]
      have hcs2 : PowerSeries.C φ + PowerSeries.C ((s - 1) / 2) = PowerSeries.C s := by
        rw [← map_add]; congr 1; dsimp [φ]; ring
      calc (1 + PowerSeries.C ((s - 1) / 2) * y) * (PowerSeries.C φ + r)
          = (PowerSeries.C φ + r) + PowerSeries.C ((s - 1) / 2) * (y * (PowerSeries.C φ + r)) := by ring
        _ = (PowerSeries.C φ + r) + PowerSeries.C ((s - 1) / 2) * (1 - PowerSeries.C φ * r) := by
              rw [hy_mul]
        _ = (PowerSeries.C φ + PowerSeries.C ((s - 1) / 2)) +
              (1 - PowerSeries.C ((s - 1) / 2) * PowerSeries.C φ) * r := by ring
        _ = PowerSeries.C s := by rw [hcs1, hcs2]; ring
    have hu1 : IsUnit (1 + PowerSeries.C ((s - 1) / 2) * y) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hc : (1 + PowerSeries.C ((s - 1) / 2) * y).constantCoeff = s / φ := by
        have h := congrArg PowerSeries.constantCoeff hmul
        rw [map_mul, PowerSeries.constantCoeff_C, hden0] at h
        exact eq_div_of_mul_eq hφne h
      rw [hc]
      exact isUnit_iff_ne_zero.mpr (div_ne_zero hsne hφne)
    exact (eq_mul_inv_of_mul_eq hu1 (by rw [mul_comm]; exact hmul)).symm
  refine ⟨y, ⟨hy_quad, hy0, hy_id⟩, ?_⟩
  rintro w ⟨hw_quad, hw0, _⟩
  have hdiff : (w - y) * (w + y + 2 * v) = 0 := by
    calc (w - y) * (w + y + 2 * v) = (w ^ 2 + 2 * v * w) - (y ^ 2 + 2 * v * y) := by ring
      _ = 1 - 1 := by rw [hw_quad, hy_quad]
      _ = 0 := sub_self 1
  have hu : IsUnit (w + y + 2 * v) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h2v0 : (2 * v).constantCoeff = 1 := by
      rw [h2v]; simp
    have hsum0 : (w + y + 2 * v).constantCoeff = s := by
      rw [map_add, map_add, hw0, hy0, h2v0]; ring
    rw [hsum0]
    exact isUnit_iff_ne_zero.mpr hsne
  exact sub_eq_zero.mp (hu.mul_right_cancel (by simpa using hdiff))

private lemma ring_eq14_fac {A : Type*} [CommRing A] (U v : A) :
    (1 - v - v ^ 2) *
      (U * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) -
        v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4)) *
      (U * v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) +
        (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)) =
      U * (1 - v - v ^ 2) ^ 6 - (1 - 11 * U - U ^ 2) * (1 - 11 * v ^ 5 - v ^ 10) * v := by
  ring

private lemma ring_eq14_core {A : Type*} [CommRing A] {U v R1 R5 f1 f5 f25 : A}
    (h7a6 : f1 ^ 6 * R5 ^ 6 = f25 ^ 6 * (1 - v - v ^ 2) ^ 6)
    (h7b1 : (1 - 11 * U - U ^ 2) * f5 ^ 6 = R1 ^ 5 * f1 ^ 6)
    (h7b5 : (1 - 11 * v ^ 5 - v ^ 10) * f25 ^ 6 = R5 ^ 5 * f5 ^ 6) :
    (1 - 11 * U - U ^ 2) * (1 - 11 * v ^ 5 - v ^ 10) * R5 * (f5 ^ 6 * R5 ^ 5) =
      R1 ^ 5 * (1 - v - v ^ 2) ^ 6 * (f5 ^ 6 * R5 ^ 5) := by
  calc (1 - 11 * U - U ^ 2) * (1 - 11 * v ^ 5 - v ^ 10) * R5 * (f5 ^ 6 * R5 ^ 5)
      = ((1 - 11 * U - U ^ 2) * f5 ^ 6) * (1 - 11 * v ^ 5 - v ^ 10) * R5 ^ 6 := by ring
    _ = (R1 ^ 5 * f1 ^ 6) * (1 - 11 * v ^ 5 - v ^ 10) * R5 ^ 6 := by rw [h7b1]
    _ = R1 ^ 5 * (f1 ^ 6 * R5 ^ 6) * (1 - 11 * v ^ 5 - v ^ 10) := by ring
    _ = R1 ^ 5 * (f25 ^ 6 * (1 - v - v ^ 2) ^ 6) * (1 - 11 * v ^ 5 - v ^ 10) := by rw [h7a6]
    _ = R1 ^ 5 * (1 - v - v ^ 2) ^ 6 * ((1 - 11 * v ^ 5 - v ^ 10) * f25 ^ 6) := by ring
    _ = R1 ^ 5 * (1 - v - v ^ 2) ^ 6 * (R5 ^ 5 * f5 ^ 6) := by rw [h7b5]
    _ = R1 ^ 5 * (1 - v - v ^ 2) ^ 6 * (f5 ^ 6 * R5 ^ 5) := by ring

private lemma ring_eq14_deriv {A : Type*} [CommRing A] (v dv : A) :
    (dv * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) +
        v * ((-2 + 8 * v - 9 * v ^ 2 + 4 * v ^ 3) * dv)) *
      (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) -
      v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) *
        (3 + 8 * v + 6 * v ^ 2 + 4 * v ^ 3) * dv =
      dv * (1 - v - v ^ 2) ^ 4 := by
  ring

private lemma ring_eq14_PQ {A : Type*} [CommRing A] (v : A) :
    (1 - v - v ^ 2) *
      ((1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) *
        (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)) =
      1 - 11 * v ^ 5 - v ^ 10 := by
  ring

private lemma ring_eq6_step {A : Type*} [CommRing A]
    {x R1 U f1 f5 dU df1 df5 P1 P5 : A}
    (hU : U = x * R1 ^ 5)
    (h7bX : (1 - 11 * U - U ^ 2) * f5 ^ 6 * x = U * f1 ^ 6)
    (hdU : dU * f5 = U * f1 ^ 5)
    (hdf1 : 24 * df1 = f1 * (P1 - 1))
    (hdf5 : 24 * df5 = 5 * f5 * (P5 - 1))
    (hd : (-(11 + 2 * U) * dU * f5 ^ 6 + (1 - 11 * U - U ^ 2) * (6 * (f5 ^ 5 * df5))) * x +
        (1 - 11 * U - U ^ 2) * f5 ^ 6 * x =
        dU * f1 ^ 6 + U * (6 * (f1 ^ 5 * df1))) :
    U * f1 ^ 5 * f5 * (4 * ((1 + U ^ 2) * f5 ^ 5) - R1 ^ 5 * f1 * (5 * P5 - P1)) = 0 := by
  have h4 : -4 * (11 + 2 * U) * (dU * f5) * f5 ^ 6 * x +
      (1 - 11 * U - U ^ 2) * f5 ^ 6 * x * (24 * df5) +
      4 * f5 * ((1 - 11 * U - U ^ 2) * f5 ^ 6 * x) =
      4 * (dU * f5) * f1 ^ 6 + U * f1 ^ 5 * f5 * (24 * df1) := by
    linear_combination 4 * f5 * hd
  rw [hdU, h7bX, hdf1, hdf5] at h4
  have h2 : 4 * (U * f1 ^ 5) * f1 ^ 6 = 4 * f1 ^ 5 * ((1 - 11 * U - U ^ 2) * f5 ^ 6 * x) := by
    rw [h7bX]; ring
  rw [h2] at h4
  have h6 : x * f1 ^ 5 * f5 *
      (4 * ((1 + U ^ 2) * f5 ^ 5) - R1 ^ 5 * f1 * (5 * P5 - P1)) = 0 := by
    linear_combination -h4 + (f1 ^ 6 * f5 * (5 * P5 - P1)) * hU
  calc U * f1 ^ 5 * f5 * (4 * ((1 + U ^ 2) * f5 ^ 5) - R1 ^ 5 * f1 * (5 * P5 - P1))
      = R1 ^ 5 * (x * f1 ^ 5 * f5 *
          (4 * ((1 + U ^ 2) * f5 ^ 5) - R1 ^ 5 * f1 * (5 * P5 - P1))) := by rw [hU]; ring
    _ = 0 := by rw [h6, mul_zero]

private lemma ring_eq5_step {A : Type*} [CommRing A]
    {x R5 v f1 f5 f25 dv df1 df25 P1 P25 : A}
    (hv : v = x * R5)
    (h7aX : f1 * v = f25 * (1 - v - v ^ 2) * x)
    (hdv : dv * f25 = v * f5 ^ 5)
    (hdf1 : 24 * df1 = f1 * (P1 - 1))
    (hdf25 : 24 * df25 = 25 * f25 * (P25 - 1))
    (hd : df1 * v + f1 * dv =
        (df25 * (1 - v - v ^ 2) + f25 * (-(1 + 2 * v) * dv)) * x +
        f25 * (1 - v - v ^ 2) * x) :
    x * f25 * (24 * ((1 + v ^ 2) * f5 ^ 5) - R5 * f1 * (25 * P25 - P1)) = 0 := by
  have h24 : (24 * df1) * v * f25 + 24 * f1 * (dv * f25) =
      (24 * df25) * (f25 * (1 - v - v ^ 2) * x) -
      24 * f25 * (1 + 2 * v) * (dv * f25) * x +
      24 * f25 * (f25 * (1 - v - v ^ 2) * x) := by
    linear_combination 24 * f25 * hd
  rw [hdf1, hdf25, hdv, ← h7aX] at h24
  have hcomb : 24 * f1 * (v * f5 ^ 5) + 24 * f25 * (1 + 2 * v) * (v * f5 ^ 5) * x =
      24 * f25 * (1 + v ^ 2) * f5 ^ 5 * x := by
    calc 24 * f1 * (v * f5 ^ 5) + 24 * f25 * (1 + 2 * v) * (v * f5 ^ 5) * x
        = 24 * (f1 * v) * f5 ^ 5 + 24 * f25 * (1 + 2 * v) * v * f5 ^ 5 * x := by ring
      _ = 24 * (f25 * (1 - v - v ^ 2) * x) * f5 ^ 5 +
            24 * f25 * (1 + 2 * v) * v * f5 ^ 5 * x := by rw [h7aX]
      _ = 24 * f25 * (1 + v ^ 2) * f5 ^ 5 * x := by ring
  linear_combination h24 - hcomb + (f1 * f25 * (25 * P25 - P1)) * hv

/-- Catalog ID: LN_p365_eq14
**Quintic Modular Equation Relating `R(q)` and `R(q⁵)`** (Book p. 365, eq. (14), cleared form
over any commutative ring `R`, where `v = R(q⁵) = q R̃(q⁵)`):
`R̃(q)⁵ * (1 + 3 v + 4 v² + 2 v³ + v⁴) = R̃(q⁵) * (1 - 2 v + 4 v² - 3 v³ + v⁴)`. -/
theorem LN_p365_eq14_cleared :
    let v : R⟦X⟧ := X * (rogersCF R).expand 5 (by decide)
    (rogersCF R) ^ 5 * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) =
      (rogersCF R).expand 5 (by decide) * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) := by
  intro v
  set R1 := rogersCF R
  set R5 := (rogersCF R).expand 5 (by decide)
  set U := X * R1 ^ 5
  have h7a : eulerProd R * R5 = eulerProdPow R 25 * (1 - v - v ^ 2) := by
    simpa [v, R5, mul_pow, mul_assoc] using LN_p364_eq7a_corrected_cleared R
  have h7b1 : (1 - 11 * U - U ^ 2) * (eulerProdPow R 5) ^ 6 = R1 ^ 5 * (eulerProd R) ^ 6 := by
    have h := LN_p364_eq7b_cleared R
    have hU2 : U ^ 2 = X ^ 2 * R1 ^ 10 := by dsimp [U]; ring
    have h11 : 11 * U = 11 * X * R1 ^ 5 := by dsimp [U]; ring
    rwa [hU2, h11]
  have h7b5 : (1 - 11 * v ^ 5 - v ^ 10) * (eulerProdPow R 25) ^ 6 =
      R5 ^ 5 * (eulerProdPow R 5) ^ 6 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p364_eq7b_cleared R)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      expand_eulerProdPow R (m := 5) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand R (k := 5) (by decide)] at h
    have h5 : (X : R⟦X⟧) ^ 5 * R5 ^ 5 = v ^ 5 := by dsimp [v]; ring
    have h10 : ((X : R⟦X⟧) ^ 5) ^ 2 * R5 ^ 10 = v ^ 10 := by dsimp [v]; ring
    calc (1 - 11 * v ^ 5 - v ^ 10) * (eulerProdPow R 25) ^ 6
        = (1 - 11 * X ^ 5 * R5 ^ 5 - (X ^ 5) ^ 2 * R5 ^ 10) * (eulerProdPow R 25) ^ 6 := by
            rw [← h5, ← h10]; ring
      _ = R5 ^ 5 * (eulerProdPow R 5) ^ 6 := h
  have hcore : (1 - 11 * U - U ^ 2) * (1 - 11 * v ^ 5 - v ^ 10) * R5 =
      R1 ^ 5 * (1 - v - v ^ 2) ^ 6 := by
    have hu : IsUnit ((eulerProdPow R 5) ^ 6 * R5 ^ 5) :=
      ((isUnit_eulerProdPow R (by decide)).pow 6).mul
        (((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersCF R)).pow 5)
    apply hu.mul_right_cancel
    have h7a6 : (eulerProd R) ^ 6 * R5 ^ 6 = (eulerProdPow R 25) ^ 6 * (1 - v - v ^ 2) ^ 6 := by
      have := congrArg (· ^ 6) h7a
      simpa [mul_pow] using this
    exact ring_eq14_core h7a6 h7b1 h7b5
  have hmulX : U * (1 - v - v ^ 2) ^ 6 - (1 - 11 * U - U ^ 2) * (1 - 11 * v ^ 5 - v ^ 10) * v = 0 := by
    have h := congrArg (X * ·) hcore
    have hL : X * ((1 - 11 * U - U ^ 2) * (1 - 11 * v ^ 5 - v ^ 10) * R5) =
        (1 - 11 * U - U ^ 2) * (1 - 11 * v ^ 5 - v ^ 10) * v := by dsimp [v]; ring
    have hR : X * (R1 ^ 5 * (1 - v - v ^ 2) ^ 6) = U * (1 - v - v ^ 2) ^ 6 := by dsimp [U]; ring
    rw [hL, hR] at h
    exact sub_eq_zero.mpr h.symm
  have hfac : (1 - v - v ^ 2) *
      (U * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) -
        v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4)) *
      (U * v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) +
        (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)) = 0 := by
    rw [ring_eq14_fac U v, hmulX]
  have hv0 : v.constantCoeff = 0 := by simp [v]
  have hU0 : U.constantCoeff = 0 := by simp [U]
  have hunit1 : IsUnit (1 - v - v ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hv0]
  have hunit2 : IsUnit (U * v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) +
      (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hv0, hU0]
  have hUv : U * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) =
      v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) := by
    have h1 : (1 - v - v ^ 2) *
        (U * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) -
          v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4)) = 0 :=
      hunit2.mul_right_cancel (by simpa using hfac)
    have h2 : U * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) -
        v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) = 0 :=
      hunit1.mul_left_cancel (by simpa using h1)
    exact sub_eq_zero.mp h2
  refine mul_X_cancel ?_
  calc X * (R1 ^ 5 * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4))
      = U * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) := by dsimp [U]; ring
    _ = v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) := hUv
    _ = X * (R5 * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4)) := by dsimp [v]; ring

/-- Catalog ID: LN_p365_eq14
Field-division form of the quintic modular equation relating `R(q)` and `R(q⁵)`:
`q R̃(q)⁵ = v (1 - 2v + 4v² - 3v³ + v⁴) / (1 + 3v + 4v² + 2v³ + v⁴)` with `v = q R̃(q⁵)`. -/
theorem LN_p365_eq14 {K : Type*} [Field K] :
    let v : K⟦X⟧ := X * (rogersCF K).expand 5 (by decide)
    X * (rogersCF K) ^ 5 =
      v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) *
        (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)⁻¹ := by
  intro v
  have hv0 : v.constantCoeff = 0 := by simp [v]
  have hu : IsUnit (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hv0]
  refine eq_mul_inv_of_mul_eq hu ?_
  have h := LN_p365_eq14_cleared K
  calc X * (rogersCF K) ^ 5 * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)
      = X * ((rogersCF K) ^ 5 * (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)) := by ring
    _ = X * ((rogersCF K).expand 5 (by decide) *
          (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4)) := by rw [h]
    _ = v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) := by dsimp [v]; ring

/-- **Ramanujan's Differential Equation for `R(q)⁵`** over any commutative ring `R`:
`qDeriv (q R̃(q)⁵) * f(-q⁵) = q R̃(q)⁵ * f(-q)⁵`, proved purely algebraically by differentiating
`LN_p365_eq14` and contracting `L(q) = L(q⁵)`. -/
theorem qDeriv_X_mul_rogersCF_pow_five :
    qDeriv (X * (rogersCF R) ^ 5) * eulerProdPow R 5 =
      X * (rogersCF R) ^ 5 * (eulerProd R) ^ 5 := by
  suffices hZ : qDeriv (X * (rogersCF ℤ) ^ 5) * eulerProdPow ℤ 5 =
      X * (rogersCF ℤ) ^ 5 * (eulerProd ℤ) ^ 5 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    have hmap_qD : ∀ f : ℤ⟦X⟧,
        PowerSeries.map (Int.castRingHom R) (qDeriv f) = qDeriv (PowerSeries.map (Int.castRingHom R) f) := by
      intro f; ext n; simp [PowerSeries.coeff_map, coeff_qDeriv]
    simpa [map_mul, map_pow, PowerSeries.map_X, hmap_qD, map_rogersCF, map_eulerProd,
      map_eulerProdPow] using h
  set R1 := rogersCF ℤ
  set R5 := (rogersCF ℤ).expand 5 (by decide)
  set U := X * R1 ^ 5
  set v := X * R5
  set P : ℤ⟦X⟧ := 1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4
  set Q : ℤ⟦X⟧ := 1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4
  have hUQ : U * Q = v * P := by
    have h := LN_p365_eq14_cleared ℤ
    calc U * Q = X * (R1 ^ 5 * Q) := by dsimp [U]; ring
      _ = X * (R5 * P) := by rw [h]
      _ = v * P := by dsimp [v]; ring
  have hdQ : qDeriv Q = (3 + 8 * v + 6 * v ^ 2 + 4 * v ^ 3) * qDeriv v := by
    dsimp [Q]
    simp only [qDeriv_add, qDeriv_one, zero_add]
    rw [qDeriv_ofNat_mul 3, qDeriv_ofNat_mul 4, qDeriv_ofNat_mul 2]
    simp only [qDeriv_pow, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hdP : qDeriv P = (-2 + 8 * v - 9 * v ^ 2 + 4 * v ^ 3) * qDeriv v := by
    dsimp [P]
    simp only [qDeriv_add, qDeriv_sub, qDeriv_one, zero_sub]
    rw [qDeriv_ofNat_mul 2, qDeriv_ofNat_mul 4, qDeriv_ofNat_mul 3]
    simp only [qDeriv_pow, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hdiff : qDeriv U * Q ^ 2 = qDeriv v * (1 - v - v ^ 2) ^ 4 := by
    have h := congrArg qDeriv hUQ
    rw [qDeriv_mul U Q, qDeriv_mul v P, hdQ, hdP] at h
    have hmul := congrArg (· * Q) h
    have hL : (qDeriv U * Q + U * ((3 + 8 * v + 6 * v ^ 2 + 4 * v ^ 3) * qDeriv v)) * Q =
        qDeriv U * Q ^ 2 + (U * Q) * (3 + 8 * v + 6 * v ^ 2 + 4 * v ^ 3) * qDeriv v := by ring
    rw [hL, hUQ] at hmul
    have hpoly : (qDeriv v * P + v * ((-2 + 8 * v - 9 * v ^ 2 + 4 * v ^ 3) * qDeriv v)) * Q -
        v * P * (3 + 8 * v + 6 * v ^ 2 + 4 * v ^ 3) * qDeriv v =
        qDeriv v * (1 - v - v ^ 2) ^ 4 := ring_eq14_deriv v (qDeriv v)
    linear_combination hmul + hpoly
  have hdiff2 : qDeriv U * v * (1 - 11 * v ^ 5 - v ^ 10) =
      U * qDeriv v * (1 - v - v ^ 2) ^ 5 := by
    have hPQ : (1 - v - v ^ 2) * (P * Q) = 1 - 11 * v ^ 5 - v ^ 10 := ring_eq14_PQ v
    have h1 : qDeriv U * Q ^ 2 * (v * P * (1 - v - v ^ 2)) =
        qDeriv v * (1 - v - v ^ 2) ^ 4 * (v * P * (1 - v - v ^ 2)) :=
      congrArg (· * (v * P * (1 - v - v ^ 2))) hdiff
    have hL : qDeriv U * Q ^ 2 * (v * P * (1 - v - v ^ 2)) =
        (qDeriv U * v * ((1 - v - v ^ 2) * (P * Q))) * Q := by ring
    have hR : qDeriv v * (1 - v - v ^ 2) ^ 4 * (v * P * (1 - v - v ^ 2)) =
        ((v * P) * qDeriv v * (1 - v - v ^ 2) ^ 5) := by ring
    rw [hL, hPQ, hR, ← hUQ] at h1
    have hQu : IsUnit Q := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [Q, v]
    exact hQu.mul_right_cancel (by linear_combination h1)
  have hdv : v ^ 4 * qDeriv v = (qDeriv U).expand 5 (by decide) := by
    have hv5 : v ^ 5 = U.expand 5 (by decide) := by
      dsimp [U, v, R5]
      rw [map_mul, map_pow, PowerSeries.expand_X]
      ring
    have h := congrArg qDeriv hv5
    rw [qDeriv_pow, qDeriv_expand (by decide)] at h
    rw [show (5 - 1 : ℕ) = 4 by decide, nsmul_eq_mul, PowerSeries.smul_eq_C_mul] at h
    have h5' : ((5 : ℤ) : ℤ⟦X⟧) * (v ^ 4 * qDeriv v) =
        ((5 : ℤ) : ℤ⟦X⟧) * (qDeriv U).expand 5 (by decide) := by
      simpa only [Int.cast_ofNat, Nat.cast_ofNat, map_ofNat] using h
    exact mul_intCast_cancel (by decide : (5 : ℤ) ≠ 0) h5'
  have h7a : eulerProd ℤ * R5 = eulerProdPow ℤ 25 * (1 - v - v ^ 2) := by
    simpa [v, R5, mul_pow, mul_assoc] using LN_p364_eq7a_corrected_cleared ℤ
  have h7b5 : (1 - 11 * v ^ 5 - v ^ 10) * (eulerProdPow ℤ 25) ^ 6 =
      R5 ^ 5 * (eulerProdPow ℤ 5) ^ 6 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 5) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] at h
    have h5 : (X : ℤ⟦X⟧) ^ 5 * R5 ^ 5 = v ^ 5 := by dsimp [v]; ring
    have h10 : ((X : ℤ⟦X⟧) ^ 5) ^ 2 * R5 ^ 10 = v ^ 10 := by dsimp [v]; ring
    calc (1 - 11 * v ^ 5 - v ^ 10) * (eulerProdPow ℤ 25) ^ 6
        = (1 - 11 * X ^ 5 * R5 ^ 5 - (X ^ 5) ^ 2 * R5 ^ 10) * (eulerProdPow ℤ 25) ^ 6 := by
            rw [← h5, ← h10]; ring
      _ = R5 ^ 5 * (eulerProdPow ℤ 5) ^ 6 := h
  -- Factor out X from qDeriv U = X * D where D = R1^5 + qDeriv (R1^5) (Wait: qDeriv (X * f) = X * (f + qDeriv f))!
  set D : ℤ⟦X⟧ := R1 ^ 5 + qDeriv (R1 ^ 5)
  have hqDU : qDeriv U = X * D := by
    dsimp [U, D]; rw [qDeriv_mul, qDeriv_X]; ring
  have hD0 : D.constantCoeff = 1 := by
    dsimp [D]
    rw [map_add, map_pow, constantCoeff_rogersCF, one_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_qDeriv, Nat.cast_zero, zero_mul, add_zero]
  set L : ℤ⟦X⟧ := D * eulerProdPow ℤ 5 * PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1
  have hL0 : L.constantCoeff = 1 := by
    dsimp [L]
    have hinv0 : (PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1).constantCoeff = 1 := by
      simp [R1]
    simp [hD0, hinv0]
  have hLeq : L = L.expand 5 (by decide) := by
    have hrel : qDeriv U * v ^ 5 * (eulerProdPow ℤ 5) ^ 6 =
        U * (qDeriv U).expand 5 (by decide) * (eulerProd ℤ) ^ 5 * eulerProdPow ℤ 25 := by
      have hu : IsUnit ((eulerProdPow ℤ 25) ^ 5 * R5 ^ 5) :=
        ((isUnit_eulerProdPow ℤ (by decide)).pow 5).mul
          (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 5)
      apply hu.mul_right_cancel
      have h7a5 : (eulerProd ℤ) ^ 5 * R5 ^ 5 = (eulerProdPow ℤ 25) ^ 5 * (1 - v - v ^ 2) ^ 5 := by
        have := congrArg (· ^ 5) h7a
        simpa [mul_pow] using this
      calc qDeriv U * v ^ 5 * (eulerProdPow ℤ 5) ^ 6 * ((eulerProdPow ℤ 25) ^ 5 * R5 ^ 5)
          = (qDeriv U * v * (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 6)) * v ^ 4 * (eulerProdPow ℤ 25) ^ 5 := by ring
        _ = (qDeriv U * v * ((1 - 11 * v ^ 5 - v ^ 10) * (eulerProdPow ℤ 25) ^ 6)) *
              v ^ 4 * (eulerProdPow ℤ 25) ^ 5 := by rw [← h7b5]
        _ = (qDeriv U * v * (1 - 11 * v ^ 5 - v ^ 10)) * v ^ 4 * (eulerProdPow ℤ 25) ^ 11 := by ring
        _ = (U * qDeriv v * (1 - v - v ^ 2) ^ 5) * v ^ 4 * (eulerProdPow ℤ 25) ^ 11 := by rw [hdiff2]
        _ = U * (v ^ 4 * qDeriv v) * ((eulerProdPow ℤ 25) ^ 5 * (1 - v - v ^ 2) ^ 5) *
              (eulerProdPow ℤ 25) ^ 6 := by ring
        _ = U * (qDeriv U).expand 5 (by decide) * ((eulerProd ℤ) ^ 5 * R5 ^ 5) *
              (eulerProdPow ℤ 25) ^ 6 := by rw [hdv, ← h7a5]
        _ = U * (qDeriv U).expand 5 (by decide) * (eulerProd ℤ) ^ 5 * eulerProdPow ℤ 25 *
              ((eulerProdPow ℤ 25) ^ 5 * R5 ^ 5) := by ring
    have hDrel : D * eulerProdPow ℤ 5 * (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5) =
        D.expand 5 (by decide) * eulerProdPow ℤ 25 * (R1 ^ 5 * (eulerProd ℤ) ^ 5) := by
      have hqDU5 : (qDeriv U).expand 5 (by decide) = X ^ 5 * D.expand 5 (by decide) := by
        rw [hqDU, map_mul, PowerSeries.expand_X]
      rw [hqDU5, hqDU] at hrel
      refine mul_X_pow_cancel (k := 6) ?_
      have hv5' : v ^ 5 = X ^ 5 * R5 ^ 5 := by dsimp [v]; ring
      rw [hv5'] at hrel
      calc X ^ 6 * (D * eulerProdPow ℤ 5 * (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5))
          = X * D * (X ^ 5 * R5 ^ 5) * (eulerProdPow ℤ 5) ^ 6 := by ring
        _ = U * (X ^ 5 * D.expand 5 (by decide)) * (eulerProd ℤ) ^ 5 * eulerProdPow ℤ 25 := hrel
        _ = X ^ 6 * (D.expand 5 (by decide) * eulerProdPow ℤ 25 * (R1 ^ 5 * (eulerProd ℤ) ^ 5)) := by
              dsimp [U]; ring
    have hinv1 : PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1 *
        (R1 ^ 5 * (eulerProd ℤ) ^ 5) = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp [R1])
    have hinv5 : (PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1).expand 5 (by decide) *
        (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5) = 1 := by
      have h := congrArg (PowerSeries.expand 5 (by decide)) hinv1
      simpa only [map_mul, map_pow, map_one, ← eulerProdPow_eq_expand ℤ (k := 5) (by decide),
        R5] using h
    have hu : IsUnit ((R1 ^ 5 * (eulerProd ℤ) ^ 5) * (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5)) :=
      (((isUnit_rogersCF ℤ).pow 5).mul ((isUnit_eulerProd ℤ).pow 5)).mul
        ((((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 5).mul
          ((isUnit_eulerProdPow ℤ (by decide)).pow 5))
    apply hu.mul_right_cancel
    have hL5 : L.expand 5 (by decide) = D.expand 5 (by decide) * eulerProdPow ℤ 25 *
        (PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1).expand 5 (by decide) := by
      dsimp [L]
      rw [map_mul, map_mul, expand_eulerProdPow ℤ (by decide) (by decide)]
    rw [hL5]
    calc L * ((R1 ^ 5 * (eulerProd ℤ) ^ 5) * (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5))
        = (D * eulerProdPow ℤ 5) *
            (PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1 *
              (R1 ^ 5 * (eulerProd ℤ) ^ 5)) *
            (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5) := by dsimp [L]; ring
      _ = D * eulerProdPow ℤ 5 * (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5) := by rw [hinv1, mul_one]
      _ = D.expand 5 (by decide) * eulerProdPow ℤ 25 * (R1 ^ 5 * (eulerProd ℤ) ^ 5) := hDrel
      _ = D.expand 5 (by decide) * eulerProdPow ℤ 25 *
            ((PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1).expand 5 (by decide) *
              (R5 ^ 5 * (eulerProdPow ℤ 5) ^ 5)) *
            (R1 ^ 5 * (eulerProd ℤ) ^ 5) := by rw [hinv5, mul_one]
      _ = _ := by ring
  have hL1 : L = 1 := eq_one_of_eq_expand (by decide) hL0 hLeq
  have hD_eq : D * eulerProdPow ℤ 5 = R1 ^ 5 * (eulerProd ℤ) ^ 5 := by
    have hinv1 : PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1 *
        (R1 ^ 5 * (eulerProd ℤ) ^ 5) = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp [R1])
    calc D * eulerProdPow ℤ 5
        = D * eulerProdPow ℤ 5 *
            (PowerSeries.invOfUnit (R1 ^ 5 * (eulerProd ℤ) ^ 5) 1 *
              (R1 ^ 5 * (eulerProd ℤ) ^ 5)) := by rw [hinv1, mul_one]
      _ = L * (R1 ^ 5 * (eulerProd ℤ) ^ 5) := by dsimp [L]; ring
      _ = R1 ^ 5 * (eulerProd ℤ) ^ 5 := by rw [hL1, one_mul]
  rw [hqDU]
  calc X * D * eulerProdPow ℤ 5 = X * (D * eulerProdPow ℤ 5) := by ring
    _ = X * (R1 ^ 5 * (eulerProd ℤ) ^ 5) := by rw [hD_eq]
    _ = X * R1 ^ 5 * (eulerProd ℤ) ^ 5 := by ring

/-- Catalog ID: LN_p364_eq6
**Level-5 Eisenstein–Lambert Identity for `R(q)⁻⁵ + R(q)⁵`** (Book p. 364, eq. (6), cleared
form over any commutative ring `R`):
`4 * (1 + q² R̃(q)¹⁰) * f(-q⁵)⁵ = R̃(q)⁵ * f(-q) * (5 P(q⁵) - P(q))`. -/
theorem LN_p364_eq6_cleared :
    4 * ((1 + X ^ 2 * (rogersCF R) ^ 10) * (eulerProdPow R 5) ^ 5) =
      (rogersCF R) ^ 5 * eulerProd R * (5 * (eisensteinP R).expand 5 (by decide) - eisensteinP R) := by
  suffices hZ : 4 * ((1 + X ^ 2 * (rogersCF ℤ) ^ 10) * (eulerProdPow ℤ 5) ^ 5) =
      (rogersCF ℤ) ^ 5 * eulerProd ℤ * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_expand, map_rogersCF, map_eulerProd, map_eulerProdPow, map_eisensteinP_hom] using h
  set R1 := rogersCF ℤ
  set U := X * R1 ^ 5
  set f1 := eulerProd ℤ
  set f5 := eulerProdPow ℤ 5
  have h7b : (1 - 11 * U - U ^ 2) * f5 ^ 6 = R1 ^ 5 * f1 ^ 6 := by
    have h := LN_p364_eq7b_cleared ℤ
    have hU2 : U ^ 2 = X ^ 2 * R1 ^ 10 := by dsimp [U]; ring
    have h11 : 11 * U = 11 * X * R1 ^ 5 := by dsimp [U]; ring
    rwa [hU2, h11]
  have h7bX : (1 - 11 * U - U ^ 2) * f5 ^ 6 * X = U * f1 ^ 6 := by
    calc (1 - 11 * U - U ^ 2) * f5 ^ 6 * X = (R1 ^ 5 * f1 ^ 6) * X := by rw [h7b]
      _ = U * f1 ^ 6 := by dsimp [U]; ring
  have hdU : qDeriv U * f5 = U * f1 ^ 5 := qDeriv_X_mul_rogersCF_pow_five ℤ
  have hdf1 : (24 : ℤ⟦X⟧) * qDeriv f1 = f1 * (eisensteinP ℤ - 1) :=
    twentyFour_mul_qDeriv_eulerProd ℤ
  have hdf5 : (24 : ℤ⟦X⟧) * qDeriv f5 = 5 * f5 * ((eisensteinP ℤ).expand 5 (by decide) - 1) := by
    simpa using twentyFour_mul_qDeriv_eulerProdPow ℤ (k := 5) (by decide)
  have hd := congrArg qDeriv h7bX
  rw [qDeriv_mul ((1 - 11 * U - U ^ 2) * f5 ^ 6) X, qDeriv_mul (1 - 11 * U - U ^ 2) (f5 ^ 6),
    qDeriv_X, qDeriv_mul U (f1 ^ 6), qDeriv_pow f5 6, qDeriv_pow f1 6] at hd
  have hd_tr : qDeriv (1 - 11 * U - U ^ 2) = -(11 + 2 * U) * qDeriv U := by
    simp only [qDeriv_sub, qDeriv_one, zero_sub]
    rw [qDeriv_ofNat_mul 11]
    simp only [qDeriv_pow, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hd_tr] at hd
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hd
  have hsimp : U * f1 ^ 5 * f5 *
      (4 * ((1 + U ^ 2) * f5 ^ 5) -
        R1 ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ)) = 0 :=
    ring_eq6_step rfl h7bX hdU hdf1 hdf5 hd
  have hcancel : 4 * ((1 + U ^ 2) * f5 ^ 5) -
      R1 ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ) = 0 := by
    have hu : IsUnit (R1 ^ 5 * f1 ^ 5 * f5) :=
      (((isUnit_rogersCF ℤ).pow 5).mul ((isUnit_eulerProd ℤ).pow 5)).mul
        (isUnit_eulerProdPow ℤ (by decide))
    refine hu.mul_left_cancel ?_
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    calc X * (R1 ^ 5 * f1 ^ 5 * f5 *
          (4 * ((1 + U ^ 2) * f5 ^ 5) -
            R1 ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ)))
        = U * f1 ^ 5 * f5 *
          (4 * ((1 + U ^ 2) * f5 ^ 5) -
            R1 ^ 5 * f1 * (5 * (eisensteinP ℤ).expand 5 (by decide) - eisensteinP ℤ)) := by
              dsimp [U]; ring
      _ = 0 := hsimp
  have hU2 : U ^ 2 = X ^ 2 * R1 ^ 10 := by dsimp [U]; ring
  rw [← hU2]
  exact sub_eq_zero.mp hcancel

/-- Catalog ID: LN_p364_eq6
Field-division form of Book p. 364, eq. (6) over any field `K` of characteristic `0`:
`((1 + q² R̃(q)¹⁰) / R̃(q)⁵) * (f(-q⁵)⁵ / f(-q)) = (5 P(q⁵) - P(q)) / 4`. -/
theorem LN_p364_eq6 {K : Type*} [Field K] [CharZero K] :
    (1 + X ^ 2 * (rogersCF K) ^ 10) * ((rogersCF K) ^ 5)⁻¹ *
      ((eulerProdPow K 5) ^ 5 * (eulerProd K)⁻¹) =
      PowerSeries.C (1 / 4 : K) * (5 * (eisensteinP K).expand 5 (by decide) - eisensteinP K) := by
  have hu : IsUnit ((4 : K⟦X⟧) * (rogersCF K) ^ 5 * eulerProd K) := by
    have h4 : IsUnit (4 : K⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat PowerSeries.constantCoeff 4]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    exact (h4.mul ((isUnit_rogersCF K).pow 5)).mul (isUnit_eulerProd K)
  apply hu.mul_right_cancel
  have hR5 : (rogersCF K) ^ 5 * ((rogersCF K) ^ 5)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hf1 : eulerProd K * (eulerProd K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h4inv : PowerSeries.C (1 / 4 : K) * (4 : K⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C, ← map_mul]; norm_num
  have h := LN_p364_eq6_cleared K
  calc (1 + X ^ 2 * (rogersCF K) ^ 10) * ((rogersCF K) ^ 5)⁻¹ *
          ((eulerProdPow K 5) ^ 5 * (eulerProd K)⁻¹) *
        (4 * (rogersCF K) ^ 5 * eulerProd K)
      = (4 * ((1 + X ^ 2 * (rogersCF K) ^ 10) * (eulerProdPow K 5) ^ 5)) *
          ((rogersCF K) ^ 5 * ((rogersCF K) ^ 5)⁻¹) * (eulerProd K * (eulerProd K)⁻¹) := by ring
    _ = ((rogersCF K) ^ 5 * eulerProd K *
          (5 * (eisensteinP K).expand 5 (by decide) - eisensteinP K)) := by
            rw [hR5, hf1, mul_one, mul_one, h]
    _ = (PowerSeries.C (1 / 4 : K) * 4) * (rogersCF K) ^ 5 * eulerProd K *
          (5 * (eisensteinP K).expand 5 (by decide) - eisensteinP K) := by rw [h4inv, one_mul]
    _ = _ := by ring

/-- Catalog ID: LN_p363_eq5
**Ramanujan's Letter-to-Hardy Level-25 Eisenstein–Lambert Identity** (Book p. 363, eq. (5),
cleared form over any commutative ring `R`, where `v = R(q⁵) = q R̃(q⁵)`):
`24 * (1 + q² R̃(q⁵)²) * f(-q⁵)⁵ = R̃(q⁵) * f(-q) * (25 P(q²⁵) - P(q))`. -/
theorem LN_p363_eq5_cleared :
    24 * ((1 + X ^ 2 * ((rogersCF R).expand 5 (by decide)) ^ 2) * (eulerProdPow R 5) ^ 5) =
      (rogersCF R).expand 5 (by decide) * eulerProd R *
        (25 * (eisensteinP R).expand 25 (by decide) - eisensteinP R) := by
  suffices hZ : 24 * ((1 + X ^ 2 * ((rogersCF ℤ).expand 5 (by decide)) ^ 2) * (eulerProdPow ℤ 5) ^ 5) =
      (rogersCF ℤ).expand 5 (by decide) * eulerProd ℤ *
        (25 * (eisensteinP ℤ).expand 25 (by decide) - eisensteinP ℤ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_expand, map_rogersCF, map_eulerProd, map_eulerProdPow, map_eisensteinP_hom] using h
  set R5 := (rogersCF ℤ).expand 5 (by decide)
  set v := X * R5
  set f1 := eulerProd ℤ
  set f5 := eulerProdPow ℤ 5
  set f25 := eulerProdPow ℤ 25
  have h7a : f1 * R5 = f25 * (1 - v - v ^ 2) := by
    simpa [v, R5, f1, f25, mul_pow, mul_assoc] using LN_p364_eq7a_corrected_cleared ℤ
  have h7aX : f1 * v = f25 * (1 - v - v ^ 2) * X := by
    calc f1 * v = (f1 * R5) * X := by dsimp [v]; ring
      _ = f25 * (1 - v - v ^ 2) * X := by rw [h7a]
  -- Differential equation for v = R(q^5): qDeriv v * f25 = v * f5^5!
  have hdv : qDeriv v * f25 = v * f5 ^ 5 := by
    have h5 := congrArg (PowerSeries.expand 5 (by decide)) (qDeriv_X_mul_rogersCF_pow_five ℤ)
    have hqDU5 : (qDeriv (X * (rogersCF ℤ) ^ 5)).expand 5 (by decide) = v ^ 4 * qDeriv v := by
      have hv5 : v ^ 5 = (X * (rogersCF ℤ) ^ 5).expand 5 (by decide) := by
        dsimp [v, R5]; rw [map_mul, map_pow, PowerSeries.expand_X]; ring
      have h := congrArg qDeriv hv5
      rw [qDeriv_pow, qDeriv_expand (by decide)] at h
      rw [show (5 - 1 : ℕ) = 4 by decide, nsmul_eq_mul, PowerSeries.smul_eq_C_mul] at h
      have h5' : ((5 : ℤ) : ℤ⟦X⟧) * (v ^ 4 * qDeriv v) =
          ((5 : ℤ) : ℤ⟦X⟧) * (qDeriv (X * (rogersCF ℤ) ^ 5)).expand 5 (by decide) := by
        simpa only [Int.cast_ofNat, Nat.cast_ofNat, map_ofNat] using h
      exact (mul_intCast_cancel (by decide : (5 : ℤ) ≠ 0) h5').symm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (by decide) (by decide), ← eulerProdPow_eq_expand ℤ (by decide)] at h5
    change (qDeriv (X * (rogersCF ℤ) ^ 5)).expand 5 (by decide) * f25 =
      X ^ 5 * R5 ^ 5 * f5 ^ 5 at h5
    rw [hqDU5] at h5
    have h4 : v ^ 4 * (qDeriv v * f25) = v ^ 4 * (v * f5 ^ 5) := by
      calc v ^ 4 * (qDeriv v * f25) = v ^ 4 * qDeriv v * f25 := by ring
        _ = X ^ 5 * R5 ^ 5 * f5 ^ 5 := h5
        _ = v ^ 4 * (v * f5 ^ 5) := by dsimp [v]; ring
    have hR5u : IsUnit (R5 ^ 4) := ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 4
    apply hR5u.mul_left_cancel
    refine mul_X_pow_cancel (k := 4) ?_
    calc X ^ 4 * (R5 ^ 4 * (qDeriv v * f25)) = v ^ 4 * (qDeriv v * f25) := by dsimp [v]; ring
      _ = v ^ 4 * (v * f5 ^ 5) := h4
      _ = X ^ 4 * (R5 ^ 4 * (v * f5 ^ 5)) := by dsimp [v]; ring
  have hdf1 : (24 : ℤ⟦X⟧) * qDeriv f1 = f1 * (eisensteinP ℤ - 1) :=
    twentyFour_mul_qDeriv_eulerProd ℤ
  have hdf25 : (24 : ℤ⟦X⟧) * qDeriv f25 = 25 * f25 * ((eisensteinP ℤ).expand 25 (by decide) - 1) := by
    simpa using twentyFour_mul_qDeriv_eulerProdPow ℤ (k := 25) (by decide)
  have hd := congrArg qDeriv h7aX
  rw [qDeriv_mul f1 v, qDeriv_mul (f25 * (1 - v - v ^ 2)) X, qDeriv_mul f25 (1 - v - v ^ 2),
    qDeriv_X] at hd
  have hd_tr : qDeriv (1 - v - v ^ 2) = -(1 + 2 * v) * qDeriv v := by
    simp only [qDeriv_sub, qDeriv_one, zero_sub, qDeriv_pow, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hd_tr] at hd
  have hfin : X * f25 *
      (24 * ((1 + v ^ 2) * f5 ^ 5) -
        R5 * f1 * (25 * (eisensteinP ℤ).expand 25 (by decide) - eisensteinP ℤ)) = 0 :=
    ring_eq5_step rfl h7aX hdv hdf1 hdf25 hd
  have hcancel : 24 * ((1 + v ^ 2) * f5 ^ 5) -
      R5 * f1 * (25 * (eisensteinP ℤ).expand 25 (by decide) - eisensteinP ℤ) = 0 := by
    apply (isUnit_eulerProdPow ℤ (k := 25) (by decide)).mul_left_cancel
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    simpa [mul_assoc] using hfin
  have hv2 : v ^ 2 = X ^ 2 * R5 ^ 2 := by dsimp [v]; ring
  rw [← hv2]
  exact sub_eq_zero.mp hcancel

/-- Catalog ID: LN_p363_eq5
Field-division form of Book p. 363, eq. (5) over any field `K` of characteristic `0`:
`((1 + q² R̃(q⁵)²) / R̃(q⁵)) * (f(-q⁵)⁵ / f(-q)) = (25 P(q²⁵) - P(q)) / 24`. -/
theorem LN_p363_eq5 {K : Type*} [Field K] [CharZero K] :
    (1 + X ^ 2 * ((rogersCF K).expand 5 (by decide)) ^ 2) *
      ((rogersCF K).expand 5 (by decide))⁻¹ *
      ((eulerProdPow K 5) ^ 5 * (eulerProd K)⁻¹) =
      PowerSeries.C (1 / 24 : K) * (25 * (eisensteinP K).expand 25 (by decide) - eisensteinP K) := by
  have hu : IsUnit ((24 : K⟦X⟧) * (rogersCF K).expand 5 (by decide) * eulerProd K) := by
    have h24 : IsUnit (24 : K⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat PowerSeries.constantCoeff 24]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    exact (h24.mul ((isUnit_expand_iff K (by decide)).mpr (isUnit_rogersCF K))).mul
      (isUnit_eulerProd K)
  apply hu.mul_right_cancel
  have hR5 : (rogersCF K).expand 5 (by decide) * ((rogersCF K).expand 5 (by decide))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hf1 : eulerProd K * (eulerProd K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h24inv : PowerSeries.C (1 / 24 : K) * (24 : K⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C, ← map_mul]; norm_num
  have h := LN_p363_eq5_cleared K
  calc (1 + X ^ 2 * ((rogersCF K).expand 5 (by decide)) ^ 2) *
          ((rogersCF K).expand 5 (by decide))⁻¹ *
          ((eulerProdPow K 5) ^ 5 * (eulerProd K)⁻¹) *
        (24 * (rogersCF K).expand 5 (by decide) * eulerProd K)
      = (24 * ((1 + X ^ 2 * ((rogersCF K).expand 5 (by decide)) ^ 2) * (eulerProdPow K 5) ^ 5)) *
          ((rogersCF K).expand 5 (by decide) * ((rogersCF K).expand 5 (by decide))⁻¹) *
          (eulerProd K * (eulerProd K)⁻¹) := by ring
    _ = ((rogersCF K).expand 5 (by decide) * eulerProd K *
          (25 * (eisensteinP K).expand 25 (by decide) - eisensteinP K)) := by
            rw [hR5, hf1, mul_one, mul_one, h]
    _ = (PowerSeries.C (1 / 24 : K) * 24) * (rogersCF K).expand 5 (by decide) * eulerProd K *
          (25 * (eisensteinP K).expand 25 (by decide) - eisensteinP K) := by rw [h24inv, one_mul]
    _ = _ := by ring

end RRCore

/-! ### Part 3: Modular Equations for `R(q)` (`rr_cf_modular`) -/

section RRModular

variable (R : Type*) [CommRing R]

private lemma ring_eq10_U {A : Type*} [CommRing A] (U t : A) :
    (U * (1 + t) ^ 2 - t * (1 - t) ^ 2) * (U * t * (1 - t) ^ 2 + (1 + t) ^ 2) =
      U * (1 + t - t ^ 2) * (1 - 4 * t - t ^ 2) ^ 2 -
        t * (1 - t ^ 2) ^ 2 * (1 - 11 * U - U ^ 2) := by
  ring

private lemma ring_eq10_V {A : Type*} [CommRing A] (V t : A) :
    (V * (1 - t) - t ^ 2 * (1 + t)) * (V * t ^ 2 * (1 + t) + (1 - t)) =
      V * (1 + t - t ^ 2) ^ 2 * (1 - 4 * t - t ^ 2) -
        t ^ 2 * (1 - t ^ 2) * (1 - 11 * V - V ^ 2) := by
  ring

private lemma ring_eq10b_of_k {A : Type*} [CommRing A] {U V k : A}
    (hU : U * (1 + k) ^ 2 = k * (1 - k) ^ 2)
    (hV : V * (1 - k) = k ^ 2 * (1 + k)) :
    (U * V ^ 2 * (U ^ 2 + V) + U ^ 2 - V + 10 * U * V * (U * V - U + V + 1)) *
        ((1 + k) ^ 6 * (1 - k) ^ 3) = 0 := by
  have h1 : (U * V ^ 2 * (U ^ 2 + V) + U ^ 2 - V + 10 * U * V * (U * V - U + V + 1)) *
        ((1 + k) ^ 6 * (1 - k) ^ 3) =
      (U * (1 + k) ^ 2) ^ 3 * (V * (1 - k)) ^ 2 * (1 - k) +
      (U * (1 + k) ^ 2) * (V * (1 - k)) ^ 3 * (1 + k) ^ 4 +
      (U * (1 + k) ^ 2) ^ 2 * (1 + k) ^ 2 * (1 - k) ^ 3 -
      (V * (1 - k)) * (1 + k) ^ 6 * (1 - k) ^ 2 +
      10 * (U * (1 + k) ^ 2) ^ 2 * (V * (1 - k)) ^ 2 * (1 + k) ^ 2 * (1 - k) -
      10 * (U * (1 + k) ^ 2) ^ 2 * (V * (1 - k)) * (1 + k) ^ 2 * (1 - k) ^ 2 +
      10 * (U * (1 + k) ^ 2) * (V * (1 - k)) ^ 2 * (1 + k) ^ 4 * (1 - k) +
      10 * (U * (1 + k) ^ 2) * (V * (1 - k)) * (1 + k) ^ 4 * (1 - k) ^ 2 := by ring
  rw [h1, hU, hV]
  ring

private lemma ring_p205_qcf02_fac {A : Type*} [CommRing A] (u up v : A) :
    up * (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) + u * (v - up ^ 2 + up * v ^ 2 * (v + up ^ 2)) =
      -(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) := by
  ring

private lemma ring_eq12_cb_fac {A : Type*} [CommRing A] (u up v : A) :
    (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) - (v - up ^ 2 + up * v ^ 2 * (v + up ^ 2)) =
      -(u + up) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3) := by
  ring

private lemma ring_eq12_cert {A : Type*} [CommRing A] {u up v : A}
    (hca : u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v = 0)
    (hcb : u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3 = 0) :
    u * up * (u - up) ^ 4 - u ^ 2 * up ^ 2 * (u - up) ^ 2 +
      (1 + u ^ 5 * up ^ 5) * (u - up) + 2 * u ^ 3 * up ^ 3 = 0 := by
  set C0 := -u ^ 6 * up ^ 4 + 2 * u ^ 5 * up ^ 5 - u ^ 4 * up ^ 6 + u ^ 4 * up -
      4 * u ^ 3 * up ^ 2 + 4 * u ^ 2 * up ^ 3 - u * up ^ 4 + 1
  set C1 := -u * up * (u - up) *
      (u ^ 4 * up - 3 * u ^ 3 * up ^ 2 + 3 * u ^ 2 * up ^ 3 - u * up ^ 4 + 1)
  set D0 := u ^ 2 * up ^ 2 *
      (u ^ 4 * up - 2 * u ^ 3 * up ^ 2 + 2 * u ^ 2 * up ^ 3 - u * up ^ 4 + 2)
  set D1 := u ^ 6 * up - 4 * u ^ 5 * up ^ 2 + 8 * u ^ 4 * up ^ 3 - 8 * u ^ 3 * up ^ 4 +
      4 * u ^ 2 * up ^ 5 + u ^ 2 - u * up ^ 6 + up ^ 2
  set D2 := u ^ 4 * up - 3 * u ^ 3 * up ^ 2 + 3 * u ^ 2 * up ^ 3 - u * up ^ 4 + 1
  have h : u * up * (u - up) ^ 4 - u ^ 2 * up ^ 2 * (u - up) ^ 2 +
      (1 + u ^ 5 * up ^ 5) * (u - up) + 2 * u ^ 3 * up ^ 3 =
      (C0 + C1 * v) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3) +
      (D0 + D1 * v + D2 * v ^ 2) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) := by
    dsimp [C0, C1, D0, D1, D2]
    ring
  rw [h, hca, hcb, mul_zero, mul_zero, add_zero]

private lemma ring_p205_qcf01_cert {A : Type*} [CommRing A] {u v w : A}
    (hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0)
    (hp2 : w - v ^ 2 - v * w ^ 2 * (w + v ^ 2) = 0) :
    (u * w + 1) * ((w - u ^ 2 * v) - u * w * (w + v ^ 2)) = 0 := by
  have h : (u * w + 1) * ((w - u ^ 2 * v) - u * w * (w + v ^ 2)) =
      (w ^ 3 + v + w ^ 2 * v ^ 2) * (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) +
      (1 - u ^ 3 * v - u * v ^ 2) * (w - v ^ 2 - v * w ^ 2 * (w + v ^ 2)) := by ring
  rw [h, hp1, hp2, mul_zero, mul_zero, add_zero]

private lemma ring_eq13_cert {A : Type*} [CommRing A] {u v w : A}
    (hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0)
    (ht1 : (w - u ^ 2 * v) - u * w * (w + v ^ 2) = 0) :
    u ^ 5 * w ^ 5 + u * w + (u ^ 5 + w ^ 5) * (u * w - 1) -
      5 * u ^ 2 * w ^ 2 * (u * w - 1) ^ 2 = 0 := by
  set A0 := -(u ^ 4 * w - u ^ 3 - u ^ 2 * w ^ 4 + 4 * u * w ^ 3 - w ^ 2)
  set A1 := -w * (u ^ 3 * w - u ^ 2 + w ^ 3)
  set B0 := -(u ^ 4 * w ^ 3 - 3 * u ^ 3 * w ^ 2 + 3 * u ^ 2 * w - u + w ^ 4)
  set B1 := u ^ 5 * w - u ^ 4 + 3 * u * w ^ 2 - w
  set B2 := u ^ 3 * w - u ^ 2 + w ^ 3
  have h : u ^ 5 * w ^ 5 + u * w + (u ^ 5 + w ^ 5) * (u * w - 1) -
      5 * u ^ 2 * w ^ 2 * (u * w - 1) ^ 2 =
      (A0 + A1 * v) * (v - u ^ 2 - u * v ^ 2 * (v + u ^ 2)) +
      (B0 + B1 * v + B2 * v ^ 2) * ((w - u ^ 2 * v) - u * w * (w + v ^ 2)) := by
    dsimp [A0, A1, B0, B1, B2]
    ring
  rw [h, hp1, ht1, mul_zero, mul_zero, add_zero]

private lemma map_qPochhammerInf_negX {S : Type*} [CommRing S] (φ : ℤ →+* S) :
    PowerSeries.map φ (qPochhammerInf (-X : ℤ⟦X⟧) X) = qPochhammerInf (-X : S⟦X⟧) X := by
  have h1 := congrArg (PowerSeries.map φ) (eulerProd_mul_neg ℤ)
  rw [map_mul, map_eulerProd, map_eulerProdPow] at h1
  exact (isUnit_eulerProd S).mul_left_cancel (h1.trans (eulerProd_mul_neg S).symm)

/-- Level-5 theta identity `f(-q) f(-q¹⁰) (ψ(q)² - q ψ(q⁵)²) = f(-q²) f(-q⁵)³` in `ℤ⟦X⟧`,
derived directly from `LN_p237_id01_cleared` and `LN_p237_id03_cleared`. -/
private lemma psi_sq_sub_X_psi5_sq :
    eulerProd ℤ * eulerProdPow ℤ 10 *
        ((ramanujanPsi ℤ) ^ 2 - X * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) =
      eulerProdPow ℤ 2 * (eulerProdPow ℤ 5) ^ 3 := by
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set f1 := eulerProd ℤ
  set fm := negSubst ℤ (eulerProd ℤ)
  set f2 := eulerProdPow ℤ 2
  set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5
  set fm5 := negSubst ℤ (eulerProdPow ℤ 5)
  set f10 := eulerProdPow ℤ 10
  set f20 := eulerProdPow ℤ 20
  set ψ2 := (ramanujanPsi ℤ).expand 2 (by decide)
  set ψ10 := (ramanujanPsi ℤ).expand 10 (by decide)
  have hsum : f2 * (G1 * Hm + Gm * H1) = 2 * ψ2 := by
    have hid1 := LN_p237_id01_cleared ℤ
    have hchi2 : (negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4 = f2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanChi_mul_eulerProdPow_two ℤ)
      simpa only [map_mul, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
    have hpsi2 : f2 * ψ2 = f4 ^ 2 := by
      have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
      simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2) :=
      (((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2).mul
        ((isUnit_eulerProdPow ℤ (k := 4) (by decide)).pow 2)
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2 *
            (f2 * (G1 * Hm + Gm * H1))
        = (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * (G1 * Hm + Gm * H1)) *
            (f4 ^ 2 * f2) := by ring
      _ = 2 * (f4 ^ 2 * f2) := by rw [hid1]
      _ = 2 * ((f2 * ψ2) * f2) := by rw [← hpsi2]
      _ = 2 * f2 ^ 2 * ψ2 := by ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide) * f4) ^ 2 * ψ2 := by rw [hchi2]
      _ = ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * f4 ^ 2 * (2 * ψ2) := by ring
  have hdiff : f2 * (G1 * Hm - Gm * H1) = 2 * (X * ψ10) := LN_p237_id03_cleared ℤ
  have hprod4 : ((4 : ℤ) : ℤ⟦X⟧) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) =
      ((4 : ℤ) : ℤ⟦X⟧) * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by
    have hsq1 := congrArg (· ^ 2) hsum
    have hsq2 := congrArg (· ^ 2) hdiff
    have hsub : (f2 * (G1 * Hm + Gm * H1)) ^ 2 - (f2 * (G1 * Hm - Gm * H1)) ^ 2 =
        (2 * ψ2) ^ 2 - (2 * (X * ψ10)) ^ 2 := by rw [hsq1, hsq2]
    have hL : (f2 * (G1 * Hm + Gm * H1)) ^ 2 - (f2 * (G1 * Hm - Gm * H1)) ^ 2 =
        ((4 : ℤ) : ℤ⟦X⟧) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) := by norm_num; ring
    have hR : (2 * ψ2) ^ 2 - (2 * (X * ψ10)) ^ 2 =
        ((4 : ℤ) : ℤ⟦X⟧) * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by norm_num; ring
    rw [← hL, ← hR]; exact hsub
  have hprod := mul_intCast_cancel (by decide : (4 : ℤ) ≠ 0) hprod4
  have hGH1 : G1 * H1 * f1 = f5 := rogersG_mul_rogersH_mul_eulerProd ℤ
  have hGHm : Gm * Hm * fm = fm5 := by
    have h := congrArg (negSubst ℤ) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simpa only [map_mul] using h
  have hf1m : f1 * fm * f4 = f2 ^ 3 := eulerProd_mul_negSubst_eulerProd ℤ
  have hf5m : f5 * fm5 * f20 = f10 ^ 3 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
    have hfm5 : (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) = fm5 := by
      dsimp [fm5]
      rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      exact (negSubst_expand_odd ℤ (k := 5) (by decide) ⟨2, rfl⟩ (eulerProd ℤ)).symm
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 5) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), hfm5] using h
  have hexp2 : f2 * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) = f4 * f10 ^ 3 := by
    apply ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul_left_cancel
    calc f2 ^ 2 * (f2 * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2))
        = (f2 ^ 3) * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by ring
      _ = (f1 * fm * f4) * f20 * (ψ2 ^ 2 - X ^ 2 * ψ10 ^ 2) := by rw [← hf1m]
      _ = (f1 * fm * f4 * f20) * (f2 ^ 2 * (G1 * H1) * (Gm * Hm)) := by rw [← hprod]
      _ = f2 ^ 2 * (f4 * ((G1 * H1 * f1) * (Gm * Hm * fm) * f20)) := by ring
      _ = f2 ^ 2 * (f4 * (f5 * fm5 * f20)) := by rw [hGH1, hGHm]
      _ = f2 ^ 2 * (f4 * f10 ^ 3) := by rw [hf5m]
  refine expand_injective (k := 2) (by decide) ?_
  have hψ10 : ((ramanujanPsi ℤ).expand 5 (by decide)).expand 2 (by decide) = ψ10 :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simpa only [map_mul, map_sub, map_pow, PowerSeries.expand_X, f1, f2, f4, f5, f10, f20, ψ2,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
    expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
    ← eulerProdPow_eq_expand ℤ (k := 2) (by decide), hψ10] using hexp2

/-- Level-5 theta identity `f(-q²) f(-q⁵) (φ(-q)² - φ(-q⁵)²) = -4 q f(-q) f(-q¹⁰)³` in `ℤ⟦X⟧`,
derived directly from `LN_p236_id02` and `LN_p236_id04_cleared`. -/
private lemma negPhi_sq_sub_negPhi5_sq :
    eulerProdPow ℤ 2 * eulerProdPow ℤ 5 *
        ((negSubst ℤ (ramanujanPhi ℤ)) ^ 2 -
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2) =
      -4 * X * eulerProd ℤ * (eulerProdPow ℤ 10) ^ 3 := by
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set G4 := G1.expand 4 (by decide)
  set H4 := H1.expand 4 (by decide)
  set Gm := negSubst ℤ (rogersG ℤ)
  set Hm := negSubst ℤ (rogersH ℤ)
  set f1 := eulerProd ℤ
  set fm := negSubst ℤ (eulerProd ℤ)
  set f2 := eulerProdPow ℤ 2
  set f4 := eulerProdPow ℤ 4
  set f5 := eulerProdPow ℤ 5
  set fm5 := negSubst ℤ (eulerProdPow ℤ 5)
  set f10 := eulerProdPow ℤ 10
  set f20 := eulerProdPow ℤ 20
  have hphi_chi : (ramanujanChi ℤ) ^ 2 * f2 = ramanujanPhi ℤ := by
    have h := congrArg (negSubst ℤ) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    rw [map_mul, map_pow, negSubst_negSubst, eulerProdPow_eq_expand ℤ (k := 2) (by decide),
      negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide), negSubst_eulerProd_eq] at h
    apply (isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul_right_cancel
    calc (ramanujanChi ℤ) ^ 2 * f2 * f2 = (ramanujanChi ℤ * f2) ^ 2 := by ring
      _ = ramanujanPhi ℤ * f2 := h.symm
  have hsum : f2 * (G1 * G4 + X * (H1 * H4)) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, mul_comm, hphi_chi]
  have hdiff : f2 * (G1 * G4 - X * (H1 * H4)) = (ramanujanPhi ℤ).expand 5 (by decide) :=
    LN_p236_id04_cleared ℤ
  have hpos : (ramanujanPhi ℤ) ^ 2 - ((ramanujanPhi ℤ).expand 5 (by decide)) ^ 2 =
      4 * X * f2 ^ 2 * (G1 * H1) * (G4 * H4) := by
    have hsq1 := congrArg (· ^ 2) hsum
    have hsq2 := congrArg (· ^ 2) hdiff
    calc (ramanujanPhi ℤ) ^ 2 - ((ramanujanPhi ℤ).expand 5 (by decide)) ^ 2
        = (f2 * (G1 * G4 + X * (H1 * H4))) ^ 2 - (f2 * (G1 * G4 - X * (H1 * H4))) ^ 2 := by
            rw [hsq1, hsq2]
      _ = 4 * X * f2 ^ 2 * (G1 * H1) * (G4 * H4) := by ring
  have hneg := congrArg (negSubst ℤ) hpos
  have hf2n : negSubst ℤ f2 = f2 := by
    dsimp [f2]; rw [eulerProdPow_eq_expand ℤ (k := 2) (by decide),
      negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩]
  have hG4n : negSubst ℤ G4 = G4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
  have hH4n : negSubst ℤ H4 = H4 := negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩ _
  have hphi5n : negSubst ℤ ((ramanujanPhi ℤ).expand 5 (by decide)) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) :=
    negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _
  rw [map_sub, map_pow, map_pow, hphi5n, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_pow, map_ofNat, negSubst_X, hf2n, hG4n, hH4n] at hneg
  have hGHm : Gm * Hm * fm = fm5 := by
    have h := congrArg (negSubst ℤ) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simpa only [map_mul] using h
  have hGH4 : G4 * H4 * f4 = f20 := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) (rogersG_mul_rogersH_mul_eulerProd ℤ)
    simpa only [map_mul, expand_eulerProdPow ℤ (m := 5) (n := 4) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 4) (by decide)] using h
  have hf1m : f1 * fm * f4 = f2 ^ 3 := eulerProd_mul_negSubst_eulerProd ℤ
  have hf5m : f5 * fm5 * f20 = f10 ^ 3 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_negSubst_eulerProd ℤ)
    have hfm5 : (negSubst ℤ (eulerProd ℤ)).expand 5 (by decide) = fm5 := by
      dsimp [fm5]
      rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide)]
      exact (negSubst_expand_odd ℤ (k := 5) (by decide) ⟨2, rfl⟩ (eulerProd ℤ)).symm
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 4) (n := 5) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide), hfm5] using h
  apply ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul_left_cancel
  calc f2 ^ 2 * (f2 * f5 * ((negSubst ℤ (ramanujanPhi ℤ)) ^ 2 -
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2))
      = (f2 ^ 3) * f5 * ((negSubst ℤ (ramanujanPhi ℤ)) ^ 2 -
          ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2) := by ring
    _ = (f1 * fm * f4) * f5 * (4 * -X * f2 ^ 2 * (Gm * Hm) * (G4 * H4)) := by rw [← hf1m, hneg]
    _ = f2 ^ 2 * (-4 * X * f1 * (f5 * (Gm * Hm * fm) * (G4 * H4 * f4))) := by ring
    _ = f2 ^ 2 * (-4 * X * f1 * (f5 * fm5 * f20)) := by rw [hGHm, hGH4]
    _ = f2 ^ 2 * (-4 * X * f1 * f10 ^ 3) := by rw [hf5m]

/-- Helper recursion: given `κ : ℤ⟦X⟧` with `κ.coeff 0 = 0`, constructs the unique `t : ℤ⟦X⟧`
satisfying `t = κ * (1 - t²)`. -/
private noncomputable def solveQuadKappaCoeff (κ : ℤ⟦X⟧) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
      κ.coeff (n + 1) -
        ∑ p ∈ (HasAntidiagonal.antidiagonal (n + 1)).attach,
          if h0 : p.1.1 = 0 then 0
          else
            κ.coeff p.1.1 *
              ∑ q ∈ (HasAntidiagonal.antidiagonal p.1.2).attach,
                have hp2 : p.1.2 < n + 1 := by
                  have := HasAntidiagonal.mem_antidiagonal.mp p.2; omega
                have hq1 : q.1.1 < n + 1 := by
                  have := HasAntidiagonal.mem_antidiagonal.mp q.2; omega
                have hq2 : q.1.2 < n + 1 := by
                  have := HasAntidiagonal.mem_antidiagonal.mp q.2; omega
                solveQuadKappaCoeff κ q.1.1 * solveQuadKappaCoeff κ q.1.2
termination_by n => n

private noncomputable def solveQuadKappa (κ : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk (solveQuadKappaCoeff κ)

private lemma solveQuadKappa_coeff_zero (κ : ℤ⟦X⟧) : (solveQuadKappa κ).coeff 0 = 0 := by
  simp [solveQuadKappa, solveQuadKappaCoeff]

private lemma solveQuadKappa_eq (κ : ℤ⟦X⟧) (hκ0 : κ.coeff 0 = 0) :
    solveQuadKappa κ = κ * (1 - (solveQuadKappa κ) ^ 2) := by
  ext n
  cases n with
  | zero =>
    rw [solveQuadKappa_coeff_zero, PowerSeries.coeff_mul]
    simp [HasAntidiagonal.antidiagonal_zero, hκ0]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul]
    simp only [solveQuadKappa, PowerSeries.coeff_mk]
    rw [solveQuadKappaCoeff.eq_def]
    dsimp only
    congr 1
    rw [← Finset.sum_attach (HasAntidiagonal.antidiagonal (n + 1))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h0 : p.1.1 = 0
    · simp [h0, hκ0]
    · simp only [h0, ↓reduceDIte, sq, PowerSeries.coeff_mul]
      congr 1
      rw [← Finset.sum_attach (HasAntidiagonal.antidiagonal p.1.2)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [PowerSeries.coeff_mk]

/-- Master `ℤ`-level theorem for Ramanujan's parameter `k = q R̃(q) R̃(q²)²` and degree-2 modular
relations: proves simultaneously `k / (1 - k²) = q (f(-q¹⁰)/f(-q⁵))⁵ (f(-q)/f(-q²))`,
`R(q)⁵ (1 + k)² = k (1 - k)²`, `R(q²)⁵ (1 - k) = k² (1 + k)`, `R̃(q²) (1 - k) = R̃(q)² (1 + k)`,
`(1 + k - k²) ψ(q⁵)² = R̃(q) R̃(q²)² ψ(q)²`, and
`(1 - k²) φ(-q)² = (1 - 4k - k²) φ(-q⁵)²`. -/
private lemma rr_param_k_master_int :
    let R1 : ℤ⟦X⟧ := rogersCF ℤ
    let R2 : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
    let k : ℤ⟦X⟧ := X * R1 * R2 ^ 2
    let κ₁ : ℤ⟦X⟧ := (eulerProdPow ℤ 10 * PowerSeries.invOfUnit (eulerProdPow ℤ 5) 1) ^ 5 *
        (eulerProd ℤ * PowerSeries.invOfUnit (eulerProdPow ℤ 2) 1)
    let κ : ℤ⟦X⟧ := X * κ₁
    k = κ * (1 - k ^ 2) ∧
    X * R1 ^ 5 * (1 + k) ^ 2 = k * (1 - k) ^ 2 ∧
    X ^ 2 * R2 ^ 5 * (1 - k) = k ^ 2 * (1 + k) ∧
    R2 * (1 - k) = R1 ^ 2 * (1 + k) ∧
    (1 + k - k ^ 2) * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2 =
      R1 * R2 ^ 2 * (ramanujanPsi ℤ) ^ 2 ∧
    (1 - k ^ 2) * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2 =
      (1 - 4 * k - k ^ 2) * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2 := by
  intro R1 R2 k κ₁ κ
  set f1 := eulerProd ℤ
  set f2 := eulerProdPow ℤ 2
  set f5 := eulerProdPow ℤ 5
  set f10 := eulerProdPow ℤ 10
  set ψ1 := ramanujanPsi ℤ
  set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set φm1 := negSubst ℤ (ramanujanPhi ℤ)
  set φm5 := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
  have hinv5 : PowerSeries.invOfUnit f5 1 * f5 = 1 :=
    PowerSeries.invOfUnit_mul f5 1 (by simp [f5])
  have hinv2 : PowerSeries.invOfUnit f2 1 * f2 = 1 :=
    PowerSeries.invOfUnit_mul f2 1 (by simp [f2])
  have hκ₁_mul : κ₁ * (f5 ^ 5 * f2) = f10 ^ 5 * f1 := by
    dsimp [κ₁]
    calc (f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1) *
            (f5 ^ 5 * f2)
        = f10 ^ 5 * f1 * (PowerSeries.invOfUnit f5 1 * f5) ^ 5 *
            (PowerSeries.invOfUnit f2 1 * f2) := by ring
      _ = f10 ^ 5 * f1 := by rw [hinv5, hinv2, one_pow, mul_one, mul_one]
  have hκ₁0 : κ₁.constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff hκ₁_mul
    simp [f1, f2, f5, f10] at h
    exact h
  have hκ0 : κ.coeff 0 = 0 := by simp [κ]
  have hκ1 : κ.coeff 1 = 1 := by
    rw [show κ = X * κ₁ from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      hκ₁0]
  have hpsi1_f : f1 * ψ1 = f2 ^ 2 := ramanujanPsi_mul_eulerProd ℤ
  have hpsi5_f : f5 * ψ5 = f10 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
  have hphi1_f : φm1 * f2 = f1 ^ 2 := negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ
  have hphi5_f : φm5 * f10 = f5 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide),
      ← negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩] using h
  -- κ₁ * ψ1^2 = (1 + κ) * ψ5^2
  have hκ_psi : κ₁ * ψ1 ^ 2 = (1 + κ) * ψ5 ^ 2 := by
    have hu : IsUnit (f1 * f10 * f5 ^ 5 * f2) :=
      (((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (k := 10) (by decide))).mul
        ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 5)).mul
        (isUnit_eulerProdPow ℤ (k := 2) (by decide))
    apply hu.mul_left_cancel
    have hsub := psi_sq_sub_X_psi5_sq
    calc f1 * f10 * f5 ^ 5 * f2 * (κ₁ * ψ1 ^ 2)
        = (κ₁ * (f5 ^ 5 * f2)) * (f1 * f10 * (ψ1 ^ 2 - X * ψ5 ^ 2)) +
            f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by dsimp [κ]; ring
      _ = (f10 ^ 5 * f1) * (f2 * f5 ^ 3) + f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by
            rw [hκ₁_mul, hsub]
      _ = f1 * f10 * f5 ^ 3 * f2 * (f10 ^ 2) ^ 2 +
            f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by ring
      _ = f1 * f10 * f5 ^ 3 * f2 * (f5 * ψ5) ^ 2 +
            f1 * f10 * f5 ^ 5 * f2 * (κ * ψ5 ^ 2) := by rw [← hpsi5_f]
      _ = f1 * f10 * f5 ^ 5 * f2 * ((1 + κ) * ψ5 ^ 2) := by ring
  -- φm1^2 = (1 - 4 * κ) * φm5^2
  have hκ_phi : φm1 ^ 2 = (1 - 4 * κ) * φm5 ^ 2 := by
    have hu : IsUnit (f2 * f5 ^ 5 * f10 ^ 2) :=
      ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul
        ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 5)).mul
        ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 2)
    apply hu.mul_left_cancel
    have hsub := negPhi_sq_sub_negPhi5_sq
    calc f2 * f5 ^ 5 * f10 ^ 2 * φm1 ^ 2
        = f5 ^ 4 * f10 ^ 2 * (f2 * f5 * (φm1 ^ 2 - φm5 ^ 2)) +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by ring
      _ = f5 ^ 4 * f10 ^ 2 * (-4 * X * f1 * f10 ^ 3) +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by rw [hsub]
      _ = -4 * X * (f10 ^ 5 * f1) * (f5 ^ 2) ^ 2 +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by ring
      _ = -4 * X * (κ₁ * (f5 ^ 5 * f2)) * (φm5 * f10) ^ 2 +
            f2 * f5 ^ 5 * f10 ^ 2 * φm5 ^ 2 := by rw [← hκ₁_mul, ← hphi5_f]
      _ = f2 * f5 ^ 5 * f10 ^ 2 * ((1 - 4 * κ) * φm5 ^ 2) := by dsimp [κ]; ring
  -- ψ1^2 * φm1^4 = f1^6 and ψ1^4 * φm1^2 = f2^6 (and similarly at q^5)
  have hf1_6 : ψ1 ^ 2 * φm1 ^ 4 = f1 ^ 6 := by
    apply (((isUnit_eulerProd ℤ).pow 2).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 4)).mul_left_cancel
    calc f1 ^ 2 * f2 ^ 4 * (ψ1 ^ 2 * φm1 ^ 4)
        = (f1 * ψ1) ^ 2 * (φm1 * f2) ^ 4 := by ring
      _ = (f2 ^ 2) ^ 2 * (f1 ^ 2) ^ 4 := by rw [hpsi1_f, hphi1_f]
      _ = f1 ^ 2 * f2 ^ 4 * f1 ^ 6 := by ring
  have hf5_6 : ψ5 ^ 2 * φm5 ^ 4 = f5 ^ 6 := by
    apply (((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 2).mul
      ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 4)).mul_left_cancel
    calc f5 ^ 2 * f10 ^ 4 * (ψ5 ^ 2 * φm5 ^ 4)
        = (f5 * ψ5) ^ 2 * (φm5 * f10) ^ 4 := by ring
      _ = (f10 ^ 2) ^ 2 * (f5 ^ 2) ^ 4 := by rw [hpsi5_f, hphi5_f]
      _ = f5 ^ 2 * f10 ^ 4 * f5 ^ 6 := by ring
  have hf2_6 : ψ1 ^ 4 * φm1 ^ 2 = f2 ^ 6 := by
    apply (((isUnit_eulerProd ℤ).pow 4).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2)).mul_left_cancel
    calc f1 ^ 4 * f2 ^ 2 * (ψ1 ^ 4 * φm1 ^ 2)
        = (f1 * ψ1) ^ 4 * (φm1 * f2) ^ 2 := by ring
      _ = (f2 ^ 2) ^ 4 * (f1 ^ 2) ^ 2 := by rw [hpsi1_f, hphi1_f]
      _ = f1 ^ 4 * f2 ^ 2 * f2 ^ 6 := by ring
  have hf10_6 : ψ5 ^ 4 * φm5 ^ 2 = f10 ^ 6 := by
    apply (((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 4).mul
      ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 2)).mul_left_cancel
    calc f5 ^ 4 * f10 ^ 2 * (ψ5 ^ 4 * φm5 ^ 2)
        = (f5 * ψ5) ^ 4 * (φm5 * f10) ^ 2 := by ring
      _ = (f10 ^ 2) ^ 4 * (f5 ^ 2) ^ 2 := by rw [hpsi5_f, hphi5_f]
      _ = f5 ^ 4 * f10 ^ 2 * f10 ^ 6 := by ring
  have hκ_f1 : κ₁ * f1 ^ 6 = (1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6 := by
    rw [← hf1_6, ← hf5_6]
    calc κ₁ * (ψ1 ^ 2 * φm1 ^ 4) = (κ₁ * ψ1 ^ 2) * (φm1 ^ 2) ^ 2 := by ring
      _ = ((1 + κ) * ψ5 ^ 2) * ((1 - 4 * κ) * φm5 ^ 2) ^ 2 := by rw [hκ_psi, hκ_phi]
      _ = (1 + κ) * (1 - 4 * κ) ^ 2 * (ψ5 ^ 2 * φm5 ^ 4) := by ring
  have hκ_f2 : κ₁ ^ 2 * f2 ^ 6 = (1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6 := by
    rw [← hf2_6, ← hf10_6]
    calc κ₁ ^ 2 * (ψ1 ^ 4 * φm1 ^ 2) = (κ₁ * ψ1 ^ 2) ^ 2 * φm1 ^ 2 := by ring
      _ = ((1 + κ) * ψ5 ^ 2) ^ 2 * ((1 - 4 * κ) * φm5 ^ 2) := by rw [hκ_psi, hκ_phi]
      _ = (1 + κ) ^ 2 * (1 - 4 * κ) * (ψ5 ^ 4 * φm5 ^ 2) := by ring
  -- Link with LN_p364_eq7b at q and q^2
  set U : ℤ⟦X⟧ := X * R1 ^ 5
  set V : ℤ⟦X⟧ := X ^ 2 * R2 ^ 5
  have h7bU : κ * (1 - 11 * U - U ^ 2) = U * (1 + κ) * (1 - 4 * κ) ^ 2 := by
    apply ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 6).mul_right_cancel
    have h7b := LN_p364_eq7b_cleared ℤ
    have h7b' : (1 - 11 * U - U ^ 2) * f5 ^ 6 = R1 ^ 5 * f1 ^ 6 := by
      have hU2 : U ^ 2 = X ^ 2 * R1 ^ 10 := by dsimp [U]; ring
      have h11 : 11 * U = 11 * X * R1 ^ 5 := by dsimp [U]; ring
      rwa [hU2, h11]
    calc κ * (1 - 11 * U - U ^ 2) * f5 ^ 6
        = X * κ₁ * ((1 - 11 * U - U ^ 2) * f5 ^ 6) := by dsimp [κ]; ring
      _ = X * κ₁ * (R1 ^ 5 * f1 ^ 6) := by rw [h7b']
      _ = U * (κ₁ * f1 ^ 6) := by dsimp [U]; ring
      _ = U * ((1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6) := by rw [hκ_f1]
      _ = U * (1 + κ) * (1 - 4 * κ) ^ 2 * f5 ^ 6 := by ring
  have h7bV : κ ^ 2 * (1 - 11 * V - V ^ 2) = V * (1 + κ) ^ 2 * (1 - 4 * κ) := by
    apply ((isUnit_eulerProdPow ℤ (k := 10) (by decide)).pow 6).mul_right_cancel
    have h7b2 := congrArg (PowerSeries.expand 2 (by decide)) (LN_p364_eq7b_cleared ℤ)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] at h7b2
    have h7b2' : (1 - 11 * V - V ^ 2) * f10 ^ 6 = R2 ^ 5 * f2 ^ 6 := by
      have hV2 : V ^ 2 = (X ^ 2) ^ 2 * R2 ^ 10 := by dsimp [V]; ring
      have h11 : 11 * V = 11 * X ^ 2 * R2 ^ 5 := by dsimp [V]; ring
      rwa [hV2, h11]
    calc κ ^ 2 * (1 - 11 * V - V ^ 2) * f10 ^ 6
        = X ^ 2 * κ₁ ^ 2 * ((1 - 11 * V - V ^ 2) * f10 ^ 6) := by dsimp [κ]; ring
      _ = X ^ 2 * κ₁ ^ 2 * (R2 ^ 5 * f2 ^ 6) := by rw [h7b2']
      _ = V * (κ₁ ^ 2 * f2 ^ 6) := by dsimp [V]; ring
      _ = V * ((1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6) := by rw [hκ_f2]
      _ = V * (1 + κ) ^ 2 * (1 - 4 * κ) * f10 ^ 6 := by ring
  -- Solve t = κ * (1 - t^2)
  set t : ℤ⟦X⟧ := solveQuadKappa κ
  have ht_eq : t = κ * (1 - t ^ 2) := solveQuadKappa_eq κ hκ0
  have ht0 : t.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact solveQuadKappa_coeff_zero κ
  have ht1_c : t.coeff 1 = 1 := by
    have h := congrArg (PowerSeries.coeff 1) ht_eq
    rw [mul_sub, mul_one, map_sub, hκ1, PowerSeries.coeff_mul] at h
    have h0' : ∑ p ∈ HasAntidiagonal.antidiagonal 1, κ.coeff p.1 * (t ^ 2).coeff p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases p with ⟨a, b⟩
      rcases a with _ | a
      · simp [hκ0]
      · have hb : b = 0 := by omega
        subst hb
        simp [sq, PowerSeries.coeff_mul, HasAntidiagonal.antidiagonal_zero, ht0]
    rw [h0', sub_zero] at h
    exact h
  have h1t2 : (1 - t ^ 2).constantCoeff = 1 := by simp [ht0]
  have hUt : U * (1 + t) ^ 2 = t * (1 - t) ^ 2 := by
    have hmul : (U * (1 + t) ^ 2 - t * (1 - t) ^ 2) * (U * t * (1 - t) ^ 2 + (1 + t) ^ 2) = 0 := by
      rw [ring_eq10_U U t]
      have h := congrArg (· * (1 - t ^ 2) ^ 3) h7bU
      have hL : κ * (1 - 11 * U - U ^ 2) * (1 - t ^ 2) ^ 3 =
          (κ * (1 - t ^ 2)) * (1 - t ^ 2) ^ 2 * (1 - 11 * U - U ^ 2) := by ring
      have hR : U * (1 + κ) * (1 - 4 * κ) ^ 2 * (1 - t ^ 2) ^ 3 =
          U * ((1 - t ^ 2) + κ * (1 - t ^ 2)) * ((1 - t ^ 2) - 4 * (κ * (1 - t ^ 2))) ^ 2 := by ring
      rw [hL, hR, ← ht_eq] at h
      have hR2 : U * (1 - t ^ 2 + t) * (1 - t ^ 2 - 4 * t) ^ 2 =
          U * (1 + t - t ^ 2) * (1 - 4 * t - t ^ 2) ^ 2 := by ring
      rw [hR2] at h
      exact sub_eq_zero.mpr h.symm
    have hu : IsUnit (U * t * (1 - t) ^ 2 + (1 + t) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [U, ht0]
    exact sub_eq_zero.mp (hu.mul_right_cancel (by simpa using hmul))
  have hVt : V * (1 - t) = t ^ 2 * (1 + t) := by
    have hmul : (V * (1 - t) - t ^ 2 * (1 + t)) * (V * t ^ 2 * (1 + t) + (1 - t)) = 0 := by
      rw [ring_eq10_V V t]
      have h := congrArg (· * (1 - t ^ 2) ^ 3) h7bV
      have hL : κ ^ 2 * (1 - 11 * V - V ^ 2) * (1 - t ^ 2) ^ 3 =
          (κ * (1 - t ^ 2)) ^ 2 * (1 - t ^ 2) * (1 - 11 * V - V ^ 2) := by ring
      have hR : V * (1 + κ) ^ 2 * (1 - 4 * κ) * (1 - t ^ 2) ^ 3 =
          V * ((1 - t ^ 2) + κ * (1 - t ^ 2)) ^ 2 * ((1 - t ^ 2) - 4 * (κ * (1 - t ^ 2))) := by ring
      rw [hL, hR, ← ht_eq] at h
      have hR2 : V * (1 - t ^ 2 + t) ^ 2 * (1 - t ^ 2 - 4 * t) =
          V * (1 + t - t ^ 2) ^ 2 * (1 - 4 * t - t ^ 2) := by ring
      rw [hR2] at h
      exact sub_eq_zero.mpr h.symm
    have hu : IsUnit (V * t ^ 2 * (1 + t) + (1 - t)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [V, ht0]
    exact sub_eq_zero.mp (hu.mul_right_cancel (by simpa using hmul))
  -- Prove t = k by 5th root!
  have hUV2 : U * V ^ 2 = t ^ 5 := by
    have hu : IsUnit ((1 + t) ^ 2 * (1 - t) ^ 2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [ht0]
    apply hu.mul_right_cancel
    calc U * V ^ 2 * ((1 + t) ^ 2 * (1 - t) ^ 2)
        = (U * (1 + t) ^ 2) * (V * (1 - t)) ^ 2 := by ring
      _ = (t * (1 - t) ^ 2) * (t ^ 2 * (1 + t)) ^ 2 := by rw [hUt, hVt]
      _ = t ^ 5 * ((1 + t) ^ 2 * (1 - t) ^ 2) := by ring
  set t₁ : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ t.coeff (n + 1)
  have ht_X : t = X * t₁ := by
    ext n
    cases n with
    | zero => simp [t, solveQuadKappa_coeff_zero]
    | succ n => simp [t₁, PowerSeries.coeff_succ_X_mul]
  have ht₁0 : t₁.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [t₁] using ht1_c
  have ht₁_eq : R1 * R2 ^ 2 = t₁ := by
    have hpow : (R1 * R2 ^ 2) ^ 5 = t₁ ^ 5 := by
      refine mul_X_pow_cancel (k := 5) ?_
      calc X ^ 5 * (R1 * R2 ^ 2) ^ 5 = U * V ^ 2 := by dsimp [U, V]; ring
        _ = t ^ 5 := hUV2
        _ = X ^ 5 * t₁ ^ 5 := by rw [ht_X]; ring
    have hR120 : (R1 * R2 ^ 2).constantCoeff = 1 := by simp [R1, R2]
    exact eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (5 : ℕ) ≠ 0) hR120 ht₁0 hpow
  have htk : t = k := by
    rw [ht_X, ← ht₁_eq]; dsimp [k]; ring
  rw [htk] at ht_eq hUt hVt
  -- Prove R2 * (1 - k) = R1^2 * (1 + k) by 5th root!
  have hVU2 : R2 * (1 - k) = R1 ^ 2 * (1 + k) := by
    have hpow : (R2 * (1 - k)) ^ 5 = (R1 ^ 2 * (1 + k)) ^ 5 := by
      have hu : IsUnit ((R1 * R2 ^ 2) ^ 2) :=
        ((isUnit_rogersCF ℤ).mul (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 2)).pow 2
      apply hu.mul_left_cancel
      refine mul_X_pow_cancel (k := 4) ?_
      calc X ^ 4 * ((R1 * R2 ^ 2) ^ 2 * (R2 * (1 - k)) ^ 5)
          = k ^ 2 * (V * (1 - k)) * (1 - k) ^ 4 := by dsimp [k, V]; ring
        _ = k ^ 2 * (k ^ 2 * (1 + k)) * (1 - k) ^ 4 := by rw [hVt]
        _ = (k * (1 - k) ^ 2) ^ 2 * (k ^ 2 * (1 + k)) := by ring
        _ = (U * (1 + k) ^ 2) ^ 2 * (k ^ 2 * (1 + k)) := by rw [← hUt]
        _ = X ^ 4 * ((R1 * R2 ^ 2) ^ 2 * (R1 ^ 2 * (1 + k)) ^ 5) := by dsimp [U, k]; ring
    have hk0 : k.constantCoeff = 0 := by simp [k]
    exact eq_of_pow_eq_of_constantCoeff_eq_one (by decide : (5 : ℕ) ≠ 0)
      (by simp [R2, hk0]) (by simp [R1, hk0]) hpow
  have hpsi_k : (1 + k - k ^ 2) * ψ5 ^ 2 = R1 * R2 ^ 2 * ψ1 ^ 2 := by
    have hκ₁_k : κ₁ * (1 - k ^ 2) = R1 * R2 ^ 2 := by
      refine mul_X_cancel ?_
      calc X * (κ₁ * (1 - k ^ 2)) = κ * (1 - k ^ 2) := by dsimp [κ]; ring
        _ = k := ht_eq.symm
        _ = X * (R1 * R2 ^ 2) := by dsimp [k]; ring
    have hu : IsUnit (1 - k ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [k]
    apply hu.mul_left_cancel
    calc (1 - k ^ 2) * ((1 + k - k ^ 2) * ψ5 ^ 2)
        = (1 - k ^ 2) * (((1 - k ^ 2) + κ * (1 - k ^ 2)) * ψ5 ^ 2) := by rw [← ht_eq]; ring
      _ = (1 - k ^ 2) ^ 2 * ((1 + κ) * ψ5 ^ 2) := by ring
      _ = (1 - k ^ 2) ^ 2 * (κ₁ * ψ1 ^ 2) := by rw [← hκ_psi]
      _ = (1 - k ^ 2) * ((κ₁ * (1 - k ^ 2)) * ψ1 ^ 2) := by ring
      _ = (1 - k ^ 2) * (R1 * R2 ^ 2 * ψ1 ^ 2) := by rw [hκ₁_k]
  have hphi_k : (1 - k ^ 2) * φm1 ^ 2 = (1 - 4 * k - k ^ 2) * φm5 ^ 2 := by
    calc (1 - k ^ 2) * φm1 ^ 2 = (1 - k ^ 2) * ((1 - 4 * κ) * φm5 ^ 2) := by rw [hκ_phi]
      _ = ((1 - k ^ 2) - 4 * (κ * (1 - k ^ 2))) * φm5 ^ 2 := by ring
      _ = ((1 - k ^ 2) - 4 * k) * φm5 ^ 2 := by rw [← ht_eq]
      _ = (1 - 4 * k - k ^ 2) * φm5 ^ 2 := by ring
  exact ⟨ht_eq, hUt, hVt, hVU2, hpsi_k, hphi_k⟩

/-- Catalog ID: LN_p365_eq10a
**Flagship Degree-2 Modular Equation Relating `R(q)` and `R(q²)`** (Book p. 365, eq. (10)(a),
cleared form over any commutative ring `R`):
`R̃(q²) - R̃(q)² = q R̃(q) R̃(q²)² * (R̃(q²) + R̃(q)²)`, equivalently `(v - u²)/(v + u²) = u v²`
for `u = R(q), v = R(q²)`. -/
theorem LN_p365_eq10a_cleared :
    (rogersCF R).expand 2 (by decide) - (rogersCF R) ^ 2 =
      X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2 *
        ((rogersCF R).expand 2 (by decide) + (rogersCF R) ^ 2) := by
  suffices hZ : (rogersCF ℤ).expand 2 (by decide) - (rogersCF ℤ) ^ 2 =
      X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2 *
        ((rogersCF ℤ).expand 2 (by decide) + (rogersCF ℤ) ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_rogersCF] using h
  have h := rr_param_k_master_int.2.2.2.1
  linear_combination h

/-- Catalog ID: LN_p365_eq10a
Field-division form of `(v - u²) / (v + u²) = u v²` over any field `K` with `2 ≠ 0`
(characteristic `≠ 2`, so `R̃(q²) + R̃(q)²` has constant term `2 ≠ 0` and is a unit in `K⟦X⟧`). -/
theorem LN_p365_eq10a {K : Type*} [Field K] [CharZero K] :
    ((rogersCF K).expand 2 (by decide) - (rogersCF K) ^ 2) *
      ((rogersCF K).expand 2 (by decide) + (rogersCF K) ^ 2)⁻¹ =
      X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 := by
  have hu : IsUnit ((rogersCF K).expand 2 (by decide) + (rogersCF K) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : ((rogersCF K).expand 2 (by decide) + (rogersCF K) ^ 2).constantCoeff = (2 : K) := by
      simp; norm_num
    rw [h0]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact (eq_mul_inv_of_mul_eq hu (LN_p365_eq10a_cleared K).symm).symm

/-- Catalog ID: LN_p365_eq10c
**Rational `k`-Parametrization of `R(q)⁵`** (Book p. 365, eq. (10)(c) & pp. 53, 56, cleared form
over any commutative ring `R`, where `k = R(q) R(q²)² = q R̃(q) R̃(q²)²`):
`q R̃(q)⁵ * (1 + k)² = k * (1 - k)²`. -/
theorem LN_p365_eq10c_cleared :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    X * (rogersCF R) ^ 5 * (1 + k) ^ 2 = k * (1 - k) ^ 2 := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      X * (rogersCF ℤ) ^ 5 * (1 + kZ) ^ 2 = kZ * (1 - kZ) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_expand,
      map_rogersCF] using h
  exact rr_param_k_master_int.2.1

/-- Catalog ID: LN_p365_eq10c
Field-division form `R(q)⁵ = k ((1 - k) / (1 + k))²` over any field `K`. -/
theorem LN_p365_eq10c {K : Type*} [Field K] :
    let k : K⟦X⟧ := X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2
    X * (rogersCF K) ^ 5 = k * ((1 - k) * (1 + k)⁻¹) ^ 2 := by
  intro k
  have hk0 : k.constantCoeff = 0 := by simp [k]
  have hu : IsUnit ((1 + k) ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  have h1 : X * (rogersCF K) ^ 5 = k * (1 - k) ^ 2 * ((1 + k) ^ 2)⁻¹ :=
    eq_mul_inv_of_mul_eq hu (LN_p365_eq10c_cleared K)
  have hinv2 : ((1 + k) ^ 2)⁻¹ = ((1 + k)⁻¹) ^ 2 := by
    apply hu.mul_left_cancel
    have h1k : (1 + k) * (1 + k)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hk0])
    have h2k : (1 + k) ^ 2 * ((1 + k) ^ 2)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [hk0])
    rw [h2k]
    symm
    calc (1 + k) ^ 2 * ((1 + k)⁻¹) ^ 2 = ((1 + k) * (1 + k)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h1k, one_pow]
  rw [h1, hinv2]
  ring

/-- Auxiliary `k`-parametrization of `V = R(q²)⁵` over any commutative ring `R`:
`q² R̃(q²)⁵ * (1 - k) = k² * (1 + k)`. -/
theorem rogersCF_expand_two_pow_five_eq_k :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    X ^ 2 * ((rogersCF R).expand 2 (by decide)) ^ 5 * (1 - k) = k ^ 2 * (1 + k) := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      X ^ 2 * ((rogersCF ℤ).expand 2 (by decide)) ^ 5 * (1 - kZ) = kZ ^ 2 * (1 + kZ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_expand,
      map_rogersCF] using h
  exact rr_param_k_master_int.2.2.1

/-- Catalog ID: LN_p365_eq10b
**Quintic-Power Degree-2 Modular Equation** (Book p. 365, eq. (10)(b)) over any commutative ring `R`:
with `U = R(q)⁵ = q R̃(q)⁵` and `V = R(q²)⁵ = q² R̃(q²)⁵`,
`U V² (U² + V) + U² - V + 10 U V (U V - U + V + 1) = 0`. -/
theorem LN_p365_eq10b :
    let U : R⟦X⟧ := X * (rogersCF R) ^ 5
    let V : R⟦X⟧ := X ^ 2 * ((rogersCF R).expand 2 (by decide)) ^ 5
    U * V ^ 2 * (U ^ 2 + V) + U ^ 2 - V + 10 * U * V * (U * V - U + V + 1) = 0 := by
  intro U V
  set k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
  have hU : U * (1 + k) ^ 2 = k * (1 - k) ^ 2 := LN_p365_eq10c_cleared R
  have hV : V * (1 - k) = k ^ 2 * (1 + k) := rogersCF_expand_two_pow_five_eq_k R
  have hmul := ring_eq10b_of_k hU hV
  have hk0 : k.constantCoeff = 0 := by simp [k]
  have hu : IsUnit ((1 + k) ^ 6 * (1 - k) ^ 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  exact hu.mul_right_cancel (by simpa using hmul)

/-- Catalog ID: LN_p056_qcf01
**Level-5 Theta Identity for `k = R(q) R(q²)²`** (Book p. 56, line 5, cleared form over any
commutative ring `R`):
`(1 + k - k²) * ψ(q⁵)² = R̃(q) R̃(q²)² * ψ(q)²`, equivalently `1/k - k + 1 = ψ(q)² / (q ψ(q⁵)²)`. -/
theorem LN_p056_qcf01_cleared :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    (1 + k - k ^ 2) * ((ramanujanPsi R).expand 5 (by decide)) ^ 2 =
      rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2 * (ramanujanPsi R) ^ 2 := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      (1 + kZ - kZ ^ 2) * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2 =
        rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2 * (ramanujanPsi ℤ) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_expand,
      map_rogersCF, map_ramanujanPsi] using h
  exact rr_param_k_master_int.2.2.2.2.1

/-- Catalog ID: LN_p056_qcf01
Field-division form of `1/k - k + 1 = ψ(q)² / (q ψ(q⁵)²)` (multiplied by `q`) over any field `K`:
`(1 + k - k²) * (R̃(q) R̃(q²)²)⁻¹ = ψ(q)² * (ψ(q⁵)²)⁻¹`. -/
theorem LN_p056_qcf01 {K : Type*} [Field K] :
    let k : K⟦X⟧ := X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2
    (1 + k - k ^ 2) * (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹ =
      (ramanujanPsi K) ^ 2 * (((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹ := by
  intro k
  have hu1 : IsUnit (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2) :=
    (isUnit_rogersCF K).mul (((isUnit_expand_iff K (by decide)).mpr (isUnit_rogersCF K)).pow 2)
  have hu2 : IsUnit (((ramanujanPsi K).expand 5 (by decide)) ^ 2) :=
    ((isUnit_expand_iff K (by decide)).mpr (isUnit_ramanujanPsi K)).pow 2
  apply (hu1.mul hu2).mul_right_cancel
  have hi1 : (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2) *
      (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hi2 : ((ramanujanPsi K).expand 5 (by decide)) ^ 2 *
      (((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h := LN_p056_qcf01_cleared K
  calc (1 + k - k ^ 2) * (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹ *
          (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 *
            ((ramanujanPsi K).expand 5 (by decide)) ^ 2)
      = ((1 + k - k ^ 2) * ((ramanujanPsi K).expand 5 (by decide)) ^ 2) *
          ((rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2) *
            (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2)⁻¹) := by ring
    _ = (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 * (ramanujanPsi K) ^ 2) * 1 := by
          rw [h, hi1]
    _ = (rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2 * (ramanujanPsi K) ^ 2) *
          (((ramanujanPsi K).expand 5 (by decide)) ^ 2 *
            (((ramanujanPsi K).expand 5 (by decide)) ^ 2)⁻¹) := by rw [hi2]
    _ = _ := by ring

/-- Catalog ID: LN_p053_qcf01
**Level-5 Rational `k`-Identity for `q (-q; q)_∞²⁴`** (Book p. 53, cleared form over any
commutative ring `R`, where `k = R(q) R(q²)² = q R̃(q) R̃(q²)²`):
`k * (1 + k - k²)⁵ = q * (-q; q)_∞²⁴ * (1 - k²) * (1 - 4 k - k²)⁵`. -/
theorem LN_p053_qcf01_cleared :
    let k : R⟦X⟧ := X * rogersCF R * ((rogersCF R).expand 2 (by decide)) ^ 2
    k * (1 + k - k ^ 2) ^ 5 =
      X * (qPochhammerInf (-X : R⟦X⟧) X) ^ 24 * (1 - k ^ 2) * (1 - 4 * k - k ^ 2) ^ 5 := by
  intro k
  suffices hZ : let kZ : ℤ⟦X⟧ := X * rogersCF ℤ * ((rogersCF ℤ).expand 2 (by decide)) ^ 2
      kZ * (1 + kZ - kZ ^ 2) ^ 5 =
        X * (qPochhammerInf (-X : ℤ⟦X⟧) X) ^ 24 * (1 - kZ ^ 2) * (1 - 4 * kZ - kZ ^ 2) ^ 5 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [k, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_expand, map_rogersCF, map_qPochhammerInf_negX] using h
  set R1 := rogersCF ℤ
  set R2 := (rogersCF ℤ).expand 2 (by decide)
  set kZ : ℤ⟦X⟧ := X * R1 * R2 ^ 2
  set f1 := eulerProd ℤ
  set f2 := eulerProdPow ℤ 2
  set f5 := eulerProdPow ℤ 5
  set f10 := eulerProdPow ℤ 10
  set E := qPochhammerInf (-X : ℤ⟦X⟧) X
  set E5 := E.expand 5 (by decide)
  set ψ1 := ramanujanPsi ℤ
  set ψ5 := (ramanujanPsi ℤ).expand 5 (by decide)
  set φm1 := negSubst ℤ (ramanujanPhi ℤ)
  set φm5 := (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)
  have hE1 : f1 * E = f2 := eulerProd_mul_neg ℤ
  have hE5 : f5 * E5 = f10 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (eulerProd_mul_neg ℤ)
    simpa only [map_mul, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
  have hmaster := rr_param_k_master_int
  have hk_κ : kZ * E = X * E5 ^ 5 * (1 - kZ ^ 2) := by
    have h1 : kZ = X * ((f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)) *
        (1 - kZ ^ 2) := hmaster.1
    have hinv5 : PowerSeries.invOfUnit f5 1 * f5 = 1 :=
      PowerSeries.invOfUnit_mul f5 1 (by simp [f5])
    have hinv2 : PowerSeries.invOfUnit f2 1 * f2 = 1 :=
      PowerSeries.invOfUnit_mul f2 1 (by simp [f2])
    have hu : IsUnit (f5 ^ 5 * f1) :=
      ((isUnit_eulerProdPow ℤ (k := 5) (by decide)).pow 5).mul (isUnit_eulerProd ℤ)
    apply hu.mul_right_cancel
    calc kZ * E * (f5 ^ 5 * f1)
        = kZ * (f1 * E) * f5 ^ 5 := by ring
      _ = kZ * f2 * f5 ^ 5 := by rw [hE1]
      _ = (X * ((f10 * PowerSeries.invOfUnit f5 1) ^ 5 * (f1 * PowerSeries.invOfUnit f2 1)) *
            (1 - kZ ^ 2)) * f2 * f5 ^ 5 := by conv_lhs => rw [h1]
      _ = X * f10 ^ 5 * f1 * (1 - kZ ^ 2) * (PowerSeries.invOfUnit f5 1 * f5) ^ 5 *
            (PowerSeries.invOfUnit f2 1 * f2) := by ring
      _ = X * (f5 * E5) ^ 5 * f1 * (1 - kZ ^ 2) := by
            rw [hinv5, hinv2, one_pow, mul_one, mul_one, ← hE5]
      _ = X * E5 ^ 5 * (1 - kZ ^ 2) * (f5 ^ 5 * f1) := by ring
  -- ψ1^2 = E^6 * φm1^2 and ψ5^2 = E5^6 * φm5^2
  have hψφ1 : ψ1 ^ 2 = E ^ 6 * φm1 ^ 2 := by
    have hpsi1_f : f1 * ψ1 = f2 ^ 2 := ramanujanPsi_mul_eulerProd ℤ
    have hphi1_f : φm1 * f2 = f1 ^ 2 := negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ
    apply (((isUnit_eulerProd ℤ).pow 2).mul ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2)).mul_left_cancel
    calc f1 ^ 2 * f2 ^ 2 * ψ1 ^ 2 = (f1 * ψ1) ^ 2 * f2 ^ 2 := by ring
      _ = (f2 ^ 2) ^ 2 * f2 ^ 2 := by rw [hpsi1_f]
      _ = f2 ^ 6 := by ring
      _ = (f1 * E) ^ 6 := by rw [← hE1]
      _ = E ^ 6 * (f1 ^ 2) ^ 2 * f1 ^ 2 := by ring
      _ = E ^ 6 * (φm1 * f2) ^ 2 * f1 ^ 2 := by rw [← hphi1_f]
      _ = f1 ^ 2 * f2 ^ 2 * (E ^ 6 * φm1 ^ 2) := by ring
  have hψφ5 : ψ5 ^ 2 = E5 ^ 6 * φm5 ^ 2 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hψφ1
    simpa only [map_mul, map_pow, ← negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩] using h
  -- Combine: (1 + k - k^2) * E5 = E^5 * (1 - 4 k - k^2)
  have hratio : (1 + kZ - kZ ^ 2) * E5 = E ^ 5 * (1 - 4 * kZ - kZ ^ 2) := by
    have hpsi_k : (1 + kZ - kZ ^ 2) * ψ5 ^ 2 = R1 * R2 ^ 2 * ψ1 ^ 2 := hmaster.2.2.2.2.1
    have hphi_k : (1 - kZ ^ 2) * φm1 ^ 2 = (1 - 4 * kZ - kZ ^ 2) * φm5 ^ 2 := hmaster.2.2.2.2.2
    have hE0 : E.constantCoeff = 1 := by
      have h := congrArg PowerSeries.constantCoeff hE1
      simp [f1, f2] at h
      exact h
    have hE5u : IsUnit (E5 ^ 5) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [E5, hE0]
    have hφ5u : IsUnit (φm5 ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanPhi ℤ))).pow 2
    have h1k2u : IsUnit (1 - kZ ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [kZ]
    apply ((hE5u.mul hφ5u).mul h1k2u).mul_right_cancel
    refine mul_X_cancel ?_
    calc X * ((1 + kZ - kZ ^ 2) * E5 * (E5 ^ 5 * φm5 ^ 2 * (1 - kZ ^ 2)))
        = (1 - kZ ^ 2) * X * ((1 + kZ - kZ ^ 2) * (E5 ^ 6 * φm5 ^ 2)) := by ring
      _ = (1 - kZ ^ 2) * X * ((1 + kZ - kZ ^ 2) * ψ5 ^ 2) := by rw [← hψφ5]
      _ = (1 - kZ ^ 2) * X * (R1 * R2 ^ 2 * ψ1 ^ 2) := by rw [hpsi_k]
      _ = kZ * ((1 - kZ ^ 2) * (E ^ 6 * φm1 ^ 2)) := by rw [hψφ1]; dsimp [kZ]; ring
      _ = (kZ * E) * E ^ 5 * ((1 - kZ ^ 2) * φm1 ^ 2) := by ring
      _ = (X * E5 ^ 5 * (1 - kZ ^ 2)) * E ^ 5 * ((1 - 4 * kZ - kZ ^ 2) * φm5 ^ 2) := by
            rw [hk_κ, hphi_k]
      _ = X * (E ^ 5 * (1 - 4 * kZ - kZ ^ 2) * (E5 ^ 5 * φm5 ^ 2 * (1 - kZ ^ 2))) := by ring
  -- Raise hratio to 5th power and multiply by hk_κ!
  have hE0 : E.constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff hE1
    simp [f1, f2] at h
    exact h
  have hEu : IsUnit E := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hE0]; exact isUnit_one
  have hE5u : IsUnit (E5 ^ 5) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [E5, hE0]
  apply (hEu.mul hE5u).mul_right_cancel
  calc kZ * (1 + kZ - kZ ^ 2) ^ 5 * (E * E5 ^ 5)
      = (kZ * E) * ((1 + kZ - kZ ^ 2) * E5) ^ 5 := by ring
    _ = (X * E5 ^ 5 * (1 - kZ ^ 2)) * (E ^ 5 * (1 - 4 * kZ - kZ ^ 2)) ^ 5 := by
          rw [hk_κ, hratio]
    _ = X * E ^ 24 * (1 - kZ ^ 2) * (1 - 4 * kZ - kZ ^ 2) ^ 5 * (E * E5 ^ 5) := by ring

/-- Catalog ID: LN_p053_qcf01
Field-division form `(k / (1 - k²)) * ((1 + k - k²) / (1 - 4 k - k²))⁵ = q (-q; q)_∞²⁴` over any
field `K`. -/
theorem LN_p053_qcf01 {K : Type*} [Field K] :
    let k : K⟦X⟧ := X * rogersCF K * ((rogersCF K).expand 2 (by decide)) ^ 2
    k * (1 - k ^ 2)⁻¹ * ((1 + k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹) ^ 5 =
      X * (qPochhammerInf (-X : K⟦X⟧) X) ^ 24 := by
  intro k
  have hk0 : k.constantCoeff = 0 := by simp [k]
  have hu1 : IsUnit (1 - k ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  have hu2 : IsUnit ((1 - 4 * k - k ^ 2) ^ 5) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hk0]
  apply (hu1.mul hu2).mul_right_cancel
  have hi1 : (1 - k ^ 2) * (1 - k ^ 2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hk0])
  have hi2 : (1 - 4 * k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hk0])
  have h := LN_p053_qcf01_cleared K
  calc k * (1 - k ^ 2)⁻¹ * ((1 + k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹) ^ 5 *
          ((1 - k ^ 2) * (1 - 4 * k - k ^ 2) ^ 5)
      = (k * (1 + k - k ^ 2) ^ 5) * ((1 - k ^ 2) * (1 - k ^ 2)⁻¹) *
          ((1 - 4 * k - k ^ 2) * (1 - 4 * k - k ^ 2)⁻¹) ^ 5 := by ring
    _ = X * (qPochhammerInf (-X : K⟦X⟧) X) ^ 24 * (1 - k ^ 2) * (1 - 4 * k - k ^ 2) ^ 5 *
          1 * 1 ^ 5 := by rw [h, hi1, hi2]
    _ = _ := by ring

/-- Helper: `LN_p365_eq10a` in `q ↦ q⁵` variables `u = X R̃(q⁵)`, `v = X² R̃(q¹⁰)` over `ℤ⟦X⟧`. -/
private lemma p12_expand5_int :
    let u : ℤ⟦X⟧ := X * (rogersCF ℤ).expand 5 (by decide)
    let v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
    v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := by
  intro u v
  have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p365_eq10a_cleared ℤ)
  have h10 : ((rogersCF ℤ).expand 2 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h10] at h
  have hmul := congrArg (X ^ 2 * ·) h
  dsimp [u, v]
  linear_combination hmul

/-- Helper: `LN_p365_eq10a` under `q ↦ -q` in `q ↦ q⁵` variables `up = X R̃(-q⁵)`, `v = X² R̃(q¹⁰)`. -/
private lemma p12_neg_expand5_int :
    let up : ℤ⟦X⟧ := X * (negSubst ℤ (rogersCF ℤ)).expand 5 (by decide)
    let v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
    v - up ^ 2 + up * v ^ 2 * (v + up ^ 2) = 0 := by
  intro up v
  have h := congrArg (negSubst ℤ) p12_expand5_int
  have h5 : negSubst ℤ ((rogersCF ℤ).expand 5 (by decide)) =
      (negSubst ℤ (rogersCF ℤ)).expand 5 (by decide) :=
    negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ _
  have h10 : negSubst ℤ ((rogersCF ℤ).expand 10 (by decide)) =
      (rogersCF ℤ).expand 10 (by decide) :=
    negSubst_expand_even ℤ (by decide) ⟨5, rfl⟩ _
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, negSubst_X, h5, h10] at h
  dsimp [up, v]
  linear_combination h

/-- Catalog ID: LN_p205_qcf02
**Three-Variable Alternating-Sign Modular Relation** (Book p. 205, bottom right) over any
commutative ring `R`: with `R₁ = R̃(q)`, `R₋ = R̃(-q)`, `R₂ = R̃(q²)` (so `u = q^{1/5} R₁`,
`u' = S(q) = -R(-q) = q^{1/5} R₋`, `v = q^{2/5} R₂`),
`R₁ R₋ - R₂ = q R₁ R₋ R₂² (R₋ - R₁)`, equivalently `(u u' - v)/(u' - u) = u u' v²`. -/
theorem LN_p205_qcf02 :
    rogersCF R * negSubst R (rogersCF R) - (rogersCF R).expand 2 (by decide) =
      X * rogersCF R * negSubst R (rogersCF R) * ((rogersCF R).expand 2 (by decide)) ^ 2 *
        (negSubst R (rogersCF R) - rogersCF R) := by
  suffices hZ : rogersCF ℤ * negSubst ℤ (rogersCF ℤ) - (rogersCF ℤ).expand 2 (by decide) =
      X * rogersCF ℤ * negSubst ℤ (rogersCF ℤ) * ((rogersCF ℤ).expand 2 (by decide)) ^ 2 *
        (negSubst ℤ (rogersCF ℤ) - rogersCF ℤ) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
      map_rogersCF] using h
  set R1 := rogersCF ℤ
  set Rm := negSubst ℤ (rogersCF ℤ)
  set R2 := (rogersCF ℤ).expand 2 (by decide)
  set u : ℤ⟦X⟧ := X * R1.expand 5 (by decide)
  set up : ℤ⟦X⟧ := X * Rm.expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  have he1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have he2 : v - up ^ 2 + up * v ^ 2 * (v + up ^ 2) = 0 := p12_neg_expand5_int
  have hfac : -(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) = 0 := by
    rw [← ring_p205_qcf02_fac u up v, he1, he2, mul_zero, mul_zero, add_zero]
  have hca : u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v = 0 := by
    have hsum0 : (R1.expand 5 (by decide) + Rm.expand 5 (by decide)).constantCoeff ≠ 0 := by
      simp [R1, Rm]
    refine mul_left_cancel_of_constantCoeff_ne_zero hsum0 ?_
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    have hL : X * ((R1.expand 5 (by decide) + Rm.expand 5 (by decide)) *
        (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) =
        -(-(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) := by
      dsimp [u, up]; ring
    rw [hL, hfac, neg_zero]
  refine expand_injective (k := 5) (by decide) ?_
  have h10 : R2.expand 5 (by decide) = (rogersCF ℤ).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X, h10]
  refine sub_eq_zero.mp ?_
  refine mul_X_pow_cancel (k := 2) ?_
  rw [mul_zero]
  have hEq : X ^ 2 * (R1.expand 5 (by decide) * Rm.expand 5 (by decide) -
      (rogersCF ℤ).expand 10 (by decide) -
      X ^ 5 * R1.expand 5 (by decide) * Rm.expand 5 (by decide) *
        ((rogersCF ℤ).expand 10 (by decide)) ^ 2 *
        (Rm.expand 5 (by decide) - R1.expand 5 (by decide))) =
      u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v := by
    dsimp [u, up, v]; ring
  rw [hEq, hca]

/-- Catalog ID: LN_p365_eq12
**Alternating-Sign Modular Equation Relating `R(q)` and `S(q) = -R(-q)`** (Book p. 365, eq. (12))
over any commutative ring `R`: with `R₁ = R̃(q)` and `R₋ = R̃(-q)` (so `u = q^{1/5} R₁`,
`v = S(q) = q^{1/5} R₋`),
`q R₁ R₋ (R₁ - R₋)⁴ - q R₁² R₋² (R₁ - R₋)² + (1 + q² R₁⁵ R₋⁵)(R₁ - R₋) + 2 q R₁³ R₋³ = 0`. -/
theorem LN_p365_eq12 :
    let R1 : R⟦X⟧ := rogersCF R
    let Rm : R⟦X⟧ := negSubst R (rogersCF R)
    X * R1 * Rm * (R1 - Rm) ^ 4 - X * R1 ^ 2 * Rm ^ 2 * (R1 - Rm) ^ 2 +
      (1 + X ^ 2 * R1 ^ 5 * Rm ^ 5) * (R1 - Rm) + 2 * X * R1 ^ 3 * Rm ^ 3 = 0 := by
  intro R1 Rm
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let RmZ : ℤ⟦X⟧ := negSubst ℤ (rogersCF ℤ)
      X * R1Z * RmZ * (R1Z - RmZ) ^ 4 - X * R1Z ^ 2 * RmZ ^ 2 * (R1Z - RmZ) ^ 2 +
        (1 + X ^ 2 * R1Z ^ 5 * RmZ ^ 5) * (R1Z - RmZ) + 2 * X * R1Z ^ 3 * RmZ ^ 3 = 0 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, Rm, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero,
      PowerSeries.map_X, map_negSubst, map_rogersCF] using h
  set R1Z := rogersCF ℤ
  set RmZ := negSubst ℤ (rogersCF ℤ)
  set u : ℤ⟦X⟧ := X * R1Z.expand 5 (by decide)
  set up : ℤ⟦X⟧ := X * RmZ.expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  have he1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have he2 : v - up ^ 2 + up * v ^ 2 * (v + up ^ 2) = 0 := p12_neg_expand5_int
  have hsum0 : (R1Z.expand 5 (by decide) + RmZ.expand 5 (by decide)).constantCoeff ≠ 0 := by
    simp [R1Z, RmZ]
  have hca : u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v = 0 := by
    have hfac : -(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v) = 0 := by
      rw [← ring_p205_qcf02_fac u up v, he1, he2, mul_zero, mul_zero, add_zero]
    refine mul_left_cancel_of_constantCoeff_ne_zero hsum0 ?_
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    have hL : X * ((R1Z.expand 5 (by decide) + RmZ.expand 5 (by decide)) *
        (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) =
        -(-(u + up) * (u ^ 2 * up * v ^ 2 - u * up ^ 2 * v ^ 2 + u * up - v)) := by
      dsimp [u, up]; ring
    rw [hL, hfac, neg_zero]
  have hcb : u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3 = 0 := by
    have hfac : -(u + up) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3) = 0 := by
      rw [← ring_eq12_cb_fac u up v, he1, he2, sub_self]
    refine mul_left_cancel_of_constantCoeff_ne_zero hsum0 ?_
    rw [mul_zero]
    refine mul_X_cancel ?_
    rw [mul_zero]
    have hL : X * ((R1Z.expand 5 (by decide) + RmZ.expand 5 (by decide)) *
        (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3)) =
        -(-(u + up) * (u ^ 2 * v ^ 2 - u * up * v ^ 2 + u + up ^ 2 * v ^ 2 - up + v ^ 3)) := by
      dsimp [u, up]; ring
    rw [hL, hfac, neg_zero]
  have heq := ring_eq12_cert hca hcb
  refine expand_injective (k := 5) (by decide) ?_
  rw [map_zero]
  refine mul_X_cancel ?_
  rw [mul_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X]
  have hEq : X * (X ^ 5 * R1Z.expand 5 (by decide) * RmZ.expand 5 (by decide) *
      (R1Z.expand 5 (by decide) - RmZ.expand 5 (by decide)) ^ 4 -
      X ^ 5 * (R1Z.expand 5 (by decide)) ^ 2 * (RmZ.expand 5 (by decide)) ^ 2 *
        (R1Z.expand 5 (by decide) - RmZ.expand 5 (by decide)) ^ 2 +
      (1 + (X ^ 5) ^ 2 * (R1Z.expand 5 (by decide)) ^ 5 * (RmZ.expand 5 (by decide)) ^ 5) *
        (R1Z.expand 5 (by decide) - RmZ.expand 5 (by decide)) +
      2 * X ^ 5 * (R1Z.expand 5 (by decide)) ^ 3 * (RmZ.expand 5 (by decide)) ^ 3) =
      u * up * (u - up) ^ 4 - u ^ 2 * up ^ 2 * (u - up) ^ 2 +
        (1 + u ^ 5 * up ^ 5) * (u - up) + 2 * u ^ 3 * up ^ 3 := by
    dsimp [u, up]; ring
  rw [hEq, heq]

/-- Catalog ID: LN_p205_qcf01
**Three-Variable Degree-4 Modular Relation** (Book p. 205, bottom left, cleared form over any
commutative ring `R`): with `R₁ = R̃(q)`, `R₂ = R̃(q²)`, `R₄ = R̃(q⁴)` (so `u = R(q), v = R(q²),
w = R(q⁴)`), `R₄ - R₁² R₂ = q R₄ R₁ (R₄ + R₂²)`, equivalently `(w - u² v) / (w + v²) = w u`. -/
theorem LN_p205_qcf01_cleared :
    let R1 : R⟦X⟧ := rogersCF R
    let R2 : R⟦X⟧ := (rogersCF R).expand 2 (by decide)
    let R4 : R⟦X⟧ := (rogersCF R).expand 4 (by decide)
    R4 - R1 ^ 2 * R2 = X * R4 * R1 * (R4 + R2 ^ 2) := by
  intro R1 R2 R4
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let R2Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
      let R4Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 4 (by decide)
      R4Z - R1Z ^ 2 * R2Z = X * R4Z * R1Z * (R4Z + R2Z ^ 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, R2, R4, map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand,
      map_rogersCF] using h
  set u : ℤ⟦X⟧ := X * (rogersCF ℤ).expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  set w : ℤ⟦X⟧ := X ^ 4 * (rogersCF ℤ).expand 20 (by decide)
  have hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have hp2 : w - v ^ 2 - v * w ^ 2 * (w + v ^ 2) = 0 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) p12_expand5_int
    have h10 : ((rogersCF ℤ).expand 5 (by decide)).expand 2 (by decide) =
        (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    have h20 : ((rogersCF ℤ).expand 10 (by decide)).expand 2 (by decide) =
        (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    simp only [map_add, map_sub, map_mul, map_pow, map_zero, PowerSeries.expand_X, h10, h20] at h
    dsimp [v, w]
    linear_combination h
  have hmul := ring_p205_qcf01_cert hp1 hp2
  have hu : IsUnit (u * w + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [u, w]
  have ht1 : (w - u ^ 2 * v) - u * w * (w + v ^ 2) = 0 :=
    hu.mul_left_cancel (by simpa using hmul)
  refine expand_injective (k := 5) (by decide) ?_
  have h10 : ((rogersCF ℤ).expand 2 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  have h20 : ((rogersCF ℤ).expand 4 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h10, h20]
  refine sub_eq_zero.mp ?_
  refine mul_X_pow_cancel (k := 4) ?_
  rw [mul_zero]
  have hEq : X ^ 4 * ((rogersCF ℤ).expand 20 (by decide) -
      ((rogersCF ℤ).expand 5 (by decide)) ^ 2 * (rogersCF ℤ).expand 10 (by decide) -
      X ^ 5 * (rogersCF ℤ).expand 20 (by decide) * (rogersCF ℤ).expand 5 (by decide) *
        ((rogersCF ℤ).expand 20 (by decide) + ((rogersCF ℤ).expand 10 (by decide)) ^ 2)) =
      (w - u ^ 2 * v) - u * w * (w + v ^ 2) := by
    dsimp [u, v, w]; ring
  rw [hEq, ht1]

/-- Catalog ID: LN_p205_qcf01
Field-division form `(w - u² v) / (w + v²) = w u` over any field `K` of characteristic `0`. -/
theorem LN_p205_qcf01 {K : Type*} [Field K] [CharZero K] :
    let R1 : K⟦X⟧ := rogersCF K
    let R2 : K⟦X⟧ := (rogersCF K).expand 2 (by decide)
    let R4 : K⟦X⟧ := (rogersCF K).expand 4 (by decide)
    (R4 - R1 ^ 2 * R2) * (R4 + R2 ^ 2)⁻¹ = X * R4 * R1 := by
  intro R1 R2 R4
  have hu : IsUnit (R4 + R2 ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : (R4 + R2 ^ 2).constantCoeff = (2 : K) := by simp [R4, R2]; norm_num
    rw [h0]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact (eq_mul_inv_of_mul_eq hu (LN_p205_qcf01_cleared K).symm).symm

private lemma ring_eq13_ht1 {A : Type*} [CommRing A] {x r1 r2 r4 : A}
    (h : r4 - r1 ^ 2 * r2 = x ^ 5 * r4 * r1 * (r4 + r2 ^ 2)) :
    (x ^ 4 * r4 - (x * r1) ^ 2 * (x ^ 2 * r2)) -
      (x * r1) * (x ^ 4 * r4) * (x ^ 4 * r4 + (x ^ 2 * r2) ^ 2) = 0 := by
  linear_combination x ^ 4 * h

private lemma ring_eq13_goal {A : Type*} [CommRing A] {x r1 r4 : A}
    (heq : (x * r1) ^ 5 * (x ^ 4 * r4) ^ 5 + (x * r1) * (x ^ 4 * r4) +
        ((x * r1) ^ 5 + (x ^ 4 * r4) ^ 5) * ((x * r1) * (x ^ 4 * r4) - 1) -
        5 * (x * r1) ^ 2 * (x ^ 4 * r4) ^ 2 * ((x * r1) * (x ^ 4 * r4) - 1) ^ 2 = 0) :
    x ^ 5 * r1 ^ 5 * ((x ^ 5) ^ 4 * r4 ^ 5) + x ^ 5 * r1 * r4 +
      (x ^ 5 * r1 ^ 5 + (x ^ 5) ^ 4 * r4 ^ 5) * (x ^ 5 * r1 * r4 - 1) =
    5 * (x ^ 5 * r1 * r4) ^ 2 * (x ^ 5 * r1 * r4 - 1) ^ 2 := by
  linear_combination heq

/-- Catalog ID: LN_p365_eq13
**Quartic Modular Equation Relating `R(q)` and `R(q⁴)`** (Book p. 365, eq. (13)) over any
commutative ring `R`: with `U = R(q)⁵ = q R̃(q)⁵`, `W = R(q⁴)⁵ = q⁴ R̃(q⁴)⁵`, and
`P = R(q) R(q⁴) = q R̃(q) R̃(q⁴)`,
`U W + P + (U + W)(P - 1) = 5 P² (P - 1)²`. -/
theorem LN_p365_eq13 :
    let R1 : R⟦X⟧ := rogersCF R
    let R4 : R⟦X⟧ := (rogersCF R).expand 4 (by decide)
    let U : R⟦X⟧ := X * R1 ^ 5
    let W : R⟦X⟧ := X ^ 4 * R4 ^ 5
    let P : R⟦X⟧ := X * R1 * R4
    U * W + P + (U + W) * (P - 1) = 5 * P ^ 2 * (P - 1) ^ 2 := by
  intro R1 R4 U W P
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let R4Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 4 (by decide)
      let UZ : ℤ⟦X⟧ := X * R1Z ^ 5
      let WZ : ℤ⟦X⟧ := X ^ 4 * R4Z ^ 5
      let PZ : ℤ⟦X⟧ := X * R1Z * R4Z
      UZ * WZ + PZ + (UZ + WZ) * (PZ - 1) = 5 * PZ ^ 2 * (PZ - 1) ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, R4, U, W, P, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.map_X, map_expand, map_rogersCF] using h
  set u : ℤ⟦X⟧ := X * (rogersCF ℤ).expand 5 (by decide)
  set v : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  set w : ℤ⟦X⟧ := X ^ 4 * (rogersCF ℤ).expand 20 (by decide)
  have hp1 : v - u ^ 2 - u * v ^ 2 * (v + u ^ 2) = 0 := p12_expand5_int
  have ht1 : (w - u ^ 2 * v) - u * w * (w + v ^ 2) = 0 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (LN_p205_qcf01_cleared ℤ)
    have h10 : ((rogersCF ℤ).expand 2 (by decide)).expand 5 (by decide) =
        (rogersCF ℤ).expand 10 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    have h20 : ((rogersCF ℤ).expand 4 (by decide)).expand 5 (by decide) =
        (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h10, h20] at h
    exact ring_eq13_ht1 h
  have heq := ring_eq13_cert hp1 ht1
  refine expand_injective (k := 5) (by decide) ?_
  have h20 : ((rogersCF ℤ).expand 4 (by decide)).expand 5 (by decide) =
      (rogersCF ℤ).expand 20 (by decide) := expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X, h20]
  exact ring_eq13_goal heq

/-! #### Cubic Modular Equation (`LN_p365_eq11`) -/

private lemma coeff_mul_congr {f₁ f₂ g₁ g₂ : ℤ⟦X⟧} {n : ℕ}
    (hf : ∀ j ≤ n, f₁.coeff j = f₂.coeff j) (hg : ∀ j ≤ n, g₁.coeff j = g₂.coeff j) :
    (f₁ * g₁).coeff n = (f₂ * g₂).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma coeff_pow_congr {f₁ f₂ : ℤ⟦X⟧} {n : ℕ} (k : ℕ)
    (hf : ∀ j ≤ n, f₁.coeff j = f₂.coeff j) :
    ∀ j ≤ n, (f₁ ^ k).coeff j = (f₂ ^ k).coeff j := by
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hj
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr (fun i hi ↦ ih i (by omega)) (fun i hi ↦ hf i (by omega))

private lemma coeff_X_mul_congr {f₁ f₂ : ℤ⟦X⟧} {n : ℕ}
    (hf : ∀ j < n, f₁.coeff j = f₂.coeff j) :
    (X * f₁).coeff n = (X * f₂).coeff n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact hf n (Nat.lt_succ_self n)

private lemma coeff_X_pow_mul_congr {f₁ f₂ : ℤ⟦X⟧} {k n : ℕ} (hk : 1 ≤ k)
    (hf : ∀ j < n, f₁.coeff j = f₂.coeff j) :
    (X ^ k * f₁).coeff n = (X ^ k * f₂).coeff n := by
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact hf (n - k) (by omega)
  · rfl

private lemma exists_fixed_point_of_causal (F : ℤ⟦X⟧ → ℤ⟦X⟧)
    (hF : ∀ f g n, (∀ j < n, f.coeff j = g.coeff j) → (F f).coeff n = (F g).coeff n) :
    ∃ f : ℤ⟦X⟧, F f = f := by
  let approx : ℕ → ℤ⟦X⟧ := Nat.rec 0 (fun _ a ↦ F a)
  have hstab : ∀ n, ∀ j < n, (approx n).coeff j = (approx (n + 1)).coeff j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      exact hF (approx n) (approx (n + 1)) j (fun i hi ↦ ih i (by omega))
  have hge : ∀ m n, m ≤ n → ∀ j < m, (approx m).coeff j = (approx n).coeff j := by
    intro m n hmn
    induction hmn with
    | refl => intro j _; rfl
    | @step k hmk ih =>
      intro j hj
      exact (ih j hj).trans (hstab k j (lt_of_lt_of_le hj hmk))
  let f : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (approx (n + 1)).coeff n
  have hf_eq : ∀ n, ∀ j < n, f.coeff j = (approx n).coeff j := by
    intro n j hj
    simp only [f, PowerSeries.coeff_mk]
    exact hge (j + 1) n (by omega) j (Nat.lt_succ_self j)
  refine ⟨f, ?_⟩
  ext n
  have h1 : (F f).coeff n = (F (approx n)).coeff n := hF f (approx n) n (hf_eq n)
  simpa [f, approx] using h1

private def eq11_p12 {A : Type*} [CommRing A] (u1 u2 : A) : A :=
  u2 - u1 ^ 2 - u1 * u2 ^ 2 * (u2 + u1 ^ 2)
private def eq11_eq11 {A : Type*} [CommRing A] (u1 u3 : A) : A :=
  (u3 - u1 ^ 3) * (1 + u1 * u3 ^ 3) - 3 * u1 ^ 2 * u3 ^ 2
private def eq11_D {A : Type*} [CommRing A] (u1 u2 u3 : A) : A := 1 - 2 * u2 * u3 - u1 * u2 ^ 2
private def eq11_N {A : Type*} [CommRing A] (u1 u2 u3 : A) : A := -u3 ^ 2 + 2 * u1 * u2 * u3 - u1 * u2 ^ 2 * u3 ^ 2
private def eq11_N1 {A : Type*} [CommRing A] (u1 u2 u3 : A) : A := -u3 + 2 * u1 * u2 - u1 * u2 ^ 2 * u3
private def eq11_F1 {A : Type*} [CommRing A] (u1 u2 : A) : A := u2 ^ 2 + 4 * u1 ^ 2 * u2 - u1 ^ 4
private def eq11_G1 {A : Type*} [CommRing A] (u1 u2 : A) : A := u1 ^ 4 + u1 ^ 2 * u2 - u2 ^ 2
private def eq11_F3c {A : Type*} [CommRing A] (u1 u2 u3 : A) : A :=
  (u1 ^ 2 * u2 ^ 2 + u1 * u2 * u3 - u3 ^ 2) * (u2 ^ 2 * u3 ^ 2 - 3 * u2 * u3 + 1)
private def eq11_G3c {A : Type*} [CommRing A] (u1 u2 u3 : A) : A :=
  u1 ^ 2 * u2 ^ 4 * u3 ^ 2 + 2 * u1 ^ 2 * u2 ^ 3 * u3 - 4 * u1 ^ 2 * u2 ^ 2 +
  6 * u1 * u2 ^ 3 * u3 ^ 3 - 8 * u1 * u2 ^ 2 * u3 ^ 2 + 6 * u1 * u2 * u3 +
  4 * u2 ^ 2 * u3 ^ 4 - 2 * u2 * u3 ^ 3 - u3 ^ 2


private abbrev Poly1 := List ℤ

private def Poly1.trim : Poly1 → Poly1
  | [] => []
  | c :: cs =>
    match Poly1.trim cs with
    | [] => if c = 0 then [] else [c]
    | t => c :: t

private def Poly1.eval {A : Type*} [CommRing A] (u1 : A) : Poly1 → A
  | [] => 0
  | c :: cs => (c : A) + u1 * Poly1.eval u1 cs

private def Poly1.add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: Poly1.add p q

private def Poly1.neg : Poly1 → Poly1
  | [] => []
  | a :: p => (-a) :: Poly1.neg p

private def Poly1.sub (p q : Poly1) : Poly1 := Poly1.add p (Poly1.neg q)

private def Poly1.scale (k : ℤ) (p : Poly1) : Poly1 :=
  if k = 0 then [] else p.map (fun a ↦ if a = 0 then 0 else k * a)

private def Poly1.mulX (p : Poly1) : Poly1 := 0 :: p

private def Poly1.mulXpow : ℕ → Poly1 → Poly1
  | 0, p => p
  | n + 1, p => 0 :: Poly1.mulXpow n p

private def Poly1.mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q =>
    match q with
    | [] => []
    | _ =>
      if a = 0 then Poly1.mulX (Poly1.mul p q)
      else Poly1.add (Poly1.scale a q) (Poly1.mulX (Poly1.mul p q))

private lemma Poly1.eval_trim {A : Type*} [CommRing A] (u1 : A) (p : Poly1) :
    (Poly1.trim p).eval u1 = p.eval u1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Poly1.trim]
    cases ht : Poly1.trim cs with
    | nil =>
      rw [ht] at ih
      simp only [Poly1.eval] at ih ⊢
      by_cases hc : c = 0 <;> simp [Poly1.eval, hc, ← ih]
    | cons d ds =>
      rw [ht] at ih
      simp only [Poly1.eval] at ih ⊢
      rw [← ih]

private lemma Poly1.eval_add {A : Type*} [CommRing A] (u1 : A) (p q : Poly1) :
    (Poly1.add p q).eval u1 = p.eval u1 + q.eval u1 := by
  induction p generalizing q with
  | nil => simp [Poly1.add, Poly1.eval]
  | cons a p ih =>
    cases q with
    | nil => simp [Poly1.add, Poly1.eval]
    | cons b q => simp [Poly1.add, Poly1.eval, ih]; ring

private lemma Poly1.eval_neg {A : Type*} [CommRing A] (u1 : A) (p : Poly1) :
    (Poly1.neg p).eval u1 = -(p.eval u1) := by
  induction p with
  | nil => simp [Poly1.neg, Poly1.eval]
  | cons a p ih => simp [Poly1.neg, Poly1.eval, ih]; ring

private lemma Poly1.eval_sub {A : Type*} [CommRing A] (u1 : A) (p q : Poly1) :
    (Poly1.sub p q).eval u1 = p.eval u1 - q.eval u1 := by
  rw [Poly1.sub, Poly1.eval_add, Poly1.eval_neg, sub_eq_add_neg]

private lemma Poly1.eval_scale {A : Type*} [CommRing A] (u1 : A) (k : ℤ) (p : Poly1) :
    (Poly1.scale k p).eval u1 = (k : A) * p.eval u1 := by
  unfold Poly1.scale
  split_ifs with hk
  · subst hk; simp [Poly1.eval]
  · induction p with
    | nil => simp [Poly1.eval]
    | cons a p ih =>
      simp only [List.map_cons, Poly1.eval, ih]
      split_ifs with ha
      · subst ha; simp; ring
      · push_cast; ring

private lemma Poly1.eval_mulX {A : Type*} [CommRing A] (u1 : A) (p : Poly1) :
    (Poly1.mulX p).eval u1 = u1 * p.eval u1 := by
  simp [Poly1.mulX, Poly1.eval]

private lemma Poly1.eval_mulXpow {A : Type*} [CommRing A] (u1 : A) (n : ℕ) (p : Poly1) :
    (Poly1.mulXpow n p).eval u1 = u1 ^ n * p.eval u1 := by
  induction n with
  | zero => simp [Poly1.mulXpow]
  | succ n ih => simp [Poly1.mulXpow, Poly1.eval, ih, pow_succ]; ring

private lemma Poly1.eval_mul {A : Type*} [CommRing A] (u1 : A) (p q : Poly1) :
    (Poly1.mul p q).eval u1 = p.eval u1 * q.eval u1 := by
  induction p with
  | nil => simp [Poly1.mul, Poly1.eval]
  | cons a p ih =>
    cases q with
    | nil => simp [Poly1.mul, Poly1.eval]
    | cons b q =>
      simp only [Poly1.mul]
      split_ifs with ha
      · subst ha; simp [Poly1.eval, Poly1.eval_mulX, ih]; ring
      · simp [Poly1.eval, Poly1.eval_add, Poly1.eval_scale, Poly1.eval_mulX, ih]; ring

private structure Alg12 where
  c00 : Poly1
  c01 : Poly1
  c02 : Poly1
  c03 : Poly1
  c10 : Poly1
  c11 : Poly1
  c12 : Poly1
  c13 : Poly1
  c20 : Poly1
  c21 : Poly1
  c22 : Poly1
  c23 : Poly1
  deriving DecidableEq

private def Alg12.eval {A : Type*} [CommRing A] (u1 u2 u3 : A) (x : Alg12) : A :=
  x.c00.eval u1 + x.c01.eval u1 * u3 + x.c02.eval u1 * u3 ^ 2 + x.c03.eval u1 * u3 ^ 3 +
  (x.c10.eval u1 + x.c11.eval u1 * u3 + x.c12.eval u1 * u3 ^ 2 + x.c13.eval u1 * u3 ^ 3) * u2 +
  (x.c20.eval u1 + x.c21.eval u1 * u3 + x.c22.eval u1 * u3 ^ 2 + x.c23.eval u1 * u3 ^ 3) * u2 ^ 2

private def Alg12.trim (x : Alg12) : Alg12 :=
  ⟨x.c00.trim, x.c01.trim, x.c02.trim, x.c03.trim,
   x.c10.trim, x.c11.trim, x.c12.trim, x.c13.trim,
   x.c20.trim, x.c21.trim, x.c22.trim, x.c23.trim⟩

private def Alg12.zero : Alg12 := ⟨[],[],[],[],[],[],[],[],[],[],[],[]⟩

private def Alg12.add (x y : Alg12) : Alg12 :=
  ⟨x.c00.add y.c00, x.c01.add y.c01, x.c02.add y.c02, x.c03.add y.c03,
   x.c10.add y.c10, x.c11.add y.c11, x.c12.add y.c12, x.c13.add y.c13,
   x.c20.add y.c20, x.c21.add y.c21, x.c22.add y.c22, x.c23.add y.c23⟩

private def Alg12.neg (x : Alg12) : Alg12 :=
  ⟨x.c00.neg, x.c01.neg, x.c02.neg, x.c03.neg,
   x.c10.neg, x.c11.neg, x.c12.neg, x.c13.neg,
   x.c20.neg, x.c21.neg, x.c22.neg, x.c23.neg⟩

private def Alg12.sub (x y : Alg12) : Alg12 := x.add y.neg

private def Alg12.scalePoly (p : Poly1) (x : Alg12) : Alg12 :=
  match p with
  | [] => Alg12.zero
  | _ =>
    ⟨p.mul x.c00, p.mul x.c01, p.mul x.c02, p.mul x.c03,
     p.mul x.c10, p.mul x.c11, p.mul x.c12, p.mul x.c13,
     p.mul x.c20, p.mul x.c21, p.mul x.c22, p.mul x.c23⟩

private def Alg12.mulU1pow (n : ℕ) (x : Alg12) : Alg12 :=
  ⟨x.c00.mulXpow n, x.c01.mulXpow n, x.c02.mulXpow n, x.c03.mulXpow n,
   x.c10.mulXpow n, x.c11.mulXpow n, x.c12.mulXpow n, x.c13.mulXpow n,
   x.c20.mulXpow n, x.c21.mulXpow n, x.c22.mulXpow n, x.c23.mulXpow n⟩

private def Alg12.mulU1U2 (x : Alg12) : Alg12 :=
  ⟨(x.c20.mulXpow 2).neg, (x.c21.mulXpow 2).neg, (x.c22.mulXpow 2).neg, (x.c23.mulXpow 2).neg,
   x.c00.mulX.add x.c20, x.c01.mulX.add x.c21, x.c02.mulX.add x.c22, x.c03.mulX.add x.c23,
   x.c10.mulX.sub (x.c20.mulXpow 3), x.c11.mulX.sub (x.c21.mulXpow 3),
   x.c12.mulX.sub (x.c22.mulXpow 3), x.c13.mulX.sub (x.c23.mulXpow 3)⟩

private def Alg12.mulU1U3 (x : Alg12) : Alg12 :=
  ⟨x.c03.mulXpow 3, x.c00.mulX.sub x.c03, x.c01.mulX.add ((x.c03.mulXpow 2).scale 3), x.c02.mulX.add (x.c03.mulXpow 4),
   x.c13.mulXpow 3, x.c10.mulX.sub x.c13, x.c11.mulX.add ((x.c13.mulXpow 2).scale 3), x.c12.mulX.add (x.c13.mulXpow 4),
   x.c23.mulXpow 3, x.c20.mulX.sub x.c23, x.c21.mulX.add ((x.c23.mulXpow 2).scale 3), x.c22.mulX.add (x.c23.mulXpow 4)⟩

private def Alg12.mul5 (x y : Alg12) : Alg12 :=
  let y1 := y.mulU1U2
  let y2 := y1.mulU1U2
  let row0 := (y.mulU1pow 2).scalePoly x.c00 |>.add (y1.mulU1pow 1 |>.scalePoly x.c10) |>.add (y2.scalePoly x.c20)
  let row1 := (y.mulU1pow 2).scalePoly x.c01 |>.add (y1.mulU1pow 1 |>.scalePoly x.c11) |>.add (y2.scalePoly x.c21)
  let row2 := (y.mulU1pow 2).scalePoly x.c02 |>.add (y1.mulU1pow 1 |>.scalePoly x.c12) |>.add (y2.scalePoly x.c22)
  let row3 := (y.mulU1pow 2).scalePoly x.c03 |>.add (y1.mulU1pow 1 |>.scalePoly x.c13) |>.add (y2.scalePoly x.c23)
  let t0 := row0.mulU1pow 3
  let t1 := (row1.mulU1U3).mulU1pow 2
  let t2 := (row2.mulU1U3.mulU1U3).mulU1pow 1
  let t3 := row3.mulU1U3.mulU1U3.mulU1U3
  (t0.add t1 |>.add t2 |>.add t3).trim

private lemma Alg12.eval_trim {A : Type*} [CommRing A] (u1 u2 u3 : A) (x : Alg12) :
    x.trim.eval u1 u2 u3 = x.eval u1 u2 u3 := by
  simp only [Alg12.trim, Alg12.eval, Poly1.eval_trim]

private lemma Alg12.eval_zero {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    Alg12.zero.eval u1 u2 u3 = 0 := by
  simp [Alg12.zero, Alg12.eval, Poly1.eval]

private lemma Alg12.eval_add {A : Type*} [CommRing A] (u1 u2 u3 : A) (x y : Alg12) :
    (x.add y).eval u1 u2 u3 = x.eval u1 u2 u3 + y.eval u1 u2 u3 := by
  simp only [Alg12.add, Alg12.eval, Poly1.eval_add]; ring

private lemma Alg12.eval_neg {A : Type*} [CommRing A] (u1 u2 u3 : A) (x : Alg12) :
    x.neg.eval u1 u2 u3 = -(x.eval u1 u2 u3) := by
  simp only [Alg12.neg, Alg12.eval, Poly1.eval_neg]; ring

private lemma Alg12.eval_sub {A : Type*} [CommRing A] (u1 u2 u3 : A) (x y : Alg12) :
    (x.sub y).eval u1 u2 u3 = x.eval u1 u2 u3 - y.eval u1 u2 u3 := by
  rw [Alg12.sub, Alg12.eval_add, Alg12.eval_neg, sub_eq_add_neg]

private lemma Alg12.eval_scalePoly {A : Type*} [CommRing A] (u1 u2 u3 : A) (p : Poly1) (x : Alg12) :
    (x.scalePoly p).eval u1 u2 u3 = p.eval u1 * x.eval u1 u2 u3 := by
  cases p with
  | nil => simp [Alg12.scalePoly, Alg12.eval_zero, Poly1.eval]
  | cons a p => simp only [Alg12.scalePoly, Alg12.eval, Poly1.eval_mul]; ring

private lemma Alg12.eval_mulU1pow {A : Type*} [CommRing A] (u1 u2 u3 : A) (n : ℕ) (x : Alg12) :
    (x.mulU1pow n).eval u1 u2 u3 = u1 ^ n * x.eval u1 u2 u3 := by
  simp only [Alg12.mulU1pow, Alg12.eval, Poly1.eval_mulXpow]; ring

private lemma Alg12.eval_mulU1U2 {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (x : Alg12) :
    x.mulU1U2.eval u1 u2 u3 = u1 * u2 * x.eval u1 u2 u3 := by
  have hu23 : u1 * u2 ^ 3 = u2 - u1 ^ 2 - u1 ^ 3 * u2 ^ 2 := by
    have : u2 - u1 ^ 2 - u1 * u2 ^ 2 * (u2 + u1 ^ 2) = 0 := hp
    linear_combination -this
  simp only [Alg12.mulU1U2, Alg12.eval, Poly1.eval_neg, Poly1.eval_add, Poly1.eval_sub,
    Poly1.eval_mulX, Poly1.eval_mulXpow]
  linear_combination -(x.c20.eval u1 + x.c21.eval u1 * u3 + x.c22.eval u1 * u3 ^ 2 +
    x.c23.eval u1 * u3 ^ 3) * hu23

private lemma Alg12.eval_mulU1U3 {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (he : eq11_eq11 u1 u3 = 0) (x : Alg12) :
    x.mulU1U3.eval u1 u2 u3 = u1 * u3 * x.eval u1 u2 u3 := by
  have hu34 : u1 * u3 ^ 4 = -u3 + u1 ^ 3 + 3 * u1 ^ 2 * u3 ^ 2 + u1 ^ 4 * u3 ^ 3 := by
    have : (u3 - u1 ^ 3) * (1 + u1 * u3 ^ 3) - 3 * u1 ^ 2 * u3 ^ 2 = 0 := he
    linear_combination this
  simp only [Alg12.mulU1U3, Alg12.eval, Poly1.eval_add, Poly1.eval_sub, Poly1.eval_scale,
    Poly1.eval_mulX, Poly1.eval_mulXpow, Int.cast_ofNat]
  linear_combination -(x.c03.eval u1 + x.c13.eval u1 * u2 + x.c23.eval u1 * u2 ^ 2) * hu34

private lemma Alg12.eval_mul5 {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (he : eq11_eq11 u1 u3 = 0) (x y : Alg12) :
    (x.mul5 y).eval u1 u2 u3 = u1 ^ 5 * x.eval u1 u2 u3 * y.eval u1 u2 u3 := by
  dsimp only [Alg12.mul5]
  simp only [Alg12.eval_trim, Alg12.eval_add, Alg12.eval_mulU1pow, Alg12.eval_scalePoly,
    Alg12.eval_mulU1U2 hp, Alg12.eval_mulU1U3 he]
  simp only [Alg12.eval]
  ring

private def a12_D : Alg12 := ⟨[1], [], [], [], [], [-2], [], [], [0, -1], [], [], []⟩
private def a12_N : Alg12 := ⟨[], [], [-1], [], [], [0, 2], [], [], [], [], [0, -1], []⟩
private def a12_N1 : Alg12 := ⟨[], [-1], [], [], [0, 2], [], [], [], [], [0, -1], [], []⟩
private def a12_F1 : Alg12 := ⟨[0, 0, 0, 0, -1], [], [], [], [0, 0, 4], [], [], [], [1], [], [], []⟩
private def a12_G1 : Alg12 := ⟨[0, 0, 0, 0, 1], [], [], [], [0, 0, 1], [], [], [], [-1], [], [], []⟩
private def a12_u3 : Alg12 := ⟨[], [1], [], [], [], [], [], [], [], [], [], []⟩
private def a12_u3sq : Alg12 := ⟨[], [], [1], [], [], [], [], [], [], [], [], []⟩
private def a12_1u2u3 : Alg12 := ⟨[1], [], [], [], [], [1], [], [], [], [], [], []⟩
private def a12_u1DmN : Alg12 := ⟨[0, 1], [], [1], [], [], [0, -4], [], [], [0, 0, -1], [], [0, 1], []⟩
private def a12_u2 : Alg12 := ⟨[], [], [], [], [1], [], [], [], [], [], [], []⟩
private def a12_u2pu1sq : Alg12 := ⟨[0, 0, 1], [], [], [], [1], [], [], [], [], [], [], []⟩
private def a12_L2b : Alg12 := ⟨[0, -1], [], [1], [], [], [0, 1], [], [], [], [], [], []⟩
private def a12_u1u2 : Alg12 := ⟨[], [], [], [], [0, 1], [], [], [], [], [], [], []⟩
private def a12_F3a : Alg12 := ⟨[], [], [-1], [], [], [0, 1], [], [], [0, 0, 1], [], [], []⟩
private def a12_F3b : Alg12 := ⟨[1], [], [], [], [], [-3], [], [], [], [], [1], []⟩
private def a12_D2 : Alg12 := ⟨[1, 0, 0, 0, 0, 1], [0, 0, -4], [], [], [0, 0, 0, -2], [], [], [], [0, -1, 0, 0, 0, 0, 1], [0, 0, 0, -4], [4], []⟩
private def a12_D3 : Alg12 := ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, -6, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, -12], [0, 0, 8], [0, 0, 0, 0, -2, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, -12], [0, 0, 0, 24], [-8], [0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1], [0, 0, 0, 0, 6, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 0, -12], [0, 0, 0, 8]⟩
private def a12_N2 : Alg12 := ⟨[0, 0, 0, 1, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, -1], [0, 0, 3, 0, 0, 0, 0, 3], [0, 0, 0, 0, 5, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -2], [0, 0, 0, 2], [0, 0, 0, 0, 0, -6], [0, 0, -8, 0, 0, 0, 0, -2], [0, 0, 0, 0, 3, 0, 0, 0, 0, 1], [0, -3, 0, 0, 0, 0, -1], [0, 0, 0, 13, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1]⟩
private def a12_ND2 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 6, 0, 0, 0, 0, -2], [0, -1, 0, 0, 0, 0, -6, 0, 0, 0, 0, -1], [0, 0, 0, -4], [0, 0, 0, 0, 0, 8], [0, 0, -8, 0, 0, 0, 0, 4], [0, 0, 0, 0, 10, 0, 0, 0, 0, 2], [0, 8], [0, 0, 0, -8, 0, 0, 0, 0, -4], [8, 0, 0, 0, 0, 2, 0, 0, 0, 0, -2], [0, 0, -23, 0, 0, 0, 0, -8, 0, 0, 0, 0, -1], [0, 0, 0, 0, -4]⟩
private def a12_u3sqD3 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 0, 12], [0, 0, -7, 0, 0, 0, 0, -12, 0, 0, 0, 0, -1], [0, 0, 0, 0, 18, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 16], [0, 0, 0, -24], [8, 0, 0, 0, 0, 46, 0, 0, 0, 0, 2], [0, 0, -24, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 0, 0, 12], [0, 0, 0, -9, 0, 0, 0, 0, -14, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 2]⟩
private def a12_u3sqD : Alg12 := ⟨[], [], [1], [], [], [], [], [-2], [], [], [0, -1], []⟩
private def a12_Nu3D : Alg12 := ⟨[], [], [], [], [], [0, 2], [], [-2], [], [], [0, -2], []⟩
private def a12_u3N2 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1], [0, 0, 0, -4], [-1, 0, 0, 0, 0, 14, 0, 0, 0, 0, 3], [0, 0, 3, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1], [0, 0, 0, 0, -8, 0, 0, 0, 0, -2], [0, 8], [0, 0, 0, -22, 0, 0, 0, 0, -6], [0, 0, 0, 0, 0, -14, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1], [0, 0, 0, 0, -4], [0, -3, 0, 0, 0, 0, 20, 0, 0, 0, 0, 3], [0, 0, 0, 13, 0, 0, 0, 0, 10, 0, 0, 0, 0, 1]⟩
private def a12_t3 : Alg12 := ⟨[], [0, 0, 0, 0, 0, -6, 0, 0, 0, 0, -2], [0, 0, 6, 0, 0, 0, 0, 6], [0, 0, 0, 0, -22, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, -8], [0, 0, 0, 16, 0, 0, 0, 0, 4], [-8, 0, 0, 0, 0, -36], [0, 0, 32, 0, 0, 0, 0, -4], [0, 0, 0, 0, -8], [0, 8, 0, 0, 0, 0, -10, 0, 0, 0, 0, -2], [0, 0, 0, -14, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, -34, 0, 0, 0, 0, -2]⟩
private def a12_L1 : Alg12 := ⟨[0, 1], [0, 0, 0, 1], [1], [0, 0, -1], [], [0, -4], [], [2], [0, 0, -1], [0, 0, 0, 0, 1], [0, -3], [0, 0, 0, -1]⟩
private def a12_L2a : Alg12 := ⟨[], [], [], [], [0, 0, 1], [], [], [], [1], [], [], []⟩
private def a12_L2 : Alg12 := ⟨[], [0, 0, -1], [], [], [0, 0, 0, -1], [1], [0, 0, 1], [], [0, -1], [], [1], []⟩
private def a12_L1sq : Alg12 := ⟨[0, 0, 0, 2, 0, 0, 0, 0, 21, 0, 0, 0, 0, 12, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, -16, 0, 0, 0, 0, -3], [0, 0, -5, 0, 0, 0, 0, 69, 0, 0, 0, 0, 37, 0, 0, 0, 0, 3], [0, 0, 0, 0, 6, 0, 0, 0, 0, 48, 0, 0, 0, 0, 15, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -28, 0, 0, 0, 0, -22, 0, 0, 0, 0, -2], [0, 0, 0, 18, 0, 0, 0, 0, 6], [8, 0, 0, 0, 0, -94, 0, 0, 0, 0, -68, 0, 0, 0, 0, -6], [0, 0, 0, 0, 0, 0, 0, -76, 0, 0, 0, 0, -28, 0, 0, 0, 0, -2], [0, 0, 0, 0, -2, 0, 0, 0, 0, 39, 0, 0, 0, 0, 14, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, -22, 0, 0, 0, 0, -3], [0, 0, 0, -11, 0, 0, 0, 0, 125, 0, 0, 0, 0, 43, 0, 0, 0, 0, 3], [-4, 0, 0, 0, 0, 42, 0, 0, 0, 0, 72, 0, 0, 0, 0, 17, 0, 0, 0, 0, 1]⟩
private def a12_L12 : Alg12 := ⟨[0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 18, 0, 0, 0, 0, 2], [0, 0, 4, 0, 0, 0, 0, -28, 0, 0, 0, 0, -2], [0, 0, 0, 0, -4, 0, 0, 0, 0, 34, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, -2], [0, 0, 0, 4, 0, 0, 0, 0, -12], [-4, 0, 0, 0, 0, 24, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 4], [0, 0, 0, 0, 4, 0, 0, 0, 0, 40, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 22, 0, 0, 0, 0, 2], [0, 0, 0, 8, 0, 0, 0, 0, -20, 0, 0, 0, 0, -2], [4, 0, 0, 0, 0, -52, 0, 0, 0, 0, 42, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, -26, 0, 0, 0, 0, -2]⟩
private def a12_LHSa : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, -736, 0, 0, 0, 0, 4844, 0, 0, 0, 0, 14832, 0, 0, 0, 0, 1616, 0, 0, 0, 0, -60, 0, 0, 0, 0, -8], [0, 0, 0, 0, -16, 0, 0, 0, 0, 624, 0, 0, 0, 0, -4092, 0, 0, 0, 0, -9136, 0, 0, 0, 0, -4448, 0, 0, 0, 0, -596, 0, 0, 0, 0, -24], [0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, -2736, 0, 0, 0, 0, 10252, 0, 0, 0, 0, 47676, 0, 0, 0, 0, 6008, 0, 0, 0, 0, -60, 0, 0, 0, 0, -20], [0, 0, 0, 32, 0, 0, 0, 0, -656, 0, 0, 0, 0, 1180, 0, 0, 0, 0, 23708, 0, 0, 0, 0, 2804, 0, 0, 0, 0, -1524, 0, 0, 0, 0, -276, 0, 0, 0, 0, -12], [0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 1184, 0, 0, 0, 0, -7552, 0, 0, 0, 0, -18136, 0, 0, 0, 0, -968, 0, 0, 0, 0, 232, 0, 0, 0, 0, 16], [0, 0, 32, 0, 0, 0, 0, -1056, 0, 0, 0, 0, 6880, 0, 0, 0, 0, 9240, 0, 0, 0, 0, 7560, 0, 0, 0, 0, 1144, 0, 0, 0, 0, 48], [0, 0, 0, 0, -192, 0, 0, 0, 0, 4128, 0, 0, 0, 0, -16736, 0, 0, 0, 0, -59768, 0, 0, 0, 0, -5024, 0, 0, 0, 0, 464, 0, 0, 0, 0, 40], [0, -32, 0, 0, 0, 0, 576, 0, 0, 0, 0, 1056, 0, 0, 0, 0, -39608, 0, 0, 0, 0, 7296, 0, 0, 0, 0, 5304, 0, 0, 0, 0, 656, 0, 0, 0, 0, 24], [0, 0, 0, 16, 0, 0, 0, 0, -448, 0, 0, 0, 0, 2096, 0, 0, 0, 0, 7876, 0, 0, 0, 0, 23448, 0, 0, 0, 0, 5016, 0, 0, 0, 0, 356, 0, 0, 0, 0, 8], [-16, 0, 0, 0, 0, 432, 0, 0, 0, 0, -2368, 0, 0, 0, 0, -3188, 0, 0, 0, 0, -20024, 0, 0, 0, 0, -6504, 0, 0, 0, 0, -692, 0, 0, 0, 0, -24], [0, 0, 64, 0, 0, 0, 0, -1264, 0, 0, 0, 0, 3808, 0, 0, 0, 0, 19092, 0, 0, 0, 0, 74396, 0, 0, 0, 0, 16376, 0, 0, 0, 0, 1196, 0, 0, 0, 0, 28], [0, 0, 0, 0, 144, 0, 0, 0, 0, -3648, 0, 0, 0, 0, 21188, 0, 0, 0, 0, 16028, 0, 0, 0, 0, 13644, 0, 0, 0, 0, 2620, 0, 0, 0, 0, 180, 0, 0, 0, 0, 4]⟩
private def a12_u1u2N1 : Alg12 := ⟨[], [0, 0, 1], [], [], [], [-2], [], [], [0, 2], [0, 0, 0, 1], [], []⟩
private def a12_LHS : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 0, 0, 0, -11648, 0, 0, 0, 0, 58148, 0, 0, 0, 0, 168584, 0, 0, 0, 0, 87656, 0, 0, 0, 0, 21624, 0, 0, 0, 0, 2728, 0, 0, 0, 0, 168, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, -416, 0, 0, 0, 0, 10528, 0, 0, 0, 0, -55524, 0, 0, 0, 0, -111172, 0, 0, 0, 0, -6252, 0, 0, 0, 0, 8712, 0, 0, 0, 0, 1908, 0, 0, 0, 0, 148, 0, 0, 0, 0, 4], [0, 0, -32, 0, 0, 0, 0, 2368, 0, 0, 0, 0, -38560, 0, 0, 0, 0, 137928, 0, 0, 0, 0, 445788, 0, 0, 0, 0, 230272, 0, 0, 0, 0, 58364, 0, 0, 0, 0, 7644, 0, 0, 0, 0, 488, 0, 0, 0, 0, 12], [0, 0, 0, 0, 192, 0, 0, 0, 0, -2656, 0, 0, 0, 0, -18304, 0, 0, 0, 0, 229424, 0, 0, 0, 0, 409352, 0, 0, 0, 0, 173684, 0, 0, 0, 0, 34228, 0, 0, 0, 0, 3552, 0, 0, 0, 0, 188, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, -544, 0, 0, 0, 0, 13632, 0, 0, 0, 0, -58816, 0, 0, 0, 0, -268840, 0, 0, 0, 0, -146088, 0, 0, 0, 0, -38472, 0, 0, 0, 0, -5128, 0, 0, 0, 0, -328, 0, 0, 0, 0, -8], [0, 0, 0, 512, 0, 0, 0, 0, -12544, 0, 0, 0, 0, 59104, 0, 0, 0, 0, 187560, 0, 0, 0, 0, 16992, 0, 0, 0, 0, -14920, 0, 0, 0, 0, -3560, 0, 0, 0, 0, -288, 0, 0, 0, 0, -8], [32, 0, 0, 0, 0, -2624, 0, 0, 0, 0, 42240, 0, 0, 0, 0, -121632, 0, 0, 0, 0, -715920, 0, 0, 0, 0, -381640, 0, 0, 0, 0, -103320, 0, 0, 0, 0, -14336, 0, 0, 0, 0, -952, 0, 0, 0, 0, -24], [0, 0, -192, 0, 0, 0, 0, 1920, 0, 0, 0, 0, 34816, 0, 0, 0, 0, -299072, 0, 0, 0, 0, -652448, 0, 0, 0, 0, -297936, 0, 0, 0, 0, -62136, 0, 0, 0, 0, -6736, 0, 0, 0, 0, -368, 0, 0, 0, 0, -8], [0, 0, 0, 0, 96, 0, 0, 0, 0, -1280, 0, 0, 0, 0, -18336, 0, 0, 0, 0, 205180, 0, 0, 0, 0, 262608, 0, 0, 0, 0, 117600, 0, 0, 0, 0, 26144, 0, 0, 0, 0, 3040, 0, 0, 0, 0, 176, 0, 0, 0, 0, 4], [0, -96, 0, 0, 0, 0, 1376, 0, 0, 0, 0, 13184, 0, 0, 0, 0, -172380, 0, 0, 0, 0, -134932, 0, 0, 0, 0, 3996, 0, 0, 0, 0, 11776, 0, 0, 0, 0, 2180, 0, 0, 0, 0, 156, 0, 0, 0, 0, 4], [0, 0, 0, 192, 0, 0, 0, 0, 480, 0, 0, 0, 0, -83136, 0, 0, 0, 0, 536536, 0, 0, 0, 0, 687156, 0, 0, 0, 0, 309784, 0, 0, 0, 0, 70940, 0, 0, 0, 0, 8548, 0, 0, 0, 0, 512, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 1120, 0, 0, 0, 0, -22912, 0, 0, 0, 0, 58112, 0, 0, 0, 0, 588208, 0, 0, 0, 0, 618552, 0, 0, 0, 0, 224380, 0, 0, 0, 0, 40276, 0, 0, 0, 0, 3904, 0, 0, 0, 0, 196, 0, 0, 0, 0, 4]⟩
private def a12_FG : Alg12 := ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, -1], [], [], [], [0, 0, -1, 0, 0, 0, 0, 3], [], [], [], [-1, 0, 0, 0, 0, 8], [], [], []⟩
private def a12_F3c : Alg12 := ⟨[], [0, 0, 0, 0, 3], [0, -1, 0, 0, 0, 0, 1], [0, 0, 0, -1], [], [0, 0, -2], [0, 0, 0, 0, -2], [0, 4], [], [1, 0, 0, 0, 0, 3], [0, 0, -5, 0, 0, 0, 0, 1], [0, 0, 0, 0, -2]⟩
private def a12_DF3 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -3], [0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1], [0, 0, 0, 0, -7], [0, 0, 0, 0, 0, 0, 6], [0, 0, 0, -4, 0, 0, 0, 0, 6], [-2, 0, 0, 0, 0, -4, 0, 0, 0, 0, 2], [0, 0, 12, 0, 0, 0, 0, -2], [0, 0, 0, 0, -8, 0, 0, 0, 0, -4], [0, 8, 0, 0, 0, 0, -2, 0, 0, 0, 0, -3], [0, 0, 0, -17, 0, 0, 0, 0, -4, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, -9]⟩
private def a12_G3_0 : Alg12 := ⟨[], [], [-1], [], [], [0, 6], [], [], [0, 0, -4], [], [0, -8], []⟩
private def a12_G3_1a : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [0, 0, 1], [], []⟩
private def a12_G3_1b : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [1], [], []⟩
private def a12_G3_2a : Alg12 := ⟨[], [], [], [], [], [], [], [], [0, 0, 2], [], [], []⟩
private def a12_G3_2b : Alg12 := ⟨[], [], [], [], [], [1], [], [], [], [], [], []⟩
private def a12_G3_3a : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [], [0, 6], []⟩
private def a12_G3_4a : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [], [4], []⟩
private def a12_G3_5a : Alg12 := ⟨[], [], [], [], [], [], [-2], [], [], [], [], []⟩
private def a12_G3 : Alg12 := ⟨[], [0, 0, 0, 0, -2], [0, -1, 0, 0, 0, 0, 1], [0, 0, 0, -6], [], [0, 0, 8], [0, 0, 0, 0, -2], [0, 4], [], [-4, 0, 0, 0, 0, -2], [0, 0, 5, 0, 0, 0, 0, 1], [0, 0, 0, 0, -2]⟩
private def a12_Ra : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 20], [], [0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40], [0, 0, 4, 0, 0, 0, 0, -52], [], [0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 24, 0, 0, 0, 0, 4], [0, 0, 0, 8, 0, 0, 0, 0, -72, 0, 0, 0, 0, -16], [-4, 0, 0, 0, 0, 40, 0, 0, 0, 0, 16], []⟩
private def a12_Rb : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 315, 0, 0, 0, 0, 134, 0, 0, 0, 0, 21, 0, 0, 0, 0, 1], [0, 0, 0, -25, 0, 0, 0, 0, -190, 0, 0, 0, 0, 34, 0, 0, 0, 0, 16, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, -42, 0, 0, 0, 0, 897, 0, 0, 0, 0, 399, 0, 0, 0, 0, 63, 0, 0, 0, 0, 3], [0, 0, -8, 0, 0, 0, 0, 224, 0, 0, 0, 0, 682, 0, 0, 0, 0, 223, 0, 0, 0, 0, 26, 0, 0, 0, 0, 1], [0, 0, 0, 0, -24, 0, 0, 0, 0, -466, 0, 0, 0, 0, -164, 0, 0, 0, 0, -32, 0, 0, 0, 0, -2], [0, 24, 0, 0, 0, 0, 314, 0, 0, 0, 0, -70, 0, 0, 0, 0, -30, 0, 0, 0, 0, -2], [0, 0, 0, 72, 0, 0, 0, 0, -1332, 0, 0, 0, 0, -486, 0, 0, 0, 0, -96, 0, 0, 0, 0, -6], [8, 0, 0, 0, 0, -248, 0, 0, 0, 0, -928, 0, 0, 0, 0, -308, 0, 0, 0, 0, -42, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 515, 0, 0, 0, 0, 178, 0, 0, 0, 0, 23, 0, 0, 0, 0, 1], [0, 0, 0, 0, -159, 0, 0, 0, 0, -208, 0, 0, 0, 0, 60, 0, 0, 0, 0, 18, 0, 0, 0, 0, 1], [0, -24, 0, 0, 0, 0, 306, 0, 0, 0, 0, 1491, 0, 0, 0, 0, 531, 0, 0, 0, 0, 69, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 0, 0, 0, 744, 0, 0, 0, 0, 1054, 0, 0, 0, 0, 277, 0, 0, 0, 0, 28, 0, 0, 0, 0, 1]⟩

private lemma h12_D2 : a12_D.mul5 a12_D = (a12_D2.mulU1pow 5).trim := by rfl
private lemma h12_D3 : a12_D.mul5 a12_D2 = (a12_D3.mulU1pow 4).trim := by rfl
private lemma h12_N2 : a12_N.mul5 a12_N = (a12_N2.mulU1pow 4).trim := by rfl
private lemma h12_ND2 : a12_N.mul5 a12_D2 = (a12_ND2.mulU1pow 4).trim := by rfl
private lemma h12_u3sqD3 : a12_u3sq.mul5 a12_D3 = (a12_u3sqD3.mulU1pow 4).trim := by rfl
private lemma h12_u3sqD : a12_u3sq.mul5 a12_D = (a12_u3sqD.mulU1pow 5).trim := by rfl
private lemma h12_Nu3D : (a12_N.add a12_u3sqD).trim = a12_Nu3D := by rfl
private lemma h12_u3N2 : a12_u3.mul5 a12_N2 = (a12_u3N2.mulU1pow 5).trim := by rfl
private lemma h12_t3 : a12_Nu3D.mul5 a12_u3N2 = (a12_t3.mulU1pow 4).trim := by rfl
private lemma h12_p36 : ((a12_ND2.mulU1pow 1).sub a12_u3sqD3 |>.sub a12_t3).trim = Alg12.zero := by rfl
private lemma h12_L1 : a12_1u2u3.mul5 a12_u1DmN = (a12_L1.mulU1pow 5).trim := by rfl
private lemma h12_L2a : a12_u2.mul5 a12_u2pu1sq = (a12_L2a.mulU1pow 5).trim := by rfl
private lemma h12_L2 : a12_L2a.mul5 a12_L2b = (a12_L2.mulU1pow 5).trim := by rfl
private lemma h12_L1sq : a12_L1.mul5 a12_L1 = (a12_L1sq.mulU1pow 4).trim := by rfl
private lemma h12_L12 : a12_L2.mul5 a12_L1sq = (a12_L12.mulU1pow 3).trim := by rfl
private lemma h12_LHSa : a12_L12.mul5 a12_L12 = (a12_LHSa.mulU1pow 3).trim := by rfl
private lemma h12_u1u2N1 : a12_u1u2.mul5 a12_N1 = (a12_u1u2N1.mulU1pow 6).trim := by rfl
private lemma h12_LHS : a12_u1u2N1.mul5 a12_LHSa = (a12_LHS.mulU1pow 4).trim := by rfl
private lemma h12_FG : a12_F1.mul5 a12_G1 = (a12_FG.mulU1pow 4).trim := by rfl
private lemma h12_F3c : a12_F3a.mul5 a12_F3b = (a12_F3c.mulU1pow 4).trim := by rfl
private lemma h12_DF3 : a12_D.mul5 a12_F3c = (a12_DF3.mulU1pow 4).trim := by rfl
private lemma h12_G3 : ((a12_G3_0.mulU1pow 5).add (a12_G3_1a.mul5 a12_G3_1b) |>.add (a12_G3_2a.mul5 a12_G3_2b) |>.add (a12_G3_3a.mul5 a12_G3_2b) |>.add (a12_G3_4a.mul5 a12_u3sq) |>.add (a12_G3_5a.mul5 a12_u3)).trim = (a12_G3.mulU1pow 4).trim := by rfl
private lemma h12_Ra : a12_D2.mul5 a12_FG = (a12_Ra.mulU1pow 4).trim := by rfl
private lemma h12_Rb : a12_G3.mul5 a12_DF3 = (a12_Rb.mulU1pow 4).trim := by rfl
private lemma h12_RHS : a12_Ra.mul5 a12_Rb = (a12_LHS.mulU1pow 3).trim := by rfl

private lemma eq11_step_p36_alg {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (he : eq11_eq11 u1 u3 = 0) :
    u1 ^ 20 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2 - u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3 -
      u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) = 0 := by
  have ev_D : a12_D.eval u1 u2 u3 = eq11_D u1 u2 u3 := by simp [a12_D, Alg12.eval, Poly1.eval, eq11_D]; ring
  have ev_N : a12_N.eval u1 u2 u3 = eq11_N u1 u2 u3 := by simp [a12_N, Alg12.eval, Poly1.eval, eq11_N]; ring
  have ev_u3 : a12_u3.eval u1 u2 u3 = u3 := by simp [a12_u3, Alg12.eval, Poly1.eval]
  have ev_u3sq : a12_u3sq.eval u1 u2 u3 = u3 ^ 2 := by simp [a12_u3sq, Alg12.eval, Poly1.eval]
  have hD2 := congrArg (Alg12.eval u1 u2 u3) h12_D2
  have hD3 := congrArg (Alg12.eval u1 u2 u3) h12_D3
  have hN2 := congrArg (Alg12.eval u1 u2 u3) h12_N2
  have hND2 := congrArg (Alg12.eval u1 u2 u3) h12_ND2
  have hu3D3 := congrArg (Alg12.eval u1 u2 u3) h12_u3sqD3
  have hu3D := congrArg (Alg12.eval u1 u2 u3) h12_u3sqD
  have hNu3D := congrArg (Alg12.eval u1 u2 u3) h12_Nu3D
  have hu3N2 := congrArg (Alg12.eval u1 u2 u3) h12_u3N2
  have ht3 := congrArg (Alg12.eval u1 u2 u3) h12_t3
  have hp36 := congrArg (Alg12.eval u1 u2 u3) h12_p36
  simp only [Alg12.eval_mul5 hp he, Alg12.eval_trim, Alg12.eval_mulU1pow, Alg12.eval_add,
    Alg12.eval_sub, Alg12.eval_zero, ev_D, ev_N, ev_u3, ev_u3sq] at hD2 hD3 hN2 hND2 hu3D3 hu3D hNu3D hu3N2 ht3 hp36
  have eND2 : u1 ^ 10 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2) = u1 ^ 9 * a12_ND2.eval u1 u2 u3 := by
    calc u1 ^ 10 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2)
        = u1 ^ 5 * eq11_N u1 u2 u3 * (u1 ^ 5 * eq11_D u1 u2 u3 * eq11_D u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_N u1 u2 u3 * (u1 ^ 5 * a12_D2.eval u1 u2 u3) := by rw [hD2]
      _ = u1 ^ 5 * (u1 ^ 5 * eq11_N u1 u2 u3 * a12_D2.eval u1 u2 u3) := by ring
      _ = u1 ^ 5 * (u1 ^ 4 * a12_ND2.eval u1 u2 u3) := by rw [hND2]
      _ = u1 ^ 9 * a12_ND2.eval u1 u2 u3 := by ring
  have eD3 : u1 ^ 10 * (eq11_D u1 u2 u3) ^ 3 = u1 ^ 9 * a12_D3.eval u1 u2 u3 := by
    calc u1 ^ 10 * (eq11_D u1 u2 u3) ^ 3
        = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 5 * eq11_D u1 u2 u3 * eq11_D u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 5 * a12_D2.eval u1 u2 u3) := by rw [hD2]
      _ = u1 ^ 5 * (u1 ^ 5 * eq11_D u1 u2 u3 * a12_D2.eval u1 u2 u3) := by ring
      _ = u1 ^ 5 * (u1 ^ 4 * a12_D3.eval u1 u2 u3) := by rw [hD3]
      _ = u1 ^ 9 * a12_D3.eval u1 u2 u3 := by ring
  have eu3D3 : u1 ^ 15 * (u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3) = u1 ^ 13 * a12_u3sqD3.eval u1 u2 u3 := by
    calc u1 ^ 15 * (u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3)
        = u1 ^ 5 * u3 ^ 2 * (u1 ^ 10 * (eq11_D u1 u2 u3) ^ 3) := by ring
      _ = u1 ^ 5 * u3 ^ 2 * (u1 ^ 9 * a12_D3.eval u1 u2 u3) := by rw [eD3]
      _ = u1 ^ 9 * (u1 ^ 5 * u3 ^ 2 * a12_D3.eval u1 u2 u3) := by ring
      _ = u1 ^ 9 * (u1 ^ 4 * a12_u3sqD3.eval u1 u2 u3) := by rw [hu3D3]
      _ = u1 ^ 13 * a12_u3sqD3.eval u1 u2 u3 := by ring
  have eu3N2 : u1 ^ 10 * (u3 * (eq11_N u1 u2 u3) ^ 2) = u1 ^ 9 * a12_u3N2.eval u1 u2 u3 := by
    calc u1 ^ 10 * (u3 * (eq11_N u1 u2 u3) ^ 2)
        = u1 ^ 5 * u3 * (u1 ^ 5 * eq11_N u1 u2 u3 * eq11_N u1 u2 u3) := by ring
      _ = u1 ^ 5 * u3 * (u1 ^ 4 * a12_N2.eval u1 u2 u3) := by rw [hN2]
      _ = u1 ^ 4 * (u1 ^ 5 * u3 * a12_N2.eval u1 u2 u3) := by ring
      _ = u1 ^ 4 * (u1 ^ 5 * a12_u3N2.eval u1 u2 u3) := by rw [hu3N2]
      _ = u1 ^ 9 * a12_u3N2.eval u1 u2 u3 := by ring
  have eNu3D : u1 ^ 5 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3) = u1 ^ 5 * a12_Nu3D.eval u1 u2 u3 := by
    calc u1 ^ 5 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)
        = u1 ^ 5 * eq11_N u1 u2 u3 + (u1 ^ 5 * u3 ^ 2 * eq11_D u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_N u1 u2 u3 + (u1 ^ 5 * a12_u3sqD.eval u1 u2 u3) := by rw [hu3D]
      _ = u1 ^ 5 * (eq11_N u1 u2 u3 + a12_u3sqD.eval u1 u2 u3) := by ring
      _ = u1 ^ 5 * a12_Nu3D.eval u1 u2 u3 := by rw [hNu3D]
  have et3 : u1 ^ 20 * (u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) =
      u1 ^ 18 * a12_t3.eval u1 u2 u3 := by
    calc u1 ^ 20 * (u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3))
        = u1 ^ 5 * (u1 ^ 5 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) *
            (u1 ^ 10 * (u3 * (eq11_N u1 u2 u3) ^ 2)) := by ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_Nu3D.eval u1 u2 u3) * (u1 ^ 9 * a12_u3N2.eval u1 u2 u3) := by
            rw [eNu3D, eu3N2]
      _ = u1 ^ 14 * (u1 ^ 5 * a12_Nu3D.eval u1 u2 u3 * a12_u3N2.eval u1 u2 u3) := by ring
      _ = u1 ^ 14 * (u1 ^ 4 * a12_t3.eval u1 u2 u3) := by rw [ht3]
      _ = u1 ^ 18 * a12_t3.eval u1 u2 u3 := by ring
  calc u1 ^ 20 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2 - u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3 -
          u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3))
      = u1 ^ 10 * (u1 ^ 10 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2)) -
        u1 ^ 5 * (u1 ^ 15 * (u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3)) -
        u1 ^ 20 * (u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) := by ring
    _ = u1 ^ 10 * (u1 ^ 9 * a12_ND2.eval u1 u2 u3) -
        u1 ^ 5 * (u1 ^ 13 * a12_u3sqD3.eval u1 u2 u3) -
        u1 ^ 18 * a12_t3.eval u1 u2 u3 := by rw [eND2, eu3D3, et3]
    _ = u1 ^ 18 * (u1 ^ 1 * a12_ND2.eval u1 u2 u3 - a12_u3sqD3.eval u1 u2 u3 - a12_t3.eval u1 u2 u3) := by ring
    _ = 0 := by rw [hp36, mul_zero]

private lemma eq11_poly_master_alg {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (he : eq11_eq11 u1 u3 = 0) :
    u1 ^ 75 * ((((1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) ^ 2 *
        (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 *
        (u1 * u2 * eq11_N1 u1 u2 u3)) =
      u1 ^ 75 * ((eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
        eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) := by
  have ev_D : a12_D.eval u1 u2 u3 = eq11_D u1 u2 u3 := by simp [a12_D, Alg12.eval, Poly1.eval, eq11_D]; ring
  have ev_N1 : a12_N1.eval u1 u2 u3 = eq11_N1 u1 u2 u3 := by simp [a12_N1, Alg12.eval, Poly1.eval, eq11_N1]; ring
  have ev_F1 : a12_F1.eval u1 u2 u3 = eq11_F1 u1 u2 := by simp [a12_F1, Alg12.eval, Poly1.eval, eq11_F1]; ring
  have ev_G1 : a12_G1.eval u1 u2 u3 = eq11_G1 u1 u2 := by simp [a12_G1, Alg12.eval, Poly1.eval, eq11_G1]; ring
  have ev_1u2u3 : a12_1u2u3.eval u1 u2 u3 = 1 + u2 * u3 := by simp [a12_1u2u3, Alg12.eval, Poly1.eval]; ring
  have ev_u1DmN : a12_u1DmN.eval u1 u2 u3 = u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3 := by
    simp [a12_u1DmN, Alg12.eval, Poly1.eval, eq11_D, eq11_N]; ring
  have ev_u2 : a12_u2.eval u1 u2 u3 = u2 := by simp [a12_u2, Alg12.eval, Poly1.eval]
  have ev_u2pu1sq : a12_u2pu1sq.eval u1 u2 u3 = u2 + u1 ^ 2 := by simp [a12_u2pu1sq, Alg12.eval, Poly1.eval]; ring
  have ev_L2b : a12_L2b.eval u1 u2 u3 = u1 * u2 * u3 - u1 + u3 ^ 2 := by simp [a12_L2b, Alg12.eval, Poly1.eval]; ring
  have ev_u1u2 : a12_u1u2.eval u1 u2 u3 = u1 * u2 := by simp [a12_u1u2, Alg12.eval, Poly1.eval]
  have ev_F3a : a12_F3a.eval u1 u2 u3 = u1 ^ 2 * u2 ^ 2 + u1 * u2 * u3 - u3 ^ 2 := by
    simp [a12_F3a, Alg12.eval, Poly1.eval]; ring
  have ev_F3b : a12_F3b.eval u1 u2 u3 = u2 ^ 2 * u3 ^ 2 - 3 * u2 * u3 + 1 := by
    simp [a12_F3b, Alg12.eval, Poly1.eval]; ring
  have hL1 := congrArg (Alg12.eval u1 u2 u3) h12_L1
  have hL2a := congrArg (Alg12.eval u1 u2 u3) h12_L2a
  have hL2 := congrArg (Alg12.eval u1 u2 u3) h12_L2
  have hL1sq := congrArg (Alg12.eval u1 u2 u3) h12_L1sq
  have hL12 := congrArg (Alg12.eval u1 u2 u3) h12_L12
  have hLHSa := congrArg (Alg12.eval u1 u2 u3) h12_LHSa
  have hu12N1 := congrArg (Alg12.eval u1 u2 u3) h12_u1u2N1
  have hLHS := congrArg (Alg12.eval u1 u2 u3) h12_LHS
  have hD2 := congrArg (Alg12.eval u1 u2 u3) h12_D2
  have hFG := congrArg (Alg12.eval u1 u2 u3) h12_FG
  have hF3c := congrArg (Alg12.eval u1 u2 u3) h12_F3c
  have hDF3 := congrArg (Alg12.eval u1 u2 u3) h12_DF3
  have hG3 := congrArg (Alg12.eval u1 u2 u3) h12_G3
  have hRa := congrArg (Alg12.eval u1 u2 u3) h12_Ra
  have hRb := congrArg (Alg12.eval u1 u2 u3) h12_Rb
  have hRHS := congrArg (Alg12.eval u1 u2 u3) h12_RHS
  simp only [Alg12.eval_mul5 hp he, Alg12.eval_trim, Alg12.eval_mulU1pow, Alg12.eval_add,
    ev_D, ev_N1, ev_F1, ev_G1, ev_1u2u3, ev_u1DmN, ev_u2, ev_u2pu1sq, ev_L2b, ev_u1u2,
    ev_F3a, ev_F3b] at hL1 hL2a hL2 hL1sq hL12 hLHSa hu12N1 hLHS hD2 hFG hF3c hDF3 hG3 hRa hRb hRHS
  have hG3' : u1 ^ 5 * eq11_G3c u1 u2 u3 = u1 ^ 4 * a12_G3.eval u1 u2 u3 := by
    have hG3L : u1 ^ 5 * a12_G3_0.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_1a.eval u1 u2 u3 * a12_G3_1b.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_2a.eval u1 u2 u3 * a12_G3_2b.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_3a.eval u1 u2 u3 * a12_G3_2b.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_4a.eval u1 u2 u3 * a12_u3sq.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_5a.eval u1 u2 u3 * a12_u3.eval u1 u2 u3 = u1 ^ 5 * eq11_G3c u1 u2 u3 := by
      simp [a12_G3_0, a12_G3_1a, a12_G3_1b, a12_G3_2a, a12_G3_2b, a12_G3_3a, a12_G3_4a, a12_G3_5a,
        a12_u3sq, a12_u3, Alg12.eval, Poly1.eval, eq11_G3c]; ring
    rw [← hG3L]; exact hG3
  have hF3c' : u1 ^ 5 * eq11_F3c u1 u2 u3 = u1 ^ 4 * a12_F3c.eval u1 u2 u3 := by
    simpa [eq11_F3c, mul_assoc] using hF3c
  -- Chain LHS to u1^67 * a12_LHS.eval
  set L1 := (1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)
  set L2 := u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2)
  have eL2 : u1 ^ 10 * L2 = u1 ^ 10 * a12_L2.eval u1 u2 u3 := by
    calc u1 ^ 10 * L2 = u1 ^ 5 * (u1 ^ 5 * u2 * (u2 + u1 ^ 2)) * (u1 * u2 * u3 - u1 + u3 ^ 2) := by
            dsimp [L2]; ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L2a.eval u1 u2 u3) * (u1 * u2 * u3 - u1 + u3 ^ 2) := by rw [hL2a]
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L2a.eval u1 u2 u3 * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L2.eval u1 u2 u3) := by rw [hL2]
      _ = u1 ^ 10 * a12_L2.eval u1 u2 u3 := by ring
  have eL1sq : u1 ^ 15 * L1 ^ 2 = u1 ^ 14 * a12_L1sq.eval u1 u2 u3 := by
    calc u1 ^ 15 * L1 ^ 2
        = u1 ^ 5 * (u1 ^ 5 * (1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) *
            (u1 ^ 5 * (1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) := by
            dsimp [L1]; ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L1.eval u1 u2 u3) * (u1 ^ 5 * a12_L1.eval u1 u2 u3) := by rw [hL1]
      _ = u1 ^ 10 * (u1 ^ 5 * a12_L1.eval u1 u2 u3 * a12_L1.eval u1 u2 u3) := by ring
      _ = u1 ^ 10 * (u1 ^ 4 * a12_L1sq.eval u1 u2 u3) := by rw [hL1sq]
      _ = u1 ^ 14 * a12_L1sq.eval u1 u2 u3 := by ring
  have eL12 : u1 ^ 30 * (L1 ^ 2 * L2) = u1 ^ 27 * a12_L12.eval u1 u2 u3 := by
    calc u1 ^ 30 * (L1 ^ 2 * L2) = u1 ^ 5 * (u1 ^ 10 * L2) * (u1 ^ 15 * L1 ^ 2) := by ring
      _ = u1 ^ 5 * (u1 ^ 10 * a12_L2.eval u1 u2 u3) * (u1 ^ 14 * a12_L1sq.eval u1 u2 u3) := by
            rw [eL2, eL1sq]
      _ = u1 ^ 24 * (u1 ^ 5 * a12_L2.eval u1 u2 u3 * a12_L1sq.eval u1 u2 u3) := by ring
      _ = u1 ^ 24 * (u1 ^ 3 * a12_L12.eval u1 u2 u3) := by rw [hL12]
      _ = u1 ^ 27 * a12_L12.eval u1 u2 u3 := by ring
  have eLHSa : u1 ^ 65 * (L1 ^ 2 * L2) ^ 2 = u1 ^ 57 * a12_LHSa.eval u1 u2 u3 := by
    calc u1 ^ 65 * (L1 ^ 2 * L2) ^ 2 = u1 ^ 5 * (u1 ^ 30 * (L1 ^ 2 * L2)) * (u1 ^ 30 * (L1 ^ 2 * L2)) := by ring
      _ = u1 ^ 5 * (u1 ^ 27 * a12_L12.eval u1 u2 u3) * (u1 ^ 27 * a12_L12.eval u1 u2 u3) := by rw [eL12]
      _ = u1 ^ 54 * (u1 ^ 5 * a12_L12.eval u1 u2 u3 * a12_L12.eval u1 u2 u3) := by ring
      _ = u1 ^ 54 * (u1 ^ 3 * a12_LHSa.eval u1 u2 u3) := by rw [hLHSa]
      _ = u1 ^ 57 * a12_LHSa.eval u1 u2 u3 := by ring
  have eLHS : u1 ^ 75 * ((L1 ^ 2 * L2) ^ 2 * (u1 * u2 * eq11_N1 u1 u2 u3)) =
      u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by
    calc u1 ^ 75 * ((L1 ^ 2 * L2) ^ 2 * (u1 * u2 * eq11_N1 u1 u2 u3))
        = u1 ^ 5 * (u1 ^ 5 * (u1 * u2) * eq11_N1 u1 u2 u3) * (u1 ^ 65 * (L1 ^ 2 * L2) ^ 2) := by ring
      _ = u1 ^ 5 * (u1 ^ 6 * a12_u1u2N1.eval u1 u2 u3) * (u1 ^ 57 * a12_LHSa.eval u1 u2 u3) := by
            rw [hu12N1, eLHSa]
      _ = u1 ^ 63 * (u1 ^ 5 * a12_u1u2N1.eval u1 u2 u3 * a12_LHSa.eval u1 u2 u3) := by ring
      _ = u1 ^ 63 * (u1 ^ 4 * a12_LHS.eval u1 u2 u3) := by rw [hLHS]
      _ = u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by ring
  -- Chain RHS to u1^32 * a12_LHS.eval (then multiply by u1^35!)
  have eRa : u1 ^ 15 * ((eq11_D u1 u2 u3) ^ 2 * eq11_F1 u1 u2 * eq11_G1 u1 u2) =
      u1 ^ 13 * a12_Ra.eval u1 u2 u3 := by
    calc u1 ^ 15 * ((eq11_D u1 u2 u3) ^ 2 * eq11_F1 u1 u2 * eq11_G1 u1 u2)
        = u1 ^ 5 * (u1 ^ 5 * eq11_D u1 u2 u3 * eq11_D u1 u2 u3) *
            (u1 ^ 5 * eq11_F1 u1 u2 * eq11_G1 u1 u2) := by ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_D2.eval u1 u2 u3) * (u1 ^ 4 * a12_FG.eval u1 u2 u3) := by
            rw [hD2, hFG]
      _ = u1 ^ 9 * (u1 ^ 5 * a12_D2.eval u1 u2 u3 * a12_FG.eval u1 u2 u3) := by ring
      _ = u1 ^ 9 * (u1 ^ 4 * a12_Ra.eval u1 u2 u3) := by rw [hRa]
      _ = u1 ^ 13 * a12_Ra.eval u1 u2 u3 := by ring
  have eDF3 : u1 ^ 10 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3) = u1 ^ 8 * a12_DF3.eval u1 u2 u3 := by
    calc u1 ^ 10 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3)
        = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 5 * eq11_F3c u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 4 * a12_F3c.eval u1 u2 u3) := by rw [hF3c']
      _ = u1 ^ 4 * (u1 ^ 5 * eq11_D u1 u2 u3 * a12_F3c.eval u1 u2 u3) := by ring
      _ = u1 ^ 4 * (u1 ^ 4 * a12_DF3.eval u1 u2 u3) := by rw [hDF3]
      _ = u1 ^ 8 * a12_DF3.eval u1 u2 u3 := by ring
  have eRb : u1 ^ 20 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) =
      u1 ^ 16 * a12_Rb.eval u1 u2 u3 := by
    calc u1 ^ 20 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3)
        = u1 ^ 5 * (u1 ^ 5 * eq11_G3c u1 u2 u3) * (u1 ^ 10 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3)) := by ring
      _ = u1 ^ 5 * (u1 ^ 4 * a12_G3.eval u1 u2 u3) * (u1 ^ 8 * a12_DF3.eval u1 u2 u3) := by
            rw [hG3', eDF3]
      _ = u1 ^ 12 * (u1 ^ 5 * a12_G3.eval u1 u2 u3 * a12_DF3.eval u1 u2 u3) := by ring
      _ = u1 ^ 12 * (u1 ^ 4 * a12_Rb.eval u1 u2 u3) := by rw [hRb]
      _ = u1 ^ 16 * a12_Rb.eval u1 u2 u3 := by ring
  have eRHS : u1 ^ 75 * ((eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
        eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) = u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by
    calc u1 ^ 75 * ((eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
            eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3)
        = u1 ^ 35 * (u1 ^ 5 * (u1 ^ 15 * ((eq11_D u1 u2 u3) ^ 2 * eq11_F1 u1 u2 * eq11_G1 u1 u2)) *
            (u1 ^ 20 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3))) := by ring
      _ = u1 ^ 35 * (u1 ^ 5 * (u1 ^ 13 * a12_Ra.eval u1 u2 u3) * (u1 ^ 16 * a12_Rb.eval u1 u2 u3)) := by
            rw [eRa, eRb]
      _ = u1 ^ 64 * (u1 ^ 5 * a12_Ra.eval u1 u2 u3 * a12_Rb.eval u1 u2 u3) := by ring
      _ = u1 ^ 64 * (u1 ^ 3 * a12_LHS.eval u1 u2 u3) := by rw [hRHS]
      _ = u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by ring
  exact eLHS.trans eRHS.symm

private lemma eq11_bridge_hF3_poly {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    (eq11_N1 u1 u2 u3) ^ 2 + 4 * u3 * eq11_N1 u1 u2 u3 * eq11_D u1 u2 u3 -
      u3 ^ 2 * (eq11_D u1 u2 u3) ^ 2 = 4 * eq11_F3c u1 u2 u3 := by
  simp [eq11_N1, eq11_D, eq11_F3c]; ring

private lemma eq11_bridge_hG3_poly {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    u3 ^ 2 * (eq11_D u1 u2 u3) ^ 2 + u3 * eq11_N1 u1 u2 u3 * eq11_D u1 u2 u3 -
      (eq11_N1 u1 u2 u3) ^ 2 = eq11_G3c u1 u2 u3 := by
  simp [eq11_N1, eq11_D, eq11_G3c]; ring

private lemma eq11_bridge_hL2_poly {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3 =
      -2 * u3 * (u2 * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by
  simp [eq11_N, eq11_D]; ring

private lemma eq11_bridge_hLHS {A : Type*} [CommRing A] {u1 u2 u3 u6 D N N1 : A}
    (hk1 : u1 * u2 ^ 2 * (u2 + u1 ^ 2) = u2 - u1 ^ 2)
    (hk3 : u3 * u6 ^ 2 * (u6 + u3 ^ 2) = u6 - u3 ^ 2)
    (hu6 : u6 * D = N) (hN : N = u3 * N1)
    (hL2p : N + u3 ^ 2 * D = -2 * u3 * (u2 * (u1 * u2 * u3 - u1 + u3 ^ 2))) :
    let k1 := u1 * u2 ^ 2
    let k3 := u3 * u6 ^ 2
    (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
        ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4) =
      64 * u1 * u3 ^ 5 *
        ((((1 + u2 * u3) * (u1 * D - N)) ^ 2 *
          (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 * (u1 * u2 * N1)) := by
  intro k1 k3
  have h1mk1 : (1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2 = 4 * u1 ^ 2 * u2 := by
    calc (1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2
        = (u2 + u1 ^ 2) ^ 2 - (k1 * (u2 + u1 ^ 2)) ^ 2 := by ring
      _ = (u2 + u1 ^ 2) ^ 2 - (u2 - u1 ^ 2) ^ 2 := by rw [hk1]
      _ = 4 * u1 ^ 2 * u2 := by ring
  have h1mk3 : (1 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D = 4 * u3 ^ 3 * N1 := by
    calc (1 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D
        = ((u6 + u3 ^ 2) ^ 2 - (k3 * (u6 + u3 ^ 2)) ^ 2) * D := by ring
      _ = ((u6 + u3 ^ 2) ^ 2 - (u6 - u3 ^ 2) ^ 2) * D := by rw [hk3]
      _ = 4 * u3 ^ 2 * (u6 * D) := by ring
      _ = 4 * u3 ^ 2 * (u3 * N1) := by rw [hu6, hN]
      _ = 4 * u3 ^ 3 * N1 := by ring
  have hL2 : (u2 + u1 ^ 2) * (u6 + u3 ^ 2) * D =
      -2 * u3 * (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by
    calc (u2 + u1 ^ 2) * (u6 + u3 ^ 2) * D = (u2 + u1 ^ 2) * (u6 * D + u3 ^ 2 * D) := by ring
      _ = (u2 + u1 ^ 2) * (N + u3 ^ 2 * D) := by rw [hu6]
      _ = (u2 + u1 ^ 2) * (-2 * u3 * (u2 * (u1 * u2 * u3 - u1 + u3 ^ 2))) := by rw [hL2p]
      _ = -2 * u3 * (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by ring
  have hL1 : (1 + u2 * u3) * (u1 - u6) * D = (1 + u2 * u3) * (u1 * D - N) := by
    calc (1 + u2 * u3) * (u1 - u6) * D = (1 + u2 * u3) * (u1 * D - u6 * D) := by ring
      _ = (1 + u2 * u3) * (u1 * D - N) := by rw [hu6]
  have hstep1 : ∀ (P1 P3 D A1 A3 Q : A),
      P1 ^ 4 * P3 ^ 4 * D ^ 7 * (A1 * A3 * Q ^ 4) =
        (A1 * P1 ^ 2) * (A3 * P3 ^ 2 * D) * (P1 * P3 * D) ^ 2 * (Q * D) ^ 4 := by
    intro P1 P3 D A1 A3 Q; ring
  have hstep2 : ∀ (u1 u2 u3 N1 X1 X2 : A),
      (4 * u1 ^ 2 * u2) * (4 * u3 ^ 3 * N1) * (-2 * u3 * X2) ^ 2 * X1 ^ 4 =
        64 * u1 * u3 ^ 5 * ((X1 ^ 2 * X2) ^ 2 * (u1 * u2 * N1)) := by
    intro u1 u2 u3 N1 X1 X2; ring
  calc (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
          ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4)
      = ((1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2) * ((1 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D) *
          ((u2 + u1 ^ 2) * (u6 + u3 ^ 2) * D) ^ 2 *
          ((1 + u2 * u3) * (u1 - u6) * D) ^ 4 := hstep1 _ _ _ _ _ _
    _ = (4 * u1 ^ 2 * u2) * (4 * u3 ^ 3 * N1) *
          (-2 * u3 * (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 *
          ((1 + u2 * u3) * (u1 * D - N)) ^ 4 := by rw [h1mk1, h1mk3, hL2, hL1]
    _ = 64 * u1 * u3 ^ 5 *
          ((((1 + u2 * u3) * (u1 * D - N)) ^ 2 *
            (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 * (u1 * u2 * N1)) :=
          hstep2 _ _ _ _ _ _

private lemma eq11_bridge_hRHS {A : Type*} [CommRing A] {u1 u2 u3 u6 D N N1 F1 G1 F3 G3 : A}
    (hk1 : u1 * u2 ^ 2 * (u2 + u1 ^ 2) = u2 - u1 ^ 2)
    (hk3 : u3 * u6 ^ 2 * (u6 + u3 ^ 2) = u6 - u3 ^ 2)
    (hu6 : u6 * D = N) (hN : N = u3 * N1)
    (hF1p : (u2 + u1 ^ 2) ^ 2 + (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = F1)
    (hG1p : (u2 + u1 ^ 2) ^ 2 - 4 * (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = 4 * G1)
    (hF3p : N1 ^ 2 + 4 * u3 * N1 * D - u3 ^ 2 * D ^ 2 = 4 * F3)
    (hG3p : u3 ^ 2 * D ^ 2 + u3 * N1 * D - N1 ^ 2 = G3) :
    let k1 := u1 * u2 ^ 2
    let k3 := u3 * u6 ^ 2
    (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
        (u1 * u3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) =
      64 * u1 * u3 ^ 5 * (D ^ 3 * F1 * G1 * F3 * G3) := by
  intro k1 k3
  have hF1 : (1 + k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2 = F1 := by
    calc (1 + k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2
        = (u2 + u1 ^ 2) ^ 2 + (k1 * (u2 + u1 ^ 2)) * (u2 + u1 ^ 2) -
            (k1 * (u2 + u1 ^ 2)) ^ 2 := by ring
      _ = (u2 + u1 ^ 2) ^ 2 + (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 := by rw [hk1]
      _ = F1 := hF1p
  have hG1 : (1 - 4 * k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2 = 4 * G1 := by
    calc (1 - 4 * k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2
        = (u2 + u1 ^ 2) ^ 2 - 4 * (k1 * (u2 + u1 ^ 2)) * (u2 + u1 ^ 2) -
            (k1 * (u2 + u1 ^ 2)) ^ 2 := by ring
      _ = (u2 + u1 ^ 2) ^ 2 - 4 * (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 := by rw [hk1]
      _ = 4 * G1 := hG1p
  have hF3 : (1 + k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2 = 4 * u3 ^ 2 * F3 := by
    calc (1 + k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2
        = ((u6 + u3 ^ 2) ^ 2 + (k3 * (u6 + u3 ^ 2)) * (u6 + u3 ^ 2) -
            (k3 * (u6 + u3 ^ 2)) ^ 2) * D ^ 2 := by ring
      _ = ((u6 + u3 ^ 2) ^ 2 + (u6 - u3 ^ 2) * (u6 + u3 ^ 2) - (u6 - u3 ^ 2) ^ 2) * D ^ 2 := by
            rw [hk3]
      _ = (u6 * D) ^ 2 + 4 * u3 ^ 2 * (u6 * D) * D - u3 ^ 4 * D ^ 2 := by ring
      _ = u3 ^ 2 * (N1 ^ 2 + 4 * u3 * N1 * D - u3 ^ 2 * D ^ 2) := by rw [hu6, hN]; ring
      _ = 4 * u3 ^ 2 * F3 := by rw [hF3p]; ring
  have hG3 : (1 - 4 * k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2 = 4 * u3 ^ 2 * G3 := by
    calc (1 - 4 * k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2
        = ((u6 + u3 ^ 2) ^ 2 - 4 * (k3 * (u6 + u3 ^ 2)) * (u6 + u3 ^ 2) -
            (k3 * (u6 + u3 ^ 2)) ^ 2) * D ^ 2 := by ring
      _ = ((u6 + u3 ^ 2) ^ 2 - 4 * (u6 - u3 ^ 2) * (u6 + u3 ^ 2) - (u6 - u3 ^ 2) ^ 2) * D ^ 2 := by
            rw [hk3]
      _ = 4 * (u3 ^ 4 * D ^ 2 + u3 ^ 2 * (u6 * D) * D - (u6 * D) ^ 2) := by ring
      _ = 4 * u3 ^ 2 * (u3 ^ 2 * D ^ 2 + u3 * N1 * D - N1 ^ 2) := by rw [hu6, hN]; ring
      _ = 4 * u3 ^ 2 * G3 := by rw [hG3p]
  calc (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
          (u1 * u3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
            (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2))
      = u1 * u3 * D ^ 3 * ((1 + k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2) *
          ((1 - 4 * k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2) *
          ((1 + k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2) *
          ((1 - 4 * k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2) := by ring
    _ = u1 * u3 * D ^ 3 * F1 * (4 * G1) * (4 * u3 ^ 2 * F3) * (4 * u3 ^ 2 * G3) := by
          rw [hF1, hG1, hF3, hG3]
    _ = 64 * u1 * u3 ^ 5 * (D ^ 3 * F1 * G1 * F3 * G3) := by ring

private lemma eq11_bridge_eq2 {A : Type*} [CommRing A] {u1 u2 u3 u6 : A}
    (hp : eq11_p12 u1 u2 = 0)
    (hp36 : u6 - u3 ^ 2 = u3 * u6 ^ 2 * (u6 + u3 ^ 2))
    (hu6 : u6 * eq11_D u1 u2 u3 = eq11_N u1 u2 u3)
    (hM : ((((1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) ^ 2 *
        (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 *
        (u1 * u2 * eq11_N1 u1 u2 u3)) =
      (eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
        eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) :
    let k1 := u1 * u2 ^ 2
    let k3 := u3 * u6 ^ 2
    (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * (eq11_D u1 u2 u3) ^ 7 *
      ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4 -
        u1 * u3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) = 0 := by
  intro k1 k3
  have hN : eq11_N u1 u2 u3 = u3 * eq11_N1 u1 u2 u3 := by simp [eq11_N, eq11_N1]; ring
  have hk1 : u1 * u2 ^ 2 * (u2 + u1 ^ 2) = u2 - u1 ^ 2 := by
    have h : u2 - u1 ^ 2 - u1 * u2 ^ 2 * (u2 + u1 ^ 2) = 0 := hp
    linear_combination -h
  have hF1p : (u2 + u1 ^ 2) ^ 2 + (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = eq11_F1 u1 u2 := by
    simp [eq11_F1]; ring
  have hG1p : (u2 + u1 ^ 2) ^ 2 - 4 * (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = 4 * eq11_G1 u1 u2 := by
    simp [eq11_G1]; ring
  have hLHS := eq11_bridge_hLHS hk1 hp36.symm hu6 hN (eq11_bridge_hL2_poly u1 u2 u3)
  have hRHS := eq11_bridge_hRHS hk1 hp36.symm hu6 hN hF1p hG1p
    (eq11_bridge_hF3_poly u1 u2 u3) (eq11_bridge_hG3_poly u1 u2 u3)
  rw [mul_sub, hLHS, hRHS, hM, sub_self]

/-- Exact Equation (2) satisfied by the actual `(R̃(q³), R̃(q⁶))` in `ℤ⟦X⟧`, proved in 15 lines
from `LN_p236_id08_cleared`, `LN_p236_id09_cleared`, and `rr_param_k_master_int`. -/
private lemma eq11_eq2_actual :
    let R1 : ℤ⟦X⟧ := rogersCF ℤ
    let R2 : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
    let R3 : ℤ⟦X⟧ := (rogersCF ℤ).expand 3 (by decide)
    let R6 : ℤ⟦X⟧ := (rogersCF ℤ).expand 6 (by decide)
    let k1 : ℤ⟦X⟧ := X * R1 * R2 ^ 2
    let k3 : ℤ⟦X⟧ := X ^ 3 * R3 * R6 ^ 2
    (1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4 =
      R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
        (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2) := by
  intro R1 R2 R3 R6 k1 k3
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set G2 := G1.expand 2 (by decide)
  set H2 := H1.expand 2 (by decide)
  set G3 := G1.expand 3 (by decide)
  set H3 := H1.expand 3 (by decide)
  set G6 := G1.expand 6 (by decide)
  set H6 := H1.expand 6 (by decide)
  set f1 := eulerProd ℤ
  set f2 := eulerProdPow ℤ 2
  set f3 := eulerProdPow ℤ 3
  set f5 := eulerProdPow ℤ 5
  set f6 := eulerProdPow ℤ 6
  set f10 := eulerProdPow ℤ 10
  set f15 := eulerProdPow ℤ 15
  set f30 := eulerProdPow ℤ 30
  -- From id08 * id09: G1 G2 G3 G6 * (1 + X R2 R3) * (R1 - X R6) = 1
  have h0809 : G1 * G2 * G3 * G6 * ((1 + X * R2 * R3) * (R1 - X * R6)) = 1 := by
    have h8 := LN_p236_id08_cleared ℤ
    have h9 := LN_p236_id09_cleared ℤ
    have hmul : (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) *
        ((G2 * G3 + X * (H2 * H3)) * (G6 * H1 - X * (G1 * H6))) =
        (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) * 1 := by
      calc _ = (negSubst ℤ (ramanujanChi ℤ) * (G2 * G3 + X * (H2 * H3))) *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
                (G6 * H1 - X * (G1 * H6))) := by ring
        _ = (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * negSubst ℤ (ramanujanChi ℤ) := by
              rw [h8, h9]
        _ = _ := by ring
    have hu : IsUnit (negSubst ℤ (ramanujanChi ℤ) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) :=
      ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ)).mul
        ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ)))
    have hprod1 := hu.mul_left_cancel hmul
    have hR1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG ℤ
    have hR2 : R2 * G2 = H2 := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 2 (by decide)) hR1
    have hR3 : R3 * G3 = H3 := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hR1
    have hR6 : R6 * G6 = H6 := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 6 (by decide)) hR1
    calc G1 * G2 * G3 * G6 * ((1 + X * R2 * R3) * (R1 - X * R6))
        = (G2 * G3 + X * ((R2 * G2) * (R3 * G3))) *
            (G6 * (R1 * G1) - X * (G1 * (R6 * G6))) := by ring
      _ = (G2 * G3 + X * (H2 * H3)) * (G6 * H1 - X * (G1 * H6)) := by rw [hR1, hR2, hR3, hR6]
      _ = 1 := hprod1
  -- (f1 * f2)^2 * R1 * R2^2 * (1 - k1^2) = (f5 * f10)^2 * (1 + k1 - k1^2) * (1 - 4*k1 - k1^2)
  have hf12 : (f1 * f2) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2)) =
      (f5 * f10) ^ 2 * ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)) := by
    have hψφ : ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ) = f1 * f2 := by
      apply ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (k := 2) (by decide))).mul_left_cancel
      calc f1 * f2 * (ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ))
          = (f1 * ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPhi ℤ) * f2) := by ring
        _ = (f2 ^ 2) * (f1 ^ 2) := by
              rw [ramanujanPsi_mul_eulerProd ℤ, negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ]
        _ = f1 * f2 * (f1 * f2) := by ring
    have hψφ5 : (ramanujanPsi ℤ).expand 5 (by decide) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) = f5 * f10 := by
      have h := congrArg (PowerSeries.expand 5 (by decide)) hψφ
      simpa only [map_mul, f1, f2, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
    have hpsi_k := rr_param_k_master_int.2.2.2.2.1
    have hphi_k := rr_param_k_master_int.2.2.2.2.2
    calc (f1 * f2) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2))
        = (ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ)) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2)) := by
            rw [hψφ]
      _ = (R1 * R2 ^ 2 * (ramanujanPsi ℤ) ^ 2) *
            ((1 - k1 ^ 2) * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) := by ring
      _ = ((1 + k1 - k1 ^ 2) * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) *
            ((1 - 4 * k1 - k1 ^ 2) * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2) := by
            rw [← hpsi_k, hphi_k]
      _ = ((ramanujanPsi ℤ).expand 5 (by decide) *
            (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2 *
            ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)) := by ring
      _ = (f5 * f10) ^ 2 * ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)) := by rw [hψφ5]
  have hf36 : (f3 * f6) ^ 2 * (R3 * R6 ^ 2 * (1 - k3 ^ 2)) =
      (f15 * f30) ^ 2 * ((1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hf12
    have hR6' : R2.expand 3 (by decide) = R6 := expand_expand_eq ℤ (by decide) (by decide) _
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      f1, f2, f5, f10, k1, R1, hR6',
      expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 10) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using h
  -- G_j^2 * R_j * f_j = f_{5j} for j = 1, 2, 3, 6
  have hG1 : G1 ^ 2 * R1 * f1 = f5 := by
    have h1 := rogersG_mul_rogersH_mul_eulerProd ℤ
    rw [← rogersCF_eq_rogersH_div_rogersG ℤ] at h1
    calc G1 ^ 2 * R1 * f1 = G1 * (R1 * G1) * f1 := by ring
      _ = f5 := h1
  have hG2 : G2 ^ 2 * R2 * f2 = f10 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5,
      expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hG3 : G3 ^ 2 * R3 * f3 = f15 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5,
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using h
  have hG6 : G6 ^ 2 * R6 * f6 = f30 := by
    have h := congrArg (PowerSeries.expand 6 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5,
      expand_eulerProdPow ℤ (m := 5) (n := 6) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 6) (by decide)] using h
  have hGprod : (G1 * G2 * G3 * G6) ^ 4 * (R1 * R2 * R3 * R6) ^ 2 * (f1 * f2 * f3 * f6) ^ 2 =
      (f5 * f10 * f15 * f30) ^ 2 := by
    calc (G1 * G2 * G3 * G6) ^ 4 * (R1 * R2 * R3 * R6) ^ 2 * (f1 * f2 * f3 * f6) ^ 2
        = ((G1 ^ 2 * R1 * f1) * (G2 ^ 2 * R2 * f2) * (G3 ^ 2 * R3 * f3) * (G6 ^ 2 * R6 * f6)) ^ 2 := by
            ring
      _ = (f5 * f10 * f15 * f30) ^ 2 := by rw [hG1, hG2, hG3, hG6]
  have hu : IsUnit ((f5 * f10 * f15 * f30) ^ 2 * (R1 * R2 ^ 2 * R3 * R6 ^ 2)) := by
    have hf : IsUnit ((f5 * f10 * f15 * f30) ^ 2) :=
      ((((isUnit_eulerProdPow ℤ (k := 5) (by decide)).mul
        (isUnit_eulerProdPow ℤ (k := 10) (by decide))).mul
        (isUnit_eulerProdPow ℤ (k := 15) (by decide))).mul
        (isUnit_eulerProdPow ℤ (k := 30) (by decide))).pow 2
    have hR : IsUnit (R1 * R2 ^ 2 * R3 * R6 ^ 2) :=
      (((isUnit_rogersCF ℤ).mul
        (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 2)).mul
        ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ))).mul
        (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 2)
    exact hf.mul hR
  apply hu.mul_left_cancel
  have h4 := congrArg (· ^ 4) h0809
  rw [mul_pow, one_pow] at h4
  calc (f5 * f10 * f15 * f30) ^ 2 * (R1 * R2 ^ 2 * R3 * R6 ^ 2) *
          ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4)
      = ((G1 * G2 * G3 * G6) ^ 4 * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4) *
          (R1 * R2 * R3 * R6) ^ 2 *
          ((f1 * f2) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2))) *
          ((f3 * f6) ^ 2 * (R3 * R6 ^ 2 * (1 - k3 ^ 2))) := by
            rw [← hGprod]; ring
    _ = 1 * (R1 * R2 * R3 * R6) ^ 2 *
          ((f5 * f10) ^ 2 * ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2))) *
          ((f15 * f30) ^ 2 * ((1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2))) := by
            rw [h4, hf12, hf36]
    _ = (f5 * f10 * f15 * f30) ^ 2 * (R1 * R2 ^ 2 * R3 * R6 ^ 2) *
          (R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
            (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) := by ring

/-- Strong-induction uniqueness for `(R₃, R₆)` solving `p36` and Equation (2) over `ℤ⟦X⟧`. -/
private lemma eq11_pair_unique {R3 R6 R3' R6' : ℤ⟦X⟧}
    (hp : R6 - R3 ^ 2 = X ^ 3 * R3 * R6 ^ 2 * (R6 + R3 ^ 2))
    (hp' : R6' - R3' ^ 2 = X ^ 3 * R3' * R6' ^ 2 * (R6' + R3' ^ 2))
    (heq : let R1 := rogersCF ℤ; let R2 := (rogersCF ℤ).expand 2 (by decide)
      let k1 := X * R1 * R2 ^ 2; let k3 := X ^ 3 * R3 * R6 ^ 2
      (1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4 =
        R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2))
    (heq' : let R1 := rogersCF ℤ; let R2 := (rogersCF ℤ).expand 2 (by decide)
      let k1 := X * R1 * R2 ^ 2; let k3' := X ^ 3 * R3' * R6' ^ 2
      (1 - k1 ^ 2) * (1 - k3' ^ 2) * ((1 + X * R2 * R3') * (R1 - X * R6')) ^ 4 =
        R1 * R3' * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3' - k3' ^ 2) * (1 - 4 * k3' - k3' ^ 2)) :
    R3 = R3' ∧ R6 = R6' := by
  set R1 := rogersCF ℤ
  set R2 := (rogersCF ℤ).expand 2 (by decide)
  set k1 := X * R1 * R2 ^ 2
  set k3 := X ^ 3 * R3 * R6 ^ 2
  set k3' := X ^ 3 * R3' * R6' ^ 2
  have hmain : ∀ n, R3.coeff n = R3'.coeff n ∧ R6.coeff n = R6'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hk3_eq : ∀ j ≤ n, k3.coeff j = k3'.coeff j := by
        intro j hj
        dsimp [k3, k3']
        rw [mul_assoc, mul_assoc]
        refine coeff_X_pow_mul_congr (k := 3) (by decide) fun i hi ↦ ?_
        exact coeff_mul_congr (fun l hl ↦ (ih l (by omega)).1)
          (coeff_pow_congr 2 (fun l hl ↦ (ih l (by omega)).2))
      have h1k3_eq : ∀ j ≤ n, (1 - k3 ^ 2).coeff j = (1 - k3' ^ 2).coeff j := by
        intro j hj
        rw [map_sub, map_sub, coeff_pow_congr 2 hk3_eq j hj]
      have hA_eq : ∀ j ≤ n, (1 + X * R2 * R3).coeff j = (1 + X * R2 * R3').coeff j := by
        intro j hj
        rw [map_add, map_add, mul_assoc, mul_assoc]
        congr 1
        refine coeff_X_mul_congr fun i hi ↦ ?_
        exact coeff_mul_congr (fun _ _ ↦ rfl) (fun l hl ↦ (ih l (by omega)).1)
      have hB_eq : ∀ j ≤ n, (R1 - X * R6).coeff j = (R1 - X * R6').coeff j := by
        intro j hj
        rw [map_sub, map_sub]
        congr 1
        exact coeff_X_mul_congr fun i hi ↦ (ih i (by omega)).2
      have hLHS_eq : ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4).coeff n =
          ((1 - k1 ^ 2) * (1 - k3' ^ 2) * ((1 + X * R2 * R3') * (R1 - X * R6')) ^ 4).coeff n := by
        refine coeff_mul_congr ?_ ?_
        · intro j hj
          exact coeff_mul_congr (fun _ _ ↦ rfl) (fun l hl ↦ h1k3_eq l (by omega))
        · intro j hj
          exact coeff_pow_congr 4
            (fun l hl ↦ coeff_mul_congr (fun i hi ↦ hA_eq i (by omega))
              (fun i hi ↦ hB_eq i (by omega))) j hj
      set C := R1 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)
      set P3 := (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)
      set P3' := (1 + k3' - k3' ^ 2) * (1 - 4 * k3' - k3' ^ 2)
      have hP3_eq : ∀ j ≤ n, P3.coeff j = P3'.coeff j := by
        intro j hj
        refine coeff_mul_congr ?_ ?_
        · intro l hl
          simp only [map_add, map_sub, hk3_eq l (by omega), coeff_pow_congr 2 hk3_eq l (by omega)]
        · intro l hl
          simp only [map_sub, coeff_pow_congr 2 hk3_eq l (by omega),
            show (4 * k3).coeff l = (4 * k3').coeff l by
              exact coeff_mul_congr (fun _ _ ↦ rfl) (fun i hi ↦ hk3_eq i (by omega))]
      have hCP_eq : ∀ j ≤ n, (C * P3).coeff j = (C * P3').coeff j := by
        intro j hj
        exact coeff_mul_congr (fun _ _ ↦ rfl) (fun l hl ↦ hP3_eq l (by omega))
      have hCP0 : (C * P3').coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        have hk10 : k1.constantCoeff = 0 := by simp [k1]
        have hk3'0 : k3'.constantCoeff = 0 := by simp [k3']
        simp [C, P3', R1, hk10, hk3'0]
      have hR3n : R3.coeff n = R3'.coeff n := by
        have h1 : (R3 * (C * P3)).coeff n = (R3' * (C * P3')).coeff n := by
          have hr1 : R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
              (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2) = R3 * (C * P3) := by dsimp [C, P3]; ring
          have hr2 : R1 * R3' * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
              (1 + k3' - k3' ^ 2) * (1 - 4 * k3' - k3' ^ 2) = R3' * (C * P3') := by
                dsimp [C, P3']; ring
          rw [← hr1, ← hr2, ← heq, ← heq']
          exact hLHS_eq
        have h2 : (R3 * (C * P3)).coeff n = (R3 * (C * P3')).coeff n :=
          coeff_mul_congr (fun _ _ ↦ rfl) hCP_eq
        rw [h2] at h1
        have hdiff : ((R3 - R3') * (C * P3')).coeff n = 0 := by
          rw [sub_mul, map_sub, h1, sub_self]
        rw [PowerSeries.coeff_mul] at hdiff
        have hsum : ∑ p ∈ HasAntidiagonal.antidiagonal n, (R3 - R3').coeff p.1 * (C * P3').coeff p.2 =
            (R3 - R3').coeff n * (C * P3').coeff 0 := by
          rw [Finset.sum_eq_single (n, 0)]
          · intro p hp hne
            rw [HasAntidiagonal.mem_antidiagonal] at hp
            have hlt : p.1 < n := by
              have : p.1 ≠ n := fun h ↦ hne (Prod.ext h (by omega))
              omega
            rw [map_sub, (ih p.1 hlt).1, sub_self, zero_mul]
          · intro hnot; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) hnot
        rw [hsum, hCP0, mul_one, map_sub] at hdiff
        exact sub_eq_zero.mp hdiff
      have hR3_le : ∀ j ≤ n, R3.coeff j = R3'.coeff j := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact hR3n
        · exact (ih j hlt).1
      have hR6n : R6.coeff n = R6'.coeff n := by
        have hassoc : ∀ a b c d : ℤ⟦X⟧, a * b * c * d = a * (b * c * d) := fun a b c d ↦ by
          rw [mul_assoc, mul_assoc, mul_assoc]
        have h1 : R6 = R3 ^ 2 + X ^ 3 * (R3 * R6 ^ 2 * (R6 + R3 ^ 2)) := by
          have h1' : R6 - R3 ^ 2 = X ^ 3 * (R3 * R6 ^ 2 * (R6 + R3 ^ 2)) := by
            rw [hp]; exact hassoc _ _ _ _
          exact eq_add_of_sub_eq' h1'
        have h2 : R6' = R3' ^ 2 + X ^ 3 * (R3' * R6' ^ 2 * (R6' + R3' ^ 2)) := by
          have h2' : R6' - R3' ^ 2 = X ^ 3 * (R3' * R6' ^ 2 * (R6' + R3' ^ 2)) := by
            rw [hp']; exact hassoc _ _ _ _
          exact eq_add_of_sub_eq' h2'
        rw [h1, h2, map_add, map_add, coeff_pow_congr 2 hR3_le n (le_refl n)]
        congr 1
        refine coeff_X_pow_mul_congr (k := 3) (by decide) fun i hi ↦ ?_
        refine coeff_mul_congr ?_ ?_
        · intro l hl
          exact coeff_mul_congr (fun j hj ↦ (ih j (by omega)).1)
            (coeff_pow_congr 2 (fun j hj ↦ (ih j (by omega)).2))
        · intro l hl
          rw [map_add, map_add, (ih l (by omega)).2,
            coeff_pow_congr 2 (fun j hj ↦ (ih j (by omega)).1) l (le_refl l)]
      exact ⟨hR3n, hR6n⟩
  exact ⟨PowerSeries.ext fun n ↦ (hmain n).1, PowerSeries.ext fun n ↦ (hmain n).2⟩

private lemma ring_R3s_of_fix {A : Type*} [CommRing A] {x r1 r3 : A}
    (h : r3 = r1 ^ 3 + x * (3 * r1 ^ 2 * r3 ^ 2 - x * (r1 * r3 ^ 3 * (r3 - r1 ^ 3)))) :
    (r3 - r1 ^ 3) * (1 + x ^ 2 * r1 * r3 ^ 3) = 3 * x * r1 ^ 2 * r3 ^ 2 := by
  linear_combination h

private lemma ring_eq11_heq11s {A : Type*} [CommRing A] {x r1 r3 : A}
    (h : (r3 - r1 ^ 3) * (1 + (x ^ 5) ^ 2 * r1 * r3 ^ 3) = 3 * x ^ 5 * r1 ^ 2 * r3 ^ 2) :
    eq11_eq11 (x * r1) (x ^ 3 * r3) = 0 := by
  dsimp [eq11_eq11]
  linear_combination x ^ 3 * h

private lemma ring_eq11_hu6D {A : Type*} [CommRing A] {x r1 r2 r3 r6 : A}
    (h : r6 * (1 - 2 * x ^ 5 * r2 * r3 - x ^ 5 * r1 * r2 ^ 2) =
      -r3 ^ 2 + 2 * r1 * r2 * r3 - x ^ 5 * r1 * r2 ^ 2 * r3 ^ 2) :
    (x ^ 6 * r6) * eq11_D (x * r1) (x ^ 2 * r2) (x ^ 3 * r3) =
      eq11_N (x * r1) (x ^ 2 * r2) (x ^ 3 * r3) := by
  dsimp [eq11_D, eq11_N]
  linear_combination x ^ 6 * h

private lemma ring_eq11_hp36_D3 {A : Type*} [CommRing A] {u3 u6 D N : A}
    (hu6 : u6 * D = N) (h0 : N * D ^ 2 - u3 ^ 2 * D ^ 3 - u3 * N ^ 2 * (N + u3 ^ 2 * D) = 0) :
    D ^ 3 * (u6 - u3 ^ 2 - u3 * u6 ^ 2 * (u6 + u3 ^ 2)) = 0 := by
  calc D ^ 3 * (u6 - u3 ^ 2 - u3 * u6 ^ 2 * (u6 + u3 ^ 2))
      = (u6 * D) * D ^ 2 - u3 ^ 2 * D ^ 3 - u3 * (u6 * D) ^ 2 * ((u6 * D) + u3 ^ 2 * D) := by ring
    _ = 0 := by rw [hu6, h0]

private lemma ring_eq11_hp36_expand {A : Type*} [CommRing A] {x r3 r6 : A}
    (h : x ^ 6 * r6 - (x ^ 3 * r3) ^ 2 =
      (x ^ 3 * r3) * (x ^ 6 * r6) ^ 2 * (x ^ 6 * r6 + (x ^ 3 * r3) ^ 2)) :
    x ^ 6 * (r6 - r3 ^ 2 - (x ^ 5) ^ 3 * r3 * r6 ^ 2 * (r6 + r3 ^ 2)) = 0 := by
  linear_combination h

private lemma ring_eq11_hfac32 {A : Type*} [CommRing A] {x r1 r2 r3 r6 D Δ : A} :
    x ^ 32 * ((r2 + r1 ^ 2) ^ 4 * (r6 + r3 ^ 2) ^ 4 * D ^ 7 * Δ) =
      (x ^ 2 * r2 + (x * r1) ^ 2) ^ 4 * (x ^ 6 * r6 + (x ^ 3 * r3) ^ 2) ^ 4 * D ^ 7 * Δ := by
  ring

private lemma ring_eq11_heq2_pull {A : Type*} [CommRing A] {x r1 r2 r3 r6 : A}
    (h : let u1 := x * r1; let u2 := x ^ 2 * r2; let u3 := x ^ 3 * r3; let u6 := x ^ 6 * r6
      (1 - (u1 * u2 ^ 2) ^ 2) * (1 - (u3 * u6 ^ 2) ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4 -
        u1 * u3 * (1 + u1 * u2 ^ 2 - (u1 * u2 ^ 2) ^ 2) *
          (1 - 4 * (u1 * u2 ^ 2) - (u1 * u2 ^ 2) ^ 2) *
          (1 + u3 * u6 ^ 2 - (u3 * u6 ^ 2) ^ 2) *
          (1 - 4 * (u3 * u6 ^ 2) - (u3 * u6 ^ 2) ^ 2) = 0) :
    let k1 := x ^ 5 * r1 * r2 ^ 2
    let k3 := (x ^ 5) ^ 3 * r3 * r6 ^ 2
    x ^ 4 * ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4 -
      r1 * r3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
        (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) = 0 := by
  intro k1 k3
  have hk1 : k1 = (x * r1) * (x ^ 2 * r2) ^ 2 := by dsimp [k1]; ring
  have hk3 : k3 = (x ^ 3 * r3) * (x ^ 6 * r6) ^ 2 := by dsimp [k3]; ring
  have hL : x ^ 4 * ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4 =
      ((1 + (x ^ 2 * r2) * (x ^ 3 * r3)) * (x * r1 - x ^ 6 * r6)) ^ 4 := by ring
  have hR : x ^ 4 * (r1 * r3) = (x * r1) * (x ^ 3 * r3) := by ring
  rw [hk1, hk3]
  set K1 := (x * r1) * (x ^ 2 * r2) ^ 2
  set K3 := (x ^ 3 * r3) * (x ^ 6 * r6) ^ 2
  calc x ^ 4 * ((1 - K1 ^ 2) * (1 - K3 ^ 2) *
          ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4 -
          r1 * r3 * (1 + K1 - K1 ^ 2) * (1 - 4 * K1 - K1 ^ 2) *
            (1 + K3 - K3 ^ 2) * (1 - 4 * K3 - K3 ^ 2))
      = (1 - K1 ^ 2) * (1 - K3 ^ 2) * (x ^ 4 * ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4) -
          (x ^ 4 * (r1 * r3)) * (1 + K1 - K1 ^ 2) * (1 - 4 * K1 - K1 ^ 2) *
            (1 + K3 - K3 ^ 2) * (1 - 4 * K3 - K3 ^ 2) := by ring
    _ = 0 := by rw [hL, hR]; exact h

/-- Catalog ID: LN_p365_eq11
**Cubic Modular Equation Relating `R(q)` and `R(q³)`** (Book p. 365, eq. (11)) over any
commutative ring `R`: with `R₁ = R̃(q)` and `R₃ = R̃(q³)` (so `u = q^{1/5} R₁`, `v = q^{3/5} R₃`),
`(R₃ - R₁³) * (1 + q² R₁ R₃³) = 3 q R₁² R₃²`, equivalently `(v - u³)(1 + u v³) = 3 u² v²`. -/
theorem LN_p365_eq11 :
    let R1 : R⟦X⟧ := rogersCF R
    let R3 : R⟦X⟧ := (rogersCF R).expand 3 (by decide)
    (R3 - R1 ^ 3) * (1 + X ^ 2 * R1 * R3 ^ 3) = 3 * X * R1 ^ 2 * R3 ^ 2 := by
  intro R1 R3
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let R3Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 3 (by decide)
      (R3Z - R1Z ^ 3) * (1 + X ^ 2 * R1Z * R3Z ^ 3) = 3 * X * R1Z ^ 2 * R3Z ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, R3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_expand, map_rogersCF] using h
  set R1Z := rogersCF ℤ
  set R2Z := (rogersCF ℤ).expand 2 (by decide)
  set R3Z := (rogersCF ℤ).expand 3 (by decide)
  set R6Z := (rogersCF ℤ).expand 6 (by decide)
  -- Construct R3s solving (R3s - R1Z^3)(1 + X^2 R1Z R3s^3) = 3 X R1Z^2 R3s^2
  let F : ℤ⟦X⟧ → ℤ⟦X⟧ := fun f ↦
    R1Z ^ 3 + X * (3 * R1Z ^ 2 * f ^ 2 - X * (R1Z * f ^ 3 * (f - R1Z ^ 3)))
  have hF_causal : ∀ f g n, (∀ j < n, f.coeff j = g.coeff j) → (F f).coeff n = (F g).coeff n := by
    intro f g n hfg
    dsimp only [F]
    rw [map_add, map_add]
    refine congrArg ((R1Z ^ 3).coeff n + ·) ?_
    refine coeff_X_mul_congr fun i hi ↦ ?_
    rw [map_sub, map_sub]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact coeff_mul_congr (fun _ _ ↦ rfl) (coeff_pow_congr 2 (fun j hj ↦ hfg j (by omega)))
    · refine coeff_X_mul_congr fun l hl ↦ ?_
      refine coeff_mul_congr ?_ ?_
      · intro m hm
        exact coeff_mul_congr (fun _ _ ↦ rfl) (coeff_pow_congr 3 (fun j hj ↦ hfg j (by omega)))
      · intro m hm
        rw [map_sub, map_sub, hfg m (by omega)]
  obtain ⟨R3s, hR3s_fix⟩ := exists_fixed_point_of_causal F hF_causal
  have hR3s_eq : (R3s - R1Z ^ 3) * (1 + X ^ 2 * R1Z * R3s ^ 3) = 3 * X * R1Z ^ 2 * R3s ^ 2 :=
    ring_R3s_of_fix hR3s_fix.symm
  have hR3s0 : R3s.constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff hR3s_fix
    simp [F, R1Z] at h
    exact h.symm
  -- Define R6s := Ns * invOfUnit Ds 1
  set Ds : ℤ⟦X⟧ := 1 - 2 * X * R2Z * R3s - X * R1Z * R2Z ^ 2
  set Ns : ℤ⟦X⟧ := -R3s ^ 2 + 2 * R1Z * R2Z * R3s - X * R1Z * R2Z ^ 2 * R3s ^ 2
  have hDs0 : Ds.constantCoeff = 1 := by simp [Ds]
  set R6s : ℤ⟦X⟧ := Ns * PowerSeries.invOfUnit Ds 1
  have hR6s_mul : R6s * Ds = Ns := by
    dsimp [R6s]
    rw [mul_assoc, PowerSeries.invOfUnit_mul Ds 1 hDs0, mul_one]
  -- Lift to q ↦ q^5 variables u1, u2, u3s, u6s
  set u1 : ℤ⟦X⟧ := X * R1Z.expand 5 (by decide)
  set u2 : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  set u3s : ℤ⟦X⟧ := X ^ 3 * R3s.expand 5 (by decide)
  set u6s : ℤ⟦X⟧ := X ^ 6 * R6s.expand 5 (by decide)
  have hp12 : eq11_p12 u1 u2 = 0 := p12_expand5_int
  have heq11s : eq11_eq11 u1 u3s = 0 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hR3s_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h
    exact ring_eq11_heq11s h
  have hu6D : u6s * eq11_D u1 u2 u3s = eq11_N u1 u2 u3s := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hR6s_mul
    have h10 : R2Z.expand 5 (by decide) = (rogersCF ℤ).expand 10 (by decide) :=
      expand_expand_eq ℤ (by decide) (by decide) _
    simp only [Ds, Ns, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_X, h10] at h
    exact ring_eq11_hu6D h
  -- Helper: cancel u1^m = X^m * (R1Z.expand 5)^m
  have cancel_u1_pow : ∀ (m : ℕ) {a b : ℤ⟦X⟧}, u1 ^ m * a = u1 ^ m * b → a = b := by
    intro m a b h
    have hR1u : IsUnit ((R1Z.expand 5 (by decide)) ^ m) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow m
    apply hR1u.mul_left_cancel
    refine mul_X_pow_cancel (k := m) ?_
    have hu1m : u1 ^ m = X ^ m * (R1Z.expand 5 (by decide)) ^ m := mul_pow X _ m
    simpa [hu1m, mul_assoc] using h
  -- Step 1: (R3s, R6s) satisfies p36
  have hp36_u : u6s - u3s ^ 2 = u3s * u6s ^ 2 * (u6s + u3s ^ 2) := by
    have hstep := eq11_step_p36_alg hp12 heq11s
    have h0 : eq11_N u1 u2 u3s * (eq11_D u1 u2 u3s) ^ 2 - u3s ^ 2 * (eq11_D u1 u2 u3s) ^ 3 -
        u3s * (eq11_N u1 u2 u3s) ^ 2 * (eq11_N u1 u2 u3s + u3s ^ 2 * eq11_D u1 u2 u3s) = 0 :=
      cancel_u1_pow 20 (by rw [hstep, mul_zero])
    have hD3 : (eq11_D u1 u2 u3s) ^ 3 *
        (u6s - u3s ^ 2 - u3s * u6s ^ 2 * (u6s + u3s ^ 2)) = 0 :=
      ring_eq11_hp36_D3 hu6D h0
    have hDu : IsUnit ((eq11_D u1 u2 u3s) ^ 3) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [eq11_D, u1, u2, u3s]
    exact sub_eq_zero.mp (hDu.mul_left_cancel (by simpa using hD3))
  have hp36s : R6s - R3s ^ 2 = X ^ 3 * R3s * R6s ^ 2 * (R6s + R3s ^ 2) := by
    refine expand_injective (k := 5) (by decide) ?_
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X]
    refine sub_eq_zero.mp ?_
    refine mul_X_pow_cancel (k := 6) ?_
    rw [mul_zero]
    exact ring_eq11_hp36_expand hp36_u
  -- Step 2: (R3s, R6s) satisfies Equation (2)
  have heq2s : let k1 := X * R1Z * R2Z ^ 2; let k3s := X ^ 3 * R3s * R6s ^ 2
      (1 - k1 ^ 2) * (1 - k3s ^ 2) * ((1 + X * R2Z * R3s) * (R1Z - X * R6s)) ^ 4 =
        R1Z * R3s * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3s - k3s ^ 2) * (1 - 4 * k3s - k3s ^ 2) := by
    intro k1 k3s
    have hM75 := eq11_poly_master_alg hp12 heq11s
    have hM : ((((1 + u2 * u3s) * (u1 * eq11_D u1 u2 u3s - eq11_N u1 u2 u3s)) ^ 2 *
          (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3s - u1 + u3s ^ 2))) ^ 2 *
          (u1 * u2 * eq11_N1 u1 u2 u3s)) =
        (eq11_D u1 u2 u3s) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
          eq11_F3c u1 u2 u3s * eq11_G3c u1 u2 u3s :=
      cancel_u1_pow 75 hM75
    have hbr := eq11_bridge_eq2 hp12 hp36_u hu6D hM
    -- Cancel D^7 (unit), (u2 + u1^2)^4 = X^8 * (R2 + R1^2)^4, (u6s + u3s^2)^4 = X^24 * (R6s + R3s^2)^4
    have hR6s0 : R6s.constantCoeff = 1 := by
      have h := congrArg PowerSeries.constantCoeff hR6s_mul
      rw [map_mul, hDs0, mul_one] at h
      have hN0 : Ns.constantCoeff = 1 := by
        simp [Ns, R1Z, R2Z, hR3s0, map_ofNat]
      exact h.trans hN0
    have hbr0 : (1 - (u1 * u2 ^ 2) ^ 2) * (1 - (u3s * u6s ^ 2) ^ 2) *
          ((1 + u2 * u3s) * (u1 - u6s)) ^ 4 -
        u1 * u3s * (1 + u1 * u2 ^ 2 - (u1 * u2 ^ 2) ^ 2) *
          (1 - 4 * (u1 * u2 ^ 2) - (u1 * u2 ^ 2) ^ 2) *
          (1 + u3s * u6s ^ 2 - (u3s * u6s ^ 2) ^ 2) *
          (1 - 4 * (u3s * u6s ^ 2) - (u3s * u6s ^ 2) ^ 2) = 0 := by
      set Δ := (1 - (u1 * u2 ^ 2) ^ 2) * (1 - (u3s * u6s ^ 2) ^ 2) *
            ((1 + u2 * u3s) * (u1 - u6s)) ^ 4 -
          u1 * u3s * (1 + u1 * u2 ^ 2 - (u1 * u2 ^ 2) ^ 2) *
            (1 - 4 * (u1 * u2 ^ 2) - (u1 * u2 ^ 2) ^ 2) *
            (1 + u3s * u6s ^ 2 - (u3s * u6s ^ 2) ^ 2) *
            (1 - 4 * (u3s * u6s ^ 2) - (u3s * u6s ^ 2) ^ 2)
      set A := ((rogersCF ℤ).expand 10 (by decide) + (R1Z.expand 5 (by decide)) ^ 2) ^ 4 *
          (R6s.expand 5 (by decide) + (R3s.expand 5 (by decide)) ^ 2) ^ 4 *
          (eq11_D u1 u2 u3s) ^ 7
      have hA0 : A.constantCoeff ≠ 0 := by
        have hD0 : (eq11_D u1 u2 u3s).constantCoeff = 1 := by simp [eq11_D, u1, u2, u3s]
        have : A.constantCoeff = 256 := by
          simp [A, R1Z, hR3s0, hR6s0, hD0]
        rw [this]; decide
      refine mul_left_cancel_of_constantCoeff_ne_zero hA0 ?_
      rw [mul_zero]
      refine mul_X_pow_cancel (k := 32) ?_
      rw [mul_zero]
      exact (ring_eq11_hfac32 (x := X) (r1 := R1Z.expand 5 (by decide))
        (r2 := (rogersCF ℤ).expand 10 (by decide)) (r3 := R3s.expand 5 (by decide))
        (r6 := R6s.expand 5 (by decide)) (D := eq11_D u1 u2 u3s) (Δ := Δ)).trans hbr
    refine expand_injective (k := 5) (by decide) ?_
    have h10 : R2Z.expand 5 (by decide) = (rogersCF ℤ).expand 10 (by decide) :=
      expand_expand_eq ℤ (by decide) (by decide) _
    simp only [k1, k3s, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_X, h10]
    refine sub_eq_zero.mp ?_
    refine mul_X_pow_cancel (k := 4) ?_
    rw [mul_zero]
    exact ring_eq11_heq2_pull hbr0
  -- Step 3: Actual (R3Z, R6Z) satisfies p36 and Equation (2)
  have hp36_act : R6Z - R3Z ^ 2 = X ^ 3 * R3Z * R6Z ^ 2 * (R6Z + R3Z ^ 2) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p365_eq10a_cleared ℤ)
    have h6 : ((rogersCF ℤ).expand 2 (by decide)).expand 3 (by decide) = R6Z :=
      expand_expand_eq ℤ (by decide) (by decide) _
    simpa only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h6] using h
  have huniq := eq11_pair_unique hp36_act hp36s eq11_eq2_actual heq2s
  rw [huniq.1]
  exact hR3s_eq

end RRModular

/-! ### Part 4: Pentagonal Quotients, 2- & 5-Dissections, and Finite CF (`rr_cf_dissection_finite`) -/

section RRDissectionFinite

variable (R : Type*) [CommRing R]

private lemma jtpPowSeries_eq_theta1D {k r : ℕ} :
    jtpPowSeries ℤ k r = theta1D (jtpPowExp k r) sAlt := by
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt, Int.cast_id]

private lemma bound_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m + 1 := by
  by_contra h
  push Not at h
  have hgt := jtpPowExp_gt_of_natAbs_gt hr0 hrk (d := jtpPowExp k r m) h
  omega

private lemma two_mul_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    (2 : ℤ) * (jtpPowExp k r m : ℤ) = m * ((k : ℤ) * m + ((k : ℤ) - 2 * (r : ℤ))) := by
  have h1 := jtpPowExp_cast hr0 hrk m
  have h2 := two_mul_triInt m
  have h3 : (2 : ℤ) * ((k : ℤ) * (triInt m : ℤ) - (r : ℤ) * m) =
      (k : ℤ) * ((2 : ℤ) * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by ring
  rw [h2] at h3
  linarith [show (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m =
    m * ((k : ℤ) * m + ((k : ℤ) - 2 * (r : ℤ))) by ring]

private lemma eulerProdPow_five_eq_theta1D :
    eulerProdPow ℤ 5 = theta1D (fun n ↦ 5 * qPent n) sAlt := by
  rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide), eulerProd_eq_theta1D]
  ext d
  by_cases h5 : 5 ∣ d
  · obtain ⟨k, rfl⟩ := h5
    rw [PowerSeries.coeff_expand_mul, coeff_theta1D_eq_finsum bound_qPent,
      coeff_theta1D_eq_finsum (bound_mul bound_qPent (by decide : 1 ≤ 5))]
    congr 1; ext n
    have : qPent n = k ↔ 5 * qPent n = 5 * k := by omega
    simp only [this]
  · rw [PowerSeries.coeff_expand_of_not_dvd 5 (by decide) _ h5,
      coeff_theta1D_eq_finsum (bound_mul bound_qPent (by decide : 1 ≤ 5))]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    exact ite_eq_right fun h ↦ h5 ⟨qPent n, h.symm⟩

/-- Catalog ID: LN_p050_top01
**Two-Part Pentagonal/Theta Representation of `R̃(q)`** (Book p. 50, line 1, cleared form over
any commutative ring `R`):
`R̃(q) * f(-q⁵) = f(-q⁴, -q¹¹) - q f(-q, -q¹⁴)`. -/
theorem LN_p050_top01_cleared :
    rogersCF R * eulerProdPow R 5 = jtpPowSeries R 15 4 - X * jtpPowSeries R 15 1 := by
  suffices hZ : rogersCF ℤ * eulerProdPow ℤ 5 = jtpPowSeries ℤ 15 4 - X * jtpPowSeries ℤ 15 1 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, PowerSeries.map_X, map_rogersCF, map_eulerProdPow,
      map_jtpPowSeries] using h
  -- Multiply by unit G(q) * f(-q) and use 2-coset lattice bijection!
  have hunit : IsUnit (rogersG ℤ * eulerProd ℤ) := (isUnit_rogersG ℤ).mul (isUnit_eulerProd ℤ)
  apply hunit.mul_left_cancel
  have hL : rogersG ℤ * eulerProd ℤ * (rogersCF ℤ * eulerProdPow ℤ 5) =
      theta1D qB sAlt * theta1D (fun n ↦ 5 * qPent n) sAlt := by
    have hRG := rogersCF_eq_rogersH_div_rogersG ℤ
    rw [← rogersH_mul_eulerProd_eq_theta1D, ← eulerProdPow_five_eq_theta1D]
    calc rogersG ℤ * eulerProd ℤ * (rogersCF ℤ * eulerProdPow ℤ 5)
        = (rogersCF ℤ * rogersG ℤ) * eulerProd ℤ * eulerProdPow ℤ 5 := by ring
      _ = rogersH ℤ * eulerProd ℤ * eulerProdPow ℤ 5 := by rw [hRG]
  have hR : rogersG ℤ * eulerProd ℤ * (jtpPowSeries ℤ 15 4 - X * jtpPowSeries ℤ 15 1) =
      theta1D qA sAlt * theta1D (jtpPowExp 15 4) sAlt -
        X ^ 1 * (theta1D qA sAlt * theta1D (jtpPowExp 15 1) sAlt) := by
    rw [rogersG_mul_eulerProd_eq_theta1D, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D]
    ring
  rw [hL, hR]
  ext d
  rw [map_sub,
    coeff_theta1D_mul_eq_finsum bound_qB (bound_mul bound_qPent (by decide : 1 ≤ 5)),
    coeff_theta1D_mul_eq_finsum bound_qA (bound_jtpPowExp (by decide) (by decide)),
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qA (bound_jtpPowExp (by decide) (by decide))]
  have hfinL : (Function.support fun p : ℤ × ℤ ↦
      if qB p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qB (bound_mul bound_qPent (by decide : 1 ≤ 5))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR0 : (Function.support fun p : ℤ × ℤ ↦
      if qA p.1 + jtpPowExp 15 4 p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qA
      (bound_jtpPowExp (k := 15) (r := 4) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR1 : (Function.support fun p : ℤ × ℤ ↦
      if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0).Finite :=
    theta2D_support_finite bound_qA
      (bound_jtpPowExp (k := 15) (r := 1) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 1 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hfinL,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR0,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR1]
  have h1 : (∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then
        if qB p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 4 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 - 3 * p.2) / 2, (p.1 - p.2) / 2))
      (fun q ↦ ((-q.1 + 3 * q.2) / 2, (-q.1 - q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (-m - 3 * n) / 2
    set b : ℤ := (m - n) / 2
    have ha : 2 * a = -m - 3 * n := by omega
    have hb : 2 * b = m - n := by omega
    have hexp : qA a + jtpPowExp 15 4 b = qB m + 5 * qPent n := by
      have hA := two_mul_qA a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) b
      have hB := two_mul_qB m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 2) + (2 * b) * (15 * (2 * b) + 14) =
          4 * (m * (5 * m + 3) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qA a + jtpPowExp 15 4 b : ℕ) : ℤ) =
          (8 : ℤ) * ((qB m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : sAlt a * sAlt b = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  have h2 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then
        if qB p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) := by
    have hneg : -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
        ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then -(sAlt p.1 * sAlt p.2) else 0 else 0 := by
      rw [← finsum_neg_distrib]
      congr 1; ext p
      split_ifs <;> simp
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 + 3 * p.2 - 1) / 2, (-p.1 - p.2 - 1) / 2))
      (fun q ↦ ((-q.1 - 3 * q.2 - 2) / 2, (q.1 - q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (-m + 3 * n - 1) / 2
    set b : ℤ := (-m - n - 1) / 2
    have ha : 2 * a = -m + 3 * n - 1 := by omega
    have hb : 2 * b = -m - n - 1 := by omega
    have hexp : qA a + jtpPowExp 15 1 b + 1 = qB m + 5 * qPent n := by
      have hA := two_mul_qA a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) b
      have hB := two_mul_qB m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 2) + (2 * b) * (15 * (2 * b) + 26) + 8 =
          4 * (m * (5 * m + 3) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qA a + jtpPowExp 15 1 b + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qB m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : -(sAlt a * sAlt b) = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      have := sAlt_eq_neg_of_mod_two (a := a + b) (b := m + n) (by omega)
      linarith
    rw [hexp, hsgn]
  have hcancel : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 4 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qA p.1 + jtpPowExp 15 1 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 - 3 * p.2 - 1) / 2, (p.1 - p.2 - 1) / 2))
      (fun q ↦ ((-q.1 + 3 * q.2 + 1) / 2, (-q.1 - q.2 - 1) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨a, b⟩ hp
    dsimp only at hp ⊢
    set ap : ℤ := (-a - 3 * b - 1) / 2
    set bp : ℤ := (a - b - 1) / 2
    have hap : 2 * ap = -a - 3 * b - 1 := by omega
    have hbp : 2 * bp = a - b - 1 := by omega
    have hexp : qA ap + jtpPowExp 15 1 bp + 1 = qA a + jtpPowExp 15 4 b := by
      have hA := two_mul_qA a
      have hAp := two_mul_qA ap
      have hJ4 := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) b
      have hJ1 := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) bp
      have hpoly : (2 * ap) * (5 * (2 * ap) + 2) + (2 * bp) * (15 * (2 * bp) + 26) + 8 =
          4 * (a * (5 * a + 1) + b * (15 * b + 7)) := by rw [hap, hbp]; ring
      have hcast : (8 : ℤ) * ((qA ap + jtpPowExp 15 1 bp + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qA a + jtpPowExp 15 4 b : ℕ) : ℤ) := by
        push_cast; norm_num at hJ4 hJ1; linarith
      omega
    have hsgn : sAlt ap * sAlt bp = sAlt a * sAlt b := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  rw [h1, h2, hcancel]
  ring

/-- Catalog ID: LN_p050_top01
Field-division form `R̃(q) = (f(-q⁴, -q¹¹) - q f(-q, -q¹⁴)) / f(-q⁵)` over any field `K`. -/
theorem LN_p050_top01 {K : Type*} [Field K] :
    rogersCF K = (jtpPowSeries K 15 4 - X * jtpPowSeries K 15 1) * (eulerProdPow K 5)⁻¹ :=
  eq_mul_inv_of_mul_eq (isUnit_eulerProdPow K (k := 5) (by decide)) (LN_p050_top01_cleared K)

/-- Catalog ID: LN_p050_top02
**Two-Part Pentagonal/Theta Representation of `1 / R̃(q)`** (Book p. 50, line 2, cleared form over
any commutative ring `R`):
`f(-q⁵) = R̃(q) * (f(-q⁷, -q⁸) + q f(-q², -q¹³))`. -/
theorem LN_p050_top02_cleared :
    eulerProdPow R 5 = rogersCF R * (jtpPowSeries R 15 7 + X * jtpPowSeries R 15 2) := by
  suffices hZ : eulerProdPow ℤ 5 = rogersCF ℤ * (jtpPowSeries ℤ 15 7 + X * jtpPowSeries ℤ 15 2) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, PowerSeries.map_X, map_rogersCF, map_eulerProdPow,
      map_jtpPowSeries] using h
  have hunit : IsUnit (rogersG ℤ * eulerProd ℤ) := (isUnit_rogersG ℤ).mul (isUnit_eulerProd ℤ)
  apply hunit.mul_left_cancel
  have hL : rogersG ℤ * eulerProd ℤ * eulerProdPow ℤ 5 =
      theta1D qA sAlt * theta1D (fun n ↦ 5 * qPent n) sAlt := by
    rw [rogersG_mul_eulerProd_eq_theta1D, eulerProdPow_five_eq_theta1D]
  have hR : rogersG ℤ * eulerProd ℤ * (rogersCF ℤ * (jtpPowSeries ℤ 15 7 + X * jtpPowSeries ℤ 15 2)) =
      theta1D qB sAlt * theta1D (jtpPowExp 15 7) sAlt +
        X ^ 1 * (theta1D qB sAlt * theta1D (jtpPowExp 15 2) sAlt) := by
    have hRG := rogersCF_eq_rogersH_div_rogersG ℤ
    rw [← rogersH_mul_eulerProd_eq_theta1D, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D]
    calc rogersG ℤ * eulerProd ℤ *
            (rogersCF ℤ * (theta1D (jtpPowExp 15 7) sAlt + X * theta1D (jtpPowExp 15 2) sAlt))
        = (rogersCF ℤ * rogersG ℤ) * eulerProd ℤ *
            (theta1D (jtpPowExp 15 7) sAlt + X * theta1D (jtpPowExp 15 2) sAlt) := by ring
      _ = rogersH ℤ * eulerProd ℤ *
            (theta1D (jtpPowExp 15 7) sAlt + X * theta1D (jtpPowExp 15 2) sAlt) := by rw [hRG]
      _ = _ := by ring
  rw [hL, hR]
  ext d
  rw [map_add,
    coeff_theta1D_mul_eq_finsum bound_qA (bound_mul bound_qPent (by decide : 1 ≤ 5)),
    coeff_theta1D_mul_eq_finsum bound_qB (bound_jtpPowExp (by decide) (by decide)),
    coeff_X_pow_mul_theta1D_mul_eq_finsum bound_qB (bound_jtpPowExp (by decide) (by decide))]
  have hfinL : (Function.support fun p : ℤ × ℤ ↦
      if qA p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qA (bound_mul bound_qPent (by decide : 1 ≤ 5))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR0 : (Function.support fun p : ℤ × ℤ ↦
      if qB p.1 + jtpPowExp 15 7 p.2 = d then sAlt p.1 * sAlt p.2 else 0).Finite := by
    simpa using theta2D_support_finite bound_qB
      (bound_jtpPowExp (k := 15) (r := 7) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 0 d
  have hfinR1 : (Function.support fun p : ℤ × ℤ ↦
      if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0).Finite :=
    theta2D_support_finite bound_qB
      (bound_jtpPowExp (k := 15) (r := 2) (by decide) (by decide))
      (fun p ↦ sAlt p.1 * sAlt p.2) 1 d
  rw [finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 - p.2) % 2 = 0) hfinL,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR0,
    finsum_split_pred (fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) hfinR1]
  have h1 : (∑ᶠ p : ℤ × ℤ, if (p.1 - p.2) % 2 = 0 then
        if qA p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 7 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((p.1 - 3 * p.2) / 2, (-p.1 - p.2) / 2))
      (fun q ↦ ((q.1 - 3 * q.2) / 2, (-q.1 - q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (m - 3 * n) / 2
    set b : ℤ := (-m - n) / 2
    have ha : 2 * a = m - 3 * n := by omega
    have hb : 2 * b = -m - n := by omega
    have hexp : qB a + jtpPowExp 15 7 b = qA m + 5 * qPent n := by
      have hB := two_mul_qB a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 7) (by decide) (by decide) b
      have hA := two_mul_qA m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 6) + (2 * b) * (15 * (2 * b) + 2) =
          4 * (m * (5 * m + 1) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qB a + jtpPowExp 15 7 b : ℕ) : ℤ) =
          (8 : ℤ) * ((qA m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : sAlt a * sAlt b = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  have h2 : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 - p.2) % 2 = 0 then
        if qA p.1 + 5 * qPent p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      ∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0 := by
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((p.1 + 3 * p.2 - 1) / 2, (-p.1 + p.2 - 1) / 2))
      (fun q ↦ ((q.1 - 3 * q.2 - 1) / 2, (q.1 + q.2 + 1) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨m, n⟩ hp
    dsimp only at hp ⊢
    set a : ℤ := (m + 3 * n - 1) / 2
    set b : ℤ := (-m + n - 1) / 2
    have ha : 2 * a = m + 3 * n - 1 := by omega
    have hb : 2 * b = -m + n - 1 := by omega
    have hexp : qB a + jtpPowExp 15 2 b + 1 = qA m + 5 * qPent n := by
      have hB := two_mul_qB a
      have hJ := two_mul_jtpPowExp (k := 15) (r := 2) (by decide) (by decide) b
      have hA := two_mul_qA m
      have hP := two_mul_qPent n
      have hpoly : (2 * a) * (5 * (2 * a) + 6) + (2 * b) * (15 * (2 * b) + 22) + 8 =
          4 * (m * (5 * m + 1) + 5 * (n * (3 * n - 1))) := by rw [ha, hb]; ring
      have hcast : (8 : ℤ) * ((qB a + jtpPowExp 15 2 b + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qA m + 5 * qPent n : ℕ) : ℤ) := by
        push_cast; norm_num at hJ; linarith
      omega
    have hsgn : sAlt a * sAlt b = sAlt m * sAlt n := by
      rw [← sAlt_add, ← sAlt_add]
      exact sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
  have hcancel : (∑ᶠ p : ℤ × ℤ, if ¬ (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 7 p.2 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
      -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) := by
    have hneg : -(∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then sAlt p.1 * sAlt p.2 else 0 else 0) =
        ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          if qB p.1 + jtpPowExp 15 2 p.2 + 1 = d then -(sAlt p.1 * sAlt p.2) else 0 else 0 := by
      rw [← finsum_neg_distrib]
      congr 1; ext p
      split_ifs <;> simp
    rw [hneg]
    refine finsum_pred_eq_finsum_pred
      (fun p ↦ ((-p.1 - 3 * p.2 - 1) / 2, (-p.1 + p.2 - 1) / 2))
      (fun q ↦ ((-q.1 - 3 * q.2 - 2) / 2, (-q.1 + q.2) / 2))
      (fun p hp ↦ by dsimp at hp ⊢; omega)
      (fun q hq ↦ by dsimp at hq ⊢; omega)
      (fun p hp ↦ by ext <;> dsimp at hp ⊢ <;> omega)
      (fun q hq ↦ by ext <;> dsimp at hq ⊢ <;> omega) _ _ ?_
    intro ⟨u, v⟩ hp
    dsimp only at hp ⊢
    set ap : ℤ := (-u - 3 * v - 1) / 2
    set bp : ℤ := (-u + v - 1) / 2
    have hap : 2 * ap = -u - 3 * v - 1 := by omega
    have hbp : 2 * bp = -u + v - 1 := by omega
    have hexp : qB ap + jtpPowExp 15 2 bp + 1 = qB u + jtpPowExp 15 7 v := by
      have hBu := two_mul_qB u
      have hBp := two_mul_qB ap
      have hJ7 := two_mul_jtpPowExp (k := 15) (r := 7) (by decide) (by decide) v
      have hJ2 := two_mul_jtpPowExp (k := 15) (r := 2) (by decide) (by decide) bp
      have hpoly : (2 * ap) * (5 * (2 * ap) + 6) + (2 * bp) * (15 * (2 * bp) + 22) + 8 =
          4 * (u * (5 * u + 3) + v * (15 * v + 1)) := by rw [hap, hbp]; ring
      have hcast : (8 : ℤ) * ((qB ap + jtpPowExp 15 2 bp + 1 : ℕ) : ℤ) =
          (8 : ℤ) * ((qB u + jtpPowExp 15 7 v : ℕ) : ℤ) := by
        push_cast; norm_num at hJ7 hJ2; linarith
      omega
    have hsgn : -(sAlt ap * sAlt bp) = sAlt u * sAlt v := by
      rw [← sAlt_add, ← sAlt_add]
      have := sAlt_eq_neg_of_mod_two (a := ap + bp) (b := u + v) (by omega)
      linarith
    rw [hexp, hsgn]
  rw [h1, h2, hcancel]
  ring

/-- Catalog ID: LN_p050_top02
Field-division form `1 / R̃(q) = (f(-q⁷, -q⁸) + q f(-q², -q¹³)) / f(-q⁵)` over any field `K`. -/
theorem LN_p050_top02 {K : Type*} [Field K] :
    (rogersCF K)⁻¹ = (jtpPowSeries K 15 7 + X * jtpPowSeries K 15 2) * (eulerProdPow K 5)⁻¹ := by
  have hu : IsUnit (rogersCF K * eulerProdPow K 5) :=
    (isUnit_rogersCF K).mul (isUnit_eulerProdPow K (k := 5) (by decide))
  apply hu.mul_left_cancel
  have hR : rogersCF K * (rogersCF K)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hf : eulerProdPow K 5 * (eulerProdPow K 5)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  calc rogersCF K * eulerProdPow K 5 * (rogersCF K)⁻¹
      = (rogersCF K * (rogersCF K)⁻¹) * eulerProdPow K 5 := by ring
    _ = eulerProdPow K 5 := by rw [hR, one_mul]
    _ = rogersCF K * (jtpPowSeries K 15 7 + X * jtpPowSeries K 15 2) := LN_p050_top02_cleared K
    _ = rogersCF K * (jtpPowSeries K 15 7 + X * jtpPowSeries K 15 2) *
          (eulerProdPow K 5 * (eulerProdPow K 5)⁻¹) := by rw [hf, mul_one]
    _ = _ := by ring

/-- Catalog ID: LN_p050_dissect5_u0
**5-Dissection (`r = 0` Component) of `R̃(q)`** (Book p. 50, cleared form over any commutative
ring `R`):
`(dissect 5 0 R̃(q)) * f(-q) = f(-q³⁴, -q⁴¹) + q³ f(-q¹⁶, -q⁵⁹)`. -/
theorem LN_p050_dissect5_u0_cleared :
    dissect 5 0 (rogersCF R) * eulerProd R =
      jtpPowSeries R 75 34 + X ^ 3 * jtpPowSeries R 75 16 := by
  suffices hZ : dissect 5 0 (rogersCF ℤ) * eulerProd ℤ =
      jtpPowSeries ℤ 75 34 + X ^ 3 * jtpPowSeries ℤ 75 16 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X, map_dissect, map_rogersCF,
      map_eulerProd, map_jtpPowSeries] using h
  have htop := congrArg (dissect 5 0) (LN_p050_top01_cleared ℤ)
  rw [eulerProdPow_eq_expand ℤ (k := 5) (by decide), mul_comm (rogersCF ℤ),
    dissect_mul_expand (by decide) (by decide), mul_comm, dissect_sub] at htop
  rw [htop]
  have hd1 : dissect 5 0 (jtpPowSeries ℤ 15 4) = jtpPowSeries ℤ 75 34 := by
    ext n
    rw [dissect, PowerSeries.coeff_mk, add_zero, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D,
      coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide)),
      coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide))]
    have hpred : (∑ᶠ m : ℤ, if jtpPowExp 15 4 m = 5 * n then sAlt m else 0) =
        ∑ᶠ m : ℤ, if m % 5 = 0 then if jtpPowExp 15 4 m = 5 * n then sAlt m else 0 else 0 := by
      congr 1; ext m
      by_cases hm : m % 5 = 0
      · simp [hm]
      · rw [ite_eq_right hm]
        refine ite_eq_right fun heq ↦ hm ?_
        have hJ := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) m
        norm_num at hJ
        have h0 : (m * (15 * m + 7)) % 5 = 0 := by
          rw [← hJ, heq]; omega
        have hrem : (m * (15 * m + 7)) % 5 = (2 * (m % 5)) % 5 := by
          have : m * (15 * m + 7) = 5 * (3 * m * m + m) + 2 * m := by ring
          rw [this]; omega
        omega
    rw [hpred]
    symm
    refine finsum_eq_finsum_pred (fun k ↦ 5 * k) (fun m ↦ m / 5)
      (fun k ↦ by omega) (fun k ↦ by omega) (fun m hm ↦ by omega) _ _ ?_
    intro k
    have hexp : jtpPowExp 15 4 (5 * k) = 5 * jtpPowExp 75 34 k := by
      have h1 := two_mul_jtpPowExp (k := 15) (r := 4) (by decide) (by decide) (5 * k)
      have h2 := two_mul_jtpPowExp (k := 75) (r := 34) (by decide) (by decide) k
      norm_num at h1 h2
      have : (5 * k) * (15 * (5 * k) + 7) = 5 * (k * (75 * k + 7)) := by ring
      have hcast : (2 : ℤ) * (jtpPowExp 15 4 (5 * k) : ℤ) =
          (2 : ℤ) * (5 * (jtpPowExp 75 34 k : ℤ)) := by linarith
      omega
    have hsgn : sAlt (5 * k) = sAlt k := sAlt_eq_of_mod_two (by omega)
    rw [hexp, hsgn]
    have : 5 * jtpPowExp 75 34 k = 5 * n ↔ jtpPowExp 75 34 k = n := by omega
    simp only [this]
  have hd2 : dissect 5 0 (X * jtpPowSeries ℤ 15 1) = -(X ^ 3 * jtpPowSeries ℤ 75 16) := by
    ext n
    rw [dissect, PowerSeries.coeff_mk, add_zero, map_neg, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_X_mul]
    | succ m =>
      have h5m : 5 * (m + 1) = (5 * m + 4) + 1 := by omega
      rw [h5m, PowerSeries.coeff_succ_X_mul, jtpPowSeries_eq_theta1D, jtpPowSeries_eq_theta1D,
        coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide)),
        coeff_theta1D_eq_finsum (bound_jtpPowExp (by decide) (by decide))]
      have hpred : (∑ᶠ t : ℤ, if jtpPowExp 15 1 t = 5 * m + 4 then sAlt t else 0) =
          ∑ᶠ t : ℤ, if t % 5 = 1 then
            if jtpPowExp 15 1 t = 5 * m + 4 then sAlt t else 0 else 0 := by
        congr 1; ext t
        by_cases ht : t % 5 = 1
        · simp [ht]
        · rw [ite_eq_right ht]
          refine ite_eq_right fun heq ↦ ht ?_
          have hJ := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) t
          norm_num at hJ
          have hmod : (t * (15 * t + 13)) % 5 = 3 := by
            rw [← hJ, heq]; omega
          have hrem : (t * (15 * t + 13)) % 5 = (3 * (t % 5)) % 5 := by
            have : t * (15 * t + 13) = 5 * (3 * t * t + 2 * t) + 3 * t := by ring
            rw [this]; omega
          omega
      rw [hpred]
      by_cases h3 : 3 ≤ m + 1
      · rw [ite_eq_left h3, ← finsum_neg_distrib]
        symm
        refine finsum_eq_finsum_pred (fun k ↦ 5 * k + 1) (fun t ↦ (t - 1) / 5)
          (fun k ↦ by omega) (fun k ↦ by omega) (fun t ht ↦ by omega) _ _ ?_
        intro k
        have hexp : jtpPowExp 15 1 (5 * k + 1) = 5 * jtpPowExp 75 16 k + 14 := by
          have h1 := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) (5 * k + 1)
          have h2 := two_mul_jtpPowExp (k := 75) (r := 16) (by decide) (by decide) k
          norm_num at h1 h2
          have : (5 * k + 1) * (15 * (5 * k + 1) + 13) = 5 * (k * (75 * k + 43)) + 28 := by ring
          have hcast : (2 : ℤ) * (jtpPowExp 15 1 (5 * k + 1) : ℤ) =
              (2 : ℤ) * (5 * (jtpPowExp 75 16 k : ℤ) + 14) := by linarith
          omega
        have hsgn : sAlt (5 * k + 1) = -sAlt k := sAlt_eq_neg_of_mod_two (by omega)
        rw [hexp, hsgn]
        have heq : 5 * jtpPowExp 75 16 k + 14 = 5 * m + 4 ↔ jtpPowExp 75 16 k = m + 1 - 3 := by
          omega
        split_ifs <;> simp_all
      · rw [ite_eq_right h3, neg_zero]
        refine finsum_eq_zero_of_forall_eq_zero fun t ↦ ?_
        split_ifs with ht heq
        · exfalso
          have hJ := two_mul_jtpPowExp (k := 15) (r := 1) (by decide) (by decide) t
          norm_num at hJ
          have hsmall : t * (15 * t + 13) ≤ 18 := by omega
          have hle : t ≤ 0 := by by_contra h; nlinarith
          have hge : -1 ≤ t := by by_contra h; nlinarith
          omega
        · rfl
        · rfl
  rw [hd1, hd2, sub_neg_eq_add]

/-- Catalog ID: LN_p050_dissect5_u0
Field-division form `dissect 5 0 R̃(q) = (f(-q³⁴, -q⁴¹) + q³ f(-q¹⁶, -q⁵⁹)) / f(-q)` over any
field `K`. -/
theorem LN_p050_dissect5_u0 {K : Type*} [Field K] :
    dissect 5 0 (rogersCF K) =
      (jtpPowSeries K 75 34 + X ^ 3 * jtpPowSeries K 75 16) * (eulerProd K)⁻¹ :=
  eq_mul_inv_of_mul_eq (isUnit_eulerProd K) (LN_p050_dissect5_u0_cleared K)

/-! #### 2-Dissections of `R̃(q)` and `1 / R̃(q)` (`LN_p050_dissect2_u0..v1`) -/

private lemma two_mul_dissect2_even (f : ℤ⟦X⟧) :
    ((2 : ℤ) : ℤ⟦X⟧) * (dissect 2 0 f).expand 2 (by decide) = f + negSubst ℤ f := by
  ext n
  have h2 : ((2 : ℤ) : ℤ⟦X⟧) = PowerSeries.C 2 := by simp
  rw [h2, PowerSeries.coeff_C_mul, map_add, coeff_negSubst]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k, PowerSeries.coeff_expand_mul, dissect, PowerSeries.coeff_mk, add_zero,
      pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  · have hnot : ¬ (2 ∣ 2 * k + 1) := by omega
    rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hnot, mul_zero,
      pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

private lemma two_mul_X_dissect2_odd (f : ℤ⟦X⟧) :
    ((2 : ℤ) : ℤ⟦X⟧) * (X * (dissect 2 1 f).expand 2 (by decide)) = f - negSubst ℤ f := by
  ext n
  have h2 : ((2 : ℤ) : ℤ⟦X⟧) = PowerSeries.C 2 := by simp
  rw [h2, PowerSeries.coeff_C_mul, map_sub, coeff_negSubst]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by ring
      rw [h2k, PowerSeries.coeff_expand_mul, dissect, PowerSeries.coeff_mk,
        pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    · have hnot : ¬ (2 ∣ 2 * k + 1) := by omega
      rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hnot, mul_zero,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow, one_mul, sub_self]

private lemma ring_gh_denom_pair {A : Type*} [CommRing A] {a b c d am bm p1 p2 : A}
    (h1 : a * am = p1) (h2 : b * bm = p2) :
    a * c * (d * b) * (am * c * (d * bm)) = p1 * p2 * d ^ 2 * c ^ 2 := by
  calc a * c * (d * b) * (am * c * (d * bm))
      = (a * am) * (b * bm) * d ^ 2 * c ^ 2 := by ring
    _ = p1 * p2 * d ^ 2 * c ^ 2 := by rw [h1, h2]

private lemma ring_gh_denom_pair_H {A : Type*} [CommRing A] {a b c d am bm p1 p2 : A}
    (h1 : a * am = p1) (h2 : b * bm = p2) :
    c * b * (a * d) * (c * bm * (am * d)) = p1 * p2 * c ^ 2 * d ^ 2 := by
  calc c * b * (a * d) * (c * bm * (am * d))
      = (a * am) * (b * bm) * c ^ 2 * d ^ 2 := by ring
    _ = p1 * p2 * c ^ 2 * d ^ 2 := by rw [h1, h2]

private lemma ring_gh_prod_calc {A : Type*} [CommRing A]
    {G Gm GD GDm p2 p8 pm2 pm8 phi2 phi10 f2 f4 f10 f20 q2 q4 q8 q12 q16 q18 r4 r6 : A}
    (hGm : G * GD = 1) (hGmn : Gm * GDm = 1)
    (hn2 : p2 * pm2 = q4) (hn8 : p8 * pm8 = q16)
    (hphi2 : phi2 * f4 = f2 ^ 2) (hphi10 : phi10 * f20 = f10 ^ 2)
    (hf2 : f2 = p2 * r4 * r6 * p8 * f10)
    (hsp2 : p2 = q2 * q12) (hsp8 : p8 = q8 * q18)
    (hGD : GD * GDm = q2 * q18 * r4 ^ 2 * r6 ^ 2)
    (hf4 : f4 = q4 * q8 * q12 * q16 * f20) :
    GD * GDm * p2 * p8 * f4 * f20 * (G * Gm * pm2 * pm8 * phi2) =
      GD * GDm * p2 * p8 * f4 * f20 * phi10 := by
  calc GD * GDm * p2 * p8 * f4 * f20 * (G * Gm * pm2 * pm8 * phi2)
      = (G * GD) * (Gm * GDm) * (p2 * pm2) * (p8 * pm8) * (phi2 * f4) * f20 := by ring
    _ = q4 * q16 * f2 ^ 2 * f20 := by rw [hGm, hGmn, hn2, hn8, hphi2]; ring
    _ = (q2 * q18 * r4 ^ 2 * r6 ^ 2) * p2 * p8 * (q4 * q8 * q12 * q16 * f20) * f10 ^ 2 := by
          rw [hf2, sq]; nth_rw 1 [hsp2, hsp8]; ring
    _ = GD * GDm * p2 * p8 * f4 * (phi10 * f20) := by rw [← hGD, ← hf4, ← hphi10]
    _ = GD * GDm * p2 * p8 * f4 * f20 * phi10 := by ring

private lemma ring_gh_prod_calc_H {A : Type*} [CommRing A]
    {H Hm HD HDm p4 p6 pm4 pm6 phi2 phi10 f2 f4 f10 f20 q4 q6 q8 q12 q14 q16 r2 r8 : A}
    (hHm : H * HD = 1) (hHmn : Hm * HDm = 1)
    (hn4 : p4 * pm4 = q8) (hn6 : p6 * pm6 = q12)
    (hphi2 : phi2 * f4 = f2 ^ 2) (hphi10 : phi10 * f20 = f10 ^ 2)
    (hf2 : f2 = r2 * p4 * p6 * r8 * f10)
    (hsp4 : p4 = q4 * q14) (hsp6 : p6 = q6 * q16)
    (hHD : HD * HDm = q6 * q14 * r2 ^ 2 * r8 ^ 2)
    (hf4 : f4 = q4 * q8 * q12 * q16 * f20) :
    HD * HDm * p4 * p6 * f4 * f20 * (H * Hm * pm4 * pm6 * phi2) =
      HD * HDm * p4 * p6 * f4 * f20 * phi10 := by
  calc HD * HDm * p4 * p6 * f4 * f20 * (H * Hm * pm4 * pm6 * phi2)
      = (H * HD) * (Hm * HDm) * (p4 * pm4) * (p6 * pm6) * (phi2 * f4) * f20 := by ring
    _ = q8 * q12 * f2 ^ 2 * f20 := by rw [hHm, hHmn, hn4, hn6, hphi2]; ring
    _ = (q6 * q14 * r2 ^ 2 * r8 ^ 2) * p4 * p6 * (q4 * q8 * q12 * q16 * f20) * f10 ^ 2 := by
          rw [hf2, sq]; nth_rw 1 [hsp4, hsp6]; ring
    _ = HD * HDm * p4 * p6 * f4 * (phi10 * f20) := by rw [← hHD, ← hf4, ← hphi10]
    _ = HD * HDm * p4 * p6 * f4 * f20 * phi10 := by ring

/-- Product identity for `G(q) G(-q)` in `ℤ⟦X⟧`:
`G(q) * G(-q) * (-q²; q¹⁰)_∞ * (-q⁸; q¹⁰)_∞ * φ(-q²) = φ(-q¹⁰)`. -/
private lemma rogersG_mul_negSubst_rogersG :
    rogersG ℤ * negSubst ℤ (rogersG ℤ) *
        qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) *
        qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) := by
  have h10 : ((X : ℤ⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have h5 : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have h2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h4 : ((X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hGD : rogersGDenom ℤ * negSubst ℤ (rogersGDenom ℤ) =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 18 : ℤ⟦X⟧) (X ^ 20) *
        (qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10)) ^ 2 *
        (qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10)) ^ 2 := by
    have hsp1 : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) * X ^ 5 = X ^ 6 by ring] at h
    have hsp4 : qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 9 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) ^ 4 * X ^ 5 = X ^ 9 by ring] at h
    have hneg1 : negSubst ℤ (qPochhammerInf (X : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp1, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 6 = X ^ 6 by ring]
    have hneg4 : negSubst ℤ (qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 9 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp4, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 4 = X ^ 4 by ring,
        show (-X : ℤ⟦X⟧) ^ 9 = -X ^ 9 by ring]
    have hp1 : qPochhammerInf (X : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧)) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    have hp9 : qPochhammerInf (X ^ 9 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 9 : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 18 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 9) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 9) ^ 2 = X ^ 18 by ring,
        show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    rw [rogersGDenom, map_mul, hneg1, hneg4, hsp1, hsp4]
    exact ring_gh_denom_pair hp1 hp9
  have hf2_m5 : eulerProdPow ℤ 2 =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 10 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) h2
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 2 = qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 2) := rfl
    have hr10 : eulerProdPow ℤ 10 = qPochhammerInf (X ^ 10 : ℤ⟦X⟧) (X ^ 10) := rfl
    rw [hr, hr10, h,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 0 = X ^ 2 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 1 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 6 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 10 by ring]
  have hf4_m5 : eulerProdPow ℤ 4 =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) *
      qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) *
      eulerProdPow ℤ 20 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 4) h4
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 4 = qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 4) := rfl
    have hr20 : eulerProdPow ℤ 20 = qPochhammerInf (X ^ 20 : ℤ⟦X⟧) (X ^ 20) := rfl
    rw [hr, hr20, h,
      show ((X : ℤ⟦X⟧) ^ 4) ^ 5 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 0 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 1 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 2 = X ^ 12 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 3 = X ^ 16 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 4 = X ^ 20 by ring]
  have hsp2 : qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * X ^ 10 = X ^ 12 by ring] at h
  have hsp8 : qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 18 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 8) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 8 * X ^ 10 = X ^ 18 by ring] at h
  have hn2 : qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hn8 : qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 8) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 8) ^ 2 = X ^ 16 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hphi10 : (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * eulerProdPow ℤ 20 =
      (eulerProdPow ℤ 10) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have hu : IsUnit (rogersGDenom ℤ * negSubst ℤ (rogersGDenom ℤ) *
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 4 * eulerProdPow ℤ 20) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hG0 : (rogersGDenom ℤ).constantCoeff = 1 := by simp [rogersGDenom]
    have h2_0 : (qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    have h8_0 : (qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    simp [hG0, h2_0, h8_0]
  apply hu.mul_left_cancel
  have hGm : rogersG ℤ * rogersGDenom ℤ = 1 := rogersG_mul_denom ℤ
  have hGmn : negSubst ℤ (rogersG ℤ) * negSubst ℤ (rogersGDenom ℤ) = 1 := by
    simpa only [map_mul, map_one] using congrArg (negSubst ℤ) hGm
  exact ring_gh_prod_calc hGm hGmn hn2 hn8 hphi2 hphi10 hf2_m5 hsp2 hsp8 hGD hf4_m5

/-- Product identity for `H(q) H(-q)` in `ℤ⟦X⟧`:
`H(q) * H(-q) * (-q⁴; q¹⁰)_∞ * (-q⁶; q¹⁰)_∞ * φ(-q²) = φ(-q¹⁰)`. -/
private lemma rogersH_mul_negSubst_rogersH :
    rogersH ℤ * negSubst ℤ (rogersH ℤ) *
        qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
        qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) := by
  have h10 : ((X : ℤ⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have h5 : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have h2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h4 : ((X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hHD : rogersHDenom ℤ * negSubst ℤ (rogersHDenom ℤ) =
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 14 : ℤ⟦X⟧) (X ^ 20) *
        (qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10)) ^ 2 *
        (qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10)) ^ 2 := by
    have hsp2 : qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 7 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) ^ 2 * X ^ 5 = X ^ 7 by ring] at h
    have hsp3 : qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 5) =
        qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) := by
      have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 3) (q := (X : ℤ⟦X⟧) ^ 5) h5
      rwa [show ((X : ℤ⟦X⟧) ^ 5) ^ 2 = X ^ 10 by ring,
        show (X : ℤ⟦X⟧) ^ 3 * X ^ 5 = X ^ 8 by ring] at h
    have hneg2 : negSubst ℤ (qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 7 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp2, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 2 = X ^ 2 by ring,
        show (-X : ℤ⟦X⟧) ^ 7 = -X ^ 7 by ring]
    have hneg3 : negSubst ℤ (qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 5)) =
        qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) := by
      rw [hsp3, map_mul, negSubst_qPochhammerInf, negSubst_qPochhammerInf,
        map_pow, map_pow, map_pow, negSubst_X,
        show (-X : ℤ⟦X⟧) ^ 10 = X ^ 10 by ring, show (-X : ℤ⟦X⟧) ^ 3 = -X ^ 3 by ring,
        show (-X : ℤ⟦X⟧) ^ 8 = X ^ 8 by ring]
    have hp3 : qPochhammerInf (X ^ 3 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 3) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 3) ^ 2 = X ^ 6 by ring,
        show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    have hp7 : qPochhammerInf (X ^ 7 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 7 : ℤ⟦X⟧) (X ^ 10) =
        qPochhammerInf (X ^ 14 : ℤ⟦X⟧) (X ^ 20) := by
      have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 7) (q := (X : ℤ⟦X⟧) ^ 10) h10
      rwa [show ((X : ℤ⟦X⟧) ^ 7) ^ 2 = X ^ 14 by ring,
        show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
    rw [rogersHDenom, map_mul, hneg2, hneg3, hsp2, hsp3]
    exact ring_gh_denom_pair_H hp3 hp7
  have hf2_m5 : eulerProdPow ℤ 2 =
      qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 10 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) h2
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 2 = qPochhammerInf (X ^ 2 : ℤ⟦X⟧) (X ^ 2) := rfl
    have hr10 : eulerProdPow ℤ 10 = qPochhammerInf (X ^ 10 : ℤ⟦X⟧) (X ^ 10) := rfl
    rw [hr, hr10, h,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 0 = X ^ 2 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 1 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 6 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 10 by ring]
  have hf4_m5 : eulerProdPow ℤ 4 =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) *
      qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) *
      eulerProdPow ℤ 20 := by
    have h := qPochhammerInf_multisection (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 4) h4
      (m := 5) (by decide)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    have hr : eulerProdPow ℤ 4 = qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 4) := rfl
    have hr20 : eulerProdPow ℤ 20 = qPochhammerInf (X ^ 20 : ℤ⟦X⟧) (X ^ 20) := rfl
    rw [hr, hr20, h,
      show ((X : ℤ⟦X⟧) ^ 4) ^ 5 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 0 = X ^ 4 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 1 = X ^ 8 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 2 = X ^ 12 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 3 = X ^ 16 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 4) ^ 4 = X ^ 20 by ring]
  have hsp4 : qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 14 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 4 * X ^ 10 = X ^ 14 by ring] at h
  have hsp6 : qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 20) * qPochhammerInf (X ^ 16 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_split_even_odd (a := (X : ℤ⟦X⟧) ^ 6) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring,
      show (X : ℤ⟦X⟧) ^ 6 * X ^ 10 = X ^ 16 by ring] at h
  have hn4 : qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 8 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 4) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 4) ^ 2 = X ^ 8 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hn6 : qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) =
      qPochhammerInf (X ^ 12 : ℤ⟦X⟧) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : ℤ⟦X⟧) ^ 6) (q := (X : ℤ⟦X⟧) ^ 10) h10
    rwa [show ((X : ℤ⟦X⟧) ^ 6) ^ 2 = X ^ 12 by ring,
      show ((X : ℤ⟦X⟧) ^ 10) ^ 2 = X ^ 20 by ring] at h
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hphi10 : (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) * eulerProdPow ℤ 20 =
      (eulerProdPow ℤ 10) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have hu : IsUnit (rogersHDenom ℤ * negSubst ℤ (rogersHDenom ℤ) *
      qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10) *
      eulerProdPow ℤ 4 * eulerProdPow ℤ 20) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hH0 : (rogersHDenom ℤ).constantCoeff = 1 := by simp [rogersHDenom]
    have h4_0 : (qPochhammerInf (X ^ 4 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    have h6_0 : (qPochhammerInf (X ^ 6 : ℤ⟦X⟧) (X ^ 10)).constantCoeff = 1 := by simp
    simp [hH0, h4_0, h6_0]
  apply hu.mul_left_cancel
  have hHm : rogersH ℤ * rogersHDenom ℤ = 1 := rogersH_mul_denom ℤ
  have hHmn : negSubst ℤ (rogersH ℤ) * negSubst ℤ (rogersHDenom ℤ) = 1 := by
    simpa only [map_mul, map_one] using congrArg (negSubst ℤ) hHm
  exact ring_gh_prod_calc_H hHm hHmn hn4 hn6 hphi2 hphi10 hf2_m5 hsp4 hsp6 hHD hf4_m5

/-- Helper: `(-q²; q¹⁰)_∞ (-q⁴; q¹⁰)_∞ (-q⁶; q¹⁰)_∞ (-q⁸; q¹⁰)_∞ * f(-q²) * f(-q²⁰) = f(-q⁴) * f(-q¹⁰)`. -/
private lemma neg_qPoch_mod10_prod :
    qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
        qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
        eulerProdPow ℤ 2 * eulerProdPow ℤ 20 =
      eulerProdPow ℤ 4 * eulerProdPow ℤ 10 := by
  have h2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hm5 := qPochhammerInf_multisection (a := -(X : ℤ⟦X⟧) ^ 2) (q := (X : ℤ⟦X⟧) ^ 2) h2
    (m := 5) (by decide)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one] at hm5
  have hneg2 : eulerProdPow ℤ 2 * qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 2) = eulerProdPow ℤ 4 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_mul_neg ℤ)
    simpa only [map_mul, expand_qPochhammerInf (k := 2) (by decide) PowerSeries.constantCoeff_X,
      map_neg, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hneg10 : eulerProdPow ℤ 10 * qPochhammerInf (-X ^ 10 : ℤ⟦X⟧) (X ^ 10) = eulerProdPow ℤ 20 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (eulerProd_mul_neg ℤ)
    simpa only [map_mul, expand_qPochhammerInf (k := 10) (by decide) PowerSeries.constantCoeff_X,
      map_neg, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have hm5' : qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 2) =
      qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (-X ^ 6 : ℤ⟦X⟧) (X ^ 10) * qPochhammerInf (-X ^ 8 : ℤ⟦X⟧) (X ^ 10) *
      qPochhammerInf (-X ^ 10 : ℤ⟦X⟧) (X ^ 10) := by
    rw [hm5,
      show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 0 = -X ^ 2 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 1 = -X ^ 4 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 2 = -X ^ 6 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 3 = -X ^ 8 by ring,
      show (-(X : ℤ⟦X⟧) ^ 2) * ((X : ℤ⟦X⟧) ^ 2) ^ 4 = -X ^ 10 by ring]
  have hu : IsUnit (qPochhammerInf (-X ^ 10 : ℤ⟦X⟧) (X ^ 10)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hu.mul_right_cancel
  have hcalc : ∀ {p2 p4 p6 p8 p10 pq2 f2 f4 f10 f20 : ℤ⟦X⟧},
      pq2 = p2 * p4 * p6 * p8 * p10 → f2 * pq2 = f4 → f10 * p10 = f20 →
      p2 * p4 * p6 * p8 * f2 * f20 * p10 = f4 * f10 * p10 := by
    intro p2 p4 p6 p8 p10 pq2 f2 f4 f10 f20 h1 h2 h3
    calc p2 * p4 * p6 * p8 * f2 * f20 * p10
        = (f2 * (p2 * p4 * p6 * p8 * p10)) * f20 := by ring
      _ = (f2 * pq2) * (f10 * p10) := by rw [← h1, ← h3]
      _ = f4 * f10 * p10 := by rw [h2]; ring
  exact hcalc hm5' hneg2 hneg10

/-- Helper: `φ(-q²) * (G(q) H(-q) + G(-q) H(q)) = 2 f(-q⁴)` in `ℤ⟦X⟧`. -/
private lemma phiNeg2_mul_GH_sum :
    (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) *
        (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) =
      2 * eulerProdPow ℤ 4 := by
  have hchi_phi : ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * eulerProdPow ℤ 4 =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) := by
    have h1 : (negSubst ℤ (ramanujanChi ℤ)) ^ 2 * eulerProdPow ℤ 2 = negSubst ℤ (ramanujanPhi ℤ) := by
      apply (isUnit_eulerProdPow ℤ (k := 2) (by decide)).mul_right_cancel
      calc (negSubst ℤ (ramanujanChi ℤ)) ^ 2 * eulerProdPow ℤ 2 * eulerProdPow ℤ 2
          = (negSubst ℤ (ramanujanChi ℤ) * eulerProdPow ℤ 2) ^ 2 := by ring
        _ = (eulerProd ℤ) ^ 2 := by rw [negSubst_ramanujanChi_mul_eulerProdPow_two ℤ]
        _ = negSubst ℤ (ramanujanPhi ℤ) * eulerProdPow ℤ 2 :=
              (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ).symm
    have h2 := congrArg (PowerSeries.expand 2 (by decide)) h1
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide)] using h2
  rw [← hchi_phi]
  calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 * eulerProdPow ℤ 4 *
          (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)
      = (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) *
          eulerProdPow ℤ 4 := by ring
    _ = 2 * eulerProdPow ℤ 4 := by rw [LN_p237_id01_cleared ℤ]

private lemma ring_dissect2_even_calc {A : Type*} [CommRing A]
    {d r rm g gm h hm pa pb phi2 phi10 f4 : A}
    (hd : 2 * d = r + rm) (hprod : g * gm * pa * pb * phi2 = phi10)
    (h1 : r * g = h) (h2 : rm * gm = hm)
    (hsum : phi2 * (g * hm + gm * h) = 2 * f4) :
    2 * (d * phi10) = 2 * (pa * pb * f4) := by
  calc 2 * (d * phi10) = (2 * d) * phi10 := by ring
    _ = (r + rm) * (g * gm * pa * pb * phi2) := by rw [hd, ← hprod]
    _ = pa * pb * (phi2 * ((r * g) * gm + g * (rm * gm))) := by ring
    _ = pa * pb * (phi2 * (g * hm + gm * h)) := by rw [h1, h2]; ring
    _ = pa * pb * (2 * f4) := by rw [hsum]
    _ = 2 * (pa * pb * f4) := by ring

private lemma ring_dissect2_even_calc_v {A : Type*} [CommRing A]
    {d r rm g gm h hm pa pb phi2 phi10 f4 : A}
    (hd : 2 * d = r + rm) (hprod : h * hm * pa * pb * phi2 = phi10)
    (h1 : r * h = g) (h2 : rm * hm = gm)
    (hsum : phi2 * (g * hm + gm * h) = 2 * f4) :
    2 * (d * phi10) = 2 * (pa * pb * f4) := by
  calc 2 * (d * phi10) = (2 * d) * phi10 := by ring
    _ = (r + rm) * (h * hm * pa * pb * phi2) := by rw [hd, ← hprod]
    _ = pa * pb * (phi2 * ((r * h) * hm + (rm * hm) * h)) := by ring
    _ = pa * pb * (phi2 * (g * hm + gm * h)) := by rw [h1, h2]
    _ = pa * pb * (2 * f4) := by rw [hsum]
    _ = 2 * (pa * pb * f4) := by ring

private lemma ring_dissect2_odd_calc_u {A : Type*} [CommRing A]
    {x d r rm g gm h hm p2 p4 p6 p8 phi2 phi10 f2 f4 f10 f20 psi10 : A}
    (hd : 2 * (x * d) = r - rm)
    (hprod : g * gm * p2 * p8 * phi2 = phi10)
    (h1 : r * g = h) (h2 : rm * gm = hm)
    (hmod10 : p2 * p4 * p6 * p8 * f2 * f20 = f4 * f10)
    (hid : f2 * (g * hm - gm * h) = 2 * (x * psi10))
    (hphi2 : phi2 * f4 = f2 ^ 2) (hpsi10 : f10 * psi10 = f20 ^ 2) :
    x * (2 * (d * (p4 * p6 * phi10))) * (f2 ^ 2 * f20) =
      x * (2 * -f20) * (f2 ^ 2 * f20) := by
  calc x * (2 * (d * (p4 * p6 * phi10))) * (f2 ^ 2 * f20)
      = (2 * (x * d)) * p4 * p6 * phi10 * (f2 ^ 2 * f20) := by ring
    _ = (r - rm) * p4 * p6 * (g * gm * p2 * p8 * phi2) * (f2 ^ 2 * f20) := by rw [hd, ← hprod]
    _ = -(f2 * (g * (rm * gm) - gm * (r * g))) * (p2 * p4 * p6 * p8 * f2 * f20) * phi2 := by ring
    _ = -(f2 * (g * hm - gm * h)) * (f4 * f10) * phi2 := by rw [h1, h2, hmod10]
    _ = -(2 * (x * psi10)) * (f4 * f10) * phi2 := by rw [hid]
    _ = -2 * x * (phi2 * f4) * (f10 * psi10) := by ring
    _ = -2 * x * f2 ^ 2 * f20 ^ 2 := by rw [hphi2, hpsi10]
    _ = x * (2 * -f20) * (f2 ^ 2 * f20) := by ring

private lemma ring_dissect2_odd_calc_v {A : Type*} [CommRing A]
    {x d r rm g gm h hm p2 p4 p6 p8 phi2 phi10 f2 f4 f10 f20 psi10 : A}
    (hd : 2 * (x * d) = r - rm)
    (hprod : h * hm * p4 * p6 * phi2 = phi10)
    (h1 : r * h = g) (h2 : rm * hm = gm)
    (hmod10 : p2 * p4 * p6 * p8 * f2 * f20 = f4 * f10)
    (hid : f2 * (g * hm - gm * h) = 2 * (x * psi10))
    (hphi2 : phi2 * f4 = f2 ^ 2) (hpsi10 : f10 * psi10 = f20 ^ 2) :
    x * (2 * (d * (p2 * p8 * phi10))) * (f2 ^ 2 * f20) =
      x * (2 * f20) * (f2 ^ 2 * f20) := by
  calc x * (2 * (d * (p2 * p8 * phi10))) * (f2 ^ 2 * f20)
      = (2 * (x * d)) * p2 * p8 * phi10 * (f2 ^ 2 * f20) := by ring
    _ = (r - rm) * p2 * p8 * (h * hm * p4 * p6 * phi2) * (f2 ^ 2 * f20) := by rw [hd, ← hprod]
    _ = (f2 * ((r * h) * hm - (rm * hm) * h)) * (p2 * p4 * p6 * p8 * f2 * f20) * phi2 := by ring
    _ = (f2 * (g * hm - gm * h)) * (f4 * f10) * phi2 := by rw [h1, h2, hmod10]
    _ = (2 * (x * psi10)) * (f4 * f10) * phi2 := by rw [hid]
    _ = 2 * x * (phi2 * f4) * (f10 * psi10) := by ring
    _ = 2 * x * f2 ^ 2 * f20 ^ 2 := by rw [hphi2, hpsi10]
    _ = x * (2 * f20) * (f2 ^ 2 * f20) := by ring

/-- Catalog ID: LN_p050_dissect2_u0
**Even 2-Dissection of `R̃(q)`** (Book p. 50, cleared form over any commutative ring `R`):
`(dissect 2 0 R̃(q)) * φ(-q⁵) = (-q; q⁵)_∞ (-q⁴; q⁵)_∞ f(-q²)`. -/
theorem LN_p050_dissect2_u0_cleared :
    dissect 2 0 (rogersCF R) * (negSubst R (ramanujanPhi R)).expand 5 (by decide) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
        eulerProdPow R 2 := by
  suffices hZ : dissect 2 0 (rogersCF ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) =
      qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 5) *
        eulerProdPow ℤ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      map_rogersCF, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_neg, map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 8 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  have hRG : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRGm : negSubst ℤ (rogersCF ℤ) * negSubst ℤ (rogersG ℤ) = negSubst ℤ (rogersH ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRG
  have h2d := two_mul_dissect2_even (rogersCF ℤ)
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_even_calc h2d rogersG_mul_negSubst_rogersG hRG hRGm phiNeg2_mul_GH_sum

/-- Catalog ID: LN_p050_dissect2_u0
Field-division form `dissect 2 0 R̃(q) = (-q; q⁵)_∞ (-q⁴; q⁵)_∞ f(-q²) / φ(-q⁵)` over any field `K`. -/
theorem LN_p050_dissect2_u0 {K : Type*} [Field K] :
    dissect 2 0 (rogersCF K) =
      qPochhammerInf (-X : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : K⟦X⟧) (X ^ 5) *
        eulerProdPow K 2 * ((negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ :=
  eq_mul_inv_of_mul_eq
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K)))
    (LN_p050_dissect2_u0_cleared K)

/-- Catalog ID: LN_p050_dissect2_u1
**Odd 2-Dissection of `R̃(q)` — Corrected Form** (Book p. 50, cleared form over any commutative
ring `R`):
`(dissect 2 1 R̃(q)) * (-q²; q⁵)_∞ (-q³; q⁵)_∞ φ(-q⁵) = -f(-q¹⁰)`.
(Ramanujan's manuscript omits the leading minus sign; see `LN_p050_dissect2_u1_slip_disproof`.) -/
theorem LN_p050_dissect2_u1_corrected_cleared :
    dissect 2 1 (rogersCF R) *
        (qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) =
      -eulerProdPow R 10 := by
  suffices hZ : dissect 2 1 (rogersCF ℤ) *
      (qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 5) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) = -eulerProdPow ℤ 10 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      map_rogersCF, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, map_neg, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
    show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  refine mul_X_cancel ?_
  have hu : IsUnit ((eulerProdPow ℤ 2) ^ 2 * eulerProdPow ℤ 20) :=
    ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul
      (isUnit_eulerProdPow ℤ (k := 20) (by decide))
  apply hu.mul_right_cancel
  have hRG : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
  have hRGm : negSubst ℤ (rogersCF ℤ) * negSubst ℤ (rogersG ℤ) = negSubst ℤ (rogersH ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRG
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hpsi10 : eulerProdPow ℤ 10 * (ramanujanPsi ℤ).expand 10 (by decide) = (eulerProdPow ℤ 20) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have h2d := two_mul_X_dissect2_odd (rogersCF ℤ)
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_odd_calc_u h2d rogersG_mul_negSubst_rogersG hRG hRGm
    neg_qPoch_mod10_prod (LN_p237_id03_cleared ℤ) hphi2 hpsi10

/-- Catalog ID: LN_p050_dissect2_u1
Field-division form of the corrected odd 2-dissection of `R̃(q)` over any field `K`:
`dissect 2 1 R̃(q) = -f(-q¹⁰) / ((-q²; q⁵)_∞ (-q³; q⁵)_∞ φ(-q⁵))`. -/
theorem LN_p050_dissect2_u1_corrected {K : Type*} [Field K] :
    dissect 2 1 (rogersCF K) =
      (-eulerProdPow K 10) *
        (qPochhammerInf (-X ^ 2 : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : K⟦X⟧) (X ^ 5) *
          (negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ := by
  have hu : IsUnit (qPochhammerInf (-X ^ 2 : K⟦X⟧) (X ^ 5) *
      qPochhammerInf (-X ^ 3 : K⟦X⟧) (X ^ 5) *
      (negSubst K (ramanujanPhi K)).expand 5 (by decide)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  exact eq_mul_inv_of_mul_eq hu (LN_p050_dissect2_u1_corrected_cleared K)

/-- Catalog ID: LN_p050_dissect2_u1
**Exact Discrepancy of Ramanujan's p. 50 Slip** on `u_{2n+1}`: the cleared difference between the
LHS and Ramanujan's manuscript RHS (missing leading minus sign) has constant coefficient `-2`. -/
theorem LN_p050_dissect2_u1_slip_discrepancy :
    (dissect 2 1 (rogersCF R) *
        (qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) -
      eulerProdPow R 10).constantCoeff = -2 := by
  rw [LN_p050_dissect2_u1_corrected_cleared R]
  simp
  ring

/-- Catalog ID: LN_p050_dissect2_u1
**Formal Disproof of Ramanujan's Manuscript Slip** on Book p. 50 (`u_{2n+1}`) over any commutative
ring `R` with `(2 : R) ≠ 0`: omitting the leading minus sign in `∑ u_{2n+1} q^n` is false. -/
theorem LN_p050_dissect2_u1_slip_disproof (h2 : (2 : R) ≠ 0) :
    dissect 2 1 (rogersCF R) *
        (qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) ≠
      eulerProdPow R 10 := by
  intro heq
  have hc := LN_p050_dissect2_u1_slip_discrepancy R
  rw [heq, sub_self, map_zero] at hc
  exact h2 (neg_eq_zero.mp hc.symm)

/-- Catalog ID: LN_p050_dissect2_v0
**Even 2-Dissection of `1 / R̃(q)`** (Book p. 50, cleared form over any commutative ring `R`,
where `PowerSeries.invOfUnit (rogersCF R) 1` is `1 / R̃(q)`):
`(dissect 2 0 (1 / R̃(q))) * φ(-q⁵) = (-q²; q⁵)_∞ (-q³; q⁵)_∞ f(-q²)`. -/
theorem LN_p050_dissect2_v0_cleared :
    dissect 2 0 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (negSubst R (ramanujanPhi R)).expand 5 (by decide) =
      qPochhammerInf (-X ^ 2 : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : R⟦X⟧) (X ^ 5) *
        eulerProdPow R 2 := by
  suffices hZ : dissect 2 0 (PowerSeries.invOfUnit (rogersCF ℤ) 1) *
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) =
      qPochhammerInf (-X ^ 2 : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : ℤ⟦X⟧) (X ^ 5) *
        eulerProdPow ℤ 2 by
    have hmap_inv : PowerSeries.map (Int.castRingHom R) (PowerSeries.invOfUnit (rogersCF ℤ) 1) =
        PowerSeries.invOfUnit (rogersCF R) 1 := by
      apply (isUnit_rogersCF R).mul_left_cancel
      have h1 : rogersCF ℤ * PowerSeries.invOfUnit (rogersCF ℤ) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF ℤ)
      have h2 : rogersCF R * PowerSeries.invOfUnit (rogersCF R) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF R)
      have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h1
      rw [map_mul, map_one, map_rogersCF] at hm
      exact hm.trans h2.symm
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      hmap_inv, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_neg, map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring,
    show ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  set Rinv := PowerSeries.invOfUnit (rogersCF ℤ) 1
  have hRH : Rinv * rogersH ℤ = rogersG ℤ := by
    have h1 : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
    have hi : Rinv * rogersCF ℤ = 1 := PowerSeries.invOfUnit_mul _ 1 (constantCoeff_rogersCF ℤ)
    calc Rinv * rogersH ℤ = Rinv * (rogersCF ℤ * rogersG ℤ) := by rw [← h1]
      _ = (Rinv * rogersCF ℤ) * rogersG ℤ := by rw [mul_assoc]
      _ = rogersG ℤ := by rw [hi, one_mul]
  have hRHm : negSubst ℤ Rinv * negSubst ℤ (rogersH ℤ) = negSubst ℤ (rogersG ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRH
  have h2d := two_mul_dissect2_even Rinv
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_even_calc_v h2d rogersH_mul_negSubst_rogersH hRH hRHm phiNeg2_mul_GH_sum

/-- Catalog ID: LN_p050_dissect2_v0
Field-division form `dissect 2 0 (1 / R̃(q)) = (-q²; q⁵)_∞ (-q³; q⁵)_∞ f(-q²) / φ(-q⁵)` over any
field `K`. -/
theorem LN_p050_dissect2_v0 {K : Type*} [Field K] :
    dissect 2 0 (rogersCF K)⁻¹ =
      qPochhammerInf (-X ^ 2 : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 3 : K⟦X⟧) (X ^ 5) *
        eulerProdPow K 2 * ((negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ := by
  have hinv : (rogersCF K)⁻¹ = PowerSeries.invOfUnit (rogersCF K) 1 := by
    apply (isUnit_rogersCF K).mul_left_cancel
    rw [PowerSeries.mul_inv_cancel _ (by simp), PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF K)]
  rw [hinv]
  exact eq_mul_inv_of_mul_eq
    ((isUnit_expand_iff K (by decide)).mpr ((isUnit_negSubst_iff K).mpr (isUnit_ramanujanPhi K)))
    (LN_p050_dissect2_v0_cleared K)

/-- Catalog ID: LN_p050_dissect2_v1
**Odd 2-Dissection of `1 / R̃(q)` — Corrected Form** (Book p. 50, cleared form over any commutative
ring `R`):
`(dissect 2 1 (1 / R̃(q))) * (-q; q⁵)_∞ (-q⁴; q⁵)_∞ φ(-q⁵) = f(-q¹⁰)`.
(Ramanujan's manuscript writes an extraneous leading minus sign; see `LN_p050_dissect2_v1_slip_disproof`.) -/
theorem LN_p050_dissect2_v1_corrected_cleared :
    dissect 2 1 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) =
      eulerProdPow R 10 := by
  suffices hZ : dissect 2 1 (PowerSeries.invOfUnit (rogersCF ℤ) 1) *
      (qPochhammerInf (-X : ℤ⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : ℤ⟦X⟧) (X ^ 5) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) = eulerProdPow ℤ 10 by
    have hmap_inv : PowerSeries.map (Int.castRingHom R) (PowerSeries.invOfUnit (rogersCF ℤ) 1) =
        PowerSeries.invOfUnit (rogersCF R) 1 := by
      apply (isUnit_rogersCF R).mul_left_cancel
      have h1 : rogersCF ℤ * PowerSeries.invOfUnit (rogersCF ℤ) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF ℤ)
      have h2 : rogersCF R * PowerSeries.invOfUnit (rogersCF R) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF R)
      have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h1
      rw [map_mul, map_one, map_rogersCF] at hm
      exact hm.trans h2.symm
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_mul, map_neg, map_pow, PowerSeries.map_X, map_dissect, map_expand, map_negSubst,
      hmap_inv, map_ramanujanPhi, map_qPochhammerInf, map_eulerProdPow] using h
  refine expand_injective (k := 2) (by decide) ?_
  have hphi10 : ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)).expand 2 (by decide) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 10 (by decide) :=
    expand_expand_eq ℤ (by decide) (by decide) _
  simp only [map_mul, hphi10,
    expand_qPochhammerInf (k := 2) (by decide) (by simp : ((X : ℤ⟦X⟧) ^ 5).constantCoeff = 0),
    map_neg, map_pow, PowerSeries.expand_X,
    expand_eulerProdPow ℤ (m := 10) (n := 2) (by decide) (by decide)]
  rw [show ((X : ℤ⟦X⟧) ^ 2) ^ 5 = X ^ 10 by ring, show ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 8 by ring]
  refine mul_intCast_cancel (by decide : (2 : ℤ) ≠ 0) ?_
  rw [Int.cast_ofNat]
  refine mul_X_cancel ?_
  have hu : IsUnit ((eulerProdPow ℤ 2) ^ 2 * eulerProdPow ℤ 20) :=
    ((isUnit_eulerProdPow ℤ (k := 2) (by decide)).pow 2).mul
      (isUnit_eulerProdPow ℤ (k := 20) (by decide))
  apply hu.mul_right_cancel
  set Rinv := PowerSeries.invOfUnit (rogersCF ℤ) 1
  have hRH : Rinv * rogersH ℤ = rogersG ℤ := by
    have h1 : rogersCF ℤ * rogersG ℤ = rogersH ℤ := rogersCF_eq_rogersH_div_rogersG ℤ
    have hi : Rinv * rogersCF ℤ = 1 := PowerSeries.invOfUnit_mul _ 1 (constantCoeff_rogersCF ℤ)
    calc Rinv * rogersH ℤ = Rinv * (rogersCF ℤ * rogersG ℤ) := by rw [← h1]
      _ = (Rinv * rogersCF ℤ) * rogersG ℤ := by rw [mul_assoc]
      _ = rogersG ℤ := by rw [hi, one_mul]
  have hRHm : negSubst ℤ Rinv * negSubst ℤ (rogersH ℤ) = negSubst ℤ (rogersG ℤ) := by
    simpa only [map_mul] using congrArg (negSubst ℤ) hRH
  have hphi2 : (negSubst ℤ (ramanujanPhi ℤ)).expand 2 (by decide) * eulerProdPow ℤ 4 =
      (eulerProdPow ℤ 2) ^ 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hpsi10 : eulerProdPow ℤ 10 * (ramanujanPsi ℤ).expand 10 (by decide) = (eulerProdPow ℤ 20) ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    simpa only [map_mul, map_pow, expand_eulerProdPow ℤ (m := 2) (n := 10) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 10) (by decide)] using h
  have h2d := two_mul_X_dissect2_odd Rinv
  rw [Int.cast_ofNat] at h2d
  exact ring_dissect2_odd_calc_v h2d rogersH_mul_negSubst_rogersH hRH hRHm
    neg_qPoch_mod10_prod (LN_p237_id03_cleared ℤ) hphi2 hpsi10

/-- Catalog ID: LN_p050_dissect2_v1
Field-division form of the corrected odd 2-dissection of `1 / R̃(q)` over any field `K`:
`dissect 2 1 (1 / R̃(q)) = f(-q¹⁰) / ((-q; q⁵)_∞ (-q⁴; q⁵)_∞ φ(-q⁵))`. -/
theorem LN_p050_dissect2_v1_corrected {K : Type*} [Field K] :
    dissect 2 1 (rogersCF K)⁻¹ =
      eulerProdPow K 10 *
        (qPochhammerInf (-X : K⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : K⟦X⟧) (X ^ 5) *
          (negSubst K (ramanujanPhi K)).expand 5 (by decide))⁻¹ := by
  have hinv : (rogersCF K)⁻¹ = PowerSeries.invOfUnit (rogersCF K) 1 := by
    apply (isUnit_rogersCF K).mul_left_cancel
    rw [PowerSeries.mul_inv_cancel _ (by simp), PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rogersCF K)]
  rw [hinv]
  have hu : IsUnit (qPochhammerInf (-X : K⟦X⟧) (X ^ 5) *
      qPochhammerInf (-X ^ 4 : K⟦X⟧) (X ^ 5) *
      (negSubst K (ramanujanPhi K)).expand 5 (by decide)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  exact eq_mul_inv_of_mul_eq hu (LN_p050_dissect2_v1_corrected_cleared K)

/-- Catalog ID: LN_p050_dissect2_v1
**Exact Discrepancy of Ramanujan's p. 50 Slip** on `v_{2n+1}`: the cleared difference between the
LHS and Ramanujan's manuscript RHS (extraneous leading minus sign) has constant coefficient `+2`. -/
theorem LN_p050_dissect2_v1_slip_discrepancy :
    (dissect 2 1 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) -
      (-eulerProdPow R 10)).constantCoeff = 2 := by
  rw [LN_p050_dissect2_v1_corrected_cleared R]
  simp
  ring

/-- Catalog ID: LN_p050_dissect2_v1
**Formal Disproof of Ramanujan's Manuscript Slip** on Book p. 50 (`v_{2n+1}`) over any commutative
ring `R` with `(2 : R) ≠ 0`: writing an extraneous minus sign in `∑ v_{2n+1} q^n` is false. -/
theorem LN_p050_dissect2_v1_slip_disproof (h2 : (2 : R) ≠ 0) :
    dissect 2 1 (PowerSeries.invOfUnit (rogersCF R) 1) *
        (qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X ^ 4 : R⟦X⟧) (X ^ 5) *
          (negSubst R (ramanujanPhi R)).expand 5 (by decide)) ≠
      -eulerProdPow R 10 := by
  intro heq
  have hc := LN_p050_dissect2_v1_slip_discrepancy R
  rw [heq, sub_self, map_zero] at hc
  exact h2 hc.symm

/-! #### Finite Rogers–Ramanujan Continued Fraction & Schur Polynomials (`LN_p057_finite_cf4`, `LN_p057_rec_slip`) -/

/-- **Schur Polynomials** `P_n(a)` (Lost Notebook p. 57) in `R⟦X⟧`:
`P_0(a) = 1`, `P_1(a) = 1 + a q`, `P_{n+2}(a) = P_{n+1}(a) + a q^{n+2} P_n(a)`. -/
noncomputable def schurP (a : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | 1 => 1 + a * X
  | n + 2 => schurP a (n + 1) + a * X ^ (n + 2) * schurP a n

/-- Partial numerators `[1, a q, a q², ...]` for the finite Rogers–Ramanujan continued fraction. -/
noncomputable def rrFinA (a : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | k + 1 => a * X ^ (k + 1)

/-- Partial denominators `[1, ..., 1, 1 + ε]` (terminated at index `n`) for the finite
Rogers–Ramanujan continued fraction. -/
noncomputable def rrFinB (n : ℕ) (ε : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  if k = n then 1 + ε else 1

private lemma cfDen_rrFin_of_lt (a ε : R⟦X⟧) {n : ℕ} :
    ∀ k ≤ n, cfDen (rrFinA R a) (rrFinB R n ε) k = schurP R a (k - 1) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [schurP]
    | 1 =>
      have h0 : (0 : ℕ) ≠ n := by omega
      simp [cfDen, rrFinB, h0, schurP]
    | 2 =>
      have h0 : (0 : ℕ) ≠ n := by omega
      have h1 : (1 : ℕ) ≠ n := by omega
      simp [cfDen, rrFinA, rrFinB, h0, h1, schurP]
    | m + 3 =>
      have hm2 : m + 2 ≠ n := by omega
      rw [cfDen_succ_succ, rrFinB, ite_eq_right hm2, one_mul, rrFinA,
        ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl

private lemma cfNum_rrFin_of_lt (a ε : R⟦X⟧) {n : ℕ} :
    ∀ k, 1 ≤ k → k ≤ n → cfNum (rrFinA R a) (rrFinB R n ε) k =
      if k = 1 then 1 else schurP R (a * X) (k - 2) := by
  intro k hk1 hkn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp [cfNum, rrFinA]
    | 2 =>
      have h1 : (1 : ℕ) ≠ n := by omega
      simp [cfNum, rrFinA, rrFinB, h1, schurP]
    | 3 =>
      have h1 : (1 : ℕ) ≠ n := by omega
      have h2 : (2 : ℕ) ≠ n := by omega
      simp [cfNum, rrFinA, rrFinB, h1, h2, schurP]; ring
    | m + 4 =>
      have hm3 : m + 3 ≠ n := by omega
      rw [cfNum_succ_succ, rrFinB, ite_eq_right hm3, one_mul, rrFinA,
        ih (m + 3) (by omega) (by omega) (by omega), ih (m + 2) (by omega) (by omega) (by omega)]
      simp only [show m + 3 ≠ 1 by omega, show m + 2 ≠ 1 by omega, show m + 4 ≠ 1 by omega,
        ↓reduceIte, show m + 3 - 2 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 4 - 2 = m + 2 by omega]
      rw [schurP]
      have hx : a * X ^ (m + 3) = a * X * X ^ (m + 2) := by ring
      rw [hx]

/-- **General Finite Rogers–Ramanujan Continued Fraction Formula** (Book p. 57):
for all `n ≥ 2` and any `a, ε ∈ R⟦X⟧`, the `(n + 1)`-st continuant numerator and denominator of
`1 / (1 + a q / (1 + a q² / ... / (1 + a qⁿ / (1 + ε))))` equal
`P_{n-1}(a q) + ε P_{n-2}(a q)` and `P_n(a) + ε P_{n-1}(a)` respectively. -/
theorem rrFiniteCF_num_den (a ε : R⟦X⟧) {n : ℕ} (hn : 2 ≤ n) :
    cfNum (rrFinA R a) (rrFinB R n ε) (n + 1) =
        schurP R (a * X) (n - 1) + ε * schurP R (a * X) (n - 2) ∧
      cfDen (rrFinA R a) (rrFinB R n ε) (n + 1) =
        schurP R a n + ε * schurP R a (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  constructor
  · rw [show m + 2 + 1 = (m + 1) + 2 by omega, cfNum_succ_succ, rrFinB, ite_eq_left rfl, rrFinA,
      cfNum_rrFin_of_lt R a ε (m + 2) (by omega) (le_refl _),
      cfNum_rrFin_of_lt R a ε (m + 1) (by omega) (by omega)]
    simp only [show m + 2 ≠ 1 by omega, ↓reduceIte, show m + 2 - 2 = m by omega,
      show m + 2 - 1 = m + 1 by omega]
    cases m with
    | zero =>
      simp [schurP]; ring
    | succ k =>
      simp only [show k + 1 + 1 ≠ 1 by omega, ↓reduceIte, show k + 1 + 1 - 2 = k by omega]
      have hrec : schurP R (a * X) (k + 2) =
          schurP R (a * X) (k + 1) + (a * X) * X ^ (k + 2) * schurP R (a * X) k := rfl
      rw [hrec]
      have hx : a * X ^ (k + 3) = a * X * X ^ (k + 2) := by ring
      rw [hx]; ring
  · rw [show m + 2 + 1 = (m + 1) + 2 by omega, cfDen_succ_succ, rrFinB, ite_eq_left rfl, rrFinA,
      cfDen_rrFin_of_lt R a ε (m + 2) (le_refl _),
      cfDen_rrFin_of_lt R a ε (m + 1) (by omega)]
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
    have hrec : schurP R a (m + 2) = schurP R a (m + 1) + a * X ^ (m + 2) * schurP R a m := rfl
    rw [hrec]; ring

/-- Catalog ID: LN_p057_finite_cf4
**Finite Rogers–Ramanujan Continued Fraction at `n = 4, a = 1, ε = q`** (Book p. 57) over any
commutative ring `R`:
`1 / (1 + q / (1 + q² / (1 + q³ / (1 + q⁴ / (1 + q))))) = (P_3(q) + q P_2(q)) / (P_4(1) + q P_3(1))`
with exact explicit numerator and denominator polynomials. -/
theorem LN_p057_finite_cf4 :
    cfNum (rrFinA R 1) (rrFinB R 4 X) 5 = schurP R X 3 + X * schurP R X 2 ∧
      cfDen (rrFinA R 1) (rrFinB R 4 X) 5 = schurP R 1 4 + X * schurP R 1 3 ∧
      schurP R X 3 + X * schurP R X 2 =
        (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6) + X * (1 + X ^ 2 + X ^ 3) ∧
      schurP R 1 4 + X * schurP R 1 3 =
        (1 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) +
          X * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) := by
  have h := rrFiniteCF_num_den R (1 : R⟦X⟧) X (n := 4) (by decide)
  rw [one_mul] at h
  refine ⟨h.1, h.2, ?_, ?_⟩
  · simp only [schurP]; ring
  · simp only [schurP]; ring

/-- Catalog ID: LN_p057_finite_cf4
Convergent (`cfConv`) form of Book p. 57 finite continued fraction at `n = 4, a = 1, ε = q` over
any commutative ring `R`:
`cfConv (rrFinA R 1) (rrFinB R 4 X) 5 * (P_4(1) + q P_3(1)) = P_3(q) + q P_2(q)`. -/
theorem LN_p057_finite_cf4_cfConv :
    cfConv (rrFinA R 1) (rrFinB R 4 X) 5 * (schurP R 1 4 + X * schurP R 1 3) =
      schurP R X 3 + X * schurP R X 2 := by
  have h := LN_p057_finite_cf4 R
  rw [cfConv, ← h.2.1, mul_assoc, PowerSeries.invOfUnit_mul, mul_one, h.1]
  rw [h.2.1, h.2.2.2]
  simp

/-- Catalog ID: LN_p057_rec_slip
**Corrected Schur Polynomial Recurrence** (Book p. 57, line 18) over any commutative ring `R`:
`P_{n+2}(a) = P_{n+1}(a) + a q^{n+2} P_n(a)` (with `P_n(a)`, NOT `P_n(a q)`), together with the
explicit `n = 4, a = 1` instance. -/
theorem LN_p057_rec_slip_corrected (a : R⟦X⟧) (n : ℕ) :
    schurP R a (n + 2) = schurP R a (n + 1) + a * X ^ (n + 2) * schurP R a n :=
  rfl

/-- Catalog ID: LN_p057_rec_slip
**Exact Polynomial Discrepancy of Ramanujan's p. 57 Slip**: at `n = 4, a = 1`, Ramanujan's
manuscript recurrence `P_4(1) = P_3(1) + q⁴ P_2(q)` differs from the true `P_4(1)` by `q⁵ - q⁷`
(coefficient `+1` at `q⁵` and `-1` at `q⁷`). -/
theorem LN_p057_rec_slip_discrepancy :
    schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2) = X ^ 5 - X ^ 7 ∧
      (schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2)).coeff 5 = 1 ∧
      (schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2)).coeff 7 = -1 := by
  have hpoly : schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2) = X ^ 5 - X ^ 7 := by
    simp only [schurP]; ring
  refine ⟨hpoly, ?_, ?_⟩
  · rw [hpoly, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp
  · rw [hpoly, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp

/-- Catalog ID: LN_p057_rec_slip
**Formal Disproof of Ramanujan's Manuscript Slip** on Book p. 57, line 18 over any nontrivial
commutative ring `R`: `P_4(1) ≠ P_3(1) + q⁴ P_2(q)`. -/
theorem LN_p057_rec_slip_disproof [Nontrivial R] :
    schurP R 1 4 ≠ schurP R 1 3 + X ^ 4 * schurP R X 2 := by
  intro heq
  have h5 := (LN_p057_rec_slip_discrepancy R).2.1
  rw [heq, sub_self, map_zero] at h5
  exact one_ne_zero h5.symm

end RRDissectionFinite

end LostNotebook
