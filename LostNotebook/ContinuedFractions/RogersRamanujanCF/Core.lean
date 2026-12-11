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
# Rogers–Ramanujan Continued Fraction: Core Identities (`rr_cf_core` + `LN_p365_eq14`)

Shared helpers for `rogersCF`, contraction/root uniqueness, `qDeriv` helpers, and the core
Rogers–Ramanujan continued fraction identities (`LN_p044_qcf_iii`, `LN_p364_eq7a`, `LN_p364_eq7b`,
`LN_p364_eq8a`, `LN_p365_eq14`, `LN_p364_eq6`, `LN_p363_eq5`).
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

end LostNotebook
