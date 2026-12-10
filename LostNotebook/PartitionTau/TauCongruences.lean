/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.PartitionTau.EisensteinIdentities
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors

/-!
# Ramanujan's Congruences for `τ(n)`

This module formalizes Ramanujan's headline congruences for the Ramanujan tau function `τ(n)`
and associated Frobenius `η`-product congruences from Section 3 ("Properties of `p(n)` and `τ(n)`",
Book pp. 135–177):

* `LN_p153_eq12_7`: `τ(n) ≡ σ₁₁(n) (mod 691)`
* `LN_p169_insA_mod2`: `∑ τ(n) x^n ≡ x ψ(x^8) (mod 2)` (`τ(n)` is odd iff `n` is an odd square)
* `LN_p153_eq12_3a`: `τ(n) ≡ n^2 σ₁(n) (mod 9)`
* `LN_p173_insG_mod3`: `τ(n) ≡ n σ₁(n) (mod 3)`
* `LN_p153_eq12_3b`: `τ(n) ≡ n^2 σ₇(n) (mod 27)`
* `LN_p135_eq1_5`, `LN_p135_eq1_6`, `LN_p136_eq2_1`, `LN_p170_insA_mod5`:
  `τ(n) ≡ n σ₁(n) (mod 5)`, `τ(5n) ≡ 0 (mod 5)`, and mod-5 generating-function congruences
* `LN_p138_eq3_3`, `LN_p138_eq3_5`, `LN_p139_eq4_2`:
  `τ(n) ≡ n σ₉(n) (mod 25)` and mod-25 generating-function congruences
* `LN_p141_eq6_2`, `LN_p170_insA_mod7a`, `LN_p170_insA_mod7b`:
  `τ(n) ≡ n σ₃(n) (mod 7)`, `τ(7n) ≡ 0 (mod 7)`, `τ(7n - 1) ≡ 0 (mod 7)`
* `LN_p150_eq10_5`: `Δ(x) ≡ x (x;x)_∞^2 (x^11;x^11)_∞^2 (mod 11)`
* `LN_p152_eq12_1b`, `LN_p152_eq12_1a`:
  `τ(n) ≡ n^3 σ₅(n) (mod 32)` and `τ(n) ≡ n^3 σ₁(n) (mod 16)`
* `LN_p153_eq12_4d`, `LN_p153_eq12_5c`, `LN_p153_eq12_6c`:
  CRT congruences mod `120`, `168`, and `1050`
* `LN_p162_eq17_1`: `Δ(x) ≡ x (x;x)_∞ (x^23;x^23)_∞ (mod 23)` and `τ(n) ≡ 0 (mod 23)` whenever
  `n` is a quadratic nonresidue modulo `23`
* `LN_p176_insJ_mod256`: `τ(n) ≡ σ₁₁(n) (mod 256)` for all odd `n`
* `LN_p177_insJ_mod176896`: `τ(n) ≡ σ₁₁(n) (mod 176896)` for all odd `n` (`176896 = 256 * 691`).
-/

@[expose] public section

open Finset Function PowerSeries
open scoped ArithmeticFunction.sigma

namespace LostNotebook

/-! ### Helper Lemmas: `ZMod` Bridges, Divisor Sums, and Frobenius on `eulerProd` -/

section Helpers

/-- Bridge from equality in `ZMod m` to `Int.ModEq m`. -/
private theorem int_modEq_of_zmod_eq {m : ℕ} {a b : ℤ}
    (h : (a : ZMod m) = (b : ZMod m)) : a ≡ b [ZMOD (m : ℤ)] :=
  (ZMod.intCast_eq_intCast_iff a b m).mp h

/-- Power congruence on `ℕ` deduced from a finite check on `ZMod m`. -/
private theorem nat_pow_modEq_of_zmod {a b m : ℕ}
    (h : ∀ x : ZMod m, x ^ a = x ^ b) (d : ℕ) : d ^ a ≡ d ^ b [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  exact h (d : ZMod m)

/-- Finite sum preserves `Nat.ModEq`. -/
private theorem finset_sum_modEq {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (ZMod.natCast_eq_natCast_iff _ _ m).mpr (h i hi)

/-- Composition of `PowerSeries.expand`: `(f.expand a ha).expand b hb = f.expand (a * b)`. -/
private theorem expand_expand_powerSeries {R : Type*} [CommRing R] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (f : R⟦X⟧) :
    (f.expand a ha).expand b hb = f.expand (a * b) (mul_ne_zero ha hb) := by
  ext n
  by_cases hdiv : a * b ∣ n
  · obtain ⟨k, rfl⟩ := hdiv
    have h1 : a * b * k = b * (a * k) := by ring
    rw [PowerSeries.coeff_expand_mul, h1, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (a * b) (mul_ne_zero ha hb) f hdiv]
    by_cases hbd : b ∣ n
    · obtain ⟨m, rfl⟩ := hbd
      rw [PowerSeries.coeff_expand_mul]
      have had : ¬ a ∣ m := by
        intro ⟨k, hk⟩
        apply hdiv
        exact ⟨k, by rw [hk]; ring⟩
      rw [PowerSeries.coeff_expand_of_not_dvd a ha f had]
    · rw [PowerSeries.coeff_expand_of_not_dvd b hb _ hbd]

/-- Power stabilization for `PowerSeries`: if `f` and `g` agree on coefficients `≤ n`,
then `f ^ k` and `g ^ k` agree on coefficient `n`. -/
private theorem coeff_pow_eq_of_forall_coeff_eq {R : Type*} [CommRing R]
    {f g : R⟦X⟧} {k n : ℕ} (h : ∀ j ≤ n, f.coeff j = g.coeff j) :
    (f ^ k).coeff n = (g ^ k).coeff n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_forall_coeff_eq
      (fun j hj ↦ ih (fun i hi ↦ h i (hi.trans hj)))
      h

/-- Equality of constant numerals in `(ZMod m)⟦X⟧` deduced from equality in `ZMod m`. -/
private theorem ofNat_eq_ofNat_powerSeries_zmod {m a b : ℕ} [a.AtLeastTwo] [b.AtLeastTwo]
    (h : (OfNat.ofNat a : ZMod m) = OfNat.ofNat b) :
    (OfNat.ofNat a : (ZMod m)⟦X⟧) = OfNat.ofNat b := by
  ext n
  rw [coeff_ofNat_powerSeries, coeff_ofNat_powerSeries]
  split_ifs
  · exact h
  · rfl

private theorem ofNat_eq_one_powerSeries_zmod {m a : ℕ} [a.AtLeastTwo]
    (h : (OfNat.ofNat a : ZMod m) = 1) :
    (OfNat.ofNat a : (ZMod m)⟦X⟧) = 1 := by
  ext n
  rw [coeff_ofNat_powerSeries, PowerSeries.coeff_one]
  split_ifs
  · exact h
  · rfl

private theorem ofNat_eq_neg_one_powerSeries_zmod {m a : ℕ} [a.AtLeastTwo]
    (h : (OfNat.ofNat a : ZMod m) = -1) :
    (OfNat.ofNat a : (ZMod m)⟦X⟧) = -1 := by
  ext n
  rw [coeff_ofNat_powerSeries, map_neg, PowerSeries.coeff_one]
  split_ifs
  · exact h
  · simp

private theorem ofNat_eq_zero_powerSeries_zmod {m a : ℕ} [a.AtLeastTwo]
    (h : (OfNat.ofNat a : ZMod m) = 0) :
    (OfNat.ofNat a : (ZMod m)⟦X⟧) = 0 := by
  ext n
  rw [coeff_ofNat_powerSeries, map_zero]
  split_ifs
  · exact h
  · rfl

/-- Prime Frobenius on `eulerProd`: over `ZMod p` (for prime `p`),
`(eulerProd (ZMod p)) ^ p = eulerProdPow (ZMod p) p`. -/
theorem eulerProd_pow_prime_zmod (p : ℕ) [Fact p.Prime] :
    (eulerProd (ZMod p)) ^ p = eulerProdPow (ZMod p) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hchar : CharP ((ZMod p)⟦X⟧) p := by
    refine ⟨fun n ↦ ?_⟩
    constructor
    · intro h
      have h0 := congrArg (PowerSeries.coeff 0) h
      simp only [map_natCast, PowerSeries.coeff_zero_eq_constantCoeff, map_zero] at h0
      exact (ZMod.natCast_eq_zero_iff n p).mp h0
    · intro h
      have hz : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr h
      ext m
      by_cases hm : m = 0
      · subst hm
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hz
      · have hC : (n : (ZMod p)⟦X⟧) = PowerSeries.C (n : ZMod p) := by simp
        rw [hC, PowerSeries.coeff_C, ite_eq_right hm, map_zero]
  ext n
  have hstab1 : ((eulerProd (ZMod p)) ^ p).coeff n =
      ((qPochhammer (X : (ZMod p)⟦X⟧) X (n + 1)) ^ p).coeff n :=
    coeff_pow_eq_of_forall_coeff_eq fun j hj ↦
      (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm
  have hpow : (qPochhammer (X : (ZMod p)⟦X⟧) X (n + 1)) ^ p =
      qPochhammer ((X : (ZMod p)⟦X⟧) ^ p) (X ^ p) (n + 1) := by
    rw [qPochhammer, qPochhammer, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [sub_pow_char (1 : (ZMod p)⟦X⟧) (X * X ^ k), one_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm k p]
  have hxp : ((X : (ZMod p)⟦X⟧) ^ p).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hp]
  rw [hstab1, hpow, eulerProdPow, coeff_qPochhammer_eq_coeff_qPochhammerInf hxp (by omega)]

/-- Algebraic identity in any commutative ring where `25 = 0`: `(1 - a)^25 = (1 - a^5)^5`. -/
private lemma one_sub_pow_25_of_char_25 {A : Type*} [CommRing A]
    (h25 : (25 : A) = 0) (a : A) : (1 - a) ^ 25 = (1 - a ^ 5) ^ 5 := by
  have hbin : ∀ x y : A, (x + 5 * y) ^ 5 = x ^ 5 := by
    intro x y
    have h2 : (x + 5 * y) ^ 5 - x ^ 5 =
        25 * (y * x ^ 4 + 10 * y ^ 2 * x ^ 3 + 50 * y ^ 3 * x ^ 2 + 125 * y ^ 4 * x +
          125 * y ^ 5) := by ring
    exact sub_eq_zero.mp (by rw [h2, h25, zero_mul])
  have hpow25 : (1 - a) ^ 25 = ((1 - a) ^ 5) ^ 5 := by
    rw [← pow_mul]
  have h1 : (1 - a) ^ 5 = (1 - a ^ 5) + 5 * (-a + 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) := by ring
  rw [hpow25, h1, hbin]

/-- Prime-square Frobenius on `eulerProd` mod 25:
`(eulerProd (ZMod 25)) ^ 25 = (eulerProdPow (ZMod 25) 5) ^ 5`. -/
theorem eulerProd_pow_25_zmod25 :
    (eulerProd (ZMod 25)) ^ 25 = (eulerProdPow (ZMod 25) 5) ^ 5 := by
  have h25 : (25 : (ZMod 25)⟦X⟧) = 0 := ofNat_eq_zero_powerSeries_zmod (by decide)
  ext n
  have hstab1 : ((eulerProd (ZMod 25)) ^ 25).coeff n =
      ((qPochhammer (X : (ZMod 25)⟦X⟧) X (n + 1)) ^ 25).coeff n :=
    coeff_pow_eq_of_forall_coeff_eq fun j hj ↦
      (coeff_qPochhammer_eq_coeff_qPochhammerInf PowerSeries.constantCoeff_X (by omega)).symm
  have hx5 : ((X : (ZMod 25)⟦X⟧) ^ 5).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide)]
  have hstab2 : ((eulerProdPow (ZMod 25) 5) ^ 5).coeff n =
      ((qPochhammer ((X : (ZMod 25)⟦X⟧) ^ 5) (X ^ 5) (n + 1)) ^ 5).coeff n :=
    coeff_pow_eq_of_forall_coeff_eq fun j hj ↦
      (coeff_qPochhammer_eq_coeff_qPochhammerInf hx5 (by omega)).symm
  have hpow : (qPochhammer (X : (ZMod 25)⟦X⟧) X (n + 1)) ^ 25 =
      (qPochhammer ((X : (ZMod 25)⟦X⟧) ^ 5) (X ^ 5) (n + 1)) ^ 5 := by
    rw [qPochhammer, qPochhammer, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [one_sub_pow_25_of_char_25 h25, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 5]
  rw [hstab1, hstab2, hpow]

/-- Helper for `coeff_qDeriv` applied to `sigmaGen ℤ k`. -/
private lemma coeff_qDeriv_sigmaGen_int (k n : ℕ) :
    (qDeriv (sigmaGen ℤ k)).coeff n = (n : ℤ) * (σ k n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private lemma coeff_qDeriv2_sigmaGen_int (k n : ℕ) :
    (qDeriv (qDeriv (sigmaGen ℤ k))).coeff n = (n : ℤ) ^ 2 * (σ k n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, pow_two, mul_assoc]

private lemma coeff_qDeriv3_sigmaGen_int (k n : ℕ) :
    (qDeriv (qDeriv (qDeriv (sigmaGen ℤ k)))).coeff n = (n : ℤ) ^ 3 * (σ k n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, pow_succ, mul_assoc]

/-- Divisor-sum congruence helper: if `d^a ≡ d^b [MOD m]` for all `d : ℕ`, then
`σ a n ≡ σ b n [MOD m]` for all `n : ℕ`. -/
private theorem sigma_modEq_of_pow_modEq {a b m : ℕ}
    (hpow : ∀ d : ℕ, d ^ a ≡ d ^ b [MOD m]) (n : ℕ) :
    σ a n ≡ σ b n [MOD m] := by
  simp only [ArithmeticFunction.sigma_apply]
  exact finset_sum_modEq _ fun d _ ↦ hpow d

private theorem sigma_int_modEq_of_pow_modEq {a b m : ℕ}
    (hpow : ∀ d : ℕ, d ^ a ≡ d ^ b [MOD m]) (n : ℕ) :
    (σ a n : ℤ) ≡ (σ b n : ℤ) [ZMOD (m : ℤ)] :=
  Int.natCast_modEq_iff.mpr (sigma_modEq_of_pow_modEq hpow n)

/-- Divisor-sum congruence lifted to `sigmaGen (ZMod m)`. -/
private theorem sigmaGen_zmod_eq_of_pow_modEq {a b m : ℕ}
    (hpow : ∀ d : ℕ, d ^ a ≡ d ^ b [MOD m]) :
    sigmaGen (ZMod m) a = sigmaGen (ZMod m) b := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [coeff_sigmaGen, ite_eq_right hn]
    exact (ZMod.natCast_eq_natCast_iff _ _ m).mpr (sigma_modEq_of_pow_modEq hpow n)

end Helpers

/-! ### Modulus 691 (`LN_p153_eq12_7`) -/

section Mod691

/-- Catalog ID: LN_p153_eq12_7
Ramanujan's celebrated congruence `τ(n) ≡ σ₁₁(n) (mod 691)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_sigma11_mod_691 (n : ℕ) :
    ramanujanTau n ≡ (σ 11 n : ℤ) [ZMOD 691] := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h := congrArg (PowerSeries.coeff n) (mul_sigma11_sub_tauGenFun ℤ)
    rw [← smul_eq_ofNat_mul 65520, ← smul_eq_ofNat_mul 691, PowerSeries.coeff_smul,
      PowerSeries.coeff_smul, map_sub, coeff_sigmaGen, ite_eq_right hn, coeff_tauGenFun_eq_intCast,
      Int.cast_id, smul_eq_mul, smul_eq_mul] at h
    have hdvd : (691 : ℤ) ∣ 65520 * ((σ 11 n : ℤ) - ramanujanTau n) :=
      ⟨((eisensteinQ ℤ) ^ 3 - 1 - 720 * tauGenFun ℤ).coeff n, h⟩
    have hcop : IsCoprime (691 : ℤ) 65520 := by
      rw [Int.isCoprime_iff_gcd_eq_one]; decide
    have hdvd' : (691 : ℤ) ∣ (σ 11 n : ℤ) - ramanujanTau n :=
      hcop.dvd_of_dvd_mul_left hdvd
    exact Int.modEq_iff_dvd.mpr hdvd'

end Mod691

/-! ### Modulus 2 (`LN_p169_insA_mod2`) -/

section Mod2

/-- Over `ZMod 2`, Jacobi's cube series equals Ramanujan's `ψ(q)`. -/
private lemma jacobiCubeSeries_zmod2 :
    jacobiCubeSeries (ZMod 2) = ramanujanPsi (ZMod 2) := by
  classical
  ext n
  simp only [jacobiCubeSeries, coeff_ramanujanPsi, PowerSeries.coeff_mk]
  split_ifs with h
  · have hneg : (-1 : ZMod 2) = 1 := by decide
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [hneg, h2]
  · rfl

/-- Catalog ID: LN_p169_insA_mod2
Generating-function parity congruence `∑ τ(n) x^n ≡ x ψ(x^8) (mod 2)`. -/
theorem tauGenFun_zmod2_eq_X_mul_psi_expand8 :
    tauGenFun (ZMod 2) = X * (ramanujanPsi (ZMod 2)).expand 8 (by decide) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (eulerProd (ZMod 2)) ^ 2 = (eulerProd (ZMod 2)).expand 2 (by decide) := by
    rw [eulerProd_pow_prime_zmod 2, eulerProdPow_eq_expand]
  have h4 : (eulerProd (ZMod 2)) ^ 4 = (eulerProd (ZMod 2)).expand 4 (by decide) := by
    calc (eulerProd (ZMod 2)) ^ 4 = ((eulerProd (ZMod 2)) ^ 2) ^ 2 := by ring
      _ = ((eulerProd (ZMod 2)).expand 2 (by decide)) ^ 2 := by rw [h2]
      _ = ((eulerProd (ZMod 2)) ^ 2).expand 2 (by decide) := (map_pow _ _ _).symm
      _ = ((eulerProd (ZMod 2)).expand 2 (by decide)).expand 2 (by decide) := by rw [h2]
      _ = (eulerProd (ZMod 2)).expand 4 (by decide) := expand_expand_powerSeries _ _ _
  have h8 : (eulerProd (ZMod 2)) ^ 8 = (eulerProd (ZMod 2)).expand 8 (by decide) := by
    calc (eulerProd (ZMod 2)) ^ 8 = ((eulerProd (ZMod 2)) ^ 4) ^ 2 := by ring
      _ = ((eulerProd (ZMod 2)).expand 4 (by decide)) ^ 2 := by rw [h4]
      _ = ((eulerProd (ZMod 2)) ^ 2).expand 4 (by decide) := (map_pow _ _ _).symm
      _ = ((eulerProd (ZMod 2)).expand 2 (by decide)).expand 4 (by decide) := by rw [h2]
      _ = (eulerProd (ZMod 2)).expand 8 (by decide) := expand_expand_powerSeries _ _ _
  have h24 : (eulerProd (ZMod 2)) ^ 24 = ((eulerProd (ZMod 2)) ^ 8) ^ 3 := by ring
  rw [tauGenFun, h24, h8, ← map_pow, jacobi_cube_identity, jacobiCubeSeries_zmod2]

/-- Catalog ID: LN_p169_insA_mod2
Parity characterization of `τ(n)`: `τ(n)` is odd if and only if `n` is an odd square `(2k + 1)^2`. -/
theorem odd_ramanujanTau_iff (n : ℕ) :
    Odd (ramanujanTau n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2 := by
  classical
  have hcoeff : (ramanujanTau n : ZMod 2) =
      (X * (ramanujanPsi (ZMod 2)).expand 8 (by decide)).coeff n := by
    rw [← coeff_tauGenFun_eq_intCast, tauGenFun_zmod2_eq_X_mul_psi_expand8]
  have hodd_iff : Odd (ramanujanTau n) ↔ (ramanujanTau n : ZMod 2) = 1 := by
    constructor
    · rintro ⟨m, hm⟩
      rw [hm]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    · intro h
      rw [Int.odd_iff]
      have hmod : ramanujanTau n ≡ 1 [ZMOD 2] := int_modEq_of_zmod_eq (by simpa using h)
      exact hmod
  rw [hodd_iff, hcoeff]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, zero_ne_one, false_iff, not_exists]
    intro k hk
    have : 0 < (2 * k + 1) ^ 2 := by positivity
    omega
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    by_cases hdiv : 8 ∣ m
    · obtain ⟨t, rfl⟩ := hdiv
      rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
      split_ifs with ht
      · simp only [true_iff]
        obtain ⟨k, hk⟩ := ht
        refine ⟨k, ?_⟩
        have htri := two_mul_triNat k
        rw [hk] at htri
        ring_nf at htri ⊢
        omega
      · simp only [zero_ne_one, false_iff, not_exists]
        intro k hk
        apply ht
        refine ⟨k, ?_⟩
        have htri := two_mul_triNat k
        have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        omega
    · rw [PowerSeries.coeff_expand_of_not_dvd 8 (by decide) _ hdiv]
      simp only [zero_ne_one, false_iff, not_exists]
      intro k hk
      apply hdiv
      have htri := two_mul_triNat k
      have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      refine ⟨triNat k, ?_⟩
      omega

end Mod2

/-! ### Moduli 3, 9, and 27 (`LN_p173_insG_mod3`, `LN_p153_eq12_3a`, `LN_p153_eq12_3b`) -/

section Mod3And9And27

/-- Catalog ID: LN_p153_eq12_3b
Ramanujan's mod-27 congruence `τ(n) ≡ n^2 σ₇(n) (mod 27)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_sq_mul_sigma7_mod_27 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) ^ 2 * (σ 7 n : ℤ) [ZMOD 27] := by
  have h := congrArg (PowerSeries.coeff n) (tauGenFun_eq_qDeriv2_sigma7_sub ℤ)
  rw [coeff_tauGenFun_eq_intCast, Int.cast_id, map_sub, coeff_qDeriv2_sigmaGen_int,
    ← smul_eq_ofNat_mul 540, PowerSeries.coeff_smul, smul_eq_mul] at h
  rw [Int.modEq_iff_dvd]
  refine ⟨20 * ((qDeriv (sigmaGen ℤ 3)) ^ 2).coeff n, ?_⟩
  linarith

/-- Catalog ID: LN_p153_eq12_3a
Ramanujan's mod-9 congruence `τ(n) ≡ n^2 σ₁(n) (mod 9)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_sq_mul_sigma1_mod_9 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) ^ 2 * (σ 1 n : ℤ) [ZMOD 9] := by
  have h11 := eisensteinQ_cube_sub_eisensteinR_sq ℤ
  have h54b := eisensteinP_cube_sub_three_PQ_add_two_R ℤ
  have hsum : 1728 * (tauGenFun ℤ - qDeriv (qDeriv (sigmaGen ℤ 1))) =
      (eisensteinQ ℤ) ^ 3 + (eisensteinP ℤ) ^ 3 + 1 - 3 * eisensteinP ℤ * eisensteinQ ℤ -
        (eisensteinR ℤ - 1) ^ 2 := by
    linear_combination -h11 - h54b
  let a : ℤ⟦X⟧ := 80 * sigmaGen ℤ 3
  let b : ℤ⟦X⟧ := -8 * sigmaGen ℤ 1
  let c : ℤ⟦X⟧ := -56 * sigmaGen ℤ 5
  have hQ : eisensteinQ ℤ = 1 + 3 * a := by
    rw [eisensteinQ, smul_eq_ofNat_mul]; dsimp [a]; ring
  have hP : eisensteinP ℤ = 1 + 3 * b := by
    rw [eisensteinP, smul_eq_ofNat_mul]; dsimp [b]; ring
  have hR : eisensteinR ℤ = 1 + 9 * c := by
    rw [eisensteinR, smul_eq_ofNat_mul]; dsimp [c]; ring
  have h3_s3_s1 : ∀ k : ℕ, (3 : ℤ) ∣ (σ 3 k : ℤ) - (σ 1 k : ℤ) := fun k ↦
    Int.modEq_iff_dvd.mp
      (sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) k).symm
  have h3_s5_s1 : ∀ k : ℕ, (3 : ℤ) ∣ (σ 5 k : ℤ) - (σ 1 k : ℤ) := fun k ↦
    Int.modEq_iff_dvd.mp
      (sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) k).symm
  let w31 : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else ((σ 3 k : ℤ) - (σ 1 k : ℤ)) / 3
  let w51 : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else ((σ 5 k : ℤ) - (σ 1 k : ℤ)) / 3
  have hw31 : sigmaGen ℤ 3 = sigmaGen ℤ 1 + 3 * w31 := by
    ext k
    rw [map_add, ← smul_eq_ofNat_mul 3, PowerSeries.coeff_smul, smul_eq_mul, coeff_sigmaGen,
      coeff_sigmaGen, PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [ite_eq_right hk]
      have hd := Int.mul_ediv_cancel' (h3_s3_s1 k)
      linarith
  have hw51 : sigmaGen ℤ 5 = sigmaGen ℤ 1 + 3 * w51 := by
    ext k
    rw [map_add, ← smul_eq_ofNat_mul 3, PowerSeries.coeff_smul, smul_eq_mul, coeff_sigmaGen,
      coeff_sigmaGen, PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [ite_eq_right hk]
      have hd := Int.mul_ediv_cancel' (h3_s5_s1 k)
      linarith
  let W9 : ℤ⟦X⟧ :=
    let s1 := sigmaGen ℤ 1
    (24 * s1 + 80 * w31) ^ 2 * (1 + 3 * (24 * s1 + 80 * w31)) -
      (80 * (s1 + 3 * w31)) * (-8 * s1) * (24 * s1 + 80 * w31) -
      (832 * s1 ^ 2 + 6272 * s1 * w51 + 9408 * w51 ^ 2 - 640 * s1 * w31)
  have h243 : 1728 * (tauGenFun ℤ - qDeriv (qDeriv (sigmaGen ℤ 1))) = 243 * W9 := by
    rw [hsum, hQ, hP, hR]
    dsimp only [a, b, c, W9]
    rw [hw31, hw51]
    ring
  have hn := congrArg (PowerSeries.coeff n) h243
  rw [← smul_eq_ofNat_mul 1728, ← smul_eq_ofNat_mul 243, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, map_sub, coeff_tauGenFun_eq_intCast, Int.cast_id,
    coeff_qDeriv2_sigmaGen_int, smul_eq_mul, smul_eq_mul] at hn
  have h9 : (9 : ℤ) ∣ 64 * (ramanujanTau n - (n : ℤ) ^ 2 * (σ 1 n : ℤ)) := by
    refine ⟨W9.coeff n, ?_⟩
    linarith
  have hcop : IsCoprime (9 : ℤ) 64 := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  exact (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left h9)).symm

/-- If `n ≡ 2 [MOD 3]`, then `3 ∣ σ₁(n)` (by pairing each divisor `d` with `n / d`). -/
private theorem three_dvd_sigma1_of_mod_three_eq_two {n : ℕ} (hn : n % 3 = 2) :
    3 ∣ σ 1 n := by
  have hpair : 2 * σ 1 n = ∑ d ∈ n.divisors, (d + n / d) := by
    rw [Finset.sum_add_distrib, ArithmeticFunction.sigma_apply]
    have hsum_div : ∑ d ∈ n.divisors, (n / d) = ∑ d ∈ n.divisors, d :=
      Nat.sum_div_divisors (f := fun d ↦ d) n
    simp only [pow_one]
    omega
  have h3_each : ∀ d ∈ n.divisors, 3 ∣ d + n / d := by
    intro d hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hcast : ((d : ZMod 3) * ((n / d : ℕ) : ZMod 3)) = (2 : ZMod 3) := by
      rw [← Nat.cast_mul, hmul, ← ZMod.natCast_mod, hn]
      rfl
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    revert hcast
    generalize (d : ZMod 3) = x
    generalize ((n / d : ℕ) : ZMod 3) = y
    revert x y
    decide
  have h3_sum : 3 ∣ 2 * σ 1 n := by
    rw [hpair]
    exact Finset.dvd_sum h3_each
  exact (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left h3_sum

/-- Catalog ID: LN_p173_insG_mod3
Ramanujan's mod-3 congruence `τ(n) ≡ n σ₁(n) (mod 3)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_mul_sigma1_mod_3 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) * (σ 1 n : ℤ) [ZMOD 3] := by
  have h9 := (ramanujanTau_modEq_sq_mul_sigma1_mod_9 n).of_dvd (by decide : (3 : ℤ) ∣ 9)
  refine h9.trans ?_
  rw [Int.modEq_iff_dvd]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h3n : (3 : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
    have : (n : ℤ) * (σ 1 n : ℤ) - (n : ℤ) ^ 2 * (σ 1 n : ℤ) =
        (n : ℤ) * ((1 - (n : ℤ)) * (σ 1 n : ℤ)) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left h3n _
  · have h3n1 : (3 : ℤ) ∣ 1 - (n : ℤ) := by
      have : (n : ℤ) % 3 = 1 := by omega
      omega
    have : (n : ℤ) * (σ 1 n : ℤ) - (n : ℤ) ^ 2 * (σ 1 n : ℤ) =
        (1 - (n : ℤ)) * ((n : ℤ) * (σ 1 n : ℤ)) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left h3n1 _
  · have h3s : (3 : ℤ) ∣ (σ 1 n : ℤ) :=
      Int.natCast_dvd_natCast.mpr (three_dvd_sigma1_of_mod_three_eq_two h2)
    have : (n : ℤ) * (σ 1 n : ℤ) - (n : ℤ) ^ 2 * (σ 1 n : ℤ) =
        (σ 1 n : ℤ) * ((n : ℤ) - (n : ℤ) ^ 2) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left h3s _

end Mod3And9And27

/-! ### Moduli 5 and 25 (`LN_p135_eq1_5`, `LN_p135_eq1_6`, `LN_p136_eq2_1`, `LN_p170_insA_mod5`,
`LN_p138_eq3_3`, `LN_p138_eq3_5`, `LN_p139_eq4_2`) -/

section Mod5And25

/-- Catalog ID: LN_p135_eq1_5
Frobenius congruence `(x;x)_∞^24 ≡ (x^25;x^25)_∞ / (x;x)_∞ (mod 5)`. -/
theorem eulerProd_pow_24_zmod5 :
    (eulerProd (ZMod 5)) ^ 24 = eulerProdPow (ZMod 5) 25 * partitionGenFun (ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 : (eulerProd (ZMod 5)) ^ 5 = (eulerProd (ZMod 5)).expand 5 (by decide) := by
    rw [eulerProd_pow_prime_zmod 5, eulerProdPow_eq_expand]
  have h25 : (eulerProd (ZMod 5)) ^ 25 = eulerProdPow (ZMod 5) 25 := by
    calc (eulerProd (ZMod 5)) ^ 25 = ((eulerProd (ZMod 5)) ^ 5) ^ 5 := by ring
      _ = ((eulerProd (ZMod 5)).expand 5 (by decide)) ^ 5 := by rw [h5]
      _ = ((eulerProd (ZMod 5)) ^ 5).expand 5 (by decide) := (map_pow _ _ _).symm
      _ = ((eulerProd (ZMod 5)).expand 5 (by decide)).expand 5 (by decide) := by rw [h5]
      _ = (eulerProd (ZMod 5)).expand 25 (by decide) := expand_expand_powerSeries _ _ _
      _ = eulerProdPow (ZMod 5) 25 := (eulerProdPow_eq_expand _ _).symm
  calc (eulerProd (ZMod 5)) ^ 24
      = (eulerProd (ZMod 5)) ^ 24 * (eulerProd (ZMod 5) * partitionGenFun (ZMod 5)) := by
          rw [eulerProd_mul_partitionGenFun, mul_one]
    _ = (eulerProd (ZMod 5)) ^ 25 * partitionGenFun (ZMod 5) := by ring
    _ = eulerProdPow (ZMod 5) 25 * partitionGenFun (ZMod 5) := by rw [h25]

/-- Over `ZMod 5`, `eisensteinQ (ZMod 5) = 1`. -/
private lemma eisensteinQ_zmod5 : eisensteinQ (ZMod 5) = 1 := by
  rw [eisensteinQ]
  have h240 : (240 : ZMod 5) = 0 := by decide
  simp [h240]

/-- Over `ZMod 5`, `eisensteinR (ZMod 5) = eisensteinP (ZMod 5)`. -/
private lemma eisensteinR_eq_eisensteinP_zmod5 :
    eisensteinR (ZMod 5) = eisensteinP (ZMod 5) := by
  rw [eisensteinR, eisensteinP]
  have h504 : (504 : ZMod 5) = (24 : ZMod 5) := by decide
  have hs : sigmaGen (ZMod 5) 5 = sigmaGen (ZMod 5) 1 :=
    sigmaGen_zmod_eq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide))
  rw [h504, hs]

/-- Generating-function mod-5 congruence `tauGenFun (ZMod 5) = qDeriv (sigmaGen (ZMod 5) 1)`. -/
theorem tauGenFun_zmod5_eq_qDeriv_sigma1 :
    tauGenFun (ZMod 5) = qDeriv (sigmaGen (ZMod 5) 1) := by
  have h11 := eisensteinQ_cube_sub_eisensteinR_sq (ZMod 5)
  have h14 := eisensteinQ_sub_eisensteinP_sq (ZMod 5)
  rw [eisensteinQ_zmod5, eisensteinR_eq_eisensteinP_zmod5] at h11
  rw [eisensteinQ_zmod5] at h14
  have h1728 : (1728 : (ZMod 5)⟦X⟧) = 3 := ofNat_eq_ofNat_powerSeries_zmod (by decide)
  have h288 : (288 : (ZMod 5)⟦X⟧) = 3 := ofNat_eq_ofNat_powerSeries_zmod (by decide)
  rw [h1728] at h11
  rw [h288] at h14
  have h3 : (3 : (ZMod 5)⟦X⟧) * tauGenFun (ZMod 5) =
      (3 : (ZMod 5)⟦X⟧) * qDeriv (sigmaGen (ZMod 5) 1) := by
    linear_combination h14 - h11
  have h6 : (6 : (ZMod 5)⟦X⟧) = 1 := ofNat_eq_one_powerSeries_zmod (by decide)
  calc tauGenFun (ZMod 5) = 6 * tauGenFun (ZMod 5) := by rw [h6, one_mul]
    _ = 2 * (3 * tauGenFun (ZMod 5)) := by ring
    _ = 2 * (3 * qDeriv (sigmaGen (ZMod 5) 1)) := by rw [h3]
    _ = 6 * qDeriv (sigmaGen (ZMod 5) 1) := by ring
    _ = qDeriv (sigmaGen (ZMod 5) 1) := by rw [h6, one_mul]

/-- Catalog ID: LN_p136_eq2_1
Ramanujan's mod-5 congruence `τ(n) ≡ n σ₁(n) (mod 5)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_mul_sigma1_mod_5 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) * (σ 1 n : ℤ) [ZMOD 5] := by
  apply int_modEq_of_zmod_eq
  have h := congrArg (PowerSeries.coeff n) tauGenFun_zmod5_eq_qDeriv_sigma1
  rw [coeff_tauGenFun_eq_intCast, coeff_qDeriv, coeff_sigmaGen] at h
  by_cases hn : n = 0
  · subst hn; simp
  · simpa [hn] using h

/-- Catalog ID: LN_p135_eq1_6
Mod-5 generating-function congruence `x (x^25;x^25)_∞ / (x;x)_∞ ≡ ∑ n σ₁(n) x^n (mod 5)`. -/
theorem X_mul_eulerProdPow25_mul_partitionGenFun_zmod5 :
    X * eulerProdPow (ZMod 5) 25 * partitionGenFun (ZMod 5) = qDeriv (sigmaGen (ZMod 5) 1) := by
  rw [mul_assoc, ← eulerProd_pow_24_zmod5, ← tauGenFun, tauGenFun_zmod5_eq_qDeriv_sigma1]

/-- Catalog ID: LN_p170_insA_mod5
Ramanujan's congruence `τ(5n) ≡ 0 (mod 5)` for all `n : ℕ`. -/
theorem ramanujanTau_five_mul_mod_5 (n : ℕ) :
    ramanujanTau (5 * n) ≡ 0 [ZMOD 5] := by
  refine (ramanujanTau_modEq_mul_sigma1_mod_5 (5 * n)).trans ?_
  rw [Int.modEq_zero_iff_dvd]
  push_cast
  exact ⟨(n : ℤ) * (σ 1 (5 * n) : ℤ), by ring⟩

/-- Dissection form of `LN_p170_insA_mod5`: `dissect 5 0 (tauGenFun (ZMod 5)) = 0`. -/
theorem dissect_5_0_tauGenFun_zmod5 :
    dissect 5 0 (tauGenFun (ZMod 5)) = 0 := by
  ext n
  rw [coeff_dissect, add_zero, coeff_tauGenFun_eq_intCast, map_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.modEq_zero_iff_dvd.mp (ramanujanTau_five_mul_mod_5 n))

/-- Catalog ID: LN_p138_eq3_3
Frobenius congruence `(x;x)_∞^24 ≡ (x^5;x^5)_∞^5 / (x;x)_∞ (mod 25)`. -/
theorem eulerProd_pow_24_zmod25 :
    (eulerProd (ZMod 25)) ^ 24 = (eulerProdPow (ZMod 25) 5) ^ 5 * partitionGenFun (ZMod 25) := by
  calc (eulerProd (ZMod 25)) ^ 24
      = (eulerProd (ZMod 25)) ^ 24 * (eulerProd (ZMod 25) * partitionGenFun (ZMod 25)) := by
          rw [eulerProd_mul_partitionGenFun, mul_one]
    _ = (eulerProd (ZMod 25)) ^ 25 * partitionGenFun (ZMod 25) := by ring
    _ = (eulerProdPow (ZMod 25) 5) ^ 5 * partitionGenFun (ZMod 25) := by
          rw [eulerProd_pow_25_zmod25]

/-- Generating-function mod-25 congruence `tauGenFun (ZMod 25) = 2 * qDeriv σ₅ - qDeriv σ₁`. -/
theorem tauGenFun_zmod25_eq :
    tauGenFun (ZMod 25) = 2 * qDeriv (sigmaGen (ZMod 25) 5) - qDeriv (sigmaGen (ZMod 25) 1) := by
  have h11 := eisensteinQ_cube_sub_eisensteinR_sq ℤ
  have h14 := eisensteinQ_sub_eisensteinP_sq ℤ
  have h32 := eisensteinQ_sq_sub_eisensteinP_mul_eisensteinR ℤ
  have hdiff : 1728 * tauGenFun ℤ -
      (2016 * qDeriv (sigmaGen ℤ 5) - 288 * qDeriv (sigmaGen ℤ 1)) =
      eisensteinQ ℤ * (eisensteinQ ℤ - 1) ^ 2 - (eisensteinR ℤ - eisensteinP ℤ) ^ 2 := by
    linear_combination -h11 + 2 * h32 - h14
  have h5_s5_s1 : ∀ k : ℕ, (5 : ℤ) ∣ (σ 5 k : ℤ) - (σ 1 k : ℤ) := fun k ↦
    Int.modEq_iff_dvd.mp
      (sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) k).symm
  let w51 : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else ((σ 5 k : ℤ) - (σ 1 k : ℤ)) / 5
  have hw51 : sigmaGen ℤ 5 = sigmaGen ℤ 1 + 5 * w51 := by
    ext k
    rw [map_add, ← smul_eq_ofNat_mul 5, PowerSeries.coeff_smul, smul_eq_mul, coeff_sigmaGen,
      coeff_sigmaGen, PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [ite_eq_right hk]
      have hd := Int.mul_ediv_cancel' (h5_s5_s1 k)
      linarith
  have hQ1 : eisensteinQ ℤ - 1 = 5 * (48 * sigmaGen ℤ 3) := by
    rw [eisensteinQ, smul_eq_ofNat_mul]; ring
  have hRP : eisensteinR ℤ - eisensteinP ℤ = 5 * (-96 * sigmaGen ℤ 1 - 504 * w51) := by
    rw [eisensteinR, eisensteinP, smul_eq_ofNat_mul, smul_eq_ofNat_mul, hw51]; ring
  have h25_main : 1728 * tauGenFun ℤ -
      (2016 * qDeriv (sigmaGen ℤ 5) - 288 * qDeriv (sigmaGen ℤ 1)) =
      25 * (eisensteinQ ℤ * (48 * sigmaGen ℤ 3) ^ 2 -
        (-96 * sigmaGen ℤ 1 - 504 * w51) ^ 2) := by
    rw [hdiff, hQ1, hRP]; ring
  have hmap := congrArg (PowerSeries.map (Int.castRingHom (ZMod 25))) h25_main
  have h25z : (25 : (ZMod 25)⟦X⟧) = 0 := ofNat_eq_zero_powerSeries_zmod (by decide)
  simp only [map_sub, map_mul, map_ofNat, map_tauGenFun, map_qDeriv, map_sigmaGen,
    h25z, zero_mul] at hmap
  have hcoeff_rel : 2016 * qDeriv (sigmaGen ℤ 5) - 288 * qDeriv (sigmaGen ℤ 1) -
      3 * (2 * qDeriv (sigmaGen ℤ 5) - qDeriv (sigmaGen ℤ 1)) =
      25 * (80 * qDeriv (sigmaGen ℤ 5) - 11 * qDeriv (sigmaGen ℤ 1) + 2 * qDeriv w51) := by
    have hq5 : qDeriv (sigmaGen ℤ 5) = qDeriv (sigmaGen ℤ 1) + 5 * qDeriv w51 := by
      rw [hw51, qDeriv_add, qDeriv_ofNat_mul]
    linear_combination 10 * hq5
  have hmap2 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 25))) hcoeff_rel
  simp only [map_sub, map_mul, map_ofNat, map_qDeriv, map_sigmaGen, h25z, zero_mul] at hmap2
  have h1728 : (1728 : (ZMod 25)⟦X⟧) = 3 := ofNat_eq_ofNat_powerSeries_zmod (by decide)
  rw [h1728] at hmap
  have h3eq : (3 : (ZMod 25)⟦X⟧) * tauGenFun (ZMod 25) =
      3 * (2 * qDeriv (sigmaGen (ZMod 25) 5) - qDeriv (sigmaGen (ZMod 25) 1)) := by
    linear_combination hmap + hmap2
  have h51 : (51 : (ZMod 25)⟦X⟧) = 1 := ofNat_eq_one_powerSeries_zmod (by decide)
  calc tauGenFun (ZMod 25) = 51 * tauGenFun (ZMod 25) := by rw [h51, one_mul]
    _ = 17 * (3 * tauGenFun (ZMod 25)) := by ring
    _ = 17 * (3 * (2 * qDeriv (sigmaGen (ZMod 25) 5) - qDeriv (sigmaGen (ZMod 25) 1))) := by
          rw [h3eq]
    _ = 51 * (2 * qDeriv (sigmaGen (ZMod 25) 5) - qDeriv (sigmaGen (ZMod 25) 1)) := by ring
    _ = 2 * qDeriv (sigmaGen (ZMod 25) 5) - qDeriv (sigmaGen (ZMod 25) 1) := by rw [h51, one_mul]

/-- Catalog ID: LN_p138_eq3_5
Mod-25 generating-function congruence
`x (x^5;x^5)_∞^5 / (x;x)_∞ ≡ ∑ (2n σ₅(n) - n σ₁(n)) x^n (mod 25)`. -/
theorem X_mul_eulerProdPow5_pow5_mul_partitionGenFun_zmod25 :
    X * (eulerProdPow (ZMod 25) 5) ^ 5 * partitionGenFun (ZMod 25) =
      2 * qDeriv (sigmaGen (ZMod 25) 5) - qDeriv (sigmaGen (ZMod 25) 1) := by
  rw [mul_assoc, ← eulerProd_pow_24_zmod25, ← tauGenFun, tauGenFun_zmod25_eq]

/-- Catalog ID: LN_p139_eq4_2
Ramanujan's mod-25 congruence `τ(n) ≡ n σ₉(n) (mod 25)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_mul_sigma9_mod_25 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) * (σ 9 n : ℤ) [ZMOD 25] := by
  have h1 : ramanujanTau n ≡ 2 * (n : ℤ) * (σ 5 n : ℤ) - (n : ℤ) * (σ 1 n : ℤ) [ZMOD 25] := by
    apply int_modEq_of_zmod_eq
    have hc := congrArg (PowerSeries.coeff n) tauGenFun_zmod25_eq
    rw [coeff_tauGenFun_eq_intCast, map_sub, ← smul_eq_ofNat_mul 2, PowerSeries.coeff_smul,
      smul_eq_mul, coeff_qDeriv, coeff_qDeriv, coeff_sigmaGen, coeff_sigmaGen] at hc
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [ite_eq_right hn] at hc
      push_cast
      linear_combination hc
  refine h1.trans ?_
  rw [Int.modEq_iff_dvd]
  have hdvd : (25 : ℤ) ∣ (n : ℤ) * ((σ 9 n : ℤ) - 2 * (σ 5 n : ℤ) + (σ 1 n : ℤ)) := by
    simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
    have hrw : (n : ℤ) * (∑ d ∈ n.divisors, (d : ℤ) ^ 9 -
        2 * ∑ d ∈ n.divisors, (d : ℤ) ^ 5 + ∑ d ∈ n.divisors, (d : ℤ) ^ 1) =
        ∑ d ∈ n.divisors, (n : ℤ) * ((d : ℤ) * ((d : ℤ) ^ 4 - 1) ^ 2) := by
      rw [Finset.mul_sum (a := (2 : ℤ)), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hrw]
    refine Finset.dvd_sum fun d hd ↦ ?_
    by_cases h5d : 5 ∣ d
    · have h5n : 5 ∣ n := dvd_trans h5d (Nat.dvd_of_mem_divisors hd)
      have h5nZ : (5 : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr h5n
      have h5dZ : (5 : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr h5d
      have h25nd : (25 : ℤ) ∣ (n : ℤ) * (d : ℤ) := by
        simpa using mul_dvd_mul h5nZ h5dZ
      rw [← mul_assoc]
      exact dvd_mul_of_dvd_left h25nd _
    · have h5f : (5 : ℤ) ∣ (d : ℤ) ^ 4 - 1 := by
        have hne : (d : ZMod 5) ≠ 0 := by
          intro h0
          exact h5d ((ZMod.natCast_eq_zero_iff d 5).mp h0)
        have hpow : ((d : ZMod 5)) ^ 4 = 1 := by
          revert hne
          generalize (d : ZMod 5) = x
          revert x
          decide
        have hz : (((d : ℤ) ^ 4 - 1 : ℤ) : ZMod 5) = 0 := by
          push_cast [hpow]; ring
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz
      have h25sq : (25 : ℤ) ∣ ((d : ℤ) ^ 4 - 1) ^ 2 := by
        rw [pow_two]
        simpa using mul_dvd_mul h5f h5f
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h25sq _) _
  convert hdvd using 1
  ring

end Mod5And25

/-! ### Modulus 7 (`LN_p141_eq6_2`, `LN_p170_insA_mod7a`, `LN_p170_insA_mod7b`) -/

section Mod7

/-- Over `ZMod 7`, `eisensteinR (ZMod 7) = 1`. -/
private lemma eisensteinR_zmod7 : eisensteinR (ZMod 7) = 1 := by
  rw [eisensteinR]
  have h504 : (504 : ZMod 7) = 0 := by decide
  simp [h504]

/-- Over `ZMod 7`, `(eisensteinQ (ZMod 7)) ^ 2 = eisensteinP (ZMod 7)`. -/
private lemma eisensteinQ_sq_eq_eisensteinP_zmod7 :
    (eisensteinQ (ZMod 7)) ^ 2 = eisensteinP (ZMod 7) := by
  rw [eisensteinQ_sq_eq, eisensteinP, ← smul_eq_ofNat_mul 480]
  have h480 : (480 : ZMod 7) = -(24 : ZMod 7) := by decide
  have hs : sigmaGen (ZMod 7) 7 = sigmaGen (ZMod 7) 1 :=
    sigmaGen_zmod_eq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide))
  rw [h480, hs, neg_smul, sub_eq_add_neg]

/-- Generating-function mod-7 congruence `tauGenFun (ZMod 7) = qDeriv (sigmaGen (ZMod 7) 3)`. -/
theorem tauGenFun_zmod7_eq_qDeriv_sigma3 :
    tauGenFun (ZMod 7) = qDeriv (sigmaGen (ZMod 7) 3) := by
  have h11 := eisensteinQ_cube_sub_eisensteinR_sq (ZMod 7)
  have h54a := eisensteinP_mul_eisensteinQ_sub_eisensteinR (ZMod 7)
  have hQ3 : (eisensteinQ (ZMod 7)) ^ 3 = eisensteinP (ZMod 7) * eisensteinQ (ZMod 7) := by
    rw [pow_succ, eisensteinQ_sq_eq_eisensteinP_zmod7]
  rw [hQ3, eisensteinR_zmod7, one_pow] at h11
  rw [eisensteinR_zmod7] at h54a
  have h1728 : (1728 : (ZMod 7)⟦X⟧) = -1 := ofNat_eq_neg_one_powerSeries_zmod (by decide)
  have h720 : (720 : (ZMod 7)⟦X⟧) = -1 := ofNat_eq_neg_one_powerSeries_zmod (by decide)
  rw [h1728] at h11
  rw [h720] at h54a
  linear_combination h11 - h54a

/-- Catalog ID: LN_p141_eq6_2
Ramanujan's mod-7 congruence `τ(n) ≡ n σ₃(n) (mod 7)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_mul_sigma3_mod_7 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) * (σ 3 n : ℤ) [ZMOD 7] := by
  apply int_modEq_of_zmod_eq
  have h := congrArg (PowerSeries.coeff n) tauGenFun_zmod7_eq_qDeriv_sigma3
  rw [coeff_tauGenFun_eq_intCast, coeff_qDeriv, coeff_sigmaGen] at h
  by_cases hn : n = 0
  · subst hn; simp
  · simpa [hn] using h

/-- Catalog ID: LN_p170_insA_mod7a
Ramanujan's congruence `τ(7n) ≡ 0 (mod 7)` for all `n : ℕ`. -/
theorem ramanujanTau_seven_mul_mod_7 (n : ℕ) :
    ramanujanTau (7 * n) ≡ 0 [ZMOD 7] := by
  refine (ramanujanTau_modEq_mul_sigma3_mod_7 (7 * n)).trans ?_
  rw [Int.modEq_zero_iff_dvd]
  push_cast
  exact ⟨(n : ℤ) * (σ 3 (7 * n) : ℤ), by ring⟩

/-- Dissection form of `LN_p170_insA_mod7a`: `dissect 7 0 (tauGenFun (ZMod 7)) = 0`. -/
theorem dissect_7_0_tauGenFun_zmod7 :
    dissect 7 0 (tauGenFun (ZMod 7)) = 0 := by
  ext n
  rw [coeff_dissect, add_zero, coeff_tauGenFun_eq_intCast, map_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.modEq_zero_iff_dvd.mp (ramanujanTau_seven_mul_mod_7 n))

/-- Whenever `n % 7 ∈ {3, 5, 6}` (quadratic nonresidue mod 7), `7 ∣ σ₃(n)` by pairing `d` with `n / d`. -/
private theorem seven_dvd_sigma3_of_qnr {n : ℕ}
    (hn : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) : 7 ∣ σ 3 n := by
  have hpair : 2 * σ 3 n = ∑ d ∈ n.divisors, (d ^ 3 + (n / d) ^ 3) := by
    rw [Finset.sum_add_distrib, ArithmeticFunction.sigma_apply]
    have hsum_div : ∑ d ∈ n.divisors, (n / d) ^ 3 = ∑ d ∈ n.divisors, d ^ 3 :=
      Nat.sum_div_divisors (f := fun d ↦ d ^ 3) n
    omega
  have h7_each : ∀ d ∈ n.divisors, 7 ∣ d ^ 3 + (n / d) ^ 3 := by
    intro d hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hcast : (d : ZMod 7) * ((n / d : ℕ) : ZMod 7) = 3 ∨
        (d : ZMod 7) * ((n / d : ℕ) : ZMod 7) = 5 ∨
        (d : ZMod 7) * ((n / d : ℕ) : ZMod 7) = 6 := by
      have hm : (d : ZMod 7) * ((n / d : ℕ) : ZMod 7) = (n % 7 : ℕ) := by
        rw [← Nat.cast_mul, hmul, ZMod.natCast_mod]
      rw [hm]
      rcases hn with h | h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
    revert hcast
    generalize (d : ZMod 7) = x
    generalize ((n / d : ℕ) : ZMod 7) = y
    revert x y
    decide
  have h7_sum : 7 ∣ 2 * σ 3 n := by
    rw [hpair]
    exact Finset.dvd_sum h7_each
  exact (show Nat.Coprime 7 2 by decide).dvd_of_dvd_mul_left h7_sum

/-- For every quadratic nonresidue `n % 7 ∈ {3, 5, 6}`, `τ(n) ≡ 0 (mod 7)`. -/
theorem ramanujanTau_mod_7_of_qnr {n : ℕ}
    (hn : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) :
    ramanujanTau n ≡ 0 [ZMOD 7] := by
  refine (ramanujanTau_modEq_mul_sigma3_mod_7 n).trans ?_
  rw [Int.modEq_zero_iff_dvd]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (seven_dvd_sigma3_of_qnr hn)) _

/-- Catalog ID: LN_p170_insA_mod7b
Ramanujan's congruence `τ(7n + 6) ≡ 0 (mod 7)` (i.e. `τ(7n - 1) ≡ 0 (mod 7)`) for all `n : ℕ`. -/
theorem ramanujanTau_seven_mul_add_six_mod_7 (n : ℕ) :
    ramanujanTau (7 * n + 6) ≡ 0 [ZMOD 7] :=
  ramanujanTau_mod_7_of_qnr (Or.inr (Or.inr (by omega)))

/-- Dissection form of `LN_p170_insA_mod7b`: `dissect 7 6 (tauGenFun (ZMod 7)) = 0`. -/
theorem dissect_7_6_tauGenFun_zmod7 :
    dissect 7 6 (tauGenFun (ZMod 7)) = 0 := by
  ext n
  rw [coeff_dissect, coeff_tauGenFun_eq_intCast, map_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.modEq_zero_iff_dvd.mp (ramanujanTau_seven_mul_add_six_mod_7 n))

end Mod7

/-! ### Modulus 11 (`LN_p150_eq10_5`) -/

section Mod11

/-- Catalog ID: LN_p150_eq10_5
Ramanujan's mod-11 congruence `Δ(x) ≡ x (x;x)_∞^2 (x^11;x^11)_∞^2 (mod 11)`. -/
theorem tauGenFun_zmod11_eq :
    tauGenFun (ZMod 11) = X * (eulerProd (ZMod 11)) ^ 2 * (eulerProdPow (ZMod 11) 11) ^ 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h24 : (eulerProd (ZMod 11)) ^ 24 =
      (eulerProd (ZMod 11)) ^ 2 * ((eulerProd (ZMod 11)) ^ 11) ^ 2 := by ring
  rw [tauGenFun, h24, eulerProd_pow_prime_zmod 11]
  ring

end Mod11

/-! ### Moduli 32 and 16 (`LN_p152_eq12_1b`, `LN_p152_eq12_1a`) -/

section Mod32And16

/-- Catalog ID: LN_p152_eq12_1b
Ramanujan's mod-32 congruence `τ(n) ≡ n^3 σ₅(n) (mod 32)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_cube_mul_sigma5_mod_32 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) ^ 3 * (σ 5 n : ℤ) [ZMOD 32] := by
  have h2_s3_s1 : ∀ k : ℕ, (2 : ℤ) ∣ (σ 3 k : ℤ) - (σ 1 k : ℤ) := fun k ↦
    Int.modEq_iff_dvd.mp
      (sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) k).symm
  have h8_s5_s3 : ∀ k : ℕ, (8 : ℤ) ∣ (σ 5 k : ℤ) - (σ 3 k : ℤ) := fun k ↦
    Int.modEq_iff_dvd.mp
      (sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) k).symm
  let u : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else ((σ 3 k : ℤ) - (σ 1 k : ℤ)) / 2
  let t : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0 else ((σ 5 k : ℤ) - (σ 3 k : ℤ)) / 8
  let s1 : ℤ⟦X⟧ := sigmaGen ℤ 1
  have hs3 : sigmaGen ℤ 3 = s1 + 2 * u := by
    ext k
    rw [map_add, ← smul_eq_ofNat_mul 2, PowerSeries.coeff_smul, smul_eq_mul, coeff_sigmaGen,
      coeff_sigmaGen, PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [ite_eq_right hk]
      have hd := Int.mul_ediv_cancel' (h2_s3_s1 k)
      linarith
  have hs5 : sigmaGen ℤ 5 = s1 + 2 * u + 8 * t := by
    ext k
    rw [map_add, map_add, ← smul_eq_ofNat_mul 2, ← smul_eq_ofNat_mul 8, PowerSeries.coeff_smul,
      PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, coeff_sigmaGen, coeff_sigmaGen,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [ite_eq_right hk]
      have hd1 := Int.mul_ediv_cancel' (h2_s3_s1 k)
      have hd2 := Int.mul_ediv_cancel' (h8_s5_s3 k)
      linarith
  let W : ℤ⟦X⟧ :=
    3348 * s1 ^ 4 - 2016 * s1 ^ 3 * t + 13896 * s1 ^ 3 * u - 1053 * s1 ^ 3 -
    2268 * s1 ^ 2 * t + 14400 * s1 ^ 2 * u ^ 2 - 5337 * s1 ^ 2 * u + 27 * s1 ^ 2 -
    5040 * s1 * t * u + 378 * s1 * t - 8460 * s1 * u ^ 2 + 117 * s1 * u +
    1176 * t ^ 2 + 798 * t * u - 4000 * u ^ 3 + 126 * u ^ 2
  have hmain : 3 * (qDeriv (qDeriv (qDeriv (sigmaGen ℤ 5))) - tauGenFun ℤ) = 32 * W := by
    apply intCast_mul_cancel_powerSeries (c := 2592) (by decide)
    have hD3 := mul_qDeriv3_sigma5_sub_tauGenFun ℤ
    have hP : eisensteinP ℤ = 1 - 24 * s1 := by rw [eisensteinP, smul_eq_ofNat_mul]
    have hQ : eisensteinQ ℤ = 1 + 240 * (s1 + 2 * u) := by
      rw [eisensteinQ, smul_eq_ofNat_mul, hs3]
    have hR : eisensteinR ℤ = 1 - 504 * (s1 + 2 * u + 8 * t) := by
      rw [eisensteinR, smul_eq_ofNat_mul, hs5]
    have hpoly : -3 * ((eisensteinP ℤ) ^ 3 * eisensteinR ℤ -
        3 * (eisensteinP ℤ) ^ 2 * (eisensteinQ ℤ) ^ 2 +
        3 * eisensteinP ℤ * eisensteinQ ℤ * eisensteinR ℤ +
        (eisensteinQ ℤ) ^ 3 - 2 * (eisensteinR ℤ) ^ 2) = 82944 * W := by
      rw [hP, hQ, hR]
      dsimp only [W]
      ring
    push_cast
    linear_combination 3 * hD3 + hpoly
  have hn := congrArg (PowerSeries.coeff n) hmain
  rw [← smul_eq_ofNat_mul 3, ← smul_eq_ofNat_mul 32, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, map_sub, coeff_qDeriv3_sigmaGen_int, coeff_tauGenFun_eq_intCast,
    Int.cast_id, smul_eq_mul, smul_eq_mul] at hn
  have h32 : (32 : ℤ) ∣ 3 * ((n : ℤ) ^ 3 * (σ 5 n : ℤ) - ramanujanTau n) :=
    ⟨W.coeff n, hn⟩
  have hcop : IsCoprime (32 : ℤ) 3 := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left h32)

/-- Catalog ID: LN_p152_eq12_1a
Ramanujan's mod-16 congruence `τ(n) ≡ n^3 σ₁(n) (mod 16)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_cube_mul_sigma1_mod_16 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) ^ 3 * (σ 1 n : ℤ) [ZMOD 16] := by
  refine ((ramanujanTau_modEq_cube_mul_sigma5_mod_32 n).of_dvd (by decide : (16 : ℤ) ∣ 32)).trans ?_
  rw [Int.modEq_iff_dvd]
  by_cases heven : Even n
  · obtain ⟨k, rfl⟩ := heven
    have h2 : (2 : ℤ) ∣ (σ 1 (k + k) : ℤ) - (σ 5 (k + k) : ℤ) :=
      Int.modEq_iff_dvd.mp
        (sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) (k + k)).symm
    have h8 : (8 : ℤ) ∣ ((k + k : ℕ) : ℤ) ^ 3 := by
      refine ⟨(k : ℤ) ^ 3, ?_⟩
      push_cast; ring
    have : ((k + k : ℕ) : ℤ) ^ 3 * (σ 1 (k + k) : ℤ) -
        ((k + k : ℕ) : ℤ) ^ 3 * (σ 5 (k + k) : ℤ) =
        ((k + k : ℕ) : ℤ) ^ 3 * ((σ 1 (k + k) : ℤ) - (σ 5 (k + k) : ℤ)) := by ring
    rw [this]
    simpa using mul_dvd_mul h8 h2
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have h16 : (16 : ℤ) ∣ (σ 1 n : ℤ) - (σ 5 n : ℤ) := by
      simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun d hd ↦ ?_
      have hd_odd : Odd d := hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
      have hdm2 : (d : ZMod 16).val % 2 = 1 := by
        rw [ZMod.val_natCast]
        have : d % 2 = 1 := Nat.odd_iff.mp hd_odd
        omega
      have hpow : (d : ZMod 16) ^ 1 = (d : ZMod 16) ^ 5 := by
        revert hdm2
        generalize (d : ZMod 16) = x
        revert x
        decide
      have hz : (((d : ℤ) ^ 1 - (d : ℤ) ^ 5 : ℤ) : ZMod 16) = 0 := by
        push_cast [hpow]; ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp hz
    have : (n : ℤ) ^ 3 * (σ 1 n : ℤ) - (n : ℤ) ^ 3 * (σ 5 n : ℤ) =
        (n : ℤ) ^ 3 * ((σ 1 n : ℤ) - (σ 5 n : ℤ)) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right h16 _

end Mod32And16

/-! ### CRT Congruences Moduli 120, 168, and 1050
(`LN_p153_eq12_4d`, `LN_p153_eq12_5c`, `LN_p153_eq12_6c`) -/

section CRTCongruences

/-- Helper: combine two `Int.ModEq` congruences modulo coprime natural moduli. -/
private theorem int_modEq_mul_of_coprime {a b : ℤ} {m₁ m₂ : ℕ}
    (hcop : Nat.Coprime m₁ m₂)
    (h1 : a ≡ b [ZMOD (m₁ : ℤ)]) (h2 : a ≡ b [ZMOD (m₂ : ℤ)]) :
    a ≡ b [ZMOD ((m₁ * m₂ : ℕ) : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h1 h2 ⊢
  rw [Nat.cast_mul]
  exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)).mul_dvd h1 h2

/-- Catalog ID: LN_p153_eq12_4d
Ramanujan's CRT congruence `τ(n) ≡ n^5 σ₁(n) (mod 120)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_pow5_mul_sigma1_mod_120 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) ^ 5 * (σ 1 n : ℤ) [ZMOD 120] := by
  have h8 : ramanujanTau n ≡ (n : ℤ) ^ 5 * (σ 1 n : ℤ) [ZMOD 8] := by
    refine ((ramanujanTau_modEq_cube_mul_sigma1_mod_16 n).of_dvd (by decide : (8 : ℤ) ∣ 16)).trans ?_
    have hpow : (n : ℤ) ^ 3 ≡ (n : ℤ) ^ 5 [ZMOD 8] :=
      Int.natCast_modEq_iff.mpr (nat_pow_modEq_of_zmod (by decide) n)
    exact hpow.mul_right _
  have h3 : ramanujanTau n ≡ (n : ℤ) ^ 5 * (σ 1 n : ℤ) [ZMOD 3] := by
    refine (ramanujanTau_modEq_mul_sigma1_mod_3 n).trans ?_
    have hpow : (n : ℤ) ≡ (n : ℤ) ^ 5 [ZMOD 3] := by
      have h : ((n ^ 1 : ℕ) : ℤ) ≡ ((n ^ 5 : ℕ) : ℤ) [ZMOD ((3 : ℕ) : ℤ)] :=
        Int.natCast_modEq_iff.mpr (nat_pow_modEq_of_zmod (a := 1) (b := 5) (m := 3) (by decide) n)
      simpa using h
    exact hpow.mul_right _
  have h5 : ramanujanTau n ≡ (n : ℤ) ^ 5 * (σ 1 n : ℤ) [ZMOD 5] := by
    refine (ramanujanTau_modEq_mul_sigma1_mod_5 n).trans ?_
    have hpow : (n : ℤ) ≡ (n : ℤ) ^ 5 [ZMOD 5] := by
      have h : ((n ^ 1 : ℕ) : ℤ) ≡ ((n ^ 5 : ℕ) : ℤ) [ZMOD ((5 : ℕ) : ℤ)] :=
        Int.natCast_modEq_iff.mpr (nat_pow_modEq_of_zmod (a := 1) (b := 5) (m := 5) (by decide) n)
      simpa using h
    exact hpow.mul_right _
  have h24 : ramanujanTau n ≡ (n : ℤ) ^ 5 * (σ 1 n : ℤ) [ZMOD ((8 * 3 : ℕ) : ℤ)] :=
    int_modEq_mul_of_coprime (by decide) h8 h3
  simpa using int_modEq_mul_of_coprime (m₁ := 24) (m₂ := 5) (by decide) h24 h5

/-- Catalog ID: LN_p153_eq12_5c
Ramanujan's CRT congruence `τ(n) ≡ n^4 σ₃(n) (mod 168)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_pow4_mul_sigma3_mod_168 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) ^ 4 * (σ 3 n : ℤ) [ZMOD 168] := by
  have h8 : ramanujanTau n ≡ (n : ℤ) ^ 4 * (σ 3 n : ℤ) [ZMOD 8] := by
    refine ((ramanujanTau_modEq_cube_mul_sigma1_mod_16 n).of_dvd (by decide : (8 : ℤ) ∣ 16)).trans ?_
    by_cases heven : Even n
    · obtain ⟨k, rfl⟩ := heven
      rw [Int.modEq_iff_dvd]
      refine ⟨(k : ℤ) ^ 3 * (2 * (k : ℤ) * (σ 3 (k + k) : ℤ) - (σ 1 (k + k) : ℤ)), ?_⟩
      push_cast; ring
    · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      have hpair : (n : ℤ) * (σ 3 n : ℤ) ≡ (σ 1 n : ℤ) [ZMOD 8] := by
        simp only [ArithmeticFunction.sigma_apply]
        have hsum : n * ∑ d ∈ n.divisors, d ^ 3 = ∑ d ∈ n.divisors, (n / d) * d ^ 4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          calc n * d ^ 3 = (d * (n / d)) * d ^ 3 := by rw [hmul]
            _ = (n / d) * d ^ 4 := by ring
        have hsum_div : ∑ d ∈ n.divisors, (n / d) = ∑ d ∈ n.divisors, d ^ 1 := by
          simpa using Nat.sum_div_divisors (f := fun d ↦ d) n
        refine Int.natCast_modEq_iff.mpr ?_
        rw [hsum, ← hsum_div]
        refine finset_sum_modEq _ fun d hd ↦ ?_
        have hd_odd : Odd d := hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
        have hdm2 : (d : ZMod 8).val % 2 = 1 := by
          rw [ZMod.val_natCast]
          have : d % 2 = 1 := Nat.odd_iff.mp hd_odd
          omega
        have hd4 : (d : ZMod 8) ^ 4 = 1 := by
          revert hdm2
          generalize (d : ZMod 8) = x
          revert x
          decide
        have hd4' : d ^ 4 ≡ 1 [MOD 8] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
          exact hd4
        simpa using hd4'.mul_left (n / d)
      have h3 := hpair.symm.mul_left ((n : ℤ) ^ 3)
      simpa [pow_succ', mul_assoc] using h3
  have h3 : ramanujanTau n ≡ (n : ℤ) ^ 4 * (σ 3 n : ℤ) [ZMOD 3] := by
    refine ((ramanujanTau_modEq_sq_mul_sigma1_mod_9 n).of_dvd (by decide : (3 : ℤ) ∣ 9)).trans ?_
    have hpow : (n : ℤ) ^ 2 ≡ (n : ℤ) ^ 4 [ZMOD 3] :=
      Int.natCast_modEq_iff.mpr (nat_pow_modEq_of_zmod (by decide) n)
    have hsig : (σ 1 n : ℤ) ≡ (σ 3 n : ℤ) [ZMOD 3] :=
      sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) n
    exact hpow.mul hsig
  have h7 : ramanujanTau n ≡ (n : ℤ) ^ 4 * (σ 3 n : ℤ) [ZMOD 7] := by
    refine (ramanujanTau_modEq_mul_sigma3_mod_7 n).trans ?_
    rw [Int.modEq_iff_dvd]
    by_cases hqnr : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6
    · have h7s : (7 : ℤ) ∣ (σ 3 n : ℤ) :=
        Int.natCast_dvd_natCast.mpr (seven_dvd_sigma3_of_qnr hqnr)
      have : (n : ℤ) ^ 4 * (σ 3 n : ℤ) - (n : ℤ) * (σ 3 n : ℤ) =
          ((n : ℤ) ^ 4 - (n : ℤ)) * (σ 3 n : ℤ) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right h7s _
    · have h7n : (7 : ℤ) ∣ (n : ℤ) ^ 4 - (n : ℤ) := by
        have hne : (n : ZMod 7).val ≠ 3 ∧ (n : ZMod 7).val ≠ 5 ∧ (n : ZMod 7).val ≠ 6 := by
          rw [ZMod.val_natCast]; omega
        have hpow : (n : ZMod 7) ^ 4 = (n : ZMod 7) := by
          revert hne
          generalize (n : ZMod 7) = x
          revert x
          decide
        have hz : (((n : ℤ) ^ 4 - (n : ℤ) : ℤ) : ZMod 7) = 0 := by
          push_cast [hpow]; ring
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz
      have : (n : ℤ) ^ 4 * (σ 3 n : ℤ) - (n : ℤ) * (σ 3 n : ℤ) =
          ((n : ℤ) ^ 4 - (n : ℤ)) * (σ 3 n : ℤ) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left h7n _
  have h24 : ramanujanTau n ≡ (n : ℤ) ^ 4 * (σ 3 n : ℤ) [ZMOD ((8 * 3 : ℕ) : ℤ)] :=
    int_modEq_mul_of_coprime (by decide) h8 h3
  simpa using int_modEq_mul_of_coprime (m₁ := 24) (m₂ := 7) (by decide) h24 h7

/-- Catalog ID: LN_p153_eq12_6c
Ramanujan's CRT congruence `τ(n) ≡ n σ₉(n) (mod 1050)` for all `n : ℕ`. -/
theorem ramanujanTau_modEq_mul_sigma9_mod_1050 (n : ℕ) :
    ramanujanTau n ≡ (n : ℤ) * (σ 9 n : ℤ) [ZMOD 1050] := by
  have h2 : ramanujanTau n ≡ (n : ℤ) * (σ 9 n : ℤ) [ZMOD 2] := by
    refine ((ramanujanTau_modEq_cube_mul_sigma1_mod_16 n).of_dvd (by decide : (2 : ℤ) ∣ 16)).trans ?_
    have hpow : (n : ℤ) ^ 3 ≡ (n : ℤ) [ZMOD 2] := by
      have h : ((n ^ 3 : ℕ) : ℤ) ≡ ((n ^ 1 : ℕ) : ℤ) [ZMOD ((2 : ℕ) : ℤ)] :=
        Int.natCast_modEq_iff.mpr (nat_pow_modEq_of_zmod (a := 3) (b := 1) (m := 2) (by decide) n)
      simpa using h
    have hsig : (σ 1 n : ℤ) ≡ (σ 9 n : ℤ) [ZMOD 2] :=
      sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) n
    exact hpow.mul hsig
  have h3 : ramanujanTau n ≡ (n : ℤ) * (σ 9 n : ℤ) [ZMOD 3] := by
    refine (ramanujanTau_modEq_mul_sigma1_mod_3 n).trans ?_
    have hsig : (σ 1 n : ℤ) ≡ (σ 9 n : ℤ) [ZMOD 3] :=
      sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) n
    exact hsig.mul_left _
  have h25 := ramanujanTau_modEq_mul_sigma9_mod_25 n
  have h7 : ramanujanTau n ≡ (n : ℤ) * (σ 9 n : ℤ) [ZMOD 7] := by
    refine (ramanujanTau_modEq_mul_sigma3_mod_7 n).trans ?_
    have hsig : (σ 3 n : ℤ) ≡ (σ 9 n : ℤ) [ZMOD 7] :=
      sigma_int_modEq_of_pow_modEq (nat_pow_modEq_of_zmod (by decide)) n
    exact hsig.mul_left _
  have h6 : ramanujanTau n ≡ (n : ℤ) * (σ 9 n : ℤ) [ZMOD ((2 * 3 : ℕ) : ℤ)] :=
    int_modEq_mul_of_coprime (by decide) h2 h3
  have h150 : ramanujanTau n ≡ (n : ℤ) * (σ 9 n : ℤ) [ZMOD ((6 * 25 : ℕ) : ℤ)] :=
    int_modEq_mul_of_coprime (by decide) h6 h25
  simpa using int_modEq_mul_of_coprime (m₁ := 150) (m₂ := 7) (by decide) h150 h7

end CRTCongruences

/-! ### Modulus 23 (`LN_p162_eq17_1`) -/

section Mod23

/-- Catalog ID: LN_p162_eq17_1
Ramanujan's mod-23 generating-function congruence `Δ(x) ≡ x (x;x)_∞ (x^23;x^23)_∞ (mod 23)`. -/
theorem tauGenFun_zmod23_eq :
    tauGenFun (ZMod 23) = X * eulerProd (ZMod 23) * eulerProdPow (ZMod 23) 23 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h24 : (eulerProd (ZMod 23)) ^ 24 =
      eulerProd (ZMod 23) * (eulerProd (ZMod 23)) ^ 23 := by ring
  rw [tauGenFun, h24, eulerProd_pow_prime_zmod 23]
  ring

/-- Catalog ID: LN_p162_eq17_1
Ramanujan's mod-23 vanishing theorem: whenever `n` is a quadratic nonresidue modulo `23`
(i.e. `∀ a : ZMod 23, a ^ 2 ≠ (n : ZMod 23)`), we have `τ(n) ≡ 0 (mod 23)`. -/
theorem ramanujanTau_mod_23_of_qnr {n : ℕ}
    (hqnr : ∀ a : ZMod 23, a ^ 2 ≠ (n : ZMod 23)) :
    ramanujanTau n ≡ 0 [ZMOD 23] := by
  apply int_modEq_of_zmod_eq
  rw [Int.cast_zero, ← coeff_tauGenFun_eq_intCast, tauGenFun_zmod23_eq, mul_assoc,
    eulerProdPow_eq_expand _ (by decide), eulerProd_eq_pentagonalSeries]
  cases n with
  | zero =>
    exfalso
    exact hqnr 0 (by simp)
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    by_cases h1 : kl.1 ∈ Set.range pentagonal
    · obtain ⟨a, ha⟩ := h1
      by_cases h2 : 23 ∣ kl.2
      · obtain ⟨t, ht⟩ := h2
        rw [ht, PowerSeries.coeff_expand_mul]
        by_cases h3 : t ∈ Set.range pentagonal
        · obtain ⟨b, hb⟩ := h3
          exfalso
          have hsum : kl.1 + kl.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
          have h24 : (24 * (m + 1 : ℕ) : ℤ) = (6 * a - 1) ^ 2 + 23 * (6 * b - 1) ^ 2 := by
            have hpa := two_mul_natCast_pentagonal a
            have hpb := two_mul_natCast_pentagonal b
            have hklZ : (m : ℤ) = (pentagonal a : ℤ) + 23 * (pentagonal b : ℤ) := by
              have : m = pentagonal a + 23 * pentagonal b := by omega
              exact_mod_cast this
            push_cast
            linear_combination 24 * hklZ + 12 * hpa + 276 * hpb
          have hcast := congrArg (Int.castRingHom (ZMod 23)) h24
          simp only [map_mul, map_add, map_pow, map_sub, map_one, map_ofNat, map_natCast] at hcast
          have h23 : (23 : ZMod 23) = 0 := by decide
          have h24z : (24 : ZMod 23) = 1 := by decide
          rw [h23, h24z, zero_mul, add_zero, one_mul] at hcast
          exact hqnr (6 * (a : ZMod 23) - 1) (by simpa using hcast.symm)
        · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ h3, mul_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 23 (by decide) _ h2, mul_zero]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ h1, zero_mul]

end Mod23

/-! ### Moduli 256 and 176896 for Odd `n` (`LN_p176_insJ_mod256`, `LN_p177_insJ_mod176896`) -/

section Mod256And176896

/-- Catalog ID: LN_p177_insJ_mod176896
Ramanujan's Insertion (J) congruence `τ(n) ≡ σ₁₁(n) (mod 176896)` (`176896 = 256 * 691`)
for all odd `n : ℕ`. -/
theorem ramanujanTau_modEq_sigma11_mod_176896_of_odd {n : ℕ} (hn : Odd n) :
    ramanujanTau n ≡ (σ 11 n : ℤ) [ZMOD 176896] := by
  have hn0 : n ≠ 0 := by rcases hn with ⟨k, rfl⟩; omega
  have hndvd : ¬ 2 ∣ n := by rcases hn with ⟨k, rfl⟩; omega
  have h := congrArg (PowerSeries.coeff n) (sigma11_sub_expand2_eq ℤ)
  rw [map_sub, map_add, map_add, ← smul_eq_ofNat_mul 2072, ← smul_eq_ofNat_mul 176896,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
    coeff_sigmaGen, ite_eq_right hn0, coeff_tauGenFun_eq_intCast, Int.cast_id,
    PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hndvd,
    PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ hndvd,
    sub_zero, mul_zero, add_zero] at h
  rw [Int.modEq_iff_dvd]
  refine ⟨((sigmaGen ℤ 3 - (sigmaGen ℤ 3).expand 2 (by decide)) ^ 3).coeff n, ?_⟩
  linarith

/-- Dissection form of `LN_p177_insJ_mod176896`:
`dissect 2 1 (tauGenFun (ZMod 176896) - sigmaGen (ZMod 176896) 11) = 0`. -/
theorem dissect_2_1_tau_sub_sigma11_zmod176896 :
    dissect 2 1 (tauGenFun (ZMod 176896) - sigmaGen (ZMod 176896) 11) = 0 := by
  ext n
  rw [coeff_dissect, map_sub, coeff_tauGenFun_eq_intCast, coeff_sigmaGen,
    ite_eq_right (by omega : 2 * n + 1 ≠ 0), map_zero, sub_eq_zero]
  have hmod := ramanujanTau_modEq_sigma11_mod_176896_of_odd ⟨n, rfl⟩
  simpa using (ZMod.intCast_eq_intCast_iff _ _ 176896).mpr hmod

/-- Catalog ID: LN_p176_insJ_mod256
Ramanujan's Insertion (J) congruence `τ(n) ≡ σ₁₁(n) (mod 256)` for all odd `n : ℕ`. -/
theorem ramanujanTau_modEq_sigma11_mod_256_of_odd {n : ℕ} (hn : Odd n) :
    ramanujanTau n ≡ (σ 11 n : ℤ) [ZMOD 256] :=
  (ramanujanTau_modEq_sigma11_mod_176896_of_odd hn).of_dvd (by decide : (256 : ℤ) ∣ 176896)

/-- Dissection form of `LN_p176_insJ_mod256`:
`dissect 2 1 (tauGenFun (ZMod 256) - sigmaGen (ZMod 256) 11) = 0`. -/
theorem dissect_2_1_tau_sub_sigma11_zmod256 :
    dissect 2 1 (tauGenFun (ZMod 256) - sigmaGen (ZMod 256) 11) = 0 := by
  ext n
  rw [coeff_dissect, map_sub, coeff_tauGenFun_eq_intCast, coeff_sigmaGen,
    ite_eq_right (by omega : 2 * n + 1 ≠ 0), map_zero, sub_eq_zero]
  have hmod := ramanujanTau_modEq_sigma11_mod_256_of_odd ⟨n, rfl⟩
  simpa using (ZMod.intCast_eq_intCast_iff _ _ 256).mpr hmod

end Mod256And176896

end LostNotebook
