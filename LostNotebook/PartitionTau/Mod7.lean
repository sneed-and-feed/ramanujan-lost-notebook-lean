/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.PartitionTau.Mod5
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Ramanujan's Partition Congruences Modulo 7 and 49 and the Generating Function (8.3)

This module formalizes Ramanujan's Section 5, 7, and 8 results from his manuscript
"Properties of `p(n)` and `τ(n)`" (Book pp. 140–145):

* `LN_p140_eq5_8`: `p(7n + 5) ≡ 0 (mod 7)`
* `LN_p145_eq8_3`:
  `∑ p(7n+5) x^n = 7 f(-x^7)^3 / f(-x)^4 + 49 x f(-x^7)^7 / f(-x)^8`
* `LN_p144_eq7_8a`: `p(49n + 47) ≡ 0 (mod 49)`
* `LN_p144_eq7_8b`: `p(49n + 40) ≡ 0 (mod 49)`
* `LN_p144_eq7_8c`: `p(49n + 33) ≡ 0 (mod 49)`
* `LN_p144_eq7_8d`: `p(49n + 19) ≡ 0 (mod 49)`
-/

@[expose] public section

open Finset Function PowerSeries
open scoped Matrix

namespace LostNotebook.PartitionTau

/-! ### Ramanujan's Second Partition Congruence `p(7n + 5) ≡ 0 (mod 7)` -/

section Mod7Congruence

private lemma triNat_mod_seven_cases (m : ℕ) :
    triNat m % 7 = 0 ∨ triNat m % 7 = 1 ∨ triNat m % 7 = 3 ∨
      (triNat m % 7 = 6 ∧ 7 ∣ (2 * m + 1)) := by
  have h := two_mul_triNat m
  set q := m / 7
  have hdiv : m = 7 * q + m % 7 := (Nat.div_add_mod m 7).symm
  have hr : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
      m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · rw [hr, add_zero] at hdiv
    have hmul : m * (m + 1) = 7 * (q * (7 * q + 1)) := by rw [hdiv]; ring
    left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 7 * (7 * q ^ 2 + 3 * q) + 2 := by rw [hdiv]; ring
    right; left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 7 * (7 * q ^ 2 + 5 * q) + 6 := by rw [hdiv]; ring
    right; right; left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 7 * (7 * q ^ 2 + 7 * q + 1) + 5 := by rw [hdiv]; ring
    right; right; right
    exact ⟨by omega, ⟨2 * q + 1, by omega⟩⟩
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 7 * (7 * q ^ 2 + 9 * q + 2) + 6 := by rw [hdiv]; ring
    right; right; left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 7 * (7 * q ^ 2 + 11 * q + 4) + 2 := by rw [hdiv]; ring
    right; left; omega
  · rw [hr] at hdiv
    have hmul : m * (m + 1) = 7 * (7 * q ^ 2 + 13 * q + 6) := by rw [hdiv]; ring
    left; omega

/-- Elementary Jacobi-cube vanishing: `dissect 7 5 (f(-x)^6) = 0` in `(ZMod 7)⟦X⟧`. -/
theorem dissect_eulerProd_pow_six_mod7 :
    dissect 7 5 ((eulerProd (ZMod 7)) ^ 6) = 0 := by
  classical
  ext n
  rw [coeff_dissect, map_zero,
    show (eulerProd (ZMod 7)) ^ 6 = (eulerProd (ZMod 7)) ^ 3 * (eulerProd (ZMod 7)) ^ 3 by ring,
    jacobi_cube_identity, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = 7 * n + 5 := HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases ht1 : ∃ j : ℕ, triNat j = ab.1
  · obtain ⟨j, hj⟩ := ht1
    by_cases ht2 : ∃ k : ℕ, triNat k = ab.2
    · obtain ⟨k, hk⟩ := ht2
      have hj7 := triNat_mod_seven_cases j
      have hk7 := triNat_mod_seven_cases k
      rw [hj] at hj7
      rw [hk] at hk7
      have hdvd : 7 ∣ (2 * j + 1) := by
        rcases hj7 with h1 | h1 | h1 | ⟨h1, hd⟩ <;>
          rcases hk7 with h2 | h2 | h2 | ⟨h2, _⟩ <;> omega
      have hcube : (jacobiCubeSeries (ZMod 7)).coeff ab.1 = 0 := by
        simp only [jacobiCubeSeries, PowerSeries.coeff_mk]
        rw [dite_eq_left ⟨j, hj⟩]
        have hch : (⟨j, hj⟩ : ∃ t : ℕ, triNat t = ab.1).choose = j :=
          triNat_injective ((⟨j, hj⟩ : ∃ t : ℕ, triNat t = ab.1).choose_spec.trans hj.symm)
        rw [hch]
        have hcast : (2 * (j : ZMod 7) + 1) = ((2 * j + 1 : ℕ) : ZMod 7) := by push_cast; ring
        rw [hcast, (ZMod.natCast_eq_zero_iff (2 * j + 1) 7).mpr hdvd, mul_zero]
      rw [hcube, zero_mul]
    · have hcube : (jacobiCubeSeries (ZMod 7)).coeff ab.2 = 0 := by
        simp only [jacobiCubeSeries, PowerSeries.coeff_mk, dite_eq_right ht2]
      rw [hcube, mul_zero]
  · have hcube : (jacobiCubeSeries (ZMod 7)).coeff ab.1 = 0 := by
      simp only [jacobiCubeSeries, PowerSeries.coeff_mk, dite_eq_right ht1]
    rw [hcube, zero_mul]

/-- **Ramanujan's Second Partition Congruence** (generating-function form, MS p. 6, eq. `(5.8)`):
`dissect 7 5 (partitionGenFun (ZMod 7)) = 0`.

Catalog ID: LN_p140_eq5_8 -/
theorem dissect_partitionGenFun_mod7 :
    dissect 7 5 (partitionGenFun (ZMod 7)) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : (eulerProd (ZMod 7)) ^ 7 = (eulerProd (ZMod 7)).expand 7 (by decide) := by
    rw [eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide)]
  have hpg : partitionGenFun (ZMod 7) =
      (eulerProd (ZMod 7)) ^ 6 * (partitionGenFun (ZMod 7)).expand 7 (by decide) := by
    calc partitionGenFun (ZMod 7)
        = partitionGenFun (ZMod 7) *
            ((eulerProd (ZMod 7) * partitionGenFun (ZMod 7)).expand 7 (by decide)) := by
            rw [eulerProd_mul_partitionGenFun, map_one, mul_one]
      _ = partitionGenFun (ZMod 7) *
            ((eulerProd (ZMod 7)).expand 7 (by decide) *
              (partitionGenFun (ZMod 7)).expand 7 (by decide)) := by rw [map_mul]
      _ = (partitionGenFun (ZMod 7) * (eulerProd (ZMod 7)) ^ 7) *
            (partitionGenFun (ZMod 7)).expand 7 (by decide) := by rw [← h7, mul_assoc]
      _ = ((partitionGenFun (ZMod 7) * eulerProd (ZMod 7)) * (eulerProd (ZMod 7)) ^ 6) *
            (partitionGenFun (ZMod 7)).expand 7 (by decide) := by ring
      _ = (eulerProd (ZMod 7)) ^ 6 * (partitionGenFun (ZMod 7)).expand 7 (by decide) := by
          rw [partitionGenFun_mul_eulerProd, one_mul]
  rw [hpg, dissect_expand_mul (by decide) (by decide), dissect_eulerProd_pow_six_mod7, zero_mul]

/-- **Ramanujan's Second Partition Congruence** (arithmetic divisibility form, MS p. 6, eq. `(5.8)`):
`7 ∣ p(7n + 5)` for all `n : ℕ`.

Catalog ID: LN_p140_eq5_8 -/
theorem partitionCount_seven_mul_add_five_dvd (n : ℕ) :
    7 ∣ partitionCount (7 * n + 5) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod7
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (7 * n + 5)) 7).mp h

end Mod7Congruence

/-! ### 7-Dissection of `f(-x)` and Ramanujan's Exact Generating Function `(8.3)` -/

section Ramanujan83

private lemma pentagonal_mod_seven (k : ℤ) :
    pentagonal k % 7 = 0 ∨ pentagonal k % 7 = 1 ∨
      pentagonal k % 7 = 2 ∨ pentagonal k % 7 = 5 := by
  have h := two_mul_natCast_pentagonal k
  set q := k / 7
  have hdiv : k = 7 * q + k % 7 := by omega
  have hr : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
      k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · rw [hr, add_zero] at hdiv
    have hmul : k * (3 * k - 1) = 7 * (q * (21 * q - 1)) := by rw [hdiv]; ring
    left; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 5 * q) + 2 := by rw [hdiv]; ring
    right; left; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 11 * q + 1) + 3 := by rw [hdiv]; ring
    right; right; right; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 17 * q + 3) + 3 := by rw [hdiv]; ring
    right; right; right; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 23 * q + 6) + 2 := by rw [hdiv]; ring
    right; left; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 29 * q + 10) := by rw [hdiv]; ring
    left; omega
  · rw [hr] at hdiv
    have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 35 * q + 14) + 4 := by rw [hdiv]; ring
    right; right; left; omega

private lemma pentagonal_mod_seven_eq_two_iff (k : ℤ) :
    pentagonal k % 7 = 2 ↔ ∃ m : ℤ, k = 7 * m - 1 := by
  have h := two_mul_natCast_pentagonal k
  constructor
  · intro h2
    set q := k / 7
    have hdiv : k = 7 * q + k % 7 := by omega
    have hr : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
        k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr
    · rw [hr, add_zero] at hdiv
      have hmul : k * (3 * k - 1) = 7 * (q * (21 * q - 1)) := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 5 * q) + 2 := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 11 * q + 1) + 3 := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 17 * q + 3) + 3 := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 23 * q + 6) + 2 := by rw [hdiv]; ring
      omega
    · rw [hr] at hdiv
      have hmul : k * (3 * k - 1) = 7 * (21 * q ^ 2 + 29 * q + 10) := by rw [hdiv]; ring
      omega
    · exact ⟨q + 1, by omega⟩
  · rintro ⟨m, rfl⟩
    have hmul : (7 * m - 1) * (3 * (7 * m - 1) - 1) = 7 * (21 * m ^ 2 - 7 * m) + 4 := by ring
    omega

private lemma pentagonal_seven_mul_sub_one (t : ℤ) :
    pentagonal (7 * t - 1) = 49 * pentagonal t + 2 := by
  have h1 := two_mul_natCast_pentagonal (7 * t - 1)
  have h2 := two_mul_natCast_pentagonal t
  have hring : (7 * t - 1) * (3 * (7 * t - 1) - 1) = 49 * (t * (3 * t - 1)) + 4 := by ring
  omega

private lemma negOnePow_seven_mul_sub_one (t : ℤ) :
    ((7 * t - 1).negOnePow : ℤ) = -(t.negOnePow : ℤ) := by
  have h : 7 * t - 1 = (6 * t - 1) + t := by ring
  rw [h, Int.negOnePow_add]
  have hodd : (6 * t - 1).negOnePow = -1 := by
    rw [show (6 * t - 1 : ℤ) = 2 * (3 * t - 1) + 1 by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, Int.negOnePow_one, one_mul]
  rw [hodd]
  simp

/-- The `7`-dissection of `eulerProd R`:
`f(-x) = A(x^7) - x B(x^7) - x^2 f(-x^49) + x^5 D(x^7)`. -/
theorem eulerProd_dissect_seven (R : Type*) [CommRing R] :
    eulerProd R =
      (dissect 7 0 (eulerProd R)).expand 7 (by decide) -
        X * (-dissect 7 1 (eulerProd R)).expand 7 (by decide) -
        X ^ 2 * (eulerProdPow R 7).expand 7 (by decide) +
        X ^ 5 * (dissect 7 5 (eulerProd R)).expand 7 (by decide) := by
  have h3 : dissect 7 3 (eulerProd R) = 0 := by
    ext n; rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
    rintro ⟨k, hk⟩; have := pentagonal_mod_seven k; omega
  have h4 : dissect 7 4 (eulerProd R) = 0 := by
    ext n; rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
    rintro ⟨k, hk⟩; have := pentagonal_mod_seven k; omega
  have h6 : dissect 7 6 (eulerProd R) = 0 := by
    ext n; rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
    rintro ⟨k, hk⟩; have := pentagonal_mod_seven k; omega
  have h2 : dissect 7 2 (eulerProd R) = -eulerProdPow R 7 := by
    ext n
    rw [coeff_dissect, map_neg, eulerProdPow_eq_expand R (by decide)]
    by_cases h7 : 7 ∣ n
    · obtain ⟨m, rfl⟩ := h7
      rw [PowerSeries.coeff_expand_mul, eulerProd_eq_pentagonalSeries]
      by_cases hex : ∃ t : ℤ, pentagonal t = m
      · obtain ⟨t, rfl⟩ := hex
        rw [show 7 * (7 * pentagonal t) + 2 = pentagonal (7 * t - 1) by
            rw [pentagonal_seven_mul_sub_one]; ring,
          PowerSeries.coeff_pentagonalSeries_pentagonal,
          PowerSeries.coeff_pentagonalSeries_pentagonal]
        have hsign : (((7 * t - 1).negOnePow : ℤ) : R) = -((t.negOnePow : ℤ) : R) := by
          rw [negOnePow_seven_mul_sub_one, Int.cast_neg]
        simpa using hsign
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hex, neg_zero]
        refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
        rintro ⟨k, hk⟩
        obtain ⟨t, rfl⟩ := (pentagonal_mod_seven_eq_two_iff k).mp (by omega)
        have h := pentagonal_seven_mul_sub_one t
        exact hex ⟨t, by omega⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd 7 (by decide) _ h7, neg_zero,
        eulerProd_eq_pentagonalSeries]
      refine PowerSeries.coeff_pentagonalSeries_eq_zero R ?_
      rintro ⟨k, hk⟩
      obtain ⟨t, rfl⟩ := (pentagonal_mod_seven_eq_two_iff k).mp (by omega)
      have h := pentagonal_seven_mul_sub_one t
      omega
  conv_lhs => rw [sum_dissect_expand (m := 7) (by decide) (eulerProd R)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    h2, h3, h4, h6, map_zero, mul_zero, add_zero, map_neg]
  ring

private lemma dissect7_X_pow {r k : ℕ} (hr : r < 7) (hk : k < 7) :
    dissect 7 r ((X : ℤ⟦X⟧) ^ k) = if r = k then 1 else 0 := by
  ext n
  rw [coeff_dissect, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h2
  · subst h1
    by_cases hn : n = 0
    · subst hn; simp
    · omega
  · exfalso; omega
  · simp [PowerSeries.coeff_one]
    omega
  · simp

private lemma dissect7_expand_mul_X_pow {r k : ℕ} (hr : r < 7) (hk : k < 7) (f : ℤ⟦X⟧) :
    dissect 7 r (X ^ k * f.expand 7 (by decide)) = if r = k then f else 0 := by
  rw [mul_comm, dissect_mul_expand (by decide) hr, dissect7_X_pow hr hk]
  split_ifs <;> simp

/-- The three fundamental cubic relations satisfied by the `7`-dissection components
`A = dissect 7 0 f`, `B = -dissect 7 1 f`, `C = f(-x^7)`, `D = dissect 7 5 f`:
1. `A * B * D = C^3`
2. `A * B^2 - A^2 * C + X * C^2 * D = 0`
3. `A * C^2 - B^2 * C - X * B * D^2 = 0` -/
theorem eulerProd_dissect_seven_relations :
    let A := dissect 7 0 (eulerProd ℤ)
    let B := -dissect 7 1 (eulerProd ℤ)
    let C := eulerProdPow ℤ 7
    let D := dissect 7 5 (eulerProd ℤ)
    A * B * D = C ^ 3 ∧
      A * B ^ 2 - A ^ 2 * C + X * C ^ 2 * D = 0 ∧
      A * C ^ 2 - B ^ 2 * C - X * B * D ^ 2 = 0 := by
  intro A B C D
  set a := A.expand 7 (by decide)
  set b := B.expand 7 (by decide)
  set c := C.expand 7 (by decide)
  set d := D.expand 7 (by decide)
  have hf : eulerProd ℤ = a - X * b - X ^ 2 * c + X ^ 5 * d :=
    eulerProd_dissect_seven ℤ
  have hgroup : (eulerProd ℤ) ^ 3 =
      (A ^ 3 - 6 * A * C * D * X + 3 * B ^ 2 * D * X).expand 7 (by decide) +
      X * ((-3 * A ^ 2 * B + 6 * B * C * D * X + D ^ 3 * X ^ 2).expand 7 (by decide)) +
      X ^ 2 * ((3 * A * B ^ 2 - 3 * A ^ 2 * C + 3 * C ^ 2 * D * X).expand 7 (by decide)) +
      X ^ 3 * ((-B ^ 3 + 6 * A * B * C + 3 * A * D ^ 2 * X).expand 7 (by decide)) +
      X ^ 4 * ((3 * A * C ^ 2 - 3 * B ^ 2 * C - 3 * B * D ^ 2 * X).expand 7 (by decide)) +
      X ^ 5 * ((3 * A ^ 2 * D - 3 * B * C ^ 2 - 3 * C * D ^ 2 * X).expand 7 (by decide)) +
      X ^ 6 * ((-C ^ 3 - 6 * A * B * D).expand 7 (by decide)) := by
    rw [hf]
    simp only [a, b, c, d, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      PowerSeries.expand_X]
    ring
  -- Vanishing of `dissect 7 2` and `dissect 7 4` of `eulerProd ℤ ^ 3` from Jacobi's cube identity:
  have hz2 : dissect 7 2 ((eulerProd ℤ) ^ 3) = 0 := by
    classical
    ext n; rw [coeff_dissect, map_zero, jacobi_cube_identity]
    simp only [jacobiCubeSeries, PowerSeries.coeff_mk]
    refine dite_eq_right ?_
    rintro ⟨k, hk⟩; rcases triNat_mod_seven_cases k with h | h | h | ⟨h, _⟩ <;> omega
  have hz4 : dissect 7 4 ((eulerProd ℤ) ^ 3) = 0 := by
    classical
    ext n; rw [coeff_dissect, map_zero, jacobi_cube_identity]
    simp only [jacobiCubeSeries, PowerSeries.coeff_mk]
    refine dite_eq_right ?_
    rintro ⟨k, hk⟩; rcases triNat_mod_seven_cases k with h | h | h | ⟨h, _⟩ <;> omega
  have hr1_3 : PowerSeries.C (3 : ℤ) * (A * B ^ 2 - A ^ 2 * C + X * C ^ 2 * D) = 0 := by
    have h := congrArg (dissect 7 2) hgroup
    rw [hz2] at h
    have hd0 : ∀ f : ℤ⟦X⟧, dissect 7 2 (f.expand 7 (by decide)) = 0 := fun f ↦ by
      simpa using dissect7_expand_mul_X_pow (r := 2) (k := 0) (by decide) (by decide) f
    have hd1 : ∀ f : ℤ⟦X⟧, dissect 7 2 (X * f.expand 7 (by decide)) = 0 := fun f ↦ by
      simpa [pow_one] using dissect7_expand_mul_X_pow (r := 2) (k := 1) (by decide) (by decide) f
    simp only [dissect_add, hd0, hd1,
      dissect7_expand_mul_X_pow (r := 2) (k := 2) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 2) (k := 3) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 2) (k := 4) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 2) (k := 5) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 2) (k := 6) (by decide) (by decide),
      ite_true, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide,
      show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 6 by decide, ite_false, zero_add, add_zero] at h
    rw [map_ofNat]
    linear_combination -h
  have hr2_3 : PowerSeries.C (3 : ℤ) * (A * C ^ 2 - B ^ 2 * C - X * B * D ^ 2) = 0 := by
    have h := congrArg (dissect 7 4) hgroup
    rw [hz4] at h
    have hd0 : ∀ f : ℤ⟦X⟧, dissect 7 4 (f.expand 7 (by decide)) = 0 := fun f ↦ by
      simpa using dissect7_expand_mul_X_pow (r := 4) (k := 0) (by decide) (by decide) f
    have hd1 : ∀ f : ℤ⟦X⟧, dissect 7 4 (X * f.expand 7 (by decide)) = 0 := fun f ↦ by
      simpa [pow_one] using dissect7_expand_mul_X_pow (r := 4) (k := 1) (by decide) (by decide) f
    simp only [dissect_add, hd0, hd1,
      dissect7_expand_mul_X_pow (r := 4) (k := 2) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 4) (k := 3) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 4) (k := 4) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 4) (k := 5) (by decide) (by decide),
      dissect7_expand_mul_X_pow (r := 4) (k := 6) (by decide) (by decide),
      ite_true, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
      show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 6 by decide, ite_false, zero_add, add_zero] at h
    rw [map_ofNat]
    linear_combination -h
  have hr1 : A * B ^ 2 - A ^ 2 * C + X * C ^ 2 * D = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) hr1_3
    rw [PowerSeries.coeff_C_mul, map_zero] at hn
    rw [map_zero]; omega
  have hr2 : A * C ^ 2 - B ^ 2 * C - X * B * D ^ 2 = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) hr2_3
    rw [PowerSeries.coeff_C_mul, map_zero] at hn
    rw [map_zero]; omega
  have hXD : X * (D * (C ^ 3 - A * B * D)) = 0 := by
    linear_combination C * hr1 + A * hr2
  have hD_zero : D * (C ^ 3 - A * B * D) = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff (n + 1)) hXD
    simpa [PowerSeries.coeff_succ_X_mul] using hn
  have hDunit : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : D.constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [D, coeff_dissect, mul_zero, zero_add, eulerProd_eq_pentagonalSeries]
      have h5 : pentagonal 2 = 5 := by
        have := two_mul_natCast_pentagonal 2; omega
      rw [← h5, PowerSeries.coeff_pentagonalSeries_pentagonal]
      decide
    rw [hc]
    exact isUnit_one
  have hr0 : A * B * D = C ^ 3 := by
    have hsub : C ^ 3 - A * B * D = 0 := hDunit.mul_left_cancel (by rwa [mul_zero])
    exact (sub_eq_zero.mp hsub).symm
  exact ⟨hr0, hr1, hr2⟩

private def fin7Vec {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) : Fin 7 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3
  | ⟨4, _⟩ => x4
  | ⟨5, _⟩ => x5
  | ⟨6, _⟩ => x6

private lemma fin7Vec_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    fin7Vec x0 x1 x2 x3 x4 x5 x6 ⟨0, by decide⟩ = x0 := rfl
private lemma fin7Vec_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    fin7Vec x0 x1 x2 x3 x4 x5 x6 ⟨1, by decide⟩ = x1 := rfl
private lemma fin7Vec_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    fin7Vec x0 x1 x2 x3 x4 x5 x6 ⟨2, by decide⟩ = x2 := rfl
private lemma fin7Vec_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    fin7Vec x0 x1 x2 x3 x4 x5 x6 ⟨3, by decide⟩ = x3 := rfl
private lemma fin7Vec_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    fin7Vec x0 x1 x2 x3 x4 x5 x6 ⟨4, by decide⟩ = x4 := rfl
private lemma fin7Vec_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    fin7Vec x0 x1 x2 x3 x4 x5 x6 ⟨5, by decide⟩ = x5 := rfl
private lemma fin7Vec_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    fin7Vec x0 x1 x2 x3 x4 x5 x6 ⟨6, by decide⟩ = x6 := rfl

private def mod7M {S : Type*} [CommRing S] (a b c d t : S) : Matrix (Fin 7) (Fin 7) S :=
  fin7Vec (α := Fin 7 → S)
    (fin7Vec (α := S) a    0   (d*t) 0     0    (-c*t) (-b*t))
    (fin7Vec (α := S) (-b) a   0     (d*t) 0    0      (-c*t))
    (fin7Vec (α := S) (-c) (-b) a    0    (d*t) 0      0)
    (fin7Vec (α := S) 0    (-c) (-b) a     0    (d*t)  0)
    (fin7Vec (α := S) 0    0   (-c)  (-b)  a    0      (d*t))
    (fin7Vec (α := S) d    0   0     (-c)  (-b) a      0)
    (fin7Vec (α := S) 0    d   0     0     (-c) (-b)   a)

private lemma mod7M_row0 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7M a b c d t ⟨0, by decide⟩ = fin7Vec (α := S) a 0 (d*t) 0 0 (-c*t) (-b*t) := rfl
private lemma mod7M_row1 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7M a b c d t ⟨1, by decide⟩ = fin7Vec (α := S) (-b) a 0 (d*t) 0 0 (-c*t) := rfl
private lemma mod7M_row2 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7M a b c d t ⟨2, by decide⟩ = fin7Vec (α := S) (-c) (-b) a 0 (d*t) 0 0 := rfl
private lemma mod7M_row3 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7M a b c d t ⟨3, by decide⟩ = fin7Vec (α := S) 0 (-c) (-b) a 0 (d*t) 0 := rfl
private lemma mod7M_row4 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7M a b c d t ⟨4, by decide⟩ = fin7Vec (α := S) 0 0 (-c) (-b) a 0 (d*t) := rfl
private lemma mod7M_row5 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7M a b c d t ⟨5, by decide⟩ = fin7Vec (α := S) d 0 0 (-c) (-b) a 0 := rfl
private lemma mod7M_row6 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7M a b c d t ⟨6, by decide⟩ = fin7Vec (α := S) 0 d 0 0 (-c) (-b) a := rfl

private def mod7N {S : Type*} [CommRing S] (a b c d t : S) : S :=
  a ^ 7 + 7 * a ^ 5 * c * d * t + 7 * a ^ 4 * b ^ 2 * d * t - 7 * a ^ 3 * b * c ^ 3 * t +
  14 * a ^ 3 * c ^ 2 * d ^ 2 * t ^ 2 - 14 * a ^ 2 * b ^ 3 * c ^ 2 * t +
  7 * a ^ 2 * b ^ 2 * c * d ^ 2 * t ^ 2 - 7 * a ^ 2 * b * d ^ 4 * t ^ 3 -
  7 * a * b ^ 5 * c * t + 7 * a * b ^ 4 * d ^ 2 * t ^ 2 - 14 * a * b * c ^ 4 * d * t ^ 2 +
  7 * a * c ^ 3 * d ^ 3 * t ^ 3 - b ^ 7 * t - 7 * b ^ 3 * c ^ 3 * d * t ^ 2 +
  14 * b ^ 2 * c ^ 2 * d ^ 3 * t ^ 3 - 7 * b * c * d ^ 5 * t ^ 4 - c ^ 7 * t ^ 2 +
  d ^ 7 * t ^ 5

private def mod7q0 {S : Type*} [CommRing S] (a b c d t : S) : S :=
  a ^ 6 + 5 * a ^ 4 * c * d * t + 4 * a ^ 3 * b ^ 2 * d * t - 3 * a ^ 2 * b * c ^ 3 * t +
  6 * a ^ 2 * c ^ 2 * d ^ 2 * t ^ 2 - 4 * a * b ^ 3 * c ^ 2 * t +
  2 * a * b ^ 2 * c * d ^ 2 * t ^ 2 - 2 * a * b * d ^ 4 * t ^ 3 - b ^ 5 * c * t +
  b ^ 4 * d ^ 2 * t ^ 2 - 2 * b * c ^ 4 * d * t ^ 2 + c ^ 3 * d ^ 3 * t ^ 3

private def mod7q1 {S : Type*} [CommRing S] (a b c d t : S) : S :=
  a ^ 5 * b + a ^ 3 * b * c * d * t - a ^ 3 * d ^ 3 * t ^ 2 + 3 * a ^ 2 * b ^ 3 * d * t +
  a ^ 2 * c ^ 4 * t + 3 * a * b ^ 2 * c ^ 3 * t + 2 * a * b * c ^ 2 * d ^ 2 * t ^ 2 -
  2 * a * c * d ^ 4 * t ^ 3 + b ^ 4 * c ^ 2 * t - 3 * b ^ 3 * c * d ^ 2 * t ^ 2 +
  b ^ 2 * d ^ 4 * t ^ 3 + c ^ 5 * d * t ^ 2

private def mod7q2 {S : Type*} [CommRing S] (a b c d t : S) : S :=
  a ^ 5 * c + a ^ 4 * b ^ 2 + 4 * a ^ 3 * c ^ 2 * d * t + 2 * a ^ 2 * b ^ 2 * c * d * t -
  4 * a ^ 2 * b * d ^ 3 * t ^ 2 + 2 * a * b ^ 4 * d * t - 2 * a * b * c ^ 4 * t +
  3 * a * c ^ 3 * d ^ 2 * t ^ 2 - b ^ 3 * c ^ 3 * t + 6 * b ^ 2 * c ^ 2 * d ^ 2 * t ^ 2 -
  5 * b * c * d ^ 4 * t ^ 3 + d ^ 6 * t ^ 4

private def mod7q3 {S : Type*} [CommRing S] (a b c d t : S) : S :=
  2 * a ^ 4 * b * c + a ^ 4 * d ^ 2 * t + a ^ 3 * b ^ 3 + 2 * a ^ 2 * b * c ^ 2 * d * t +
  3 * a ^ 2 * c * d ^ 3 * t ^ 2 + a * b ^ 3 * c * d * t - 3 * a * b ^ 2 * d ^ 3 * t ^ 2 +
  a * c ^ 5 * t + b ^ 5 * d * t + b ^ 2 * c ^ 4 * t - 3 * b * c ^ 3 * d ^ 2 * t ^ 2 +
  c ^ 2 * d ^ 4 * t ^ 3

private def mod7q4 {S : Type*} [CommRing S] (a b c d t : S) : S :=
  a ^ 4 * c ^ 2 + 3 * a ^ 3 * b ^ 2 * c + 3 * a ^ 3 * b * d ^ 2 * t + a ^ 2 * b ^ 4 +
  3 * a ^ 2 * c ^ 3 * d * t - 2 * a * b ^ 2 * c ^ 2 * d * t +
  a * b * c * d ^ 3 * t ^ 2 - a * d ^ 5 * t ^ 3 - 2 * b ^ 4 * c * d * t +
  b ^ 3 * d ^ 3 * t ^ 2 - b * c ^ 5 * t + c ^ 4 * d ^ 2 * t ^ 2

private def mod7q5 {S : Type*} [CommRing S] (a b c d t : S) : S :=
  -a ^ 5 * d + 3 * a ^ 3 * b * c ^ 2 - 4 * a ^ 3 * c * d ^ 2 * t + 4 * a ^ 2 * b ^ 3 * c -
  a ^ 2 * b ^ 2 * d ^ 2 * t + a * b ^ 5 + 8 * a * b * c ^ 3 * d * t -
  3 * a * c ^ 2 * d ^ 3 * t ^ 2 + 3 * b ^ 3 * c ^ 2 * d * t -
  4 * b ^ 2 * c * d ^ 3 * t ^ 2 + b * d ^ 5 * t ^ 3 + c ^ 6 * t

private def mod7q6 {S : Type*} [CommRing S] (a b c d t : S) : S :=
  -2 * a ^ 4 * b * d + a ^ 3 * c ^ 3 + 6 * a ^ 2 * b ^ 2 * c ^ 2 -
  2 * a ^ 2 * b * c * d ^ 2 * t + a ^ 2 * d ^ 4 * t ^ 2 + 5 * a * b ^ 4 * c -
  4 * a * b ^ 3 * d ^ 2 * t + 2 * a * c ^ 4 * d * t + b ^ 6 +
  3 * b ^ 2 * c ^ 3 * d * t - 4 * b * c ^ 2 * d ^ 3 * t ^ 2 + c * d ^ 5 * t ^ 3

private def mod7q {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S)
    (mod7q0 a b c d t) (mod7q1 a b c d t) (mod7q2 a b c d t) (mod7q3 a b c d t)
    (mod7q4 a b c d t) (mod7q5 a b c d t) (mod7q6 a b c d t)

private lemma mod7q_0 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7q a b c d t ⟨0, by decide⟩ = mod7q0 a b c d t := rfl
private lemma mod7q_1 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7q a b c d t ⟨1, by decide⟩ = mod7q1 a b c d t := rfl
private lemma mod7q_2 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7q a b c d t ⟨2, by decide⟩ = mod7q2 a b c d t := rfl
private lemma mod7q_3 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7q a b c d t ⟨3, by decide⟩ = mod7q3 a b c d t := rfl
private lemma mod7q_4 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7q a b c d t ⟨4, by decide⟩ = mod7q4 a b c d t := rfl
private lemma mod7q_5 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7q a b c d t ⟨5, by decide⟩ = mod7q5 a b c d t := rfl
private lemma mod7q_6 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7q a b c d t ⟨6, by decide⟩ = mod7q6 a b c d t := rfl

private def mod7L_r0 {S : Type*} [CommRing S] (_a _b _c _d _t : S) : Fin 7 → S :=
  fin7Vec (α := S) 1 0 0 0 0 0 0
private def mod7L_r1 {S : Type*} [CommRing S] (a b _c _d _t : S) : Fin 7 → S :=
  fin7Vec (α := S) b a 0 0 0 0 0
private def mod7L_r2 {S : Type*} [CommRing S] (a b c _d _t : S) : Fin 7 → S :=
  fin7Vec (α := S) (a * c + b ^ 2) (a * b) (a ^ 2) 0 0 0 0
private def mod7L_r3 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) (2 * a * b * c + b ^ 3)
    (a ^ 2 * c + a * b ^ 2 + c ^ 2 * d * t)
    (a ^ 2 * b - b * c * d * t)
    (a ^ 3 + a * c * d * t + b ^ 2 * d * t) 0 0 0
private def mod7L_r4 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) (a ^ 2 * c ^ 2 + 3 * a * b ^ 2 * c + b ^ 4 + c ^ 3 * d * t)
    (2 * a ^ 2 * b * c + a * b ^ 3 + b * c ^ 2 * d * t)
    (a ^ 3 * c + a ^ 2 * b ^ 2 + a * c ^ 2 * d * t - b ^ 2 * c * d * t)
    (a ^ 3 * b + b ^ 3 * d * t)
    (a ^ 4 + 2 * a ^ 2 * c * d * t + 2 * a * b ^ 2 * d * t + c ^ 2 * d ^ 2 * t ^ 2) 0 0
private def mod7L_r5 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S)
    (-a ^ 4 * d + 3 * a ^ 2 * b * c ^ 2 - 2 * a ^ 2 * c * d ^ 2 * t + 4 * a * b ^ 3 * c -
      2 * a * b ^ 2 * d ^ 2 * t + b ^ 5 + 2 * b * c ^ 3 * d * t - c ^ 2 * d ^ 3 * t ^ 2)
    (a ^ 3 * c ^ 2 + 3 * a ^ 2 * b ^ 2 * c + a ^ 2 * b * d ^ 2 * t + a * b ^ 4 +
      2 * a * c ^ 3 * d * t + b ^ 2 * c ^ 2 * d * t - b * c * d ^ 3 * t ^ 2)
    (2 * a ^ 3 * b * c + a ^ 3 * d ^ 2 * t + a ^ 2 * b ^ 3 + a * c * d ^ 3 * t ^ 2 -
      b ^ 3 * c * d * t)
    (a ^ 4 * c + a ^ 3 * b ^ 2 + 2 * a ^ 2 * c ^ 2 * d * t + a * b ^ 2 * c * d * t -
      2 * a * b * d ^ 3 * t ^ 2 + b ^ 4 * d * t)
    (a ^ 4 * b + a ^ 2 * b * c * d * t - a ^ 2 * d ^ 3 * t ^ 2 + 2 * a * b ^ 3 * d * t +
      2 * b * c ^ 2 * d ^ 2 * t ^ 2 - c * d ^ 4 * t ^ 3)
    (a ^ 5 + 3 * a ^ 3 * c * d * t + 3 * a ^ 2 * b ^ 2 * d * t +
      2 * a * c ^ 2 * d ^ 2 * t ^ 2 - b ^ 2 * c * d ^ 2 * t ^ 2) 0
private def mod7L_r6 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S)
    (mod7q6 a b c d t) (mod7q5 a b c d t) (mod7q4 a b c d t) (mod7q3 a b c d t)
    (mod7q2 a b c d t) (mod7q1 a b c d t) (mod7q0 a b c d t)

private def mod7L {S : Type*} [CommRing S] (a b c d t : S) : Matrix (Fin 7) (Fin 7) S :=
  fin7Vec (α := Fin 7 → S)
    (mod7L_r0 a b c d t) (mod7L_r1 a b c d t) (mod7L_r2 a b c d t) (mod7L_r3 a b c d t)
    (mod7L_r4 a b c d t) (mod7L_r5 a b c d t) (mod7L_r6 a b c d t)

private lemma mod7L_row0 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t ⟨0, by decide⟩ = mod7L_r0 a b c d t := rfl
private lemma mod7L_row1 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t ⟨1, by decide⟩ = mod7L_r1 a b c d t := rfl
private lemma mod7L_row2 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t ⟨2, by decide⟩ = mod7L_r2 a b c d t := rfl
private lemma mod7L_row3 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t ⟨3, by decide⟩ = mod7L_r3 a b c d t := rfl
private lemma mod7L_row4 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t ⟨4, by decide⟩ = mod7L_r4 a b c d t := rfl
private lemma mod7L_row5 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t ⟨5, by decide⟩ = mod7L_r5 a b c d t := rfl
private lemma mod7L_row6 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t ⟨6, by decide⟩ = mod7L_r6 a b c d t := rfl

private def mod7U_r0 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) a 0 (d * t) 0 0 (-c * t) (-b * t)
private def mod7U_r1 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) 0 (a ^ 2) (b * d * t) (a * d * t) 0 (-b * c * t) (-a * c * t - b ^ 2 * t)
private def mod7U_r2 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) 0 0 (a ^ 3 + a * c * d * t + b ^ 2 * d * t) (a * b * d * t) (a ^ 2 * d * t)
    (-a * c ^ 2 * t - b ^ 2 * c * t) (-2 * a * b * c * t - b ^ 3 * t)
private def mod7U_r3 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) 0 0 0
    (a ^ 4 + 2 * a ^ 2 * c * d * t + 2 * a * b ^ 2 * d * t + c ^ 2 * d ^ 2 * t ^ 2)
    (a ^ 2 * b * d * t - b * c * d ^ 2 * t ^ 2)
    (a ^ 3 * d * t - 2 * a * b * c ^ 2 * t + a * c * d ^ 2 * t ^ 2 - b ^ 3 * c * t +
      b ^ 2 * d ^ 2 * t ^ 2)
    (-a ^ 2 * c ^ 2 * t - 3 * a * b ^ 2 * c * t - b ^ 4 * t - c ^ 3 * d * t ^ 2)
private def mod7U_r4 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) 0 0 0 0
    (a ^ 5 + 3 * a ^ 3 * c * d * t + 3 * a ^ 2 * b ^ 2 * d * t +
      2 * a * c ^ 2 * d ^ 2 * t ^ 2 - b ^ 2 * c * d ^ 2 * t ^ 2)
    (a ^ 3 * b * d * t - a ^ 2 * c ^ 3 * t - 3 * a * b ^ 2 * c ^ 2 * t - b ^ 4 * c * t +
      b ^ 3 * d ^ 2 * t ^ 2 - c ^ 4 * d * t ^ 2)
    (a ^ 4 * d * t - 3 * a ^ 2 * b * c ^ 2 * t + 2 * a ^ 2 * c * d ^ 2 * t ^ 2 -
      4 * a * b ^ 3 * c * t + 2 * a * b ^ 2 * d ^ 2 * t ^ 2 - b ^ 5 * t -
      2 * b * c ^ 3 * d * t ^ 2 + c ^ 2 * d ^ 3 * t ^ 3)
private def mod7U_r5 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) 0 0 0 0 0 (mod7q0 a b c d t) (-(mod7q6 a b c d t) * t)
private def mod7U_r6 {S : Type*} [CommRing S] (a b c d t : S) : Fin 7 → S :=
  fin7Vec (α := S) 0 0 0 0 0 0 (mod7N a b c d t)

private def mod7U {S : Type*} [CommRing S] (a b c d t : S) : Matrix (Fin 7) (Fin 7) S :=
  fin7Vec (α := Fin 7 → S)
    (mod7U_r0 a b c d t) (mod7U_r1 a b c d t) (mod7U_r2 a b c d t) (mod7U_r3 a b c d t)
    (mod7U_r4 a b c d t) (mod7U_r5 a b c d t) (mod7U_r6 a b c d t)

private lemma mod7U_row0 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7U a b c d t ⟨0, by decide⟩ = mod7U_r0 a b c d t := rfl
private lemma mod7U_row1 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7U a b c d t ⟨1, by decide⟩ = mod7U_r1 a b c d t := rfl
private lemma mod7U_row2 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7U a b c d t ⟨2, by decide⟩ = mod7U_r2 a b c d t := rfl
private lemma mod7U_row3 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7U a b c d t ⟨3, by decide⟩ = mod7U_r3 a b c d t := rfl
private lemma mod7U_row4 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7U a b c d t ⟨4, by decide⟩ = mod7U_r4 a b c d t := rfl
private lemma mod7U_row5 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7U a b c d t ⟨5, by decide⟩ = mod7U_r5 a b c d t := rfl
private lemma mod7U_row6 {S : Type*} [CommRing S] (a b c d t : S) :
    mod7U a b c d t ⟨6, by decide⟩ = mod7U_r6 a b c d t := rfl

private def mod7Piv {S : Type*} [CommRing S] (a b c d t : S) : S :=
  a * a ^ 2 * (a ^ 3 + a * c * d * t + b ^ 2 * d * t) *
  (a ^ 4 + 2 * a ^ 2 * c * d * t + 2 * a * b ^ 2 * d * t + c ^ 2 * d ^ 2 * t ^ 2) *
  (a ^ 5 + 3 * a ^ 3 * c * d * t + 3 * a ^ 2 * b ^ 2 * d * t +
    2 * a * c ^ 2 * d ^ 2 * t ^ 2 - b ^ 2 * c * d ^ 2 * t ^ 2) *
  mod7q0 a b c d t

private lemma sum_fin7 {S : Type*} [AddCommMonoid S] (f : Fin 7 → S) :
    ∑ i : Fin 7, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
        f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ := by
  rw [Fin.sum_univ_seven]
  rfl

private lemma prod_fin7 {S : Type*} [CommMonoid S] (f : Fin 7 → S) :
    ∏ i : Fin 7, f i =
      f ⟨0, by decide⟩ * f ⟨1, by decide⟩ * f ⟨2, by decide⟩ * f ⟨3, by decide⟩ *
        f ⟨4, by decide⟩ * f ⟨5, by decide⟩ * f ⟨6, by decide⟩ := by
  rw [Fin.prod_univ_seven]
  rfl

private lemma fin7_forall {P : Fin 7 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) : ∀ i : Fin 7, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6

private lemma mod7_LM_row0 {S : Type*} [CommRing S] (a b c d t : S) :
    ∀ j : Fin 7, (mod7L a b c d t * mod7M a b c d t) ⟨0, by decide⟩ j = mod7U a b c d t ⟨0, by decide⟩ j := by
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · rw [Matrix.mul_apply, sum_fin7]
    simp only [mod7L_row0, mod7L_r0, mod7U_row0, mod7U_r0,
      mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
      fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
      zero_mul, mul_zero, add_zero, one_mul]

private lemma mod7_LM_row1 {S : Type*} [CommRing S] (a b c d t : S) :
    ∀ j : Fin 7, (mod7L a b c d t * mod7M a b c d t) ⟨1, by decide⟩ j = mod7U a b c d t ⟨1, by decide⟩ j := by
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [Matrix.mul_apply, sum_fin7]
    simp only [mod7L_row1, mod7L_r1, mod7U_row1, mod7U_r1,
      mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
      fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
      zero_mul, mul_zero, zero_add, add_zero]
  all_goals ring

private lemma mod7_LM_row2 {S : Type*} [CommRing S] (a b c d t : S) :
    ∀ j : Fin 7, (mod7L a b c d t * mod7M a b c d t) ⟨2, by decide⟩ j = mod7U a b c d t ⟨2, by decide⟩ j := by
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · rw [Matrix.mul_apply, sum_fin7]
    simp only [mod7L_row2, mod7L_r2, mod7U_row2, mod7U_r2,
      mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
      fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
      zero_mul, mul_zero, zero_add, add_zero]
    ring

private lemma mod7_LM_row3 {S : Type*} [CommRing S] (a b c d t : S) :
    ∀ j : Fin 7, (mod7L a b c d t * mod7M a b c d t) ⟨3, by decide⟩ j = mod7U a b c d t ⟨3, by decide⟩ j := by
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · rw [Matrix.mul_apply, sum_fin7]
    simp only [mod7L_row3, mod7L_r3, mod7U_row3, mod7U_r3,
      mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
      fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
      zero_mul, mul_zero, zero_add, add_zero]
    ring

private lemma mod7_LM_row4 {S : Type*} [CommRing S] (a b c d t : S) :
    ∀ j : Fin 7, (mod7L a b c d t * mod7M a b c d t) ⟨4, by decide⟩ j = mod7U a b c d t ⟨4, by decide⟩ j := by
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · rw [Matrix.mul_apply, sum_fin7]
    simp only [mod7L_row4, mod7L_r4, mod7U_row4, mod7U_r4,
      mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
      fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
      zero_mul, mul_zero, zero_add, add_zero]
    ring

private lemma mod7_LM_row5 {S : Type*} [CommRing S] (a b c d t : S) :
    ∀ j : Fin 7, (mod7L a b c d t * mod7M a b c d t) ⟨5, by decide⟩ j = mod7U a b c d t ⟨5, by decide⟩ j := by
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [Matrix.mul_apply, sum_fin7]
    simp only [mod7L_row5, mod7L_r5, mod7U_row5, mod7U_r5,
      mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
      fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
      zero_mul, mul_zero, zero_add, add_zero]
    first
      | (simp only [mod7q0, mod7q6]; ring)
      | ring

private lemma mod7_LM_row6 {S : Type*} [CommRing S] (a b c d t : S) :
    ∀ j : Fin 7, (mod7L a b c d t * mod7M a b c d t) ⟨6, by decide⟩ j = mod7U a b c d t ⟨6, by decide⟩ j := by
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · rw [Matrix.mul_apply, sum_fin7]
    simp only [mod7L_row6, mod7L_r6, mod7U_row6, mod7U_r6,
      mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
      fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
      mul_zero, zero_add, add_zero]
    simp only [mod7q0, mod7q1, mod7q2, mod7q3, mod7q4, mod7q5, mod7q6, mod7N]
    ring

private lemma mod7_LM_eq_U {S : Type*} [CommRing S] (a b c d t : S) :
    mod7L a b c d t * mod7M a b c d t = mod7U a b c d t :=
  Matrix.ext (fin7_forall
    (mod7_LM_row0 a b c d t) (mod7_LM_row1 a b c d t) (mod7_LM_row2 a b c d t)
    (mod7_LM_row3 a b c d t) (mod7_LM_row4 a b c d t) (mod7_LM_row5 a b c d t)
    (mod7_LM_row6 a b c d t))

/-- Exact Bareiss triangular factorization `L * M = U` for the `7 × 7` circulant dissection matrix
of `a - b X - c X^2 + d X^5` over any commutative ring `S`, giving `piv * M.det = piv * N`
and the explicit adjugate vector `q` satisfying `M *ᵥ q = N • e_0`. -/
private lemma mod7_circulant_algebra {S : Type*} [CommRing S] (a b c d t : S) :
    (mod7Piv a b c d t * (mod7M a b c d t).det = mod7Piv a b c d t * mod7N a b c d t) ∧
      (∀ r : Fin 7, (mod7M a b c d t *ᵥ mod7q a b c d t) r = if r = 0 then mod7N a b c d t else 0) := by
  have hLtri : (mod7L a b c d t).BlockTriangular OrderDual.toDual := by
    refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · intro hij
        change _ < _ at hij
        first | (exfalso; revert hij; decide) | rfl
  have hUtri : (mod7U a b c d t).BlockTriangular id := by
    refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · intro hij
        change _ < _ at hij
        first | (exfalso; revert hij; decide) | rfl
  have hdetL : (mod7L a b c d t).det = mod7Piv a b c d t := by
    rw [Matrix.det_of_isLowerTriangular (mod7L a b c d t) hLtri, prod_fin7]
    simp only [mod7L_row0, mod7L_row1, mod7L_row2, mod7L_row3, mod7L_row4, mod7L_row5, mod7L_row6,
      mod7L_r0, mod7L_r1, mod7L_r2, mod7L_r3, mod7L_r4, mod7L_r5, mod7L_r6,
      mod7Piv, fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6]
    ring
  have hdetU : (mod7U a b c d t).det = mod7Piv a b c d t * mod7N a b c d t := by
    rw [Matrix.det_of_isUpperTriangular hUtri, prod_fin7]
    simp only [mod7U_row0, mod7U_row1, mod7U_row2, mod7U_row3, mod7U_row4, mod7U_row5, mod7U_row6,
      mod7U_r0, mod7U_r1, mod7U_r2, mod7U_r3, mod7U_r4, mod7U_r5, mod7U_r6,
      mod7Piv, fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6]
  refine ⟨?_, ?_⟩
  · have h := congrArg Matrix.det (mod7_LM_eq_U a b c d t)
    rw [Matrix.det_mul, hdetL, hdetU] at h
    exact h
  · refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      rw [Matrix.mulVec, dotProduct, sum_fin7]
      simp only [mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
        fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6,
        zero_mul, zero_add, add_zero]
      simp only [mod7q_0, mod7q_1, mod7q_2, mod7q_3, mod7q_4, mod7q_5, mod7q_6,
        mod7q0, mod7q1, mod7q2, mod7q3, mod7q4, mod7q5, mod7q6, mod7N]
      split_ifs with hr
    all_goals
      first
        | (exfalso; revert hr; decide)
        | ring

private lemma mod7_E1_identity {S : Type*} [CommRing S] (A B C D t : S)
    (hr1 : A * B ^ 2 - A ^ 2 * C + t * C ^ 2 * D = 0)
    (hr2 : A * C ^ 2 - B ^ 2 * C - t * B * D ^ 2 = 0)
    (hr4 : A ^ 3 * B * C - A ^ 2 * B ^ 3 - t * C ^ 5 = 0) :
    B ^ 2 * C ^ 5 * mod7N A B C D t =
      (-A * (A ^ 3 * C ^ 3 + 5 * A ^ 2 * B ^ 2 * C ^ 2 - 8 * A * B ^ 4 * C + B ^ 6)) ^ 2 := by
  have hdiff :
      B ^ 2 * C ^ 5 * mod7N A B C D t -
        (-A * (A ^ 3 * C ^ 3 + 5 * A ^ 2 * B ^ 2 * C ^ 2 - 8 * A * B ^ 4 * C + B ^ 6)) ^ 2 = 0 := by
    dsimp only [mod7N]
    linear_combination
      (A ^ 6 * C ^ 5 + 6 * A ^ 5 * B ^ 2 * C ^ 4 + 7 * A ^ 4 * B ^ 4 * C ^ 3 +
        A ^ 4 * C ^ 6 * D * t - 2 * A ^ 2 * B * C ^ 8 * t + A ^ 2 * C ^ 7 * D ^ 2 * t ^ 2 +
        10 * A * B ^ 3 * C ^ 7 * t - 29 * B ^ 5 * C ^ 6 * t) * hr1 +
      (-6 * A ^ 3 * B * C ^ 7 * t - 14 * A ^ 2 * B ^ 3 * C ^ 6 * t +
        7 * A ^ 2 * B ^ 2 * C ^ 5 * D ^ 2 * t ^ 2 - 7 * A * B ^ 5 * C ^ 5 * t +
        2 * A * B * C ^ 8 * D * t ^ 2 - A * C ^ 7 * D ^ 3 * t ^ 3 -
        22 * B ^ 3 * C ^ 7 * D * t ^ 2 + 8 * B ^ 2 * C ^ 6 * D ^ 3 * t ^ 3 -
        B * C ^ 5 * D ^ 5 * t ^ 4) * hr2 +
      (-4 * A ^ 4 * B * C ^ 4 - 12 * A ^ 3 * B ^ 3 * C ^ 3 + 59 * A ^ 2 * B ^ 5 * C ^ 2 -
        15 * A * B ^ 7 * C + B ^ 9 + B ^ 2 * C ^ 7 * t) * hr4
  exact sub_eq_zero.mp hdiff

private lemma mod7_E2_identity {S : Type*} [CommRing S] (A B C D t : S)
    (hr0 : A * B * D = C ^ 3)
    (hr1 : A * B ^ 2 - A ^ 2 * C + t * C ^ 2 * D = 0)
    (hr2 : A * C ^ 2 - B ^ 2 * C - t * B * D ^ 2 = 0)
    (hr4 : A ^ 3 * B * C - A ^ 2 * B ^ 3 - t * C ^ 5 = 0) :
    B * C ^ 3 * mod7q A B C D t ⟨5, by decide⟩ =
      7 * C ^ 3 * (-A * (A ^ 3 * C ^ 3 + 5 * A ^ 2 * B ^ 2 * C ^ 2 - 8 * A * B ^ 4 * C + B ^ 6)) +
        49 * t * B * C ^ 9 := by
  have hdiff :
      B * C ^ 3 * mod7q A B C D t ⟨5, by decide⟩ -
        (7 * C ^ 3 * (-A * (A ^ 3 * C ^ 3 + 5 * A ^ 2 * B ^ 2 * C ^ 2 - 8 * A * B ^ 4 * C + B ^ 6)) +
          49 * t * B * C ^ 9) = 0 := by
    rw [mod7q_5, mod7q5]
    linear_combination
      (-A ^ 4 * C ^ 3) * hr0 +
      (-2 * A ^ 2 * C ^ 5 + 5 * A * B ^ 2 * C ^ 4 + 8 * B ^ 4 * C ^ 3) * hr1 +
      (4 * A ^ 3 * C ^ 4 + A ^ 2 * B ^ 2 * C ^ 3 + 2 * A * C ^ 5 * D * t +
        5 * B ^ 2 * C ^ 4 * D * t - B * C ^ 3 * D ^ 3 * t ^ 2) * hr2 +
      (48 * B * C ^ 4) * hr4
  exact sub_eq_zero.mp hdiff

/-- **Ramanujan's Exact Mod-7 Partition Generating Function** (MS p. 11, eq. `(8.3)`),
denominator-free form over any commutative ring `R`:
`(∑ p(7n+5) x^n) * f(-x)^8 = 7 * f(-x)^4 * f(-x^7)^3 + 49 * x * f(-x^7)^7`.

Catalog ID: LN_p145_eq8_3 -/
theorem ramanujan_mod7_genfun (R : Type*) [CommRing R] :
    dissect 7 5 (partitionGenFun R) * (eulerProd R) ^ 8 =
      (7 : R) • ((eulerProd R) ^ 4 * (eulerProdPow R 7) ^ 3) +
        (49 : R) • (X * (eulerProdPow R 7) ^ 7) := by
  suffices hZ :
      dissect 7 5 (partitionGenFun ℤ) * (eulerProd ℤ) ^ 8 =
        (7 : ℤ) • ((eulerProd ℤ) ^ 4 * (eulerProdPow ℤ 7) ^ 3) +
          (49 : ℤ) • (X * (eulerProdPow ℤ 7) ^ 7) by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    rw [map_mul, map_pow, map_dissect, map_partitionGenFun, map_eulerProd, map_add,
      zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_eulerProd, map_eulerProdPow, PowerSeries.map_X, Int.cast_ofNat, Int.cast_ofNat,
      map_ofNat, map_ofNat] at hmap
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_ofNat, map_ofNat]
    exact hmap
  set A : ℤ⟦X⟧ := dissect 7 0 (eulerProd ℤ)
  set B : ℤ⟦X⟧ := -dissect 7 1 (eulerProd ℤ)
  set C : ℤ⟦X⟧ := eulerProdPow ℤ 7
  set D : ℤ⟦X⟧ := dissect 7 5 (eulerProd ℤ)
  obtain ⟨hr0, hr1, hr2⟩ := eulerProd_dissect_seven_relations
  have hA0 : A.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [A, PowerSeries.coeff_zero_eq_constantCoeff]
  have hB0 : B.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [B, map_neg, coeff_dissect, mul_zero, zero_add, eulerProd_eq_pentagonalSeries]
    have h1 : pentagonal 1 = 1 := by have := two_mul_natCast_pentagonal 1; omega
    rw [← h1, PowerSeries.coeff_pentagonalSeries_pentagonal]; decide
  have hC0 : C.constantCoeff = 1 := constantCoeff_eulerProdPow ℤ (by decide)
  have hD0 : D.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [D, coeff_dissect, mul_zero, zero_add, eulerProd_eq_pentagonalSeries]
    have h5 : pentagonal 2 = 5 := by have := two_mul_natCast_pentagonal 2; omega
    rw [← h5, PowerSeries.coeff_pentagonalSeries_pentagonal]; decide
  have hBunit : IsUnit B := by rw [PowerSeries.isUnit_iff_constantCoeff, hB0]; exact isUnit_one
  have hCunit : IsUnit C := by rw [PowerSeries.isUnit_iff_constantCoeff, hC0]; exact isUnit_one
  -- Derived relation `r4 : A^3 * B * C - A^2 * B^3 - X * C^5 = 0` (from `C * r4 = -A*B*C*r1 + X*C^3*r0`):
  have hr4 : A ^ 3 * B * C - A ^ 2 * B ^ 3 - X * C ^ 5 = 0 := by
    have hcr4 : C * (A ^ 3 * B * C - A ^ 2 * B ^ 3 - X * C ^ 5) = 0 := by
      linear_combination -A * B * C * hr1 + X * C ^ 3 * hr0
    exact hCunit.mul_left_cancel (by rwa [mul_zero])
  -- Identify `dissectMat 7 (eulerProd ℤ)` explicitly:
  have hdis1 : dissect 7 1 (eulerProd ℤ) = -B := by simp [B]
  have hdis2 : dissect 7 2 (eulerProd ℤ) = -C := by
    have h := congrArg (dissect 7 2) (eulerProd_dissect_seven ℤ)
    have hd0 : dissect 7 2 ((dissect 7 0 (eulerProd ℤ)).expand 7 (by decide)) = 0 := by
      simpa using dissect7_expand_mul_X_pow (r := 2) (k := 0) (by decide) (by decide) _
    have hd1 : dissect 7 2 (X * (-dissect 7 1 (eulerProd ℤ)).expand 7 (by decide)) = 0 := by
      simpa [pow_one] using dissect7_expand_mul_X_pow (r := 2) (k := 1) (by decide) (by decide) _
    have hd5 : dissect 7 2 (X ^ 5 * (dissect 7 5 (eulerProd ℤ)).expand 7 (by decide)) = 0 := by
      simpa using dissect7_expand_mul_X_pow (r := 2) (k := 5) (by decide) (by decide) _
    simp only [dissect_add, dissect_sub, hd0, hd1, hd5,
      dissect7_expand_mul_X_pow (r := 2) (k := 2) (by decide) (by decide),
      ite_true, zero_sub, sub_zero, add_zero] at h
    exact h
  have hdis3 : dissect 7 3 (eulerProd ℤ) = 0 := by
    ext n; rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
    rintro ⟨k, hk⟩; have := pentagonal_mod_seven k; omega
  have hdis4 : dissect 7 4 (eulerProd ℤ) = 0 := by
    ext n; rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
    rintro ⟨k, hk⟩; have := pentagonal_mod_seven k; omega
  have hdis6 : dissect 7 6 (eulerProd ℤ) = 0 := by
    ext n; rw [coeff_dissect, map_zero, eulerProd_eq_pentagonalSeries]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ?_
    rintro ⟨k, hk⟩; have := pentagonal_mod_seven k; omega
  -- Apply `mod7_circulant_algebra` to `A, B, C, D, X`:
  obtain ⟨hdet_piv, hMq⟩ := mod7_circulant_algebra A B C D (X : ℤ⟦X⟧)
  set M := mod7M A B C D (X : ℤ⟦X⟧)
  set N := mod7N A B C D (X : ℤ⟦X⟧)
  set q := mod7q A B C D (X : ℤ⟦X⟧)
  have hM_eq : dissectMat 7 (eulerProd ℤ) = M := by
    refine Matrix.ext (fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [dissectMat, M, Matrix.of_apply,
        mod7M_row0, mod7M_row1, mod7M_row2, mod7M_row3, mod7M_row4, mod7M_row5, mod7M_row6,
        fin7Vec_0, fin7Vec_1, fin7Vec_2, fin7Vec_3, fin7Vec_4, fin7Vec_5, fin7Vec_6]
      split_ifs with hle
    all_goals
      first
        | (exfalso; revert hle; decide)
        | simp only [Nat.reduceAdd, Nat.reduceSub, hdis1, hdis2, hdis3, hdis4, hdis6, mul_zero]
    all_goals
      first | rfl | exact mul_comm _ _
  have hdetM : (dissectMat 7 (eulerProd ℤ)).det = N := by
    rw [hM_eq]
    have hpiv_unit : IsUnit (mod7Piv A B C D (X : ℤ⟦X⟧)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hq0 : (mod7q0 A B C D (X : ℤ⟦X⟧)).constantCoeff = 1 := by
        simp [mod7q0, hA0, hB0, hC0, hD0]
      simp [mod7Piv, hA0, hB0, hC0, hD0, hq0]
    exact hpiv_unit.mul_left_cancel hdet_piv
  -- Step 1: Prove `C * N = (eulerProd ℤ)^8` via `eulerProd_cyclotomic_prod (p := 7)`!
  have hCN : C * N = (eulerProd ℤ) ^ 8 := by
    suffices hC_exp : (C * N).expand 7 (by decide) = ((eulerProd ℤ) ^ 8).expand 7 (by decide) by
      ext n
      have h := congrArg (PowerSeries.coeff (7 * n)) hC_exp
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at h
      exact h
    suffices hC' : PowerSeries.map (Int.castRingHom ℂ) ((C * N).expand 7 (by decide)) =
        PowerSeries.map (Int.castRingHom ℂ) (((eulerProd ℤ) ^ 8).expand 7 (by decide)) by
      ext n
      have h := congrArg (PowerSeries.coeff n) hC'
      simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at h
      exact Int.cast_injective h
    have hcyc := eulerProd_cyclotomic_prod (p := 7) (by decide)
    have hdet := prod_scalePS_eq_det_dissectMat (p := 7) (by decide) (eulerProd ℂ)
    dsimp only at hcyc hdet
    rw [hdet] at hcyc
    have hdetC : (dissectMat 7 (eulerProd ℂ)).det =
        PowerSeries.map (Int.castRingHom ℂ) N := by
      rw [← hdetM, ← map_eulerProd ℤ (Int.castRingHom ℂ), ← map_dissectMat]
      exact (RingHom.map_det (PowerSeries.map (Int.castRingHom ℂ))
        (dissectMat 7 (eulerProd ℤ))).symm
    have hC_map : PowerSeries.map (Int.castRingHom ℂ) (C.expand 7 (by decide)) =
        eulerProdPow ℂ (7 * 7) := by
      rw [show C = eulerProdPow ℤ 7 from rfl, eulerProdPow_eq_expand ℤ (by decide),
        expand_expand_eq (by decide) (by decide), map_expand_eq, map_eulerProd,
        eulerProdPow_eq_expand ℂ (by decide)]
    have hRHS_map : PowerSeries.map (Int.castRingHom ℂ) (((eulerProd ℤ) ^ 8).expand 7 (by decide)) =
        (eulerProdPow ℂ 7) ^ (7 + 1) := by
      rw [map_expand_eq, map_pow, map_eulerProd, map_pow, eulerProdPow_eq_expand ℂ (by decide)]
    rw [map_mul, map_mul, hC_map, map_expand_eq, ← hdetC, hRHS_map]
    exact hcyc
  -- Step 2: Identify `B * C^2 * (eulerProd ℤ)^4 = S_num` via `E1`!
  set S_num : ℤ⟦X⟧ := -A * (A ^ 3 * C ^ 3 + 5 * A ^ 2 * B ^ 2 * C ^ 2 - 8 * A * B ^ 4 * C + B ^ 6)
  have hE1 : B ^ 2 * C ^ 5 * N = S_num ^ 2 := mod7_E1_identity A B C D X hr1 hr2 hr4
  have hS_eq : B * C ^ 2 * (eulerProd ℤ) ^ 4 = S_num := by
    have hsq : (B * C ^ 2 * (eulerProd ℤ) ^ 4) ^ 2 = S_num ^ 2 := by
      calc (B * C ^ 2 * (eulerProd ℤ) ^ 4) ^ 2
          = B ^ 2 * C ^ 4 * (eulerProd ℤ) ^ 8 := by ring
        _ = B ^ 2 * C ^ 4 * (C * N) := by rw [← hCN]
        _ = B ^ 2 * C ^ 5 * N := by ring
        _ = S_num ^ 2 := hE1
    have hfac : (B * C ^ 2 * (eulerProd ℤ) ^ 4 - S_num) *
        (B * C ^ 2 * (eulerProd ℤ) ^ 4 + S_num) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hc := congrArg PowerSeries.constantCoeff hadd
      simp only [S_num, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_zero,
        hA0, hB0, hC0, constantCoeff_eulerProd] at hc
      norm_num at hc
  -- Step 3: Prove `B * C^3 * q 5 = 7 * C^3 * S_num + 49 * X * B * C^9` via `E2`!
  have hE2 : B * C ^ 3 * q 5 = 7 * C ^ 3 * S_num + 49 * X * B * C ^ 9 :=
    mod7_E2_identity A B C D X hr0 hr1 hr2 hr4
  have hq5_C : C * q 5 = 7 * (eulerProd ℤ) ^ 4 * C ^ 3 + 49 * X * C ^ 7 := by
    have hBC2_unit : IsUnit (B * C ^ 2) := hBunit.mul (hCunit.pow 2)
    refine hBC2_unit.mul_left_cancel ?_
    calc B * C ^ 2 * (C * q 5) = B * C ^ 3 * q 5 := by ring
      _ = 7 * C ^ 3 * S_num + 49 * X * B * C ^ 9 := hE2
      _ = 7 * C ^ 3 * (B * C ^ 2 * (eulerProd ℤ) ^ 4) + 49 * X * B * C ^ 9 := by rw [← hS_eq]
      _ = B * C ^ 2 * (7 * (eulerProd ℤ) ^ 4 * C ^ 3 + 49 * X * C ^ 7) := by ring
  -- Step 4: Multiply `eulerProd ℤ * Q = N.expand 7` by `partitionGenFun ℤ` and take `dissect 7 5`!
  have hPQ : eulerProd ℤ * (∑ col : Fin 7, (q col).expand 7 (by decide) * X ^ col.val) =
      N.expand 7 (by decide) := by
    rw [mul_sum_expand_eq_dissectMat_mulVec (by decide) (eulerProd ℤ) q, hM_eq]
    simp_rw [hMq]
    rw [Finset.sum_eq_single (0 : Fin 7)]
    · simp
    · intro r _ hr; simp [hr]
    · intro hnot; exact absurd (Finset.mem_univ (0 : Fin 7)) hnot
  have hpg_mul : partitionGenFun ℤ * N.expand 7 (by decide) =
      ∑ col : Fin 7, (q col).expand 7 (by decide) * X ^ col.val := by
    calc partitionGenFun ℤ * N.expand 7 (by decide)
        = partitionGenFun ℤ *
            (eulerProd ℤ * (∑ col : Fin 7, (q col).expand 7 (by decide) * X ^ col.val)) := by
            rw [← hPQ]
      _ = (partitionGenFun ℤ * eulerProd ℤ) *
            (∑ col : Fin 7, (q col).expand 7 (by decide) * X ^ col.val) := by ring
      _ = ∑ col : Fin 7, (q col).expand 7 (by decide) * X ^ col.val := by
          rw [partitionGenFun_mul_eulerProd, one_mul]
  have hdis5 : dissect 7 5 (partitionGenFun ℤ) * N = q 5 := by
    have h := congrArg (dissect 7 5) hpg_mul
    rw [dissect_expand_mul (by decide) (by decide), dissect_sum] at h
    have hsum : ∑ col : Fin 7, dissect 7 5 ((q col).expand 7 (by decide) * X ^ col.val) = q 5 := by
      rw [Finset.sum_eq_single (5 : Fin 7)]
      · have h5val : ((5 : Fin 7) : ℕ) = 5 := rfl
        rw [h5val, mul_comm, dissect7_expand_mul_X_pow (r := 5) (k := 5) (by decide) (by decide)]
        simp
      · intro col _ hne
        rw [mul_comm, dissect7_expand_mul_X_pow (r := 5) (k := col.val) (by decide) col.isLt]
        have hne' : (5 : ℕ) ≠ col.val := fun heq ↦ hne (Fin.ext heq.symm)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ (5 : Fin 7)) hnot
    exact h.trans hsum
  calc dissect 7 5 (partitionGenFun ℤ) * (eulerProd ℤ) ^ 8
      = dissect 7 5 (partitionGenFun ℤ) * (C * N) := by rw [← hCN]
    _ = C * (dissect 7 5 (partitionGenFun ℤ) * N) := by ring
    _ = C * q 5 := by rw [hdis5]
    _ = 7 * (eulerProd ℤ) ^ 4 * C ^ 3 + 49 * X * C ^ 7 := hq5_C
    _ = (7 : ℤ) • ((eulerProd ℤ) ^ 4 * C ^ 3) + (49 : ℤ) • (X * C ^ 7) := by
        simp only [zsmul_eq_mul, Int.cast_ofNat]; ring

/-- **Ramanujan's Exact Mod-7 Partition Generating Function** (MS p. 11, eq. `(8.3)`), explicit form:
`∑ p(7n+5) x^n = 7 * f(-x^7)^3 * (partitionGenFun R)^4 + 49 * x * f(-x^7)^7 * (partitionGenFun R)^8`.

Catalog ID: LN_p145_eq8_3 -/
theorem ramanujan_mod7_genfun_explicit (R : Type*) [CommRing R] :
    dissect 7 5 (partitionGenFun R) =
      (7 : R) • ((eulerProdPow R 7) ^ 3 * (partitionGenFun R) ^ 4) +
        (49 : R) • (X * (eulerProdPow R 7) ^ 7 * (partitionGenFun R) ^ 8) := by
  have h := congrArg (· * (partitionGenFun R) ^ 8) (ramanujan_mod7_genfun R)
  have hL : dissect 7 5 (partitionGenFun R) * (eulerProd R) ^ 8 * (partitionGenFun R) ^ 8 =
      dissect 7 5 (partitionGenFun R) := by
    calc dissect 7 5 (partitionGenFun R) * (eulerProd R) ^ 8 * (partitionGenFun R) ^ 8
        = dissect 7 5 (partitionGenFun R) * ((eulerProd R * partitionGenFun R) ^ 8) := by ring
      _ = dissect 7 5 (partitionGenFun R) := by rw [eulerProd_mul_partitionGenFun, one_pow, mul_one]
  have hR1 : (eulerProd R) ^ 4 * (eulerProdPow R 7) ^ 3 * (partitionGenFun R) ^ 8 =
      (eulerProdPow R 7) ^ 3 * (partitionGenFun R) ^ 4 := by
    calc (eulerProd R) ^ 4 * (eulerProdPow R 7) ^ 3 * (partitionGenFun R) ^ 8
        = ((eulerProd R * partitionGenFun R) ^ 4) *
            ((eulerProdPow R 7) ^ 3 * (partitionGenFun R) ^ 4) := by ring
      _ = (eulerProdPow R 7) ^ 3 * (partitionGenFun R) ^ 4 := by
          rw [eulerProd_mul_partitionGenFun, one_pow, one_mul]
  rw [hL, add_mul, smul_mul_assoc, smul_mul_assoc, hR1] at h
  exact h

end Ramanujan83

/-! ### Ramanujan's Four Mod-49 Partition Congruences `(7.8a)–(7.8d)` -/

section Mod49Congruences

private lemma dissect_eulerProd_cube_mod7_zero {r : ℕ}
    (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    dissect 7 r ((eulerProd (ZMod 7)) ^ 3) = 0 := by
  classical
  ext n
  rw [coeff_dissect, map_zero, jacobi_cube_identity]
  simp only [jacobiCubeSeries, PowerSeries.coeff_mk]
  by_cases ht : ∃ k : ℕ, triNat k = 7 * n + r
  · obtain ⟨k, hk⟩ := ht
    rw [dite_eq_left ⟨k, hk⟩]
    have hch : (⟨k, hk⟩ : ∃ t : ℕ, triNat t = 7 * n + r).choose = k :=
      triNat_injective ((⟨k, hk⟩ : ∃ t : ℕ, triNat t = 7 * n + r).choose_spec.trans hk.symm)
    rw [hch]
    have hk7 := triNat_mod_seven_cases k
    have hdvd : 7 ∣ (2 * k + 1) := by
      rcases hr with rfl | rfl | rfl | rfl <;>
        rcases hk7 with h | h | h | ⟨h, hd⟩ <;> omega
    have hcast : (2 * (k : ZMod 7) + 1) = ((2 * k + 1 : ℕ) : ZMod 7) := by push_cast; ring
    rw [hcast, (ZMod.natCast_eq_zero_iff (2 * k + 1) 7).mpr hdvd, mul_zero]
  · exact dite_eq_right ht

/-- Master Mod-49 congruence deduced directly from `(8.3)`:
for `r ∈ {2, 4, 5, 6}`, `dissect 49 (7 * r + 5) (partitionGenFun (ZMod 49)) = 0`. -/
theorem dissect_partitionGenFun_mod49_of_mem {r : ℕ}
    (hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6) :
    dissect 49 (7 * r + 5) (partitionGenFun (ZMod 49)) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hrl : r < 7 := by rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hcomp : dissect 49 (7 * r + 5) (partitionGenFun ℤ) =
      dissect 7 r (dissect 7 5 (partitionGenFun ℤ)) := by
    ext n
    simp only [coeff_dissect]
    rw [show 49 * n + (7 * r + 5) = 7 * (7 * n + r) + 5 by omega]
  have hinner_mod7 :
      dissect 7 r ((eulerProdPow (ZMod 7) 7) ^ 3 * (partitionGenFun (ZMod 7)) ^ 4) = 0 := by
    have h7 : (eulerProd (ZMod 7)) ^ 7 = (eulerProd (ZMod 7)).expand 7 (by decide) := by
      rw [eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide)]
    have hpg4 : (partitionGenFun (ZMod 7)) ^ 4 =
        (partitionGenFun (ZMod 7)).expand 7 (by decide) * (eulerProd (ZMod 7)) ^ 3 := by
      have hmul : (eulerProd (ZMod 7)) ^ 7 * (partitionGenFun (ZMod 7)).expand 7 (by decide) = 1 := by
        rw [h7, ← map_mul, eulerProd_mul_partitionGenFun, map_one]
      calc (partitionGenFun (ZMod 7)) ^ 4
          = (partitionGenFun (ZMod 7)) ^ 4 *
              ((eulerProd (ZMod 7)) ^ 7 * (partitionGenFun (ZMod 7)).expand 7 (by decide)) := by
              rw [hmul, mul_one]
        _ = ((partitionGenFun (ZMod 7) * eulerProd (ZMod 7)) ^ 4) *
              ((partitionGenFun (ZMod 7)).expand 7 (by decide) * (eulerProd (ZMod 7)) ^ 3) := by
              ring
        _ = (partitionGenFun (ZMod 7)).expand 7 (by decide) * (eulerProd (ZMod 7)) ^ 3 := by
            rw [partitionGenFun_mul_eulerProd, one_pow, one_mul]
    have hrew : (eulerProdPow (ZMod 7) 7) ^ 3 * (partitionGenFun (ZMod 7)) ^ 4 =
        (((eulerProd (ZMod 7)) ^ 3 * partitionGenFun (ZMod 7)).expand 7 (by decide)) *
          (eulerProd (ZMod 7)) ^ 3 := by
      rw [hpg4, map_mul, map_pow, ← eulerProdPow_eq_expand _ (by decide)]
      ring
    rw [hrew, dissect_mul_expand (by decide) hrl, dissect_eulerProd_cube_mod7_zero hr, mul_zero]
  ext n
  rw [coeff_dissect_partitionGenFun, map_zero]
  have hZ := congrArg (PowerSeries.coeff n)
    (hcomp.trans (by rw [ramanujan_mod7_genfun_explicit ℤ, dissect_add, dissect_smul, dissect_smul]))
  rw [coeff_dissect_partitionGenFun, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul] at hZ
  have h7dvd : (7 : ℤ) ∣
      (dissect 7 r ((eulerProdPow ℤ 7) ^ 3 * (partitionGenFun ℤ) ^ 4)).coeff n := by
    have hm := congrArg (PowerSeries.coeff n) hinner_mod7
    have hmap : PowerSeries.map (Int.castRingHom (ZMod 7))
        (dissect 7 r ((eulerProdPow ℤ 7) ^ 3 * (partitionGenFun ℤ) ^ 4)) =
        dissect 7 r ((eulerProdPow (ZMod 7) 7) ^ 3 * (partitionGenFun (ZMod 7)) ^ 4) := by
      simp [map_dissect, map_mul, map_pow, map_eulerProdPow, map_partitionGenFun]
    rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom, map_zero] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hm
  obtain ⟨k, hk⟩ := h7dvd
  have h49dvd : (49 : ℤ) ∣ (partitionCount (49 * n + (7 * r + 5)) : ℤ) := by
    refine ⟨k + (dissect 7 r (X * (eulerProdPow ℤ 7) ^ 7 * (partitionGenFun ℤ) ^ 8)).coeff n, ?_⟩
    rw [hZ, hk]
    ring
  exact (ZMod.natCast_eq_zero_iff (partitionCount (49 * n + (7 * r + 5))) 49).mpr
    (Int.ofNat_dvd.mp h49dvd)

/-- **Ramanujan's First Mod-49 Congruence** (MS p. 10, eq. `(7.8a)`):
`dissect 49 47 (partitionGenFun (ZMod 49)) = 0`.

Catalog ID: LN_p144_eq7_8a -/
theorem dissect_partitionGenFun_mod49_47 :
    dissect 49 47 (partitionGenFun (ZMod 49)) = 0 :=
  dissect_partitionGenFun_mod49_of_mem (r := 6) (Or.inr (Or.inr (Or.inr rfl)))

/-- **Ramanujan's First Mod-49 Congruence** (arithmetic form, MS p. 10, eq. `(7.8a)`):
`49 ∣ p(49n + 47)` for all `n : ℕ`.

Catalog ID: LN_p144_eq7_8a -/
theorem partitionCount_49_mul_add_47_dvd (n : ℕ) :
    49 ∣ partitionCount (49 * n + 47) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod49_47
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (49 * n + 47)) 49).mp h

/-- **Ramanujan's Second Mod-49 Congruence** (MS p. 10, eq. `(7.8b)`):
`dissect 49 40 (partitionGenFun (ZMod 49)) = 0`.

Catalog ID: LN_p144_eq7_8b -/
theorem dissect_partitionGenFun_mod49_40 :
    dissect 49 40 (partitionGenFun (ZMod 49)) = 0 :=
  dissect_partitionGenFun_mod49_of_mem (r := 5) (Or.inr (Or.inr (Or.inl rfl)))

/-- **Ramanujan's Second Mod-49 Congruence** (arithmetic form, MS p. 10, eq. `(7.8b)`):
`49 ∣ p(49n + 40)` for all `n : ℕ`.

Catalog ID: LN_p144_eq7_8b -/
theorem partitionCount_49_mul_add_40_dvd (n : ℕ) :
    49 ∣ partitionCount (49 * n + 40) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod49_40
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (49 * n + 40)) 49).mp h

/-- **Ramanujan's Third Mod-49 Congruence** (MS p. 10, eq. `(7.8c)`):
`dissect 49 33 (partitionGenFun (ZMod 49)) = 0`.

Catalog ID: LN_p144_eq7_8c -/
theorem dissect_partitionGenFun_mod49_33 :
    dissect 49 33 (partitionGenFun (ZMod 49)) = 0 :=
  dissect_partitionGenFun_mod49_of_mem (r := 4) (Or.inr (Or.inl rfl))

/-- **Ramanujan's Third Mod-49 Congruence** (arithmetic form, MS p. 10, eq. `(7.8c)`):
`49 ∣ p(49n + 33)` for all `n : ℕ`.

Catalog ID: LN_p144_eq7_8c -/
theorem partitionCount_49_mul_add_33_dvd (n : ℕ) :
    49 ∣ partitionCount (49 * n + 33) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod49_33
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (49 * n + 33)) 49).mp h

/-- **Ramanujan's Fourth Mod-49 Congruence** (MS p. 10, eq. `(7.8d)`):
`dissect 49 19 (partitionGenFun (ZMod 49)) = 0`.

Catalog ID: LN_p144_eq7_8d -/
theorem dissect_partitionGenFun_mod49_19 :
    dissect 49 19 (partitionGenFun (ZMod 49)) = 0 :=
  dissect_partitionGenFun_mod49_of_mem (r := 2) (Or.inl rfl)

/-- **Ramanujan's Fourth Mod-49 Congruence** (arithmetic form, MS p. 10, eq. `(7.8d)`):
`49 ∣ p(49n + 19)` for all `n : ℕ`.

Catalog ID: LN_p144_eq7_8d -/
theorem partitionCount_49_mul_add_19_dvd (n : ℕ) :
    49 ∣ partitionCount (49 * n + 19) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod49_19
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (49 * n + 19)) 49).mp h

end Mod49Congruences

end LostNotebook.PartitionTau
