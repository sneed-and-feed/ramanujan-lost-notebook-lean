/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.TenthOrder.SlipDisproof
public import LostNotebook.MockTheta.TenthOrder.Dissections

/-!
# Tenth-Order Hecke Double-Sum 3-Dissections

3-dissection theorems for `φ(-q) φ₁₀(q)`, `φ(-q) ψ₁₀(q)`, `ψ(q) X₁₀(q)`, and `ψ(q) χ₁₀(q)`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.TenthOrder

open LostNotebook LostNotebook.MockTheta.SixthOrder

section HeckeDissections3

variable (R : Type*) [CommRing R]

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


end HeckeDissections3

end LostNotebook.MockTheta.TenthOrder
