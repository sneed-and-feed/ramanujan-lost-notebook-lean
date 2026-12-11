/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HeineBailey

/-!
# Andrews–Hickerson Hecke-to-Appell–Lerch Slice Reduction

Proves the 1-variable master `[y^d]` slice identity `LostNotebook.hecke121_slice_eq` for
Andrews–Hickerson Theorem 1.3 over any commutative ring `R`, entirely within `R⟦X⟧`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Section 5: Andrews–Hickerson Hecke-to-Appell–Lerch Reduction Theorem (1-Variable Master Identity) -/

section HeckeToAppellLerch

variable {R : Type*} [CommRing R]

/-- Floor division by 2 on `ℤ`: `halfFloor (2 * a) = a` and `halfFloor (2 * a + 1) = a`. -/
def halfFloor (u : ℤ) : ℤ := u / 2

private lemma halfFloor_two_mul (a : ℤ) : halfFloor (2 * a) = a := by
  unfold halfFloor; omega

private lemma halfFloor_two_mul_add_one (a : ℤ) : halfFloor (2 * a + 1) = a := by
  unfold halfFloor; omega

/-- LHS exponent `E_L(d, u, s) = (3d² - d + u² + u)/2 - (3d + 1)s` in the `[y^d]` slice
of `j(q y; q³) * f_{1,2,1}(q, y, q)`. -/
def hecke121ExpL (d u s : ℤ) : ℤ :=
  (3 * d * d - d + u * u + u) / 2 - (3 * d + 1) * s

/-- RHS exponent `E_R(d, u, s) = (d² - d + u² + u)/2 + u d - (3d + 1)s` in the `[y^d]` slice
of `j(y; q) * M(q³/y², q³, q y)`. -/
def hecke121ExpR (d u s : ℤ) : ℤ :=
  (d * d - d + u * u + u) / 2 + u * d - (3 * d + 1) * s

private lemma two_mul_hecke121ExpL (d u s : ℤ) :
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

private lemma two_mul_hecke121ExpR (d u s : ℤ) :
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
    rw [show d * d - d + u * u + u = (d * d - d) + (u * u + u) by ring]
    exact dvd_add h1 h2
  have hdiv := Int.mul_ediv_cancel' hev
  linarith

/-- Lower bound on `hecke121ExpL` at the cone boundary `s = halfFloor u` (when `d ≥ 0`)
or `s = halfFloor u + 1` (when `d < 0`), proving both non-negativity and quadratic growth in `u`. -/
private lemma hecke121ExpL_boundary_bound (d u : ℤ) :
    let sB := if 0 ≤ d then halfFloor u else halfFloor u + 1
    0 ≤ hecke121ExpL d u sB ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpL d u sB := by
  dsimp only
  have h2 := two_mul_hecke121ExpL d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)
  rcases Int.even_or_odd u with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have h2a : a + a = 2 * a := by ring
    rw [h2a] at h2 ⊢
    rw [halfFloor_two_mul] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpL d (2 * a) a = (4 * a - 3 * d) ^ 2 + 3 * d * d - 4 * d := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a) a := by
        by_cases hd2 : 2 ≤ d
        · nlinarith [sq_nonneg (4 * a - 3 * d)]
        · have : d = 0 ∨ d = 1 := by omega
          rcases this with rfl | rfl
          · nlinarith [sq_nonneg (4 * a)]
          · have hodd : (4 * a - 3) ^ 2 ≥ 1 := by
              by_cases hx : 1 ≤ a <;> nlinarith
            linarith
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - 3 * d - 2), sq_nonneg (4 * a - 3 * d + 2)]
    · have h4 : 8 * hecke121ExpL d (2 * a) (a + 1) = (4 * a - 3 * d) ^ 2 + 3 * d * d - 28 * d - 8 := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a) (a + 1) := by nlinarith [sq_nonneg (4 * a - 3 * d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - 3 * d - 2), sq_nonneg (4 * a - 3 * d + 2)]
  · rw [halfFloor_two_mul_add_one] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpL d (2 * a + 1) a = (4 * a + 2 - 3 * d) ^ 2 + 3 * d * d + 8 * d + 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a + 1) a := by nlinarith [sq_nonneg (4 * a + 2 - 3 * d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - 3 * d - 2), sq_nonneg (4 * a + 2 - 3 * d + 2)]
    · have h4 : 8 * hecke121ExpL d (2 * a + 1) (a + 1) = (4 * a + 2 - 3 * d) ^ 2 + 3 * d * d - 16 * d - 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpL d (2 * a + 1) (a + 1) := by nlinarith [sq_nonneg (4 * a + 2 - 3 * d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - 3 * d - 2), sq_nonneg (4 * a + 2 - 3 * d + 2)]

/-- Lower bound on `hecke121ExpR` at the cone boundary `s = halfFloor u` (when `d ≥ 0`)
or `s = halfFloor u + 1` (when `d < 0`). -/
private lemma hecke121ExpR_boundary_bound (d u : ℤ) :
    let sB := if 0 ≤ d then halfFloor u else halfFloor u + 1
    0 ≤ hecke121ExpR d u sB ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpR d u sB := by
  dsimp only
  have h2 := two_mul_hecke121ExpR d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)
  rcases Int.even_or_odd u with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have h2a : a + a = 2 * a := by ring
    rw [h2a] at h2 ⊢
    rw [halfFloor_two_mul] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpR d (2 * a) a = (4 * a - d) ^ 2 + 3 * d * d - 4 * d := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a) a := by
        by_cases hd2 : 2 ≤ d
        · nlinarith [sq_nonneg (4 * a - d)]
        · have : d = 0 ∨ d = 1 := by omega
          rcases this with rfl | rfl
          · nlinarith [sq_nonneg (4 * a)]
          · have hodd : (4 * a - 1) ^ 2 ≥ 1 := by
              by_cases hx : 1 ≤ a <;> nlinarith
            linarith
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - d - 2), sq_nonneg (4 * a - d + 2)]
    · have h4 : 8 * hecke121ExpR d (2 * a) (a + 1) = (4 * a - d) ^ 2 + 3 * d * d - 28 * d - 8 := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a) (a + 1) := by nlinarith [sq_nonneg (4 * a - d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a).natAbs : ℤ) = if 0 ≤ a then 2 * a else -2 * a := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a - d - 2), sq_nonneg (4 * a - d + 2)]
  · rw [halfFloor_two_mul_add_one] at h2 ⊢
    split_ifs at h2 ⊢ with hd
    · have h4 : 8 * hecke121ExpR d (2 * a + 1) a = (4 * a + 2 - d) ^ 2 + 3 * d * d + 8 * d + 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a + 1) a := by nlinarith [sq_nonneg (4 * a + 2 - d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - d - 2), sq_nonneg (4 * a + 2 - d + 2)]
    · have h4 : 8 * hecke121ExpR d (2 * a + 1) (a + 1) = (4 * a + 2 - d) ^ 2 + 3 * d * d - 16 * d - 4 := by linarith
      have hge0 : 0 ≤ hecke121ExpR d (2 * a + 1) (a + 1) := by nlinarith [sq_nonneg (4 * a + 2 - d)]
      refine ⟨hge0, ?_⟩
      have habs_d : (d.natAbs : ℤ) = -d := by omega
      have habs_u : ((2 * a + 1).natAbs : ℤ) = if 0 ≤ a then 2 * a + 1 else -(2 * a + 1) := by
        split_ifs <;> omega
      rw [habs_d, habs_u]
      split_ifs <;> nlinarith [sq_nonneg (4 * a + 2 - d - 2), sq_nonneg (4 * a + 2 - d + 2)]

/-- Finite geometric cone sum `∑_{s ∈ cone(u)} X^{E s}` for `u : ℤ`:
positive for `u ≥ 0` (`s = 0..⌊u/2⌋`), negative for `u ≤ -3` (`s = ⌊(u+2)/2⌋..-1`), and `0` for `u ∈ {-1, -2}`. -/
noncomputable def heckeConeSum (R : Type*) [CommRing R] (E : ℤ → ℤ) (u : ℤ) : R⟦X⟧ :=
  if 0 ≤ u then
    ∑ s ∈ Finset.range (u.toNat / 2 + 1), (X : R⟦X⟧) ^ (E (s : ℤ)).toNat
  else if u ≤ -3 then
    -(∑ k ∈ Finset.range ((-u - 1).toNat / 2), (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat)
  else 0

/-- Telescoping of `heckeConeSum` when `E (s - 1) = E s + p` (case `d ≥ 0`). -/
private lemma one_sub_pow_mul_heckeConeSum_pos {E : ℤ → ℤ} {p : ℕ}
    (hstep : ∀ s : ℤ, E (s - 1) = E s + (p : ℤ))
    {u : ℤ} (hmin1 : 0 ≤ E (-1)) (hminB : 0 ≤ E (halfFloor u)) :
    (1 - (X : R⟦X⟧) ^ p) * heckeConeSum R E u =
      (X : R⟦X⟧) ^ (E (halfFloor u)).toNat - (X : R⟦X⟧) ^ (E (-1)).toNat := by
  have hmono_le : ∀ a s : ℤ, s ≤ a → 0 ≤ E a → 0 ≤ E s := by
    intro a s hs ha
    obtain ⟨k, hk⟩ := Int.exists_add_of_le hs
    induction k generalizing s with
    | zero => simp at hk; subst hk; exact ha
    | succ k ih =>
      have hs1 : a = s + 1 + (k : ℤ) := by omega
      have hih := ih (s + 1) (by omega) hs1
      have hst := hstep (s + 1)
      simp only [add_sub_cancel_right] at hst
      linarith
  have hstepX : ∀ s : ℤ, 0 ≤ E s →
      (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E s).toNat =
        (X : R⟦X⟧) ^ (E s).toNat - (X : R⟦X⟧) ^ (E (s - 1)).toNat := by
    intro s hs
    have h1 : (E (s - 1)).toNat = (E s).toNat + p := by
      have := hstep s; omega
    rw [sub_mul, one_mul, h1, pow_add, mul_comm ((X : R⟦X⟧) ^ p)]
  unfold heckeConeSum
  by_cases hu0 : 0 ≤ u
  · rw [ite_eq_left hu0, Finset.mul_sum]
    set m := u.toNat / 2
    have hfl : halfFloor u = (m : ℤ) := by unfold halfFloor; omega
    have hsum : ∑ s ∈ Finset.range (m + 1), (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (s : ℤ)).toNat =
        ∑ s ∈ Finset.range (m + 1),
          ((X : R⟦X⟧) ^ (E (s : ℤ)).toNat - (X : R⟦X⟧) ^ (E ((s : ℤ) - 1)).toNat) := by
      refine Finset.sum_congr rfl fun s hs ↦ hstepX (s : ℤ) (hmono_le (halfFloor u) (s : ℤ) ?_ hminB)
      rw [hfl]; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); omega
    rw [hsum]
    have htele := Finset.sum_range_sub (fun i : ℕ ↦ (X : R⟦X⟧) ^ (E ((i : ℤ) - 1)).toNat) (m + 1)
    have hmatch : ∑ s ∈ Finset.range (m + 1),
        ((X : R⟦X⟧) ^ (E (s : ℤ)).toNat - (X : R⟦X⟧) ^ (E ((s : ℤ) - 1)).toNat) =
        ∑ i ∈ Finset.range (m + 1),
          ((X : R⟦X⟧) ^ (E (((i + 1 : ℕ) : ℤ) - 1)).toNat - (X : R⟦X⟧) ^ (E ((i : ℤ) - 1)).toNat) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rw [add_sub_cancel_right]
    rw [hmatch, htele, hfl]
    push_cast; rw [add_sub_cancel_right]
  · rw [ite_eq_right hu0]
    by_cases hu3 : u ≤ -3
    · rw [ite_eq_left hu3, mul_neg, Finset.mul_sum]
      set M := (-u - 1).toNat / 2
      have hfl : halfFloor u = -((M + 1 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hsum : ∑ k ∈ Finset.range M,
            (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat =
          ∑ k ∈ Finset.range M,
            ((X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat -
              (X : R⟦X⟧) ^ (E (-((k + 2 : ℕ) : ℤ))).toNat) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs := hstepX (-((k + 1 : ℕ) : ℤ)) (hmono_le (-1) (-((k + 1 : ℕ) : ℤ)) (by omega) hmin1)
        rw [show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by push_cast; ring] at hs
        exact hs
      rw [hsum, Finset.sum_range_sub' (fun k : ℕ ↦ (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat) M,
        hfl]
      push_cast; ring
    · rw [ite_eq_right hu3, mul_zero]
      have hfl : halfFloor u = -1 := by unfold halfFloor; omega
      rw [hfl, sub_self]

/-- Telescoping of `heckeConeSum` when `E (s + 1) = E s + p` (case `d < 0`). -/
private lemma one_sub_pow_mul_heckeConeSum_neg {E : ℤ → ℤ} {p : ℕ}
    (hstep : ∀ s : ℤ, E (s + 1) = E s + (p : ℤ))
    {u : ℤ} (hmin0 : 0 ≤ E 0) (hminB : 0 ≤ E (halfFloor u + 1)) :
    (1 - (X : R⟦X⟧) ^ p) * heckeConeSum R E u =
      (X : R⟦X⟧) ^ (E 0).toNat - (X : R⟦X⟧) ^ (E (halfFloor u + 1)).toNat := by
  have hmono_ge : ∀ s : ℤ, 0 ≤ s → 0 ≤ E s := by
    intro s hs
    lift s to ℕ using hs
    induction s with
    | zero => exact hmin0
    | succ s ih =>
      have := hstep (s : ℤ); push_cast; linarith
  have hmono_le : ∀ s : ℤ, halfFloor u + 1 ≤ s → 0 ≤ E s := by
    intro s hs
    obtain ⟨k, hk⟩ := Int.exists_add_of_le hs
    induction k generalizing s with
    | zero => simp at hk; subst hk; exact hminB
    | succ k ih =>
      have hs' : s - 1 = halfFloor u + 1 + (k : ℤ) := by omega
      have hih := ih (s - 1) (by omega) hs'
      have hst := hstep (s - 1)
      rw [sub_add_cancel] at hst
      linarith
  have hstepX : ∀ s : ℤ, 0 ≤ E s →
      (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E s).toNat =
        (X : R⟦X⟧) ^ (E s).toNat - (X : R⟦X⟧) ^ (E (s + 1)).toNat := by
    intro s hs
    have h1 : (E (s + 1)).toNat = (E s).toNat + p := by
      have := hstep s; omega
    rw [sub_mul, one_mul, h1, pow_add, mul_comm ((X : R⟦X⟧) ^ p)]
  unfold heckeConeSum
  by_cases hu0 : 0 ≤ u
  · rw [ite_eq_left hu0, Finset.mul_sum]
    set m := u.toNat / 2
    have hfl : halfFloor u = (m : ℤ) := by unfold halfFloor; omega
    have hsum : ∑ s ∈ Finset.range (m + 1), (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (s : ℤ)).toNat =
        ∑ s ∈ Finset.range (m + 1),
          ((X : R⟦X⟧) ^ (E (s : ℤ)).toNat - (X : R⟦X⟧) ^ (E (((s + 1 : ℕ) : ℤ))).toNat) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := hstepX (s : ℤ) (hmono_ge (s : ℤ) (Int.natCast_nonneg s))
      push_cast; exact hs
    rw [hsum, Finset.sum_range_sub' (fun s : ℕ ↦ (X : R⟦X⟧) ^ (E (s : ℤ)).toNat) (m + 1), hfl]
    push_cast; rfl
  · rw [ite_eq_right hu0]
    by_cases hu3 : u ≤ -3
    · rw [ite_eq_left hu3, mul_neg, Finset.mul_sum]
      set M := (-u - 1).toNat / 2
      have hfl : halfFloor u + 1 = -(M : ℤ) := by unfold halfFloor; omega
      have hsum : ∑ k ∈ Finset.range M,
            (1 - (X : R⟦X⟧) ^ p) * (X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat =
          ∑ k ∈ Finset.range M,
            ((X : R⟦X⟧) ^ (E (-((k + 1 : ℕ) : ℤ))).toNat -
              (X : R⟦X⟧) ^ (E (-(k : ℤ))).toNat) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < M := Finset.mem_range.mp hk
        have hs := hstepX (-((k + 1 : ℕ) : ℤ)) (hmono_le _ (by rw [hfl]; omega))
        rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hs
        exact hs
      rw [hsum, Finset.sum_range_sub (fun k : ℕ ↦ (X : R⟦X⟧) ^ (E (-(k : ℤ))).toNat) M, hfl]
      simp
    · rw [ite_eq_right hu3, mul_zero]
      have hfl : halfFloor u + 1 = 0 := by unfold halfFloor; omega
      rw [hfl, sub_self]

private lemma hecke121ExpL_const_bound (d u : ℤ) :
    let sC : ℤ := if 0 ≤ d then -1 else 0
    0 ≤ hecke121ExpL d u sC ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpL d u sC := by
  dsimp only
  have h2 := two_mul_hecke121ExpL d u (if 0 ≤ d then -1 else 0)
  have hu_abs : (u.natAbs : ℤ) = if 0 ≤ u then u else -u := by split_ifs <;> omega
  have hu2 : 0 ≤ u * u + u := by
    by_cases h : 0 ≤ u <;> nlinarith
  have hu_lin : (u.natAbs : ℤ) - 1 ≤ u * u + u := by
    rw [hu_abs]; split_ifs <;> nlinarith
  split_ifs at h2 ⊢ with hd
  · have hd_abs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    refine ⟨by nlinarith, by rw [hd_abs]; nlinarith⟩
  · have hd_abs : (d.natAbs : ℤ) = -d := by omega
    refine ⟨by nlinarith, by rw [hd_abs]; nlinarith⟩

private lemma hecke121ExpR_const_bound (d u : ℤ) :
    let sC : ℤ := if 0 ≤ d then -1 else 0
    0 ≤ hecke121ExpR d u sC ∧ (u.natAbs : ℤ) - 3 * (d.natAbs : ℤ) - 4 ≤ 2 * hecke121ExpR d u sC := by
  dsimp only
  have h2 := two_mul_hecke121ExpR d u (if 0 ≤ d then -1 else 0)
  have htri : 0 ≤ (u + d) * (u + d) + (u + d) := by
    by_cases h : 0 ≤ u + d <;> nlinarith
  have hlin : ((u + d).natAbs : ℤ) - 1 ≤ (u + d) * (u + d) + (u + d) := by
    have habs : ((u + d).natAbs : ℤ) = if 0 ≤ u + d then u + d else -(u + d) := by
      split_ifs <;> omega
    rw [habs]; split_ifs <;> nlinarith
  have htri_ineq : (u.natAbs : ℤ) - (d.natAbs : ℤ) ≤ ((u + d).natAbs : ℤ) := by omega
  split_ifs at h2 ⊢ with hd
  · have hd_abs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    have hrew : 2 * hecke121ExpR d u (-1) = (u + d) * (u + d) + (u + d) + 4 * d + 2 := by linarith
    refine ⟨by omega, by rw [hd_abs]; omega⟩
  · have hd_abs : (d.natAbs : ℤ) = -d := by omega
    have hrew : 2 * hecke121ExpR d u 0 = (u + d) * (u + d) + (u + d) - 2 * d := by linarith
    refine ⟨by omega, by rw [hd_abs]; omega⟩

private lemma coeff_heckeConeSum_eq_zero_of_bound {E : ℤ → ℤ} {u : ℤ} {N : ℕ}
    (hpos : 0 ≤ u → ∀ s : ℕ, s ≤ u.toNat / 2 → (N : ℤ) < E (s : ℤ))
    (hneg : u ≤ -3 → ∀ k : ℕ, k < (-u - 1).toNat / 2 → (N : ℤ) < E (-((k + 1 : ℕ) : ℤ))) :
    (heckeConeSum R E u).coeff N = 0 := by
  unfold heckeConeSum
  split_ifs with hu0 hu3
  · rw [map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hlt := hpos hu0 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
  · rw [map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt := hneg hu3 k (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
  · exact map_zero _

private lemma coeff_heckeConeSum_expL_eq_zero (d u : ℤ) (N : ℕ)
    (hu : 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs) :
    (heckeConeSum R (hecke121ExpL d u) u).coeff N = 0 := by
  have hb := hecke121ExpL_boundary_bound d u
  have hc := hecke121ExpL_const_bound d u
  dsimp only at hb hc
  refine coeff_heckeConeSum_eq_zero_of_bound ?_ ?_
  · intro hu0 s hs
    have h2s := two_mul_hecke121ExpL d u (s : ℤ)
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hb
      have h2b := two_mul_hecke121ExpL d u (halfFloor u)
      have hfl : halfFloor u = ((u.toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hle : (s : ℤ) ≤ halfFloor u := by rw [hfl]; exact_mod_cast hs
      have hmono : hecke121ExpL d u (halfFloor u) ≤ hecke121ExpL d u (s : ℤ) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hc
      have h2c := two_mul_hecke121ExpL d u 0
      have hmono : hecke121ExpL d u 0 ≤ hecke121ExpL d u (s : ℤ) := by nlinarith
      omega
  · intro hu3 k hk
    have h2k := two_mul_hecke121ExpL d u (-((k + 1 : ℕ) : ℤ))
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hc
      have h2c := two_mul_hecke121ExpL d u (-1)
      have hk1 : -((k + 1 : ℕ) : ℤ) ≤ -1 := by omega
      have hmono : hecke121ExpL d u (-1) ≤ hecke121ExpL d u (-((k + 1 : ℕ) : ℤ)) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hb
      have h2b := two_mul_hecke121ExpL d u (halfFloor u + 1)
      have hfl : halfFloor u + 1 = -(((-u - 1).toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hge : halfFloor u + 1 ≤ -((k + 1 : ℕ) : ℤ) := by rw [hfl]; omega
      have hmono : hecke121ExpL d u (halfFloor u + 1) ≤ hecke121ExpL d u (-((k + 1 : ℕ) : ℤ)) := by
        nlinarith
      omega

private lemma coeff_heckeConeSum_expR_eq_zero (d u : ℤ) (N : ℕ)
    (hu : 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs) :
    (heckeConeSum R (hecke121ExpR d u) u).coeff N = 0 := by
  have hb := hecke121ExpR_boundary_bound d u
  have hc := hecke121ExpR_const_bound d u
  dsimp only at hb hc
  refine coeff_heckeConeSum_eq_zero_of_bound ?_ ?_
  · intro hu0 s hs
    have h2s := two_mul_hecke121ExpR d u (s : ℤ)
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hb
      have h2b := two_mul_hecke121ExpR d u (halfFloor u)
      have hfl : halfFloor u = ((u.toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hle : (s : ℤ) ≤ halfFloor u := by rw [hfl]; exact_mod_cast hs
      have hmono : hecke121ExpR d u (halfFloor u) ≤ hecke121ExpR d u (s : ℤ) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hc
      have h2c := two_mul_hecke121ExpR d u 0
      have hmono : hecke121ExpR d u 0 ≤ hecke121ExpR d u (s : ℤ) := by nlinarith
      omega
  · intro hu3 k hk
    have h2k := two_mul_hecke121ExpR d u (-((k + 1 : ℕ) : ℤ))
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd] at hc
      have h2c := two_mul_hecke121ExpR d u (-1)
      have hk1 : -((k + 1 : ℕ) : ℤ) ≤ -1 := by omega
      have hmono : hecke121ExpR d u (-1) ≤ hecke121ExpR d u (-((k + 1 : ℕ) : ℤ)) := by nlinarith
      omega
    · rw [ite_eq_right hd] at hb
      have h2b := two_mul_hecke121ExpR d u (halfFloor u + 1)
      have hfl : halfFloor u + 1 = -(((-u - 1).toNat / 2 : ℕ) : ℤ) := by unfold halfFloor; omega
      have hge : halfFloor u + 1 ≤ -((k + 1 : ℕ) : ℤ) := by rw [hfl]; omega
      have hmono : hecke121ExpR d u (halfFloor u + 1) ≤ hecke121ExpR d u (-((k + 1 : ℕ) : ℤ)) := by
        nlinarith
      omega

/-- Exact `[y^d]` slice power series `∑_{u ∈ ℤ} (-1)^u heckeConeSum R (E u) u`, constructed via
`PowerSeries.mk` at the guaranteed stabilization cutoff `B(N, d) = 2 * N + 3 * |d| + 6`. -/
noncomputable def heckeSlicePS (R : Type*) [CommRing R] (E : ℤ → ℤ → ℤ) (d : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun N ↦
    ∑ u ∈ Finset.Icc (-(2 * N + 3 * d.natAbs + 6 : ℤ)) (2 * N + 3 * d.natAbs + 6 : ℤ),
      ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u).coeff N

private lemma coeff_negOnePow_mul_eq_zero {u : ℤ} {f : R⟦X⟧} {N : ℕ} (hf : f.coeff N = 0) :
    ((u.negOnePow : R⟦X⟧) * f).coeff N = 0 := by
  have hcast : (u.negOnePow : R⟦X⟧) = PowerSeries.C ((u.negOnePow : ℤ) : R) := by
    rw [map_intCast]
  rw [hcast, PowerSeries.coeff_C_mul, hf, mul_zero]

private lemma coeff_heckeSlicePS_eq_Icc {E : ℤ → ℤ → ℤ} {d : ℤ}
    (hvan : ∀ u : ℤ, ∀ M : ℕ, 2 * M + 3 * d.natAbs + 5 ≤ u.natAbs →
      (heckeConeSum R (E u) u).coeff M = 0)
    (N : ℕ) (a b : ℤ)
    (ha : a ≤ -(2 * N + 3 * d.natAbs + 6 : ℤ))
    (hb : (2 * N + 3 * d.natAbs + 6 : ℤ) ≤ b) :
    (heckeSlicePS R E d).coeff N =
      ∑ u ∈ Finset.Icc a b, ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u).coeff N := by
  unfold heckeSlicePS
  rw [PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.Icc_subset_Icc ha hb) ?_
  intro u _ hnot
  rw [Finset.mem_Icc] at hnot
  exact coeff_negOnePow_mul_eq_zero (hvan u N (by omega))

private lemma coeff_mul_heckeSlicePS_eq_Icc {E : ℤ → ℤ → ℤ} {d : ℤ}
    (hvan : ∀ u : ℤ, ∀ M : ℕ, 2 * M + 3 * d.natAbs + 5 ≤ u.natAbs →
      (heckeConeSum R (E u) u).coeff M = 0)
    (g : R⟦X⟧) (N : ℕ) (a b : ℤ)
    (ha : a ≤ -(2 * N + 3 * d.natAbs + 6 : ℤ))
    (hb : (2 * N + 3 * d.natAbs + 6 : ℤ) ≤ b) :
    (g * heckeSlicePS R E d).coeff N =
      (∑ u ∈ Finset.Icc a b, g * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u)).coeff N := by
  rw [PowerSeries.coeff_mul, map_sum]
  trans (∑ x ∈ Finset.HasAntidiagonal.antidiagonal N,
    ∑ u ∈ Finset.Icc a b,
      g.coeff x.1 * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (E u) u).coeff x.2)
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : x.2 ≤ N := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) ▸ Nat.le_add_left x.2 x.1
    rw [coeff_heckeSlicePS_eq_Icc hvan x.2 a b (by omega) (by omega), Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [PowerSeries.coeff_mul]

/-- Odd-involution cancellation over ANY `CommRing R` (no division by `2` required):
if `E (c - u) = E u` with `c` odd, then `∑_{u ∈ [c - M .. M]} (-1)^u X^{E u} = 0`. -/
private lemma sum_Icc_negOnePow_X_pow_eq_zero_of_odd_involution
    (E : ℤ → ℤ) (c : ℤ) (M : ℤ) (hc_odd : c % 2 = 1) (hM : c - M ≤ (c - 1) / 2)
    (hEsym : ∀ u, E (c - u) = E u) :
    ∑ u ∈ Finset.Icc (c - M) M, ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (E u).toNat) = 0 := by
  set h : ℤ := (c - 1) / 2
  have hc2 : c = 2 * h + 1 := by omega
  have hle : h ≤ M := by omega
  have hdisj : Disjoint (Finset.Icc (c - M) h) (Finset.Icc (h + 1) M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc (c - M) M = Finset.Icc (c - M) h ∪ Finset.Icc (h + 1) M := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hpair : ∑ u ∈ Finset.Icc (h + 1) M, ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (E u).toNat) =
      -(∑ u ∈ Finset.Icc (c - M) h, ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (E u).toNat)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun u _ ↦ c - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
    · intro u₁ _ u₂ _ h; omega
    · intro v hv; refine ⟨c - v, ?_, by ring⟩; rw [Finset.mem_Icc] at hv ⊢; omega
    · intro u _
      have hneg : ((c - u).negOnePow : R⟦X⟧) = -((u.negOnePow : R⟦X⟧)) := by
        have h1 : (c - u).negOnePow = -(u.negOnePow) := by
          have : c - u = (-u) + (2 * h + 1) := by omega
          rw [this, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_odd (2 * h + 1) ⟨h, rfl⟩]
          simp
        rw [h1, Units.val_neg, Int.cast_neg]
      rw [hEsym u, hneg, neg_mul, neg_neg]
  rw [hpair, add_neg_cancel]

/-- **Core `[y^d]` Slice Identity for Andrews–Hickerson Theorem 1.3**:
for EVERY `d : ℤ` and ANY commutative ring `R`,
$$\sum_{u \in \mathbb{Z}} (-1)^u \sum_{s \in \text{cone}(u)} X^{E_L(d, u, s)}
  = \sum_{u \in \mathbb{Z}} (-1)^u \sum_{s \in \text{cone}(u)} X^{E_R(d, u, s)}.$$
Proved purely algebraically via multiplication by the unit `1 - X^{|3d+1|}`, finite geometric
telescoping, odd-involution cancellation `u ↦ -1 - u` / `u ↦ -1 - 2d - u`, and even/odd reversal
`a ↦ d - a` / `a ↦ d - 1 - a`. -/
theorem hecke121_slice_eq (R : Type*) [CommRing R] (d : ℤ) :
    heckeSlicePS R (hecke121ExpL d) d = heckeSlicePS R (hecke121ExpR d) d := by
  set p : ℕ := (3 * d + 1).natAbs
  have hp_pos : 0 < p := by omega
  have h1Xp : (1 - (X : R⟦X⟧) ^ p).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.ne_of_gt hp_pos)]
  apply (isUnit_of_constantCoeff_eq_one h1Xp).mul_left_cancel
  ext N
  set M : ℕ := 2 * N + 5 * d.natAbs + 14
  -- Bound: every u with |u| ≥ 2 * N + 3 * |d| + 5 has coeff N = 0 for boundary & const exponents
  have hEL_b_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpL d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N = 0 := by
    intro u hu
    have hb := hecke121ExpL_boundary_bound d u; dsimp only at hb
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  have hER_b_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpR d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N = 0 := by
    intro u hu
    have hb := hecke121ExpR_boundary_bound d u; dsimp only at hb
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  have hEL_c_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    intro u hu
    have hc := hecke121ExpL_const_bound d u; dsimp only at hc
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  have hER_c_zero : ∀ u : ℤ, 2 * N + 3 * d.natAbs + 5 ≤ u.natAbs →
      ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
        (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    intro u hu
    have hc := hecke121ExpR_const_bound d u; dsimp only at hc
    exact coeff_negOnePow_mul_eq_zero (by rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)])
  -- Step 1: express both sides as finite sums over Icc (-2*M) (2*M + 1)
  rw [coeff_mul_heckeSlicePS_eq_Icc (coeff_heckeConeSum_expL_eq_zero d) _ N
        (-(2 * M : ℤ)) (2 * M + 1 : ℤ) (by omega) (by omega),
      coeff_mul_heckeSlicePS_eq_Icc (coeff_heckeConeSum_expR_eq_zero d) _ N
        (-(2 * M : ℤ)) (2 * M + 1 : ℤ) (by omega) (by omega)]
  -- Helper: boundary-only sum equality (works identically for d ≥ 0 and d < 0!)
  have hbound_eq :
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N =
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then halfFloor u else halfFloor u + 1)).toNat).coeff N := by
    -- Split any sum over Icc (-2*M) (2*M + 1) into even (2a) and odd (2a + 1) for a ∈ Icc (-M) M
    have hsplit : ∀ (F : ℤ → R),
        ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ), F u =
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), F (2 * a) +
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), F (2 * a + 1) := by
      intro F
      rw [← Finset.sum_add_distrib]
      have hbi : ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ), F u =
          ∑ p ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ ({0, 1} : Finset ℤ), F (2 * p.1 + p.2) := by
        refine Finset.sum_bij (fun u _ ↦ (halfFloor u, u - 2 * halfFloor u)) ?_ ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_Icc] at hu
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          unfold halfFloor; omega
        · intro u₁ _ u₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h1 h2; omega
        · intro p hp
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp
          refine ⟨2 * p.1 + p.2, ?_, ?_⟩
          · rw [Finset.mem_Icc]; rcases hp.2 with h0 | h1 <;> omega
          · rcases hp.2 with h0 | h1
            · ext <;> simp [h0, halfFloor_two_mul]
            · ext <;> simp [h1, halfFloor_two_mul_add_one]
        · intro u _; congr 1; ring
      rw [hbi, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp
    simp only [map_sum]
    rw [hsplit, hsplit]
    congr 1
    · -- Even terms: a ↦ d - a matches E_L(d, 2a, sB) = E_R(d, 2(d-a), sB')
      have hshift_even :
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (((2 * a).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a) (if 0 ≤ d then halfFloor (2 * a) else halfFloor (2 * a) + 1)).toNat).coeff N =
          ∑ a ∈ Finset.Icc (d - M) (d + M),
            (((2 * a).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a) (if 0 ≤ d then halfFloor (2 * a) else halfFloor (2 * a) + 1)).toNat).coeff N := by
        have hsub1 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
        have hsub2 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (d - M) (d + M) := Finset.Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hsub1 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a) (by omega)),
            ← Finset.sum_subset hsub2 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a) (by omega))]
      rw [hshift_even]
      refine Finset.sum_bij (fun a _ ↦ d - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ _ a₂ _ h; omega
      · intro b hb; refine ⟨d - b, ?_, by ring⟩; rw [Finset.mem_Icc] at hb ⊢; omega
      · intro a _
        rw [halfFloor_two_mul, halfFloor_two_mul]
        have hpow1 : (2 * a).negOnePow = 1 := Int.negOnePow_even (2 * a) ⟨a, by ring⟩
        have hpow2 : (2 * (d - a)).negOnePow = 1 := Int.negOnePow_even (2 * (d - a)) ⟨d - a, by ring⟩
        rw [hpow1, hpow2]
        have hexp : hecke121ExpL d (2 * a) (if 0 ≤ d then a else a + 1) =
            hecke121ExpR d (2 * (d - a)) (if 0 ≤ d then d - a else d - a + 1) := by
          split_ifs
          · have h1 := two_mul_hecke121ExpL d (2 * a) a
            have h2 := two_mul_hecke121ExpR d (2 * (d - a)) (d - a)
            linarith
          · have h1 := two_mul_hecke121ExpL d (2 * a) (a + 1)
            have h2 := two_mul_hecke121ExpR d (2 * (d - a)) (d - a + 1)
            linarith
        rw [hexp]
    · -- Odd terms: a ↦ d - 1 - a matches E_L(d, 2a + 1, sB) = E_R(d, 2(d - 1 - a) + 1, sB')
      have hshift_odd :
          ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (((2 * a + 1).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a + 1)
                (if 0 ≤ d then halfFloor (2 * a + 1) else halfFloor (2 * a + 1) + 1)).toNat).coeff N =
          ∑ a ∈ Finset.Icc (d - 1 - M) (d - 1 + M),
            (((2 * a + 1).negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
              (hecke121ExpR d (2 * a + 1)
                (if 0 ≤ d then halfFloor (2 * a + 1) else halfFloor (2 * a + 1) + 1)).toNat).coeff N := by
        have hsub1 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.Icc_subset_Icc (by omega) (by omega)
        have hsub2 : Finset.Icc (-(N + 2 * d.natAbs + 3 : ℤ)) (N + 2 * d.natAbs + 3 : ℤ) ⊆
            Finset.Icc (d - 1 - M) (d - 1 + M) := Finset.Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hsub1 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a + 1) (by omega)),
            ← Finset.sum_subset hsub2 (fun a _ hnot ↦ by
              rw [Finset.mem_Icc] at hnot; exact hER_b_zero (2 * a + 1) (by omega))]
      rw [hshift_odd]
      refine Finset.sum_bij (fun a _ ↦ d - 1 - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ _ a₂ _ h; omega
      · intro b hb; refine ⟨d - 1 - b, ?_, by ring⟩; rw [Finset.mem_Icc] at hb ⊢; omega
      · intro a _
        rw [halfFloor_two_mul_add_one, halfFloor_two_mul_add_one]
        have hpow1 : (2 * a + 1).negOnePow = -1 := Int.negOnePow_odd (2 * a + 1) ⟨a, rfl⟩
        have hpow2 : (2 * (d - 1 - a) + 1).negOnePow = -1 :=
          Int.negOnePow_odd (2 * (d - 1 - a) + 1) ⟨d - 1 - a, rfl⟩
        rw [hpow1, hpow2]
        have hexp : hecke121ExpL d (2 * a + 1) (if 0 ≤ d then a else a + 1) =
            hecke121ExpR d (2 * (d - 1 - a) + 1) (if 0 ≤ d then d - 1 - a else d - 1 - a + 1) := by
          split_ifs
          · have h1 := two_mul_hecke121ExpL d (2 * a + 1) a
            have h2 := two_mul_hecke121ExpR d (2 * (d - 1 - a) + 1) (d - 1 - a)
            linarith
          · have h1 := two_mul_hecke121ExpL d (2 * a + 1) (a + 1)
            have h2 := two_mul_hecke121ExpR d (2 * (d - 1 - a) + 1) (d - 1 - a + 1)
            linarith
        rw [hexp]
  -- Helper: constant-s sums vanish on BOTH sides!
  have hconstL_zero :
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    rw [map_sum]
    have hshift :
        ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N =
        ∑ u ∈ Finset.Icc (-1 - (2 * M + 2 : ℤ)) (2 * M + 2 : ℤ),
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpL d u (if 0 ≤ d then -1 else 0)).toNat).coeff N := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
      intro u _ hnot; rw [Finset.mem_Icc] at hnot; exact hEL_c_zero u (by omega)
    rw [hshift, ← map_sum,
      sum_Icc_negOnePow_X_pow_eq_zero_of_odd_involution
        (fun u ↦ hecke121ExpL d u (if 0 ≤ d then -1 else 0)) (-1) (2 * M + 2 : ℤ)
        (by decide) (by omega) (fun u ↦ by
          have h1 := two_mul_hecke121ExpL d (-1 - u) (if 0 ≤ d then -1 else 0)
          have h2 := two_mul_hecke121ExpL d u (if 0 ≤ d then -1 else 0)
          linarith),
      map_zero]
  have hconstR_zero :
      (∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N = 0 := by
    rw [map_sum]
    set c : ℤ := -1 - 2 * d
    set K : ℤ := 2 * M + 2 * (d.natAbs : ℤ) + 2
    have hshift :
        ∑ u ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M + 1 : ℤ),
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N =
        ∑ u ∈ Finset.Icc (c - K) K,
          ((u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^
            (hecke121ExpR d u (if 0 ≤ d then -1 else 0)).toNat).coeff N := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
      intro u _ hnot; rw [Finset.mem_Icc] at hnot; exact hER_c_zero u (by omega)
    rw [hshift, ← map_sum,
      sum_Icc_negOnePow_X_pow_eq_zero_of_odd_involution
        (fun u ↦ hecke121ExpR d u (if 0 ≤ d then -1 else 0)) c K
        (by omega) (by omega) (fun u ↦ by
          have h1 := two_mul_hecke121ExpR d (c - u) (if 0 ≤ d then -1 else 0)
          have h2 := two_mul_hecke121ExpR d u (if 0 ≤ d then -1 else 0)
          linarith),
      map_zero]
  -- Step 2: Telescope each cone sum and combine!
  by_cases hd : 0 ≤ d
  · have hp_eq : (p : ℤ) = 3 * d + 1 := by omega
    have hL_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpL d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u (halfFloor u)).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u (-1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_pos
        (fun s ↦ by have h1 := two_mul_hecke121ExpL d u (s - 1); have h2 := two_mul_hecke121ExpL d u s; linarith)
        (by have hc := hecke121ExpL_const_bound d u; dsimp only at hc; rw [ite_eq_left hd] at hc; exact hc.1)
        (by have hb := hecke121ExpL_boundary_bound d u; dsimp only at hb; rw [ite_eq_left hd] at hb; exact hb.1),
        mul_sub]
    have hR_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpR d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u (halfFloor u)).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u (-1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_pos
        (fun s ↦ by have h1 := two_mul_hecke121ExpR d u (s - 1); have h2 := two_mul_hecke121ExpR d u s; linarith)
        (by have hc := hecke121ExpR_const_bound d u; dsimp only at hc; rw [ite_eq_left hd] at hc; exact hc.1)
        (by have hb := hecke121ExpR_boundary_bound d u; dsimp only at hb; rw [ite_eq_left hd] at hb; exact hb.1),
        mul_sub]
    simp_rw [hL_tele, hR_tele, Finset.sum_sub_distrib, map_sub]
    simp only [ite_eq_left hd] at hbound_eq hconstL_zero hconstR_zero
    rw [hbound_eq, hconstL_zero, hconstR_zero]
  · have hp_eq : (p : ℤ) = -(3 * d + 1) := by omega
    have hL_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpL d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u 0).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpL d u (halfFloor u + 1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_neg
        (fun s ↦ by have h1 := two_mul_hecke121ExpL d u (s + 1); have h2 := two_mul_hecke121ExpL d u s; linarith)
        (by have hc := hecke121ExpL_const_bound d u; dsimp only at hc; rw [ite_eq_right hd] at hc; exact hc.1)
        (by have hb := hecke121ExpL_boundary_bound d u; dsimp only at hb; rw [ite_eq_right hd] at hb; exact hb.1),
        mul_sub]
    have hR_tele : ∀ u : ℤ,
        (1 - (X : R⟦X⟧) ^ p) * ((u.negOnePow : R⟦X⟧) * heckeConeSum R (hecke121ExpR d u) u) =
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u 0).toNat -
          (u.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ (hecke121ExpR d u (halfFloor u + 1)).toNat := by
      intro u
      rw [mul_left_comm, one_sub_pow_mul_heckeConeSum_neg
        (fun s ↦ by have h1 := two_mul_hecke121ExpR d u (s + 1); have h2 := two_mul_hecke121ExpR d u s; linarith)
        (by have hc := hecke121ExpR_const_bound d u; dsimp only at hc; rw [ite_eq_right hd] at hc; exact hc.1)
        (by have hb := hecke121ExpR_boundary_bound d u; dsimp only at hb; rw [ite_eq_right hd] at hb; exact hb.1),
        mul_sub]
    simp_rw [hL_tele, hR_tele, Finset.sum_sub_distrib, map_sub]
    simp only [ite_eq_right hd] at hbound_eq hconstL_zero hconstR_zero
    rw [hbound_eq, hconstL_zero, hconstR_zero]

end HeckeToAppellLerch

end LostNotebook
