/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.HeckeSlice

/-!
# Sixth-Order Appell–Lerch Representation of `ψ₆(q)` (`LN_p004_mt6_03`)

Formal proof of `LostNotebook.MockTheta.SixthOrder.LN_p004_mt6_03` via the `y = 1`
specialization of `hecke121_slice_eq`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

section AppellLerchPsi6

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


end AppellLerchPsi6

end LostNotebook.MockTheta.SixthOrder
