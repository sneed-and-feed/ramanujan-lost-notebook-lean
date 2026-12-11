/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.ModularEta39.Lattice

/-!
# Level-39 Eta-Quotient Identity (`LN_p236_id23`): Lattice Equality & Main Theorem

Proves `LP39 = R39` across all 2-adic residue classes and derives `ln_p236_id23_theta_int` and
the main theorem `ln_p236_id23` over any commutative ring `R`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.FortyIdentities.ModularEta

section Level39_LN_p236_id22_id23_Proof

/-- Case 1 (`n` odd): `LP39 n = R39 n` by the pointwise mod-40 indicator identity and 4 bijections. -/
private lemma LP39_eq_R39_of_odd {n : ℕ} (hn : n % 2 = 1) : LP39 n = R39 n := by
  unfold LP39 R39
  dsimp only
  set B : ℤ := 40 * (n : ℤ) + 40
  set S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by simp only [B]; omega
  have hL : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ)
        then s20 p.1 * s20 p.2 else 0) =
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (p.1 - p.2) % 40 = 0 then (1 : ℤ) else 0) +
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (p.1 + p.2) % 40 = 0 then (1 : ℤ) else 0) -
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (3 * p.1 + 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) -
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (3 * p.1 - 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ)
    · rw [ite_eq_left hp, s20_mul_eq_indicators_39_odd hp.1 hp.2.1 (by omega) (by rw [hp.2.2]; omega)]
      simp only [hp.1, hp.2.1, hp.2.2, true_and]
    · rw [ite_eq_right hp]
      have hnot : ∀ Q : Prop, ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧ Q) := fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right (hnot _), ite_eq_right (hnot _), ite_eq_right (hnot _),
        ite_eq_right (hnot _)]
      ring
  rw [hL]
  have hflip1 : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (p.1 + p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (p.1 - p.2) % 40 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    · intro p hp; refine ⟨(p.1, -p.2), ?_, by simp⟩
      simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm40 : (p.1 - -p.2) % 40 = 0 ↔ (p.1 + p.2) % 40 = 0 := by omega
      simp only [hm2, hm40, neg_mul_neg]
  have hflip2 : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (3 * p.1 - 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (3 * p.1 + 13 * p.2) % 40 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    · intro p hp; refine ⟨(p.1, -p.2), ?_, by simp⟩
      simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm40 : (3 * p.1 + 13 * (-p.2)) % 40 = 0 ↔ (3 * p.1 - 13 * p.2) % 40 = 0 := by omega
      simp only [hm2, hm40, neg_mul_neg]
  have hBijX : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (p.1 - p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ q ∈ S, if q.1 * q.1 + 39 * (q.2 * q.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ ((p.1 + 39 * p.2) / 40, (p.1 - p.2) / 40))
      (fun q ↦ (q.1 + 39 * q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨_, _, hsq, h40⟩
      set x := (p.1 + 39 * p.2) / 40; set y := (p.1 - p.2) / 40
      have hx : 40 * x = p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 40 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
      have hqsq : x * x + 39 * (y * y) = (n : ℤ) := by
        have h1600 : 1600 * (x * x + 39 * (y * y)) = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by
          calc 1600 * (x * x + 39 * (y * y))
              = (40 * x) * (40 * x) + 39 * ((40 * y) * (40 * y)) := by ring
            _ = (p.1 + 39 * p.2) * (p.1 + 39 * p.2) + 39 * ((p.1 - p.2) * (p.1 - p.2)) := by
                rw [hx, hy]
            _ = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by ring
        omega
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, hqsq⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      have hpar := sum_1_39_mod_2 q.1 q.2
      have hpsq : (q.1 + 39 * q.2) * (q.1 + 39 * q.2) + 39 * ((q.1 - q.2) * (q.1 - q.2)) =
          40 * (n : ℤ) := by nlinarith [hq.2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨_, _, _, h40⟩
      set x := (p.1 + 39 * p.2) / 40; set y := (p.1 - p.2) / 40
      have hx : 40 * x = p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 40 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
      ext <;> dsimp <;> omega
    · intro q _; ext <;> dsimp <;> omega
    · intro _ _; rfl
  have hBijR : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (3 * p.1 + 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ q ∈ S, if 3 * (q.1 * q.1) + 13 * (q.2 * q.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ ((3 * p.1 + 13 * p.2) / 40, (-p.1 + 9 * p.2) / 40))
      (fun q ↦ (9 * q.1 - 13 * q.2, q.1 + 3 * q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨_, _, hsq, h40⟩
      have hd2 : 40 ∣ (-p.1 + 9 * p.2) := by
        have : 3 * (-p.1 + 9 * p.2) = -(3 * p.1 + 13 * p.2) + 40 * p.2 := by ring
        omega
      set r := (3 * p.1 + 13 * p.2) / 40; set s := (-p.1 + 9 * p.2) / 40
      have hr : 40 * r = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 40 * s = -p.1 + 9 * p.2 := Int.mul_ediv_cancel' hd2
      have hqsq : 3 * (r * r) + 13 * (s * s) = (n : ℤ) := by
        have h1600 : 1600 * (3 * (r * r) + 13 * (s * s)) = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by
          calc 1600 * (3 * (r * r) + 13 * (s * s))
              = 3 * ((40 * r) * (40 * r)) + 13 * ((40 * s) * (40 * s)) := by ring
            _ = 3 * ((3 * p.1 + 13 * p.2) * (3 * p.1 + 13 * p.2)) +
                13 * ((-p.1 + 9 * p.2) * (-p.1 + 9 * p.2)) := by rw [hr, hs]
            _ = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by ring
        omega
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, hqsq⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      have hpar := sum_3_13_mod_2 q.1 q.2
      have hpsq : (9 * q.1 - 13 * q.2) * (9 * q.1 - 13 * q.2) +
          39 * ((q.1 + 3 * q.2) * (q.1 + 3 * q.2)) = 40 * (n : ℤ) := by nlinarith [hq.2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨_, _, _, h40⟩
      have hd2 : 40 ∣ (-p.1 + 9 * p.2) := by
        have : 3 * (-p.1 + 9 * p.2) = -(3 * p.1 + 13 * p.2) + 40 * p.2 := by ring
        omega
      set r := (3 * p.1 + 13 * p.2) / 40; set s := (-p.1 + 9 * p.2) / 40
      have hr : 40 * r = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 40 * s = -p.1 + 9 * p.2 := Int.mul_ediv_cancel' hd2
      ext <;> dsimp <;> omega
    · intro q _; ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [hflip1, hflip2, hBijX, hBijR]
  have hR1 : (∑ p ∈ S, if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ)
        then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
      -2 * ∑ p ∈ S, if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ)
    · have hpar := sum_3_13_mod_2 p.1 p.2
      have ho : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
      rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_odd _ ho]; norm_num
    · simp [h]
  have hR2 : (∑ p ∈ S, if p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ)
        then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
      -2 * ∑ p ∈ S, if p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ)
    · have hpar := sum_1_39_mod_2 p.1 p.2
      have ho : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
      rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_odd _ ho]; norm_num
    · simp [h]
  rw [hR1, hR2]
  ring

/-- Sign behavior of `s20(u)*s20(v)` under the `T`-scaling `(k*u', k*v') = (5a - 39b, a + 5b)`
for `k ∈ {8, 16, 32}`. -/
private lemma s20_mul_T_sign {a b u' v' k : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hu' : u' % 2 = 1) (hv' : v' % 2 = 1) (h5 : (a * a + 39 * (b * b)) % 5 = 0)
    (hk : k = 8 ∨ k = 16 ∨ k = 32)
    (hu : k * u' = 5 * a - 39 * b) (hv : k * v' = a + 5 * b) :
    s20 u' * s20 v' = if k = 32 then s20 a * s20 b else -(s20 a * s20 b) := by
  have h5' : (u' * u' + 39 * (v' * v')) % 5 = 0 := by
    have hsq : k * k * (u' * u' + 39 * (v' * v')) = 64 * (a * a + 39 * (b * b)) := by
      calc k * k * (u' * u' + 39 * (v' * v'))
          = (k * u') * (k * u') + 39 * ((k * v') * (k * v')) := by ring
        _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hu, hv]
        _ = 64 * (a * a + 39 * (b * b)) := by ring
    rcases hk with rfl | rfl | rfl <;> omega
  have hba := mod5_sub_or_add_of_sq_add_39_sq h5
  rw [s20_mul_factorized hu' hv' h5', s20_mul_factorized ha hb h5]
  clear h5 h5'
  have hdiff : k * (u' - v') = 4 * (k * v') - 64 * b := by linarith
  have hdiff5 : k * (u' - v') = 4 * (a - b) - 40 * b := by linarith
  rcases hk with rfl | rfl | rfl
  · have h4a : (a - b) % 4 ≠ 0 := by clear hu hba hdiff hdiff5; omega
    have h4u : (u' - v') % 4 = 0 := by
      have : u' - v' = 4 * v' - 8 * b := by linarith
      omega
    have h5eq : (u' - v') % 5 = 0 ↔ (a - b) % 5 = 0 := by
      clear ha hb hu' hv' hu hv hba hdiff h4a h4u; omega
    have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by
      have hb5 : u' % 5 = 0 ↔ b % 5 = 0 := by
        clear ha hb hu' hv' hv hba hdiff hdiff5 h4a h4u h5eq; omega
      have hab5 : b % 5 = 0 ↔ a % 5 = 0 := by
        rcases hba with h | h <;> (clear ha hb hu' hv' hu hv hdiff hdiff5 h4a h4u h5eq hb5; omega)
      exact hb5.trans hab5
    by_cases h0 : a % 5 = 0
    · simp [h0, ha5.mpr h0]
    · simp only [ite_eq_right h0, ite_eq_right (mt ha5.mp h0), ite_eq_right h4a, ite_eq_left h4u,
        h5eq, show ¬ ((8 : ℤ) = 32) by decide, ite_false]
      split_ifs <;> norm_num
  · have h4a : (a - b) % 4 ≠ 0 := by clear hu hba hdiff hdiff5; omega
    have h4u : (u' - v') % 4 = 0 := by
      have : u' - v' = 4 * v' - 4 * b := by linarith
      omega
    have h5eq : (u' - v') % 5 = 0 ↔ (a - b) % 5 = 0 := by
      clear ha hb hu' hv' hu hv hba hdiff h4a h4u; omega
    have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by
      have hb5 : u' % 5 = 0 ↔ b % 5 = 0 := by
        clear ha hb hu' hv' hv hba hdiff hdiff5 h4a h4u h5eq; omega
      have hab5 : b % 5 = 0 ↔ a % 5 = 0 := by
        rcases hba with h | h <;> (clear ha hb hu' hv' hu hv hdiff hdiff5 h4a h4u h5eq hb5; omega)
      exact hb5.trans hab5
    by_cases h0 : a % 5 = 0
    · simp [h0, ha5.mpr h0]
    · simp only [ite_eq_right h0, ite_eq_right (mt ha5.mp h0), ite_eq_right h4a, ite_eq_left h4u,
        h5eq, show ¬ ((16 : ℤ) = 32) by decide, ite_false]
      split_ifs <;> norm_num
  · have h4a : (a - b) % 4 ≠ 0 := by clear hu hba hdiff hdiff5; omega
    have h4u : (u' - v') % 4 ≠ 0 := by
      have : u' - v' = 4 * v' - 2 * b := by linarith
      clear ha hu' hv' hu hv hba hdiff hdiff5 h4a; omega
    have h5eq : (u' - v') % 5 = 0 ↔ (a - b) % 5 = 0 := by
      clear ha hb hu' hv' hu hv hba hdiff h4a h4u; omega
    have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by
      have hb5 : u' % 5 = 0 ↔ b % 5 = 0 := by
        clear ha hb hu' hv' hv hba hdiff hdiff5 h4a h4u h5eq; omega
      have hab5 : b % 5 = 0 ↔ a % 5 = 0 := by
        rcases hba with h | h <;> (clear ha hb hu' hv' hu hv hdiff hdiff5 h4a h4u h5eq hb5; omega)
      exact hb5.trans hab5
    by_cases h0 : a % 5 = 0
    · simp [h0, ha5.mpr h0]
    · simp only [ite_eq_right h0, ite_eq_right (mt ha5.mp h0), ite_eq_right h4a, ite_eq_right h4u,
        h5eq, ite_true]

/-- Case 2 (`n ≡ 2 mod 4`): `LP39 n = 0` via the sign-reversing involution `T / T⁻¹`. -/
private lemma LP39_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) : LP39 n = 0 := by
  unfold LP39
  set B : ℤ := 40 * (n : ℤ) + 40
  set S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by simp only [B]; omega
  have hmod16 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * (n : ℤ) →
      (a + 5 * b) % 16 = 8 ∨ (a - 5 * b) % 16 = 8 := by
    intro a b ha hb hsq
    have hprod : ((a + 5 * b) * (a - 5 * b)) % 32 = 16 := by
      have : (a + 5 * b) * (a - 5 * b) = (a * a + 39 * (b * b)) - 64 * (b * b) := by ring
      omega
    exact two_pow_of_mul_mod (r := 3) (by decide) (by omega) hprod
  refine sum_eq_zero_of_sign_reversing_bij S
    (fun p ↦ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ))
    (fun p ↦ s20 p.1 * s20 p.2)
    (fun p ↦ if (p.1 + 5 * p.2) % 8 = 0 then ((5 * p.1 - 39 * p.2) / 8, (p.1 + 5 * p.2) / 8)
             else ((5 * p.1 + 39 * p.2) / 8, (-p.1 + 5 * p.2) / 8)) ?_ ?_ ?_
  · intro p _ ⟨h1, h2, hsq⟩
    have hm16 := hmod16 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + 5 * b) % 16 = 8 →
        a * a + 39 * (b * b) = 40 * (n : ℤ) →
        ((5 * a - 39 * b) / 8) % 2 = 1 ∧ ((a + 5 * b) / 8) % 2 = 1 ∧
        ((5 * a - 39 * b) / 8) * ((5 * a - 39 * b) / 8) +
          39 * (((a + 5 * b) / 8) * ((a + 5 * b) / 8)) = 40 * (n : ℤ) := by
      intro a b ha hb h16 hsq'
      set u' := (5 * a - 39 * b) / 8; set v' := (a + 5 * b) / 8
      have hu : 8 * u' = 5 * a - 39 * b := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * v' = a + 5 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : u' * u' + 39 * (v' * v') = 40 * (n : ℤ) := by
        have h64 : 64 * (u' * u' + 39 * (v' * v')) = 64 * (a * a + 39 * (b * b)) := by
          calc 64 * (u' * u' + 39 * (v' * v'))
              = (8 * u') * (8 * u') + 39 * ((8 * v') * (8 * v')) := by ring
            _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hu, hv]
            _ = 64 * (a * a + 39 * (b * b)) := by ring
        omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h8 : (p.1 + 5 * p.2) % 8 = 0
    · rw [ite_eq_left h8]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h8]
      have h16' : (p.1 + 5 * (-p.2)) % 16 = 8 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h16' (by linarith)
      have he1 : 5 * p.1 - 39 * (-p.2) = 5 * p.1 + 39 * p.2 := by ring
      have he2 : (-p.1 + 5 * p.2) / 8 = -((p.1 + 5 * (-p.2)) / 8) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p _ ⟨h1, h2, hsq⟩
    have hm16 := hmod16 p.1 p.2 h1 h2 hsq
    by_cases h8 : (p.1 + 5 * p.2) % 8 = 0
    · rw [ite_eq_left h8]
      set u' := (5 * p.1 - 39 * p.2) / 8; set v' := (p.1 + 5 * p.2) / 8
      have hu : 8 * u' = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * v' = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h8' : (u' + 5 * v') % 8 ≠ 0 := by omega
      rw [ite_eq_right h8']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h8]
      set u' := (5 * p.1 + 39 * p.2) / 8; set v' := (-p.1 + 5 * p.2) / 8
      have hu : 8 * u' = 5 * p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * v' = -p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h8' : (u' + 5 * v') % 8 = 0 := by omega
      rw [ite_eq_left h8']
      ext <;> dsimp <;> omega
  · intro p _ ⟨h1, h2, hsq⟩
    have hm16 := hmod16 p.1 p.2 h1 h2 hsq
    by_cases h8 : (p.1 + 5 * p.2) % 8 = 0
    · rw [ite_eq_left h8]
      have hu : 8 * ((5 * p.1 - 39 * p.2) / 8) = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * ((p.1 + 5 * p.2) / 8) = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs := s20_mul_T_sign h1 h2 (by omega) (by omega) (by omega) (Or.inl rfl) hu hv
      simpa using hs
    · rw [ite_eq_right h8]
      have hu : 8 * ((5 * p.1 + 39 * p.2) / 8) = 5 * p.1 - 39 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 8) (b := 5 * p.1 + 39 * p.2) (by omega); omega
      have hv : 8 * (-((-p.1 + 5 * p.2) / 8)) = p.1 + 5 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 8) (b := -p.1 + 5 * p.2) (by omega); omega
      have hs := s20_mul_T_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) (Or.inl rfl) hu hv
      simp only [show ¬ ((8 : ℤ) = 32) by decide, ite_false, s20_neg] at hs
      exact hs

/-- Case 3 (`n = 4 * m`, `m` odd): `LP39 (4 * m) = -LP39 m` via `T / 2`. -/
private lemma LP39_four_mul_of_odd {m : ℕ} (hm : m % 2 = 1) : LP39 (4 * m) = -LP39 m := by
  unfold LP39
  set B4 : ℤ := 40 * ((4 * m : ℕ) : ℤ) + 40
  set B1 : ℤ := 40 * (m : ℤ) + 40
  have hB4 : 0 ≤ B4 := by simp only [B4]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  have hmod32 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * ((4 * m : ℕ) : ℤ) →
      (a + 5 * b) % 32 = 16 ∨ (a - 5 * b) % 32 = 16 := by
    intro a b ha hb hsq
    have hprod : ((a + 5 * b) * (a - 5 * b)) % 64 = 32 := by
      have : (a + 5 * b) * (a - 5 * b) = (a * a + 39 * (b * b)) - 64 * (b * b) := by ring
      push_cast at hsq; omega
    exact two_pow_of_mul_mod (r := 4) (by decide) (by omega) hprod
  have hmod8 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * (m : ℤ) →
      (a - b) % 8 = 0 ∨ (a + b) % 8 = 0 := by
    intro a b ha hb hsq
    have h16 := mod16_sq_add_39_sq a b
    have ha' : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hb' : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb' <;>
      rw [ha', hb'] at h16 <;> omega
  refine Finset.sum_nbij'
    (fun p ↦ if (p.1 + 5 * p.2) % 32 = 16 then ((5 * p.1 - 39 * p.2) / 16, (p.1 + 5 * p.2) / 16)
             else ((5 * p.1 + 39 * p.2) / 16, (-p.1 + 5 * p.2) / 16))
    (fun q ↦ if (q.1 - q.2) % 4 = 0 then ((5 * q.1 + 39 * q.2) / 4, (-q.1 + 5 * q.2) / 4)
             else ((5 * q.1 - 39 * q.2) / 4, (q.1 + 5 * q.2) / 4)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm32 := hmod32 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + 5 * b) % 32 = 16 →
        a * a + 39 * (b * b) = 40 * ((4 * m : ℕ) : ℤ) →
        ((5 * a - 39 * b) / 16) % 2 = 1 ∧ ((a + 5 * b) / 16) % 2 = 1 ∧
        ((5 * a - 39 * b) / 16) * ((5 * a - 39 * b) / 16) +
          39 * (((a + 5 * b) / 16) * ((a + 5 * b) / 16)) = 40 * (m : ℤ) := by
      intro a b ha hb h32 hsq'
      set U := (5 * a - 39 * b) / 16; set V := (a + 5 * b) / 16
      have hU : 16 * U = 5 * a - 39 * b := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * V = a + 5 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : U * U + 39 * (V * V) = 40 * (m : ℤ) := by
        have h256 : 256 * (U * U + 39 * (V * V)) = 64 * (a * a + 39 * (b * b)) := by
          calc 256 * (U * U + 39 * (V * V))
              = (16 * U) * (16 * U) + 39 * ((16 * V) * (16 * V)) := by ring
            _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hU, hV]
            _ = 64 * (a * a + 39 * (b * b)) := by ring
        push_cast at hsq'; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 16
    · rw [ite_eq_left h32]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 h32 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h32]
      have h32' : (p.1 + 5 * (-p.2)) % 32 = 16 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h32' (by linarith)
      have he1 : 5 * p.1 - 39 * (-p.2) = 5 * p.1 + 39 * p.2 := by ring
      have he2 : (-p.1 + 5 * p.2) / 16 = -((p.1 + 5 * (-p.2)) / 16) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hm8 := hmod8 q.1 q.2 h1 h2 hsq
    have hchk : ∀ A B : ℤ, A % 2 = 1 → B % 2 = 1 → (A - B) % 8 = 0 →
        A * A + 39 * (B * B) = 40 * (m : ℤ) →
        ((5 * A + 39 * B) / 4) % 2 = 1 ∧ ((-A + 5 * B) / 4) % 2 = 1 ∧
        ((5 * A + 39 * B) / 4) * ((5 * A + 39 * B) / 4) +
          39 * (((-A + 5 * B) / 4) * ((-A + 5 * B) / 4)) = 40 * ((4 * m : ℕ) : ℤ) := by
      intro A B hA hB h8 hsq'
      set u := (5 * A + 39 * B) / 4; set v := (-A + 5 * B) / 4
      have hu : 4 * u = 5 * A + 39 * B := Int.mul_ediv_cancel' (by omega)
      have hv : 4 * v = -A + 5 * B := Int.mul_ediv_cancel' (by omega)
      have hnsq : u * u + 39 * (v * v) = 40 * ((4 * m : ℕ) : ℤ) := by
        have h16 : 16 * (u * u + 39 * (v * v)) = 64 * (A * A + 39 * (B * B)) := by
          calc 16 * (u * u + 39 * (v * v))
              = (4 * u) * (4 * u) + 39 * ((4 * v) * (4 * v)) := by ring
            _ = (5 * A + 39 * B) * (5 * A + 39 * B) + 39 * ((-A + 5 * B) * (-A + 5 * B)) := by rw [hu, hv]
            _ = 64 * (A * A + 39 * (B * B)) := by ring
        push_cast; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h4 : (q.1 - q.2) % 4 = 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 q.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h4]
      have h8' : (q.1 - (-q.2)) % 8 = 0 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 (-q.2) h1 (by omega) h8' (by linarith)
      have he1 : 5 * q.1 + 39 * (-q.2) = 5 * q.1 - 39 * q.2 := by ring
      have he2 : (q.1 + 5 * q.2) / 4 = -((-q.1 + 5 * (-q.2)) / 4) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm32 := hmod32 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 16
    · rw [ite_eq_left h32]
      set U := (5 * p.1 - 39 * p.2) / 16; set V := (p.1 + 5 * p.2) / 16
      have hU : 16 * U = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * V = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (U - V) % 4 = 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h32]
      set U := (5 * p.1 + 39 * p.2) / 16; set V := (-p.1 + 5 * p.2) / 16
      have hU : 16 * U = 5 * p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * V = -p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (U - V) % 4 ≠ 0 := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hm8 := hmod8 q.1 q.2 h1 h2 hsq
    by_cases h4 : (q.1 - q.2) % 4 = 0
    · rw [ite_eq_left h4]
      set u := (5 * q.1 + 39 * q.2) / 4; set v := (-q.1 + 5 * q.2) / 4
      have hu : 4 * u = 5 * q.1 + 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 4 * v = -q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 = 16 := by omega
      rw [ite_eq_left h32']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      set u := (5 * q.1 - 39 * q.2) / 4; set v := (q.1 + 5 * q.2) / 4
      have hu : 4 * u = 5 * q.1 - 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 4 * v = q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 ≠ 16 := by omega
      rw [ite_eq_right h32']
      ext <;> dsimp <;> omega
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm32 := hmod32 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 16
    · rw [ite_eq_left h32]
      have hU : 16 * ((5 * p.1 - 39 * p.2) / 16) = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * ((p.1 + 5 * p.2) / 16) = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs := s20_mul_T_sign h1 h2 (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) hU hV
      simp only [show ¬ ((16 : ℤ) = 32) by decide, ite_false] at hs
      dsimp; linarith
    · rw [ite_eq_right h32]
      have hU : 16 * ((5 * p.1 + 39 * p.2) / 16) = 5 * p.1 - 39 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 16) (b := 5 * p.1 + 39 * p.2) (by omega); omega
      have hV : 16 * (-((-p.1 + 5 * p.2) / 16)) = p.1 + 5 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 16) (b := -p.1 + 5 * p.2) (by omega); omega
      have hs := s20_mul_T_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) (Or.inr (Or.inl rfl)) hU hV
      simp only [show ¬ ((16 : ℤ) = 32) by decide, ite_false, s20_neg] at hs
      dsimp; linarith

/-- Sign behavior of `s20(u)*s20(v)` under the `M`-involution `(32*u', 32*v') = (7a + 195b, 5a - 7b)`. -/
private lemma s20_mul_M_sign {a b u' v' : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hu' : u' % 2 = 1) (hv' : v' % 2 = 1) (h5 : (a * a + 39 * (b * b)) % 5 = 0)
    (hu : 32 * u' = 7 * a + 195 * b) (hv : 32 * v' = 5 * a - 7 * b) :
    s20 u' * s20 v' = -(s20 a * s20 b) := by
  have h5' : (u' * u' + 39 * (v' * v')) % 5 = 0 := by
    have h1024 : 1024 * (u' * u' + 39 * (v' * v')) = 1024 * (a * a + 39 * (b * b)) := by
      calc 1024 * (u' * u' + 39 * (v' * v'))
          = (32 * u') * (32 * u') + 39 * ((32 * v') * (32 * v')) := by ring
        _ = (7 * a + 195 * b) * (7 * a + 195 * b) + 39 * ((5 * a - 7 * b) * (5 * a - 7 * b)) := by
            rw [hu, hv]
        _ = 1024 * (a * a + 39 * (b * b)) := by ring
    omega
  have hba := mod5_sub_or_add_of_sq_add_39_sq h5
  rw [s20_mul_factorized hu' hv' h5', s20_mul_factorized ha hb h5]
  clear h5 h5'
  have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by clear ha hb hu' hv' hv hba; omega
  have h4a : (a - b) % 4 ≠ 0 := by clear hu' hv' hu hba ha5; omega
  have h4u : (u' - v') % 4 ≠ 0 := by
    have hrel : 5 * u' - 7 * v' = 32 * b := by linarith
    clear ha hb hu hv hba ha5 h4a; omega
  by_cases h0 : a % 5 = 0
  · simp [h0, ha5.mpr h0]
  · have h5u : (u' - v') % 5 = 0 ↔ (a + b) % 5 = 0 := by
      have hrel : 32 * (u' - v') = 2 * (a + b) + 200 * b := by linarith
      clear ha hb hu' hv' hu hv hba ha5 h4a h4u h0; omega
    have h5flip : (u' - v') % 5 = 0 ↔ (a - b) % 5 ≠ 0 := by
      rw [h5u]
      rcases hba with h | h <;> (clear ha hb hu' hv' hu hv ha5 h4a h4u h5u; omega)
    by_cases h5ab : (a - b) % 5 = 0
    · have h5u' : (u' - v') % 5 ≠ 0 := fun h ↦ h5flip.mp h h5ab
      simp [h0, mt ha5.mp h0, h4a, h4u, h5ab, h5u']
    · have h5u' : (u' - v') % 5 = 0 := h5flip.mpr h5ab
      simp [h0, mt ha5.mp h0, h4a, h4u, h5ab, h5u']

/-- Case 4 (`n ≡ 8 mod 16`): `LP39 n = 0` via the single sign-reversing involution `M`. -/
private lemma LP39_mod_16_eq_8 {n : ℕ} (hn : n % 16 = 8) : LP39 n = 0 := by
  unfold LP39
  set B : ℤ := 40 * (n : ℤ) + 40
  set S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by simp only [B]; omega
  have hmod64 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * (n : ℤ) →
      (5 * a - 7 * b) % 64 = 32 ∨ (5 * a + 7 * b) % 64 = 32 := by
    intro a b ha hb hsq
    have hprod : ((5 * a - 7 * b) * (5 * a + 7 * b)) % 128 = 64 := by
      have : (5 * a - 7 * b) * (5 * a + 7 * b) = 25 * (a * a + 39 * (b * b)) - 1024 * (b * b) := by ring
      omega
    exact two_pow_of_mul_mod (r := 5) (by decide) (by omega) hprod
  refine sum_eq_zero_of_sign_reversing_bij S
    (fun p ↦ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ))
    (fun p ↦ s20 p.1 * s20 p.2)
    (fun p ↦ if (5 * p.1 - 7 * p.2) % 32 = 0
             then ((7 * p.1 + 195 * p.2) / 32, (5 * p.1 - 7 * p.2) / 32)
             else ((7 * p.1 - 195 * p.2) / 32, (-5 * p.1 - 7 * p.2) / 32)) ?_ ?_ ?_
  · intro p _ ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (5 * a - 7 * b) % 64 = 32 →
        a * a + 39 * (b * b) = 40 * (n : ℤ) →
        ((7 * a + 195 * b) / 32) % 2 = 1 ∧ ((5 * a - 7 * b) / 32) % 2 = 1 ∧
        ((7 * a + 195 * b) / 32) * ((7 * a + 195 * b) / 32) +
          39 * (((5 * a - 7 * b) / 32) * ((5 * a - 7 * b) / 32)) = 40 * (n : ℤ) := by
      intro a b ha hb h64 hsq'
      set u' := (7 * a + 195 * b) / 32; set v' := (5 * a - 7 * b) / 32
      have hdiv : 5 * (7 * a + 195 * b) - 7 * (5 * a - 7 * b) = 1024 * b := by ring
      have hu : 32 * u' = 7 * a + 195 * b := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * v' = 5 * a - 7 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : u' * u' + 39 * (v' * v') = 40 * (n : ℤ) := by
        have h1024 : 1024 * (u' * u' + 39 * (v' * v')) = 1024 * (a * a + 39 * (b * b)) := by
          calc 1024 * (u' * u' + 39 * (v' * v'))
              = (32 * u') * (32 * u') + 39 * ((32 * v') * (32 * v')) := by ring
            _ = (7 * a + 195 * b) * (7 * a + 195 * b) + 39 * ((5 * a - 7 * b) * (5 * a - 7 * b)) := by
                rw [hu, hv]
            _ = 1024 * (a * a + 39 * (b * b)) := by ring
        omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h32 : (5 * p.1 - 7 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h32]
      have h64' : (5 * p.1 - 7 * (-p.2)) % 64 = 32 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h64' (by linarith)
      have he1 : 7 * p.1 + 195 * (-p.2) = 7 * p.1 - 195 * p.2 := by ring
      have he2 : (-5 * p.1 - 7 * p.2) / 32 = -((5 * p.1 - 7 * (-p.2)) / 32) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p _ ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (5 * p.1 - 7 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      set u' := (7 * p.1 + 195 * p.2) / 32; set v' := (5 * p.1 - 7 * p.2) / 32
      have hdiv : 5 * (7 * p.1 + 195 * p.2) - 7 * (5 * p.1 - 7 * p.2) = 1024 * p.2 := by ring
      have hu : 32 * u' = 7 * p.1 + 195 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * v' = 5 * p.1 - 7 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (5 * u' - 7 * v') % 32 = 0 := by omega
      rw [ite_eq_left h32']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h32]
      set u' := (7 * p.1 - 195 * p.2) / 32; set v' := (-5 * p.1 - 7 * p.2) / 32
      have hdiv : 5 * (7 * p.1 - 195 * p.2) + 7 * (-5 * p.1 - 7 * p.2) = -1024 * p.2 := by ring
      have hu : 32 * u' = 7 * p.1 - 195 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * v' = -5 * p.1 - 7 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (5 * u' - 7 * v') % 32 ≠ 0 := by omega
      rw [ite_eq_right h32']
      ext <;> dsimp <;> omega
  · intro p _ ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (5 * p.1 - 7 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      have hdiv : 5 * (7 * p.1 + 195 * p.2) - 7 * (5 * p.1 - 7 * p.2) = 1024 * p.2 := by ring
      have hu : 32 * ((7 * p.1 + 195 * p.2) / 32) = 7 * p.1 + 195 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * ((5 * p.1 - 7 * p.2) / 32) = 5 * p.1 - 7 * p.2 := Int.mul_ediv_cancel' (by omega)
      exact s20_mul_M_sign h1 h2 (by omega) (by omega) (by omega) hu hv
    · rw [ite_eq_right h32]
      have hdiv : 5 * (7 * p.1 - 195 * p.2) + 7 * (-5 * p.1 - 7 * p.2) = -1024 * p.2 := by ring
      have hu : 32 * ((7 * p.1 - 195 * p.2) / 32) = 7 * p.1 + 195 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := 7 * p.1 - 195 * p.2) (by omega); omega
      have hv : 32 * (-((-5 * p.1 - 7 * p.2) / 32)) = 5 * p.1 - 7 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := -5 * p.1 - 7 * p.2) (by omega); omega
      have hs := s20_mul_M_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) hu hv
      rwa [s20_neg, s20_neg] at hs

/-- Case 5 (`n = 16 * k`): `LP39 (16 * k) = LP39 k` via `T / 4`. -/
private lemma LP39_sixteen_mul (k : ℕ) : LP39 (16 * k) = LP39 k := by
  unfold LP39
  set B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
  set B1 : ℤ := 40 * (k : ℤ) + 40
  have hB16 : 0 ≤ B16 := by simp only [B16]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hmod64 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * ((16 * k : ℕ) : ℤ) →
      (a + 5 * b) % 64 = 32 ∨ (a - 5 * b) % 64 = 32 := by
    intro a b ha hb hsq
    have hprod : ((a + 5 * b) * (a - 5 * b)) % 128 = 64 := by
      have : (a + 5 * b) * (a - 5 * b) = (a * a + 39 * (b * b)) - 64 * (b * b) := by ring
      have hb8 := sq_mod_8_of_odd hb
      push_cast at hsq; omega
    exact two_pow_of_mul_mod (r := 5) (by decide) (by omega) hprod
  refine Finset.sum_nbij'
    (fun p ↦ if (p.1 + 5 * p.2) % 32 = 0 then ((5 * p.1 - 39 * p.2) / 32, (p.1 + 5 * p.2) / 32)
             else ((5 * p.1 + 39 * p.2) / 32, (-p.1 + 5 * p.2) / 32))
    (fun q ↦ if (q.1 - q.2) % 4 ≠ 0 then ((5 * q.1 + 39 * q.2) / 2, (-q.1 + 5 * q.2) / 2)
             else ((5 * q.1 - 39 * q.2) / 2, (q.1 + 5 * q.2) / 2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + 5 * b) % 64 = 32 →
        a * a + 39 * (b * b) = 40 * ((16 * k : ℕ) : ℤ) →
        ((5 * a - 39 * b) / 32) % 2 = 1 ∧ ((a + 5 * b) / 32) % 2 = 1 ∧
        ((5 * a - 39 * b) / 32) * ((5 * a - 39 * b) / 32) +
          39 * (((a + 5 * b) / 32) * ((a + 5 * b) / 32)) = 40 * (k : ℤ) := by
      intro a b ha hb h64 hsq'
      set U := (5 * a - 39 * b) / 32; set V := (a + 5 * b) / 32
      have hU : 32 * U = 5 * a - 39 * b := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * V = a + 5 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : U * U + 39 * (V * V) = 40 * (k : ℤ) := by
        have h1024 : 1024 * (U * U + 39 * (V * V)) = 64 * (a * a + 39 * (b * b)) := by
          calc 1024 * (U * U + 39 * (V * V))
              = (32 * U) * (32 * U) + 39 * ((32 * V) * (32 * V)) := by ring
            _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hU, hV]
            _ = 64 * (a * a + 39 * (b * b)) := by ring
        push_cast at hsq'; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h32]
      have h64' : (p.1 + 5 * (-p.2)) % 64 = 32 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h64' (by linarith)
      have he1 : 5 * p.1 - 39 * (-p.2) = 5 * p.1 + 39 * p.2 := by ring
      have he2 : (-p.1 + 5 * p.2) / 32 = -((p.1 + 5 * (-p.2)) / 32) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hchk : ∀ A B : ℤ, A % 2 = 1 → B % 2 = 1 → (A - B) % 4 ≠ 0 →
        A * A + 39 * (B * B) = 40 * (k : ℤ) →
        ((5 * A + 39 * B) / 2) % 2 = 1 ∧ ((-A + 5 * B) / 2) % 2 = 1 ∧
        ((5 * A + 39 * B) / 2) * ((5 * A + 39 * B) / 2) +
          39 * (((-A + 5 * B) / 2) * ((-A + 5 * B) / 2)) = 40 * ((16 * k : ℕ) : ℤ) := by
      intro A B hA hB h4 hsq'
      set u := (5 * A + 39 * B) / 2; set v := (-A + 5 * B) / 2
      have hu : 2 * u = 5 * A + 39 * B := Int.mul_ediv_cancel' (by omega)
      have hv : 2 * v = -A + 5 * B := Int.mul_ediv_cancel' (by omega)
      have hnsq : u * u + 39 * (v * v) = 40 * ((16 * k : ℕ) : ℤ) := by
        have h4m : 4 * (u * u + 39 * (v * v)) = 64 * (A * A + 39 * (B * B)) := by
          calc 4 * (u * u + 39 * (v * v))
              = (2 * u) * (2 * u) + 39 * ((2 * v) * (2 * v)) := by ring
            _ = (5 * A + 39 * B) * (5 * A + 39 * B) + 39 * ((-A + 5 * B) * (-A + 5 * B)) := by rw [hu, hv]
            _ = 64 * (A * A + 39 * (B * B)) := by ring
        push_cast; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h4 : (q.1 - q.2) % 4 ≠ 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 q.2 h1 h2 h4 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h4]
      have h4' : (q.1 - (-q.2)) % 4 ≠ 0 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 (-q.2) h1 (by omega) h4' (by linarith)
      have he1 : 5 * q.1 + 39 * (-q.2) = 5 * q.1 - 39 * q.2 := by ring
      have he2 : (q.1 + 5 * q.2) / 2 = -((-q.1 + 5 * (-q.2)) / 2) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      set U := (5 * p.1 - 39 * p.2) / 32; set V := (p.1 + 5 * p.2) / 32
      have hU : 32 * U = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * V = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (U - V) % 4 ≠ 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h32]
      set U := (5 * p.1 + 39 * p.2) / 32; set V := (-p.1 + 5 * p.2) / 32
      have hU : 32 * U = 5 * p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * V = -p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : ¬ ((U - V) % 4 ≠ 0) := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨h1, h2, _⟩
    by_cases h4 : (q.1 - q.2) % 4 ≠ 0
    · rw [ite_eq_left h4]
      set u := (5 * q.1 + 39 * q.2) / 2; set v := (-q.1 + 5 * q.2) / 2
      have hu : 2 * u = 5 * q.1 + 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 2 * v = -q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 = 0 := by omega
      rw [ite_eq_left h32']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      set u := (5 * q.1 - 39 * q.2) / 2; set v := (q.1 + 5 * q.2) / 2
      have hu : 2 * u = 5 * q.1 - 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 2 * v = q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 ≠ 0 := by omega
      rw [ite_eq_right h32']
      ext <;> dsimp <;> omega
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      have hU : 32 * ((5 * p.1 - 39 * p.2) / 32) = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * ((p.1 + 5 * p.2) / 32) = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs := s20_mul_T_sign h1 h2 (by omega) (by omega) (by omega) (Or.inr (Or.inr rfl)) hU hV
      simp only [ite_true] at hs
      exact hs.symm
    · rw [ite_eq_right h32]
      have hU : 32 * ((5 * p.1 + 39 * p.2) / 32) = 5 * p.1 - 39 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := 5 * p.1 + 39 * p.2) (by omega); omega
      have hV : 32 * (-((-p.1 + 5 * p.2) / 32)) = p.1 + 5 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := -p.1 + 5 * p.2) (by omega); omega
      have hs := s20_mul_T_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) (Or.inr (Or.inr rfl)) hU hV
      simp only [ite_true, s20_neg] at hs
      exact hs.symm

/-- Master Level-39 lattice identity 1: `LP39 n = R39 n` for ALL `n : ℕ`. -/
private lemma LP39_eq_R39 : ∀ n : ℕ, LP39 n = R39 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hL0 : LP39 0 = 0 := by
        unfold LP39
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun ⟨h1, _, hsq⟩ ↦ ?_
        have hpos := sq_pos_of_odd h1
        have hnonneg : 0 ≤ p.2 * p.2 := mul_self_nonneg p.2
        simp only [Nat.cast_zero, mul_zero] at hsq
        omega
      have hR0 : R39 0 = 0 := by
        have h := R39_four_mul 0
        rw [mul_zero] at h
        omega
      rw [hL0, hR0]
    · by_cases h1 : n % 2 = 1
      · exact LP39_eq_R39_of_odd h1
      · by_cases h2 : n % 4 = 2
        · rw [LP39_mod_four_eq_two h2, R39_mod_four_eq_two h2]
        · by_cases h4 : n % 8 = 4
          · set m := n / 4
            have hnm : n = 4 * m := by omega
            rw [hnm, LP39_four_mul_of_odd (by omega), R39_four_mul m, ih m (by omega)]
          · by_cases h8 : n % 16 = 8
            · rw [LP39_mod_16_eq_8 h8]
              set m := n / 4
              have hnm : n = 4 * m := by omega
              rw [hnm, R39_four_mul m, R39_mod_four_eq_two (by omega), neg_zero]
            · set k := n / 16
              have hnk : n = 16 * k := by omega
              have h16 : 16 * k = 4 * (4 * k) := by ring
              rw [hnk, LP39_sixteen_mul k, h16, R39_four_mul (4 * k), R39_four_mul k, neg_neg,
                ih k (by omega)]

/-- Coefficient formula for `φ(-q) = ∑_{r ∈ ℤ} (-1)^r q^{r²}`. -/
private lemma coeff_negSubst_ramanujanPhi_eq_sum {d : ℕ} {B : ℤ} (hB : (d : ℤ) ≤ B) :
    (negSubst ℤ (ramanujanPhi ℤ)).coeff d =
      ∑ r ∈ Finset.Icc (-B) B, if r * r = (d : ℤ) then (r.negOnePow : ℤ) else 0 := by
  rw [coeff_negSubst, coeff_ramanujanPhi_eq_sum hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r * r = (d : ℤ)
  · rw [ite_eq_left hr, ite_eq_left hr, mul_one]
    rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hd : Even d := by
        have h2 : (d : ℤ) = 2 * (2 * t * t) := by linarith
        refine ⟨(2 * t * t).toNat, ?_⟩
        have hnn : 0 ≤ 2 * t * t := by nlinarith
        omega
      rw [hd.neg_one_pow, show t + t = 2 * t by ring, Int.negOnePow_even _ ⟨t, by ring⟩]
      rfl
    · have hd : Odd d := by
        have h2 : (d : ℤ) = 2 * (2 * t * t + 2 * t) + 1 := by linarith
        refine ⟨(2 * t * t + 2 * t).toNat, ?_⟩
        have hnn : 0 ≤ 2 * t * t + 2 * t := by
          have : 0 ≤ (2 * t + 1) * (2 * t + 1) := mul_self_nonneg _
          omega
        omega
      rw [hd.neg_one_pow, Int.negOnePow_odd _ ⟨t, rfl⟩]
      rfl
  · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]

/-- Double-sum coefficient formula for `φ(-q^a) * φ(-q^b)`. -/
private lemma coeff_negPhi_expand_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) {B : ℤ}
    (hB : (n : ℤ) ≤ B) :
    ((negSubst ℤ (ramanujanPhi ℤ)).expand a ha *
      (negSubst ℤ (ramanujanPhi ℤ)).expand b hb).coeff n =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if (a : ℤ) * (p.1 * p.1) + (b : ℤ) * (p.2 * p.2) = (n : ℤ)
        then ((p.1 + p.2).negOnePow : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul]
  have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal n,
      ((negSubst ℤ (ramanujanPhi ℤ)).expand a ha).coeff kl.1 *
        ((negSubst ℤ (ramanujanPhi ℤ)).expand b hb).coeff kl.2 =
      if a ∣ kl.1 ∧ b ∣ kl.2 then
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if p.1 * p.1 = ((kl.1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((kl.2 / b : ℕ) : ℤ)
          then ((p.1 + p.2).negOnePow : ℤ) else 0
      else 0 := by
    intro kl hkl
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
    by_cases hdiv : a ∣ kl.1 ∧ b ∣ kl.2
    · rw [ite_eq_left hdiv]
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hdiv
      have hdi : kl.1 / a = i := by rw [hi, Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)]
      have hdj : kl.2 / b = j := by rw [hj, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hb)]
      have hiB : (i : ℤ) ≤ B := by
        have : i ≤ a * i := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero ha)
        omega
      have hjB : (j : ℤ) ≤ B := by
        have : j ≤ b * j := Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hb)
        omega
      rw [hi, hj, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← hi, ← hj, hdi, hdj,
        coeff_negSubst_ramanujanPhi_eq_sum hiB, coeff_negSubst_ramanujanPhi_eq_sum hjB,
        Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hp : x * x = (i : ℤ) ∧ y * y = (j : ℤ)
      · rw [ite_eq_left hp.1, ite_eq_left hp.2, ite_eq_left hp, Int.negOnePow_add, Units.val_mul]
      · rw [ite_eq_right hp]
        by_cases h1 : x * x = (i : ℤ)
        · have h2 : y * y ≠ (j : ℤ) := fun h2 ↦ hp ⟨h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    · rw [ite_eq_right hdiv]
      by_cases ha' : a ∣ kl.1
      · have hb' : ¬ b ∣ kl.2 := fun hb' ↦ hdiv ⟨ha', hb'⟩
        rw [PowerSeries.coeff_expand_of_not_dvd b hb _ hb', mul_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd a ha _ ha', zero_mul]
  rw [Finset.sum_congr rfl hstep]
  have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal n,
        if a ∣ kl.1 ∧ b ∣ kl.2 then
          ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
            if p.1 * p.1 = ((kl.1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((kl.2 / b : ℕ) : ℤ)
            then ((p.1 + p.2).negOnePow : ℤ) else 0
        else 0) =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        ∑ kl ∈ HasAntidiagonal.antidiagonal n,
          if (a ∣ kl.1 ∧ b ∣ kl.2) ∧
             (p.1 * p.1 = ((kl.1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((kl.2 / b : ℕ) : ℤ))
          then ((p.1 + p.2).negOnePow : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    split_ifs with hdiv
    · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [hdiv]
    · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [hdiv]
  rw [hcomm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : (a : ℤ) * (p.1 * p.1) + (b : ℤ) * (p.2 * p.2) = (n : ℤ)
  · rw [ite_eq_left hp]
    set d1 : ℕ := (p.1 * p.1).toNat
    set d2 : ℕ := (p.2 * p.2).toNat
    have hd1 : (d1 : ℤ) = p.1 * p.1 := Int.toNat_of_nonneg (mul_self_nonneg p.1)
    have hd2 : (d2 : ℤ) = p.2 * p.2 := Int.toNat_of_nonneg (mul_self_nonneg p.2)
    have hdm : a * d1 + b * d2 = n := by
      rw [← hd1, ← hd2] at hp
      exact_mod_cast hp
    rw [Finset.sum_eq_single (a * d1, b * d2)]
    · have hcond : (a ∣ a * d1 ∧ b ∣ b * d2) ∧
          (p.1 * p.1 = ((a * d1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((b * d2 / b : ℕ) : ℤ)) := by
        refine ⟨⟨⟨d1, rfl⟩, ⟨d2, rfl⟩⟩, ?_, ?_⟩
        · rw [Nat.mul_div_cancel_left d1 (Nat.pos_of_ne_zero ha), hd1]
        · rw [Nat.mul_div_cancel_left d2 (Nat.pos_of_ne_zero hb), hd2]
      rw [ite_eq_left hcond]
    · intro kl _ hne
      apply ite_eq_right
      rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, h1, h2⟩
      rw [hi, Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)] at h1
      rw [hj, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hb)] at h2
      have hi' : i = d1 := by omega
      have hj' : j = d2 := by omega
      exact hne (Prod.ext (by rw [hi, hi']) (by rw [hj, hj']))
    · intro hnot
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    apply ite_eq_right
    rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, h1, h2⟩
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [hi, Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)] at h1
    rw [hj, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hb)] at h2
    have heq : (a : ℤ) * (p.1 * p.1) + (b : ℤ) * (p.2 * p.2) = (n : ℤ) := by
      rw [h1, h2]; exact_mod_cast (by omega : a * i + b * j = n)
    exact hp heq

/-- Double-sum coefficient formula for the RHS of `LN_p236_id23`: `2 * coeff n RHS = R39 n`. -/
private lemma two_mul_coeff_rhs_id23 (n : ℕ) :
    2 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) *
          (negSubst ℤ (ramanujanPhi ℤ)).expand 13 (by decide) -
        negSubst ℤ (ramanujanPhi ℤ) *
          (negSubst ℤ (ramanujanPhi ℤ)).expand 39 (by decide)).coeff n = R39 n := by
  have hexp1 : (negSubst ℤ (ramanujanPhi ℤ)).expand 1 (by decide) = negSubst ℤ (ramanujanPhi ℤ) := by
    ext k; simp
  set B : ℤ := 40 * (n : ℤ) + 40
  have hB : (n : ℤ) ≤ B := by simp only [B]; omega
  have h1 := coeff_negPhi_expand_mul (a := 3) (b := 13) (by decide) (by decide) n hB
  have h2 := coeff_negPhi_expand_mul (a := 1) (b := 39) (by decide) (by decide) n hB
  rw [hexp1] at h2
  rw [map_sub, mul_sub, h1, h2, Finset.mul_sum, Finset.mul_sum]
  unfold R39
  dsimp only
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Nat.cast_ofNat]
    split_ifs with h <;> simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    split_ifs with h <;> simp

/-- Double-sum coefficient formula for the LHS of `LN_p236_id23`: `2 * coeff n LHS = LP39 n`. -/
private lemma two_mul_coeff_lhs_id23 (n : ℕ) :
    let P39 : ℤ⟦X⟧ :=
      jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 39 (by decide) +
        X ^ 8 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 39 (by decide))
    2 * (2 * X * P39).coeff n = LP39 n := by
  intro P39
  have h2X : 2 * (2 * X * P39).coeff n = 4 * (X * P39).coeff n := by
    rw [mul_assoc, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    ring
  rw [h2X]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, mul_zero]
    symm
    unfold LP39
    refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun ⟨h1, _, hsq⟩ ↦ ?_
    have hpos := sq_pos_of_odd h1
    have hnonneg : 0 ≤ p.2 * p.2 := mul_self_nonneg p.2
    simp only [Nat.cast_zero, mul_zero] at hsq
    omega
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [P39, map_add, mul_add]
    unfold LP39
    set B : ℤ := 40 * ((m + 1 : ℕ) : ℤ) + 40
    have hB_ge : 40 * (m : ℤ) + 40 ≤ B := by simp only [B]; push_cast; omega
    have hGG : 4 * (jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 39 (by decide)).coeff m =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
              p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
          then s20 p.1 * s20 p.2 else 0 := by
      rw [PowerSeries.coeff_mul, Finset.mul_sum]
      have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal m,
          4 * ((jtpPowSeries ℤ 5 2).coeff kl.1 *
            ((jtpPowSeries ℤ 5 2).expand 39 (by decide)).coeff kl.2) =
          if 39 ∣ kl.2 then
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              if ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                 ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 1)
              then s20 p.1 * s20 p.2 else 0
          else 0 := by
        intro kl hkl
        have hsum : kl.1 + kl.2 = m := HasAntidiagonal.mem_antidiagonal.mp hkl
        by_cases h39 : 39 ∣ kl.2
        · rw [ite_eq_left h39]
          obtain ⟨j, hj⟩ := h39
          have hdiv : kl.2 / 39 = j := by omega
          rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv]
          have h1 := two_mul_coeff_jtpPowSeries_5_2 (d := kl.1) (B := B) (by omega)
          have h2 := two_mul_coeff_jtpPowSeries_5_2 (d := j) (B := B) (by omega)
          calc 4 * ((jtpPowSeries ℤ 5 2).coeff kl.1 * (jtpPowSeries ℤ 5 2).coeff j)
              = (2 * (jtpPowSeries ℤ 5 2).coeff kl.1) * (2 * (jtpPowSeries ℤ 5 2).coeff j) := by ring
            _ = (∑ u ∈ Finset.Icc (-B) B,
                  if (u % 10 = 1 ∨ u % 10 = 9) ∧ u * u = 40 * (kl.1 : ℤ) + 1 then s20 u else 0) *
                (∑ v ∈ Finset.Icc (-B) B,
                  if (v % 10 = 1 ∨ v % 10 = 9) ∧ v * v = 40 * (j : ℤ) + 1 then s20 v else 0) := by
                rw [h1, h2]
            _ = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                  (if (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1
                    then s20 p.1 else 0) *
                  (if (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * (j : ℤ) + 1
                    then s20 p.2 else 0) := by
                rw [Finset.sum_mul_sum, Finset.sum_product]
            _ = _ := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                split_ifs <;> simp_all
        · rw [ite_eq_right h39, PowerSeries.coeff_expand_of_not_dvd 39 (by decide) _ h39,
            mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hstep]
      have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal m,
            if 39 ∣ kl.2 then
              ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                if ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                   ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 1)
                then s20 p.1 * s20 p.2 else 0
            else 0) =
          ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
            ∑ kl ∈ HasAntidiagonal.antidiagonal m,
              if 39 ∣ kl.2 ∧
                 ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                 ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 1)
              then s20 p.1 * s20 p.2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        split_ifs with h39
        · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h39]
        · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h39]
      rw [hcomm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
      · rw [ite_eq_left hp]
        rcases hp with ⟨hp1, hp2, hsq⟩
        have h40_1 : 40 ∣ (p.1 * p.1 - 1) := dvd_40_sq_sub_one hp1
        have h40_2 : 40 ∣ (p.2 * p.2 - 1) := dvd_40_sq_sub_one hp2
        have hnn1 : 0 ≤ (p.1 * p.1 - 1) / 40 := by
          have := sq_pos_of_odd (a := p.1) (by omega); omega
        have hnn2 : 0 ≤ (p.2 * p.2 - 1) / 40 := by
          have := sq_pos_of_odd (a := p.2) (by omega); omega
        set d1 : ℕ := ((p.1 * p.1 - 1) / 40).toNat
        set d2 : ℕ := ((p.2 * p.2 - 1) / 40).toNat
        have hd1 : p.1 * p.1 = 40 * (d1 : ℤ) + 1 := by
          obtain ⟨t, ht⟩ := h40_1
          have : (d1 : ℤ) = t := by simp only [d1]; omega
          omega
        have hd2 : p.2 * p.2 = 40 * (d2 : ℤ) + 1 := by
          obtain ⟨t, ht⟩ := h40_2
          have : (d2 : ℤ) = t := by simp only [d2]; omega
          omega
        have hdm : d1 + 39 * d2 = m := by push_cast at hsq; omega
        rw [Finset.sum_eq_single (d1, 39 * d2)]
        · have hcond : 39 ∣ 39 * d2 ∧
              ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (d1 : ℤ) + 1) ∧
              ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((39 * d2 / 39 : ℕ) : ℤ) + 1) := by
            refine ⟨⟨d2, rfl⟩, ⟨hp1, hd1⟩, ⟨hp2, ?_⟩⟩
            rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
          rw [ite_eq_left hcond]
        · intro kl _ hne
          apply ite_eq_right
          rintro ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩
          have hkl1 : kl.1 = d1 := by omega
          have hj2 : j = d2 := by
            rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2; omega
          exact hne (Prod.ext hkl1 (by omega))
        · intro hnot
          exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
      · rw [ite_eq_right hp]
        refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        apply ite_eq_right
        rintro ⟨⟨j, hj⟩, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
        rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
        apply hp
        refine ⟨hp1, hp2, ?_⟩
        push_cast; omega
    have hHH : 4 * (X ^ 8 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 39 (by decide))).coeff m =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
              p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
          then s20 p.1 * s20 p.2 else 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      by_cases hm8 : 8 ≤ m
      · rw [ite_eq_left hm8, PowerSeries.coeff_mul, Finset.mul_sum]
        have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal (m - 8),
            4 * ((jtpPowSeries ℤ 5 1).coeff kl.1 *
              ((jtpPowSeries ℤ 5 1).expand 39 (by decide)).coeff kl.2) =
            if 39 ∣ kl.2 then
              ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                if ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                   ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 9)
                then s20 p.1 * s20 p.2 else 0
            else 0 := by
          intro kl hkl
          have hsum : kl.1 + kl.2 = m - 8 := HasAntidiagonal.mem_antidiagonal.mp hkl
          by_cases h39 : 39 ∣ kl.2
          · rw [ite_eq_left h39]
            obtain ⟨j, hj⟩ := h39
            have hdiv : kl.2 / 39 = j := by omega
            rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv]
            have h1 := two_mul_coeff_jtpPowSeries_5_1 (d := kl.1) (B := B) (by omega)
            have h2 := two_mul_coeff_jtpPowSeries_5_1 (d := j) (B := B) (by omega)
            calc 4 * ((jtpPowSeries ℤ 5 1).coeff kl.1 * (jtpPowSeries ℤ 5 1).coeff j)
                = (2 * (jtpPowSeries ℤ 5 1).coeff kl.1) * (2 * (jtpPowSeries ℤ 5 1).coeff j) := by ring
              _ = (∑ u ∈ Finset.Icc (-B) B,
                    if (u % 10 = 3 ∨ u % 10 = 7) ∧ u * u = 40 * (kl.1 : ℤ) + 9 then s20 u else 0) *
                  (∑ v ∈ Finset.Icc (-B) B,
                    if (v % 10 = 3 ∨ v % 10 = 7) ∧ v * v = 40 * (j : ℤ) + 9 then s20 v else 0) := by
                  rw [h1, h2]
              _ = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                    (if (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9
                      then s20 p.1 else 0) *
                    (if (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * (j : ℤ) + 9
                      then s20 p.2 else 0) := by
                  rw [Finset.sum_mul_sum, Finset.sum_product]
              _ = _ := by
                  refine Finset.sum_congr rfl fun p _ ↦ ?_
                  split_ifs <;> simp_all
          · rw [ite_eq_right h39, PowerSeries.coeff_expand_of_not_dvd 39 (by decide) _ h39,
              mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hstep]
        have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal (m - 8),
              if 39 ∣ kl.2 then
                ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                  if ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                     ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 9)
                  then s20 p.1 * s20 p.2 else 0
              else 0) =
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              ∑ kl ∈ HasAntidiagonal.antidiagonal (m - 8),
                if 39 ∣ kl.2 ∧
                   ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                   ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 9)
                then s20 p.1 * s20 p.2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun kl _ ↦ ?_
          split_ifs with h39
          · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h39]
          · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h39]
        rw [hcomm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
        · rw [ite_eq_left hp]
          rcases hp with ⟨hp1, hp2, hsq⟩
          have h40_1 : 40 ∣ (p.1 * p.1 - 9) := dvd_40_sq_sub_nine hp1
          have h40_2 : 40 ∣ (p.2 * p.2 - 9) := dvd_40_sq_sub_nine hp2
          have hnn1 : 0 ≤ (p.1 * p.1 - 9) / 40 := by
            have := sq_ge_nine_of_mod_ten hp1; omega
          have hnn2 : 0 ≤ (p.2 * p.2 - 9) / 40 := by
            have := sq_ge_nine_of_mod_ten hp2; omega
          set d1 : ℕ := ((p.1 * p.1 - 9) / 40).toNat
          set d2 : ℕ := ((p.2 * p.2 - 9) / 40).toNat
          have hd1 : p.1 * p.1 = 40 * (d1 : ℤ) + 9 := by
            obtain ⟨t, ht⟩ := h40_1
            have : (d1 : ℤ) = t := by simp only [d1]; omega
            omega
          have hd2 : p.2 * p.2 = 40 * (d2 : ℤ) + 9 := by
            obtain ⟨t, ht⟩ := h40_2
            have : (d2 : ℤ) = t := by simp only [d2]; omega
            omega
          have hdm : d1 + 39 * d2 = m - 8 := by push_cast at hsq; omega
          rw [Finset.sum_eq_single (d1, 39 * d2)]
          · have hcond : 39 ∣ 39 * d2 ∧
                ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (d1 : ℤ) + 9) ∧
                ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((39 * d2 / 39 : ℕ) : ℤ) + 9) := by
              refine ⟨⟨d2, rfl⟩, ⟨hp1, hd1⟩, ⟨hp2, ?_⟩⟩
              rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
            rw [ite_eq_left hcond]
          · intro kl _ hne
            apply ite_eq_right
            rintro ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩
            have hkl1 : kl.1 = d1 := by omega
            have hj2 : j = d2 := by
              rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2; omega
            exact hne (Prod.ext hkl1 (by omega))
          · intro hnot
            exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
        · rw [ite_eq_right hp]
          refine Finset.sum_eq_zero fun kl hkl ↦ ?_
          apply ite_eq_right
          rintro ⟨⟨j, hj⟩, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
          have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
          rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
          apply hp
          refine ⟨hp1, hp2, ?_⟩
          push_cast; omega
      · rw [ite_eq_right hm8, mul_zero]
        refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
        apply ite_eq_right
        rintro ⟨hp1, hp2, hsq⟩
        have hge1 := sq_ge_nine_of_mod_ten hp1
        have hge2 := sq_ge_nine_of_mod_ten hp2
        push_cast at hsq
        omega
    rw [hGG, hHH, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hsq : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
        p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
    · rw [ite_eq_left hsq]
      rcases hsq with ⟨h1, h2, hsum⟩
      have h5 : (p.1 * p.1 + 19 * (p.2 * p.2)) % 5 = 0 := by omega
      have h10 := mod10_cases_of_sq_add_19_sq h1 h2 h5
      rcases h10 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hnot : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_left ⟨ha, hb, hsum⟩, ite_eq_right hnot, add_zero]
      · have hnot : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_right hnot, ite_eq_left ⟨ha, hb, hsum⟩, zero_add]
      · have hs0 : s20 p.1 = 0 := by
          unfold s20
          have : p.1 % 20 = 5 ∨ p.1 % 20 = 15 := by omega
          rcases this with h | h <;> simp [h]
        have hnot1 : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        have hnot3 : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_right hnot1, ite_eq_right hnot3, hs0, zero_mul, add_zero]
    · rw [ite_eq_right hsq]
      have hnot1 : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := by
        rintro ⟨ha, hb, hs⟩; exact hsq ⟨by omega, by omega, hs⟩
      have hnot3 : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := by
        rintro ⟨ha, hb, hs⟩; exact hsq ⟨by omega, by omega, hs⟩
      rw [ite_eq_right hnot1, ite_eq_right hnot3, add_zero]

/-- Master integer theta-series form of `LN_p236_id23` in `ℤ⟦X⟧`. -/
theorem ln_p236_id23_theta_int :
    2 * X * (jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 39 (by decide) +
        X ^ 8 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 39 (by decide))) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 13 (by decide) -
      negSubst ℤ (ramanujanPhi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 39 (by decide) := by
  ext n
  have hL := two_mul_coeff_lhs_id23 n
  have hR := two_mul_coeff_rhs_id23 n
  have hEq := LP39_eq_R39 n
  dsimp only at hL
  omega

/--
Catalog ID: LN_p236_id23
**Ramanujan's Level-39 Theta-Product Identity** (Book p. 236, lines 24 & 26; Berndt et al.
Entry 3.19, second equality), expressed faithfully over any commutative ring `R` (clearing `2 x`):
$$2 x \big(G(x) G(x^{39}) + x^8 H(x) H(x^{39})\big) f(-x) f(-x^{39})
  = \phi(-x^3) \phi(-x^{13}) - \phi(-x) \phi(-x^{39}).$$
Proved completely elementarily via 2-adic lattice bijections and involutions on the binary quadratic
forms `u² + 39 v²` and `3 r² + 13 s²` (zero `sorry`, zero custom axioms).
-/
theorem ln_p236_id23 (R : Type*) [CommRing R] :
    2 * X * ((rogersG R * (rogersG R).expand 39 (by decide) +
        X ^ 8 * (rogersH R * (rogersH R).expand 39 (by decide))) *
        eulerProd R * eulerProdPow R 39) =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (negSubst R (ramanujanPhi R)).expand 13 (by decide) -
      negSubst R (ramanujanPhi R) * (negSubst R (ramanujanPhi R)).expand 39 (by decide) := by
  have htheta :
      2 * X * (jtpPowSeries R 5 2 * (jtpPowSeries R 5 2).expand 39 (by decide) +
          X ^ 8 * (jtpPowSeries R 5 1 * (jtpPowSeries R 5 1).expand 39 (by decide))) =
        (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
          (negSubst R (ramanujanPhi R)).expand 13 (by decide) -
        negSubst R (ramanujanPhi R) * (negSubst R (ramanujanPhi R)).expand 39 (by decide) := by
    have hZ := congrArg (PowerSeries.map (Int.castRingHom R)) ln_p236_id23_theta_int
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat, map_expand, map_negSubst,
      map_jtpPowSeries, map_ramanujanPhi] using hZ
  have hG39 : (rogersG R).expand 39 (by decide) * eulerProdPow R 39 =
      (jtpPowSeries R 5 2).expand 39 (by decide) := by
    rw [eulerProdPow_eq_expand R (by decide), ← map_mul, rogersG_mul_eulerProd_eq_theta]
  have hH39 : (rogersH R).expand 39 (by decide) * eulerProdPow R 39 =
      (jtpPowSeries R 5 1).expand 39 (by decide) := by
    rw [eulerProdPow_eq_expand R (by decide), ← map_mul, rogersH_mul_eulerProd_eq_theta]
  rw [← htheta]
  calc 2 * X * ((rogersG R * (rogersG R).expand 39 (by decide) +
          X ^ 8 * (rogersH R * (rogersH R).expand 39 (by decide))) *
          eulerProd R * eulerProdPow R 39)
      = 2 * X * ((rogersG R * eulerProd R) * ((rogersG R).expand 39 (by decide) * eulerProdPow R 39) +
          X ^ 8 * ((rogersH R * eulerProd R) * ((rogersH R).expand 39 (by decide) * eulerProdPow R 39))) := by
        ring
    _ = 2 * X * (jtpPowSeries R 5 2 * (jtpPowSeries R 5 2).expand 39 (by decide) +
          X ^ 8 * (jtpPowSeries R 5 1 * (jtpPowSeries R 5 1).expand 39 (by decide))) := by
        rw [rogersG_mul_eulerProd_eq_theta, rogersH_mul_eulerProd_eq_theta, hG39, hH39]

end Level39_LN_p236_id22_id23_Proof

end LostNotebook.FortyIdentities.ModularEta
