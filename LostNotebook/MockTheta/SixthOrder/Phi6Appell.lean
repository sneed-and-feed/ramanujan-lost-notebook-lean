/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra
public import LostNotebook.MockTheta.SixthOrder.HeckeSlice

/-!
# Sixth-Order Appell–Lerch Representation of `φ₆(q)` (`LN_p004_mt6_01`)

Formal proof of `LostNotebook.MockTheta.SixthOrder.LN_p004_mt6_01` via the `y = q`
specialization of `hecke121_slice_eq`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

section AppellLerchPhi6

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


end AppellLerchPhi6

end LostNotebook.MockTheta.SixthOrder
