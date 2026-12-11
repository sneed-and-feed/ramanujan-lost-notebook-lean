/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.SixthOrder.Statements
public import LostNotebook.MockTheta.SixthOrder.Infra

/-!
# Sixth-Order Hecke Slice and Bilateral Theta Infrastructure

Shared pentagonal/triangular arithmetic, bilateral theta coefficient formulas
(`fTheta_X_X_sq_eq_bilat`), and quadrant slice extraction (`coeff_heckeSlicePS_eq_quadrants`)
used by both `Phi6Appell` and `Psi6Appell`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.MockTheta.SixthOrder

open LostNotebook

/-! ### Appell–Lerch Representations of `φ₆(q)` and `ψ₆(q)` (Lost Notebook p. 4) -/

section AppellLerchSixthOrder

/-- Generalized pentagonal exponent `k(3k + 1)/2` on `ℤ`. -/
def pentInt (k : ℤ) : ℤ := k * (3 * k + 1) / 2

lemma two_mul_pentInt (k : ℤ) : 2 * pentInt k = k * (3 * k + 1) := by
  unfold pentInt
  have hev : 2 ∣ k * (3 * k + 1) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  exact Int.mul_ediv_cancel' hev

lemma pentInt_nonneg (k : ℤ) : 0 ≤ pentInt k := by
  have h := two_mul_pentInt k
  rcases le_or_gt 0 k with hk | hk
  · nlinarith
  · have : k ≤ -1 := by omega
    nlinarith

lemma natAbs_le_pentInt (k : ℤ) : (k.natAbs : ℤ) ≤ pentInt k := by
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

lemma two_mul_hecke121ExpL' (d u s : ℤ) :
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

lemma two_mul_hecke121ExpR' (d u s : ℤ) :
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

lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by
  have huS : (PowerSeries.map φ u).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hu, map_one]
  apply (isUnit_of_constantCoeff_eq_one huS).mul_left_cancel
  rw [← map_mul, mul_invOfUnit_of_eq_one hu, map_one, mul_invOfUnit_of_eq_one huS]

lemma two_mul_triInt_z (k : ℤ) : 2 * (triInt k : ℤ) = k * (k + 1) := by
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

lemma triInt_abs (k : ℤ) : (k.natAbs : ℤ) ≤ (triInt k : ℤ) + 1 := by
  have := two_mul_triInt_z k
  rcases le_or_gt 0 k with hk | hk
  · have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [this]; nlinarith
  · have : (k.natAbs : ℤ) = -k := by omega
    have hk' : k ≤ -1 := by omega
    rw [this]; nlinarith

lemma psi_bilat_coeff (N x : ℕ) (hx : x ≤ N) :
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

lemma psi_even_coeff (N : ℕ) :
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

lemma coeff_fTheta12Series_eq_Icc (R : Type*) [CommRing R] (N : ℕ) {K : ℕ} (hK : N < K) :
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
lemma coeff_heckeSlicePS_eq_quadrants (E : ℤ → ℤ → ℤ) (d : ℤ) (M : ℕ) :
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

lemma invOfUnit_one_add_X_pow_coeff (R : Type*) [CommRing R] {p : ℕ} (hp : 0 < p) (d : ℕ) :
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


end AppellLerchSixthOrder

end LostNotebook.MockTheta.SixthOrder
