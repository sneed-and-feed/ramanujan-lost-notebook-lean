/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrderConjectures.ThetaLemmas

/-!
# Andrews–Garvan (1989) Theta/RR Identities and Mock Theta Conjecture Equivalences

Parts 2 and 3 of `LostNotebook.MockTheta.FifthOrderConjectures`: 2D theta parity bijections,
all eight Andrews–Garvan theta/Rogers–Ramanujan identities (`ag0_a..ag0_d`, `ag1_a..ag1_d`),
exact formal statements `MTC01..MTC10`, and the complete Group 0 & Group 1 equivalence theorems.
-/

@[expose] public section

namespace LostNotebook.MockTheta.FifthOrderConjectures

open PowerSeries LostNotebook LostNotebook.MockTheta

/-! ### Part 2: 2D Theta Parity Bijections and All 8 Andrews–Garvan Theta/RR Identities -/

section AndrewsGarvanTheta

variable (R : Type*) [CommRing R]

private lemma natAbs_le_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m := by
  have h1 := jtpPowExp_cast hr0 hrk m
  have h2 := two_mul_triInt m
  have hkr : (r : ℤ) + 1 ≤ k := by omega
  have hr1 : (1 : ℤ) ≤ r := by omega
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢
    change n ≤ jtpPowExp k r (n : ℤ)
    by_cases hn : n = 0
    · subst hn; exact Nat.zero_le _
    · have hterm1 : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) * k :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have hterm2 : (0 : ℤ) ≤ (n : ℤ) * ((k : ℤ) - r - 1) :=
        mul_nonneg (by omega) (by omega)
      zify; nlinarith
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    have hneg : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := by omega
    rw [hneg] at h1 h2 ⊢
    have hterm1 : (0 : ℤ) ≤ ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * k :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hterm2 : (0 : ℤ) ≤ ((n : ℤ) + 1) * ((r : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    zify; nlinarith

private lemma jtpPowExp_bound {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m + 1 :=
  Nat.le_succ_of_le (natAbs_le_jtpPowExp hr0 hrk m)

private lemma fTheta_neg_eq_theta1D {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta (-((X : ℤ⟦X⟧) ^ r)) (-((X : ℤ⟦X⟧) ^ (k - r))) =
      theta1D (jtpPowExp k r) sAlt := by
  have hmul : (-((X : ℤ⟦X⟧) ^ r)) * (-((X : ℤ⟦X⟧) ^ (k - r))) = (X : ℤ⟦X⟧) ^ k := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (le_of_lt hrk)]
  have hprod : fTheta (-((X : ℤ⟦X⟧) ^ r)) (-((X : ℤ⟦X⟧) ^ (k - r))) = jtpPowSeries ℤ k r := by
    unfold fTheta
    rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : ℤ⟦X⟧) ^ k) (X ^ k) = eulerProdPow ℤ k from rfl,
      ← jacobi_triple_product_pow ℤ hr0 hrk]
    ring
  rw [hprod]
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> rfl

private lemma fTheta_pos_eq_theta1D {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ (k - r)) =
      theta1D (jtpPowExp k r) (fun _ ↦ 1) := by
  rw [jacobi_triple_product_pos_pow ℤ hr0 hrk]
  ext d
  unfold jtpPosPowSeries theta1D
  rw [coeff_psBilateralSum_eq_Icc (fun m s hs ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        have hle := natAbs_le_jtpPowExp hr0 hrk m
        omega)]) (N := d + 1) (by omega), map_sum, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  by_cases h : jtpPowExp k r m = d
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

private lemma jtpPowExp_five_two (m : ℤ) : jtpPowExp 5 2 m = qA m := by
  have h1 := jtpPowExp_cast (k := 5) (r := 2) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := two_mul_qA m
  norm_num at h1; zify; nlinarith

private lemma jtpPowExp_five_one (m : ℤ) : jtpPowExp 5 1 m = qB m := by
  have h1 := jtpPowExp_cast (k := 5) (r := 1) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := two_mul_qB m
  norm_num at h1; zify; nlinarith

/-- 2D theta parity bijection (difference):
`f(-q², -q³) f(q, q⁴) - f(q², q³) f(-q, -q⁴) = 2 q f(-q², -q⁸) f(-q, -q⁹)`. -/
lemma fTheta_diff_identity :
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) -
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) =
    2 * X * fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) *
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) := by
  suffices hZ : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) * fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) -
      fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) * fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) =
      2 * X * fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 8)) *
        fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X, map_fTheta] using h
  have hA_neg : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) = theta1D qA sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hA_pos : fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) = theta1D qA (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hB_neg : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) = theta1D qB sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have hB_pos : fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) = theta1D qB (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have h28 : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 8)) =
      theta1D (jtpPowExp 10 2) sAlt := fTheta_neg_eq_theta1D (k := 10) (r := 2) (by decide) (by decide)
  have h19 : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) =
      theta1D (jtpPowExp 10 1) sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 10) (r := 1) (by decide) (by decide)
    simpa using h
  rw [hA_neg, hA_pos, hB_neg, hB_pos, h28, h19]
  ext d
  rw [map_sub, coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    show 2 * (X : ℤ⟦X⟧) * theta1D (jtpPowExp 10 2) sAlt * theta1D (jtpPowExp 10 1) sAlt =
      PowerSeries.C 2 * ((X : ℤ⟦X⟧) ^ 1 * (theta1D (jtpPowExp 10 2) sAlt *
        theta1D (jtpPowExp 10 1) sAlt)) by
      rw [pow_one, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl]; ring,
    PowerSeries.coeff_C_mul,
    coeff_X_pow_mul_theta1D_mul_eq_finsum (jtpPowExp_bound (by decide) (by decide))
      (jtpPowExp_bound (by decide) (by decide))]
  have hfin1 := theta2D_support_finite bound_qA bound_qB (fun p ↦ sAlt p.1 * 1) 0 d
  have hfin2 := theta2D_support_finite bound_qA bound_qB (fun p ↦ 1 * sAlt p.2) 0 d
  simp only [add_zero] at hfin1 hfin2
  rw [← finsum_sub_distrib hfin1 hfin2]
  have hsub_eq : (∑ᶠ p : ℤ × ℤ,
      ((if qA p.1 + qB p.2 = d then sAlt p.1 * 1 else 0) -
        (if qA p.1 + qB p.2 = d then 1 * sAlt p.2 else 0))) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 ≠ 0 then
        (if qA p.1 + qB p.2 = d then 2 * sAlt p.1 else 0) else 0 := by
    congr 1; ext ⟨m, n⟩
    by_cases hpar : (m + n) % 2 = 0
    · rw [ite_eq_right (not_not.mpr hpar)]
      have heq : sAlt m = sAlt n := sAlt_eq_of_mod_two (by omega)
      split_ifs <;> linarith
    · rw [ite_eq_left hpar]
      have hneg : sAlt m = -sAlt n := sAlt_eq_neg_of_mod_two (by omega)
      split_ifs <;> linarith
  have hRHS_eq : 2 * ∑ᶠ p : ℤ × ℤ, (if jtpPowExp 10 2 p.1 + jtpPowExp 10 1 p.2 + 1 = d then
      sAlt p.1 * sAlt p.2 else 0) =
      ∑ᶠ p : ℤ × ℤ, if jtpPowExp 10 2 p.1 + jtpPowExp 10 1 p.2 + 1 = d then
        2 * (sAlt p.1 * sAlt p.2) else 0 := by
    rw [mul_finsum]
    congr 1; ext p; split_ifs <;> ring
  rw [hsub_eq, hRHS_eq]
  symm
  refine finsum_eq_finsum_pred
    (f := fun q : ℤ × ℤ ↦ (-q.1 + q.2, -q.1 - q.2 - 1))
    (g := fun p : ℤ × ℤ ↦ (-(p.1 + p.2 + 1) / 2, (p.1 - p.2 - 1) / 2))
    (R := fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 ≠ 0) ?_ ?_ ?_ _ _ ?_
  · intro ⟨k, j⟩; dsimp only; omega
  · intro ⟨k, j⟩; ext <;> dsimp only <;> omega
  · intro ⟨m, n⟩ hR; ext <;> dsimp only at hR ⊢ <;> omega
  · intro ⟨k, j⟩
    dsimp only
    have h1 := two_mul_qA (-k + j)
    have h2 := two_mul_qB (-k - j - 1)
    have h3 := jtpPowExp_cast (k := 10) (r := 2) (by decide) (by decide) k
    have h4 := jtpPowExp_cast (k := 10) (r := 1) (by decide) (by decide) j
    have h5 := two_mul_triInt k
    have h6 := two_mul_triInt j
    have hexp : qA (-k + j) + qB (-k - j - 1) = jtpPowExp 10 2 k + jtpPowExp 10 1 j + 1 := by
      norm_num at h3 h4; zify; nlinarith
    have hsgn : sAlt (-k + j) = sAlt k * sAlt j := by
      rw [← sAlt_neg k, sAlt_add]
    rw [hexp, hsgn]

/-- 2D theta parity bijection (sum):
`f(-q², -q³) f(q, q⁴) + f(q², q³) f(-q, -q⁴) = 2 f(-q⁴, -q⁶) f(-q³, -q⁷)`. -/
lemma fTheta_sum_identity :
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) +
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) =
    2 * fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) *
      fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) := by
  suffices hZ : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) * fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) +
      fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) * fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) =
      2 * fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-((X : ℤ⟦X⟧) ^ 6)) *
        fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X, map_fTheta] using h
  have hA_neg : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) = theta1D qA sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hA_pos : fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) = theta1D qA (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hB_neg : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) = theta1D qB sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have hB_pos : fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) = theta1D qB (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have h46 : fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-((X : ℤ⟦X⟧) ^ 6)) =
      theta1D (jtpPowExp 10 4) sAlt := fTheta_neg_eq_theta1D (k := 10) (r := 4) (by decide) (by decide)
  have h37 : fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) =
      theta1D (jtpPowExp 10 3) sAlt := fTheta_neg_eq_theta1D (k := 10) (r := 3) (by decide) (by decide)
  rw [hA_neg, hA_pos, hB_neg, hB_pos, h46, h37]
  ext d
  rw [map_add, coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    show 2 * theta1D (jtpPowExp 10 4) sAlt * theta1D (jtpPowExp 10 3) sAlt =
      PowerSeries.C 2 * (theta1D (jtpPowExp 10 4) sAlt * theta1D (jtpPowExp 10 3) sAlt) by
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl]; ring,
    PowerSeries.coeff_C_mul,
    coeff_theta1D_mul_eq_finsum (jtpPowExp_bound (by decide) (by decide))
      (jtpPowExp_bound (by decide) (by decide))]
  have hfin1 := theta2D_support_finite bound_qA bound_qB (fun p ↦ sAlt p.1 * 1) 0 d
  have hfin2 := theta2D_support_finite bound_qA bound_qB (fun p ↦ 1 * sAlt p.2) 0 d
  simp only [add_zero] at hfin1 hfin2
  rw [← finsum_add_distrib hfin1 hfin2]
  have hadd_eq : (∑ᶠ p : ℤ × ℤ,
      ((if qA p.1 + qB p.2 = d then sAlt p.1 * 1 else 0) +
        (if qA p.1 + qB p.2 = d then 1 * sAlt p.2 else 0))) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        (if qA p.1 + qB p.2 = d then 2 * sAlt p.1 else 0) else 0 := by
    congr 1; ext ⟨m, n⟩
    by_cases hpar : (m + n) % 2 = 0
    · rw [ite_eq_left hpar]
      have heq : sAlt m = sAlt n := sAlt_eq_of_mod_two (by omega)
      split_ifs <;> linarith
    · rw [ite_eq_right hpar]
      have hneg : sAlt m = -sAlt n := sAlt_eq_neg_of_mod_two (by omega)
      split_ifs <;> linarith
  have hRHS_eq : 2 * ∑ᶠ p : ℤ × ℤ, (if jtpPowExp 10 4 p.1 + jtpPowExp 10 3 p.2 = d then
      sAlt p.1 * sAlt p.2 else 0) =
      ∑ᶠ p : ℤ × ℤ, if jtpPowExp 10 4 p.1 + jtpPowExp 10 3 p.2 = d then
        2 * (sAlt p.1 * sAlt p.2) else 0 := by
    rw [mul_finsum]
    congr 1; ext p; split_ifs <;> ring
  rw [hadd_eq, hRHS_eq]
  symm
  refine finsum_eq_finsum_pred
    (f := fun q : ℤ × ℤ ↦ (q.2 - q.1, q.2 + q.1))
    (g := fun p : ℤ × ℤ ↦ ((p.2 - p.1) / 2, (p.1 + p.2) / 2))
    (R := fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) ?_ ?_ ?_ _ _ ?_
  · intro ⟨j, k⟩; dsimp only; omega
  · intro ⟨j, k⟩; ext <;> dsimp only <;> omega
  · intro ⟨m, n⟩ hR; ext <;> dsimp only at hR ⊢ <;> omega
  · intro ⟨j, k⟩
    dsimp only
    have h1 := two_mul_qA (k - j)
    have h2 := two_mul_qB (k + j)
    have h3 := jtpPowExp_cast (k := 10) (r := 4) (by decide) (by decide) j
    have h4 := jtpPowExp_cast (k := 10) (r := 3) (by decide) (by decide) k
    have h5 := two_mul_triInt j
    have h6 := two_mul_triInt k
    have hexp : qA (k - j) + qB (k + j) = jtpPowExp 10 4 j + jtpPowExp 10 3 k := by
      norm_num at h3 h4; zify; nlinarith
    have hsgn : sAlt (k - j) = sAlt j * sAlt k := by
      rw [mul_comm, sAlt_sub]
    rw [hexp, hsgn]

/-- Helper: `f(-q²) (G(-q) G(q⁴) + q H(-q) H(q⁴)) = φ(-q⁵)`. -/
private lemma neg_id04_cleared :
    eulerProdPow R 2 * (negSubst R (rogersG R) * (rogersG R).expand 4 (by decide) +
      X * (negSubst R (rogersH R) * (rogersH R).expand 4 (by decide))) =
    (negSubst R (ramanujanPhi R)).expand 5 (by decide) := by
  have h := congrArg (negSubst R) (LN_p236_id04_cleared R)
  have hodd5 : negSubst R ((ramanujanPhi R).expand 5 (by decide)) =
      (negSubst R (ramanujanPhi R)).expand 5 (by decide) :=
    negSubst_expand_odd R (by decide) ⟨2, rfl⟩ (ramanujanPhi R)
  rw [map_mul, map_sub, map_mul, map_mul, map_mul, negSubst_X,
    eulerProdPow_eq_expand R (by decide), negSubst_expand_even R (by decide) ⟨1, rfl⟩,
    ← eulerProdPow_eq_expand R (by decide),
    negSubst_expand_even R (by decide) ⟨2, rfl⟩,
    negSubst_expand_even R (by decide) ⟨2, rfl⟩, hodd5] at h
  linear_combination h

/-- Helper: `f(-q²) (G(q) G(q⁴) + q H(q) H(q⁴)) = φ(q)`. -/
private lemma id02_cleared :
    eulerProdPow R 2 * (rogersG R * (rogersG R).expand 4 (by decide) +
      X * (rogersH R * (rogersH R).expand 4 (by decide))) = ramanujanPhi R := by
  rw [LN_p236_id02 R, LN_p236_id03_cleared R]

/-- Helper: `f(-q²) (G(-q) G(q⁴) - q H(-q) H(q⁴)) = φ(-q)`. -/
private lemma neg_id02_cleared :
    eulerProdPow R 2 * (negSubst R (rogersG R) * (rogersG R).expand 4 (by decide) -
      X * (negSubst R (rogersH R) * (rogersH R).expand 4 (by decide))) =
    negSubst R (ramanujanPhi R) := by
  have h := congrArg (negSubst R) (id02_cleared R)
  rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
    eulerProdPow_eq_expand R (by decide), negSubst_expand_even R (by decide) ⟨1, rfl⟩,
    ← eulerProdPow_eq_expand R (by decide),
    negSubst_expand_even R (by decide) ⟨2, rfl⟩,
    negSubst_expand_even R (by decide) ⟨2, rfl⟩] at h
  linear_combination h

/-- Helper: `f(-q²) (G(q) H(-q) + G(-q) H(q)) = 2 ψ(q²)`. -/
private lemma gh_sum_eq_two_psi2 :
    eulerProdPow R 2 * (rogersG R * negSubst R (rogersH R) + negSubst R (rogersG R) * rogersH R) =
      2 * (ramanujanPsi R).expand 2 (by decide) := by
  have h1 := LN_p237_id01_cleared R
  have h2 : (negSubst R (ramanujanChi R)).expand 2 (by decide) ^ 2 *
      (ramanujanPsi R).expand 2 (by decide) = eulerProdPow R 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanChi_sq_mul_ramanujanPsi R)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand R (by decide : (2 : ℕ) ≠ 0)] at h
    exact h
  have hu : IsUnit ((negSubst R (ramanujanChi R)).expand 2 (by decide) ^ 2) :=
    ((isUnit_expand_iff R (by decide)).mpr ((isUnit_negSubst_iff R).mpr (isUnit_ramanujanChi R))).pow 2
  apply hu.mul_left_cancel
  linear_combination eulerProdPow R 2 * h1 - 2 * h2

/-- Andrews–Garvan Group-0 theta identity (a):
`φ(-q⁵) G(q) - 2 q² ψ(q¹⁰) H(q⁴) = φ(q) G(-q)`. -/
theorem ag0_a :
    (negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersG R -
      2 * X ^ 2 * (ramanujanPsi R).expand 10 (by decide) * (rogersH R).expand 4 (by decide) =
    ramanujanPhi R * negSubst R (rogersG R) := by
  have h1 := neg_id04_cleared R
  have h2 := id02_cleared R
  have h3 := LN_p237_id03_cleared R
  linear_combination -rogersG R * h1 + negSubst R (rogersG R) * h2 +
    X * (rogersH R).expand 4 (by decide) * h3

/-- Andrews–Garvan Group-0 theta identity (b):
`f(-q, -q⁹) H(q) + q ψ(q¹⁰) H(q⁴) = ψ(q²) H(q⁴)`. -/
theorem ag0_b :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersH R +
      X * (ramanujanPsi R).expand 10 (by decide) * (rogersH R).expand 4 (by decide) =
    (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) := by
  suffices hZ : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) * rogersH ℤ +
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide) =
      (ramanujanPsi ℤ).expand 2 (by decide) * (rogersH ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand, map_fTheta,
      map_rogersH, map_ramanujanPsi] using h
  have h2 : 2 * (fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) * rogersH ℤ +
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide)) =
      2 * ((ramanujanPsi ℤ).expand 2 (by decide) * (rogersH ℤ).expand 4 (by decide)) := by
    have hsum := gh_sum_eq_two_psi2 ℤ
    have hdiff := LN_p237_id03_cleared ℤ
    have hf19 := fTheta_neg_one_nine ℤ
    linear_combination 2 * rogersH ℤ * hf19 - (rogersH ℤ).expand 4 (by decide) * hdiff +
      (rogersH ℤ).expand 4 (by decide) * hsum
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Andrews–Garvan Group-0 theta identity (c):
`2 f(q⁴, q⁶) G(q⁴) = (φ(-q⁵) + φ(-q)) G(q)`. -/
theorem ag0_c :
    2 * fTheta ((X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) * (rogersG R).expand 4 (by decide) =
    ((negSubst R (ramanujanPhi R)).expand 5 (by decide) + negSubst R (ramanujanPhi R)) *
      rogersG R := by
  have h1 := neg_id04_cleared R
  have h2 := neg_id02_cleared R
  have hGG := eulerProdPow_two_mul_rogersG_mul_negSubst R
  linear_combination -2 * (rogersG R).expand 4 (by decide) * hGG + rogersG R * h1 + rogersG R * h2

/-- Andrews–Garvan Group-0 theta identity (d):
`f(q², q³) G(q²) + 2 q ψ(q⁵) H(q²) = f(-q², -q³) G(q)²`. -/
theorem ag0_d :
    fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * (rogersG R).expand 2 (by decide) +
      2 * X * (ramanujanPsi R).expand 5 (by decide) * (rogersH R).expand 2 (by decide) =
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * rogersG R ^ 2 := by
  have hu : IsUnit (fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4)) :=
    isUnit_fTheta R PowerSeries.constantCoeff_X (by simp)
  apply hu.mul_right_cancel
  have hG2_f14 : (rogersG R).expand 2 (by decide) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * rogersG R ^ 2 := by
    have huG : IsUnit ((rogersGDenom R).expand 2 (by decide) * rogersGDenom R ^ 2) :=
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersGDenom R)).mul
        ((isUnit_rogersGDenom R).pow 2)
    apply huG.mul_right_cancel
    have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
    have hG2_cancel : (rogersG R).expand 2 (by decide) * (rogersGDenom R).expand 2 (by decide) = 1 := by
      rw [← map_mul, rogersG_mul_denom, map_one]
    have hG_cancel : rogersG R ^ 2 * rogersGDenom R ^ 2 = 1 := by
      rw [← mul_pow, rogersG_mul_denom, one_pow]
    have hG2 : (rogersGDenom R).expand 2 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) := by
      unfold rogersGDenom
      rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
        map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul]
    have hp1 : qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X : R⟦X⟧) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 5) hX5
      rw [← pow_mul] at h; exact h
    have hp4 : qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 4)) (q := X ^ 5) hX5
      rw [← pow_mul, ← pow_mul] at h; exact h
    have hf14 : fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) =
        qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [← pow_succ']
    have hf14n : fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [neg_mul_neg, ← pow_succ', neg_neg, neg_neg]
    calc (rogersG R).expand 2 (by decide) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) *
          ((rogersGDenom R).expand 2 (by decide) * rogersGDenom R ^ 2)
        = ((rogersG R).expand 2 (by decide) * (rogersGDenom R).expand 2 (by decide)) *
          (fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * rogersGDenom R) * rogersGDenom R := by ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) * rogersGDenom R := by
            rw [hG2_cancel, one_mul, hf14, rogersGDenom]
            calc qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5)) *
                  (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5))
                = (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X : R⟦X⟧) (X ^ 5)) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5)) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5)) := by ring
              _ = _ := by rw [hp1, hp4]
      _ = fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * (rogersGDenom R).expand 2 (by decide) *
          (rogersG R ^ 2 * rogersGDenom R ^ 2) := by
            rw [hG_cancel, mul_one, hf14n, hG2, rogersGDenom]; ring
      _ = _ := by ring
  have hdiff := fTheta_diff_identity R
  have hprod0 := psi5_mul_H2_mul_f14 R
  linear_combination fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * hG2_f14 +
    2 * X * hprod0 - rogersG R ^ 2 * hdiff

/-- Andrews–Garvan Group-1 theta identity (a):
`φ(-q⁵) H(q) + 2 q ψ(q¹⁰) G(q⁴) = φ(q) H(-q)`. -/
theorem ag1_a :
    (negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersH R +
      2 * X * (ramanujanPsi R).expand 10 (by decide) * (rogersG R).expand 4 (by decide) =
    ramanujanPhi R * negSubst R (rogersH R) := by
  have h1 := neg_id04_cleared R
  have h2 := id02_cleared R
  have h3 := LN_p237_id03_cleared R
  linear_combination -rogersH R * h1 + negSubst R (rogersH R) * h2 -
    (rogersG R).expand 4 (by decide) * h3

/-- Andrews–Garvan Group-1 theta identity (b):
`f(-q³, -q⁷) G(q) - q ψ(q¹⁰) G(q⁴) = ψ(q²) G(q⁴)`. -/
theorem ag1_b :
    fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersG R -
      X * (ramanujanPsi R).expand 10 (by decide) * (rogersG R).expand 4 (by decide) =
    (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) := by
  suffices hZ : fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) * rogersG ℤ -
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide) =
      (ramanujanPsi ℤ).expand 2 (by decide) * (rogersG ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand, map_fTheta,
      map_rogersG, map_ramanujanPsi] using h
  have h2 : 2 * (fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) * rogersG ℤ -
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide)) =
      2 * ((ramanujanPsi ℤ).expand 2 (by decide) * (rogersG ℤ).expand 4 (by decide)) := by
    have hsum := gh_sum_eq_two_psi2 ℤ
    have hdiff := LN_p237_id03_cleared ℤ
    have hf37 := fTheta_neg_three_seven ℤ
    linear_combination 2 * rogersG ℤ * hf37 + (rogersG ℤ).expand 4 (by decide) * hdiff +
      (rogersG ℤ).expand 4 (by decide) * hsum
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Andrews–Garvan Group-1 theta identity (c):
`(φ(-q⁵) - φ(-q)) H(q) = 2 q f(q², q⁸) H(q⁴)`. -/
theorem ag1_c :
    ((negSubst R (ramanujanPhi R)).expand 5 (by decide) - negSubst R (ramanujanPhi R)) *
      rogersH R =
    2 * X * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 8) * (rogersH R).expand 4 (by decide) := by
  have h1 := neg_id04_cleared R
  have h2 := neg_id02_cleared R
  have hHH := eulerProdPow_two_mul_rogersH_mul_negSubst R
  linear_combination 2 * X * (rogersH R).expand 4 (by decide) * hHH - rogersH R * h1 + rogersH R * h2

/-- Andrews–Garvan Group-1 theta identity (d):
`f(-q, -q⁴) H(q)² + f(q, q⁴) H(q²) = 2 ψ(q⁵) G(q²)`. -/
theorem ag1_d :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * rogersH R ^ 2 +
      fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * (rogersH R).expand 2 (by decide) =
    2 * (ramanujanPsi R).expand 5 (by decide) * (rogersG R).expand 2 (by decide) := by
  have hu : IsUnit (fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3)) :=
    isUnit_fTheta R (by simp) (by simp)
  apply hu.mul_right_cancel
  have hH2_f23 : (rogersH R).expand 2 (by decide) * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * rogersH R ^ 2 := by
    have huH : IsUnit ((rogersHDenom R).expand 2 (by decide) * rogersHDenom R ^ 2) :=
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersHDenom R)).mul
        ((isUnit_rogersHDenom R).pow 2)
    apply huH.mul_right_cancel
    have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
    have hH2_cancel : (rogersH R).expand 2 (by decide) * (rogersHDenom R).expand 2 (by decide) = 1 := by
      rw [← map_mul, rogersH_mul_denom, map_one]
    have hH_cancel : rogersH R ^ 2 * rogersHDenom R ^ 2 = 1 := by
      rw [← mul_pow, rogersH_mul_denom, one_pow]
    have hH2 : (rogersHDenom R).expand 2 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) := by
      unfold rogersHDenom
      rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
        map_pow, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul]
    have hp2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 5) hX5
      rw [← pow_mul, ← pow_mul] at h; exact h
    have hp3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 3)) (q := X ^ 5) hX5
      rw [← pow_mul, ← pow_mul] at h; exact h
    have hf23 : fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) =
        qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [← pow_add]
    have hf23n : fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [neg_mul_neg, ← pow_add, neg_neg, neg_neg]
    calc (rogersH R).expand 2 (by decide) * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) *
          ((rogersHDenom R).expand 2 (by decide) * rogersHDenom R ^ 2)
        = ((rogersH R).expand 2 (by decide) * (rogersHDenom R).expand 2 (by decide)) *
          (fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * rogersHDenom R) * rogersHDenom R := by ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) * rogersHDenom R := by
            rw [hH2_cancel, one_mul, hf23, rogersHDenom]
            calc qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5)) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5))
                = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5)) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5)) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5)) := by ring
              _ = _ := by rw [hp2, hp3]
      _ = fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * (rogersHDenom R).expand 2 (by decide) *
          (rogersH R ^ 2 * rogersHDenom R ^ 2) := by
            rw [hH_cancel, mul_one, hf23n, hH2, rogersHDenom]; ring
      _ = _ := by ring
  have hsum := fTheta_sum_identity R
  have hprod1 := psi5_mul_G2_mul_f23 R
  linear_combination fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * hH2_f23 +
    rogersH R ^ 2 * hsum - 2 * hprod1

end AndrewsGarvanTheta

/-! ### Part 3: Statements and Complete Andrews–Garvan (1989) Equivalence Theorems
    for All Ten Mock Theta Conjectures -/

section MockThetaConjectureEquivalences

variable (R : Type*) [CommRing R]

/-- Deferred statement (ref: LN_p019_mtc_01).
Lost Notebook Book p. 19, line 1 (Group 0, Mock Theta Conjecture #1):
`φ₀(-q) = f(q², q³) G(q²) - Φ₅(q)`. -/
def MTC01 : Prop :=
  negSubst R (phi0_5 R) =
    fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * (rogersG R).expand 2 (by decide) - Phi5 R

/-- Deferred statement (ref: LN_p019_mtc_02).
Lost Notebook Book p. 19, line 2 (Group 1, Mock Theta Conjecture #2):
`-φ₁(-q) = q f(q, q⁴) H(q²) - Ψ₅(q)`. -/
def MTC02 : Prop :=
  -negSubst R (phi1_5 R) =
    X * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * (rogersH R).expand 2 (by decide) - Psi5 R

/-- Deferred statement (ref: LN_p019_mtc_03).
Lost Notebook Book p. 19, line 3 (Group 0, Mock Theta Conjecture #3):
`ψ₀(q) = Φ₅(q²) + q f(-q, -q⁹) H(q)`. -/
def MTC03 : Prop :=
  psi0_5 R =
    (Phi5 R).expand 2 (by decide) + X * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersH R

/-- Deferred statement (ref: LN_p019_mtc_04).
Lost Notebook Book p. 19, line 4 (Group 1, Mock Theta Conjecture #4, division-free):
`q ψ₁(q) = Ψ₅(q²) + q f(-q³, -q⁷) G(q)`. -/
def MTC04 : Prop :=
  X * psi1_5 R =
    (Psi5 R).expand 2 (by decide) +
      X * fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersG R

/-- Deferred statement (ref: LN_p019_mtc_05).
Lost Notebook Book p. 19, line 5 (Flagship Group 0, Mock Theta Conjecture #5):
`f₀(q) = φ(-q⁵) G(q) - 2 Φ₅(q²)`. -/
def MTC05 : Prop :=
  f0_5 R = (negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersG R -
    2 * (Phi5 R).expand 2 (by decide)

/-- Deferred statement (ref: LN_p019_mtc_06).
Lost Notebook Book p. 19, line 6 (Flagship Group 1, Mock Theta Conjecture #6, division-free):
`q f₁(q) = q φ(-q⁵) H(q) - 2 Ψ₅(q²)`. -/
def MTC06 : Prop :=
  X * f1_5 R = X * ((negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersH R) -
    2 * (Psi5 R).expand 2 (by decide)

/-- Deferred statement (ref: LN_p020_mtc_07).
Lost Notebook Book p. 20, bottom 1 (Group 0, Mock Theta Conjecture #7):
`χ₀(q) - 1 = 3 Φ₅(q) + 1 - f(-q², -q³) G(q)²`. -/
def MTC07 : Prop :=
  chi0_5 R - 1 =
    3 * Phi5 R + 1 - fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * rogersG R ^ 2

/-- Deferred statement (ref: LN_p020_mtc_08).
Lost Notebook Book p. 20, bottom 2 (Group 1, Mock Theta Conjecture #8):
`q χ₁(q) = 3 Ψ₅(q) + q f(-q, -q⁴) H(q)²`. -/
def MTC08 : Prop :=
  X * chi1_5 R =
    3 * Psi5 R + X * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * rogersH R ^ 2

/-- Deferred statement (ref: LN_p020_mtc_09).
Lost Notebook Book p. 20, bottom 3 (Group 0, Mock Theta Conjecture #9):
`F₀(q) - 1 = Φ₅(q) - q ψ(q⁵) H(q²)`. -/
def MTC09 : Prop :=
  F0_5 R - 1 =
    Phi5 R - X * (ramanujanPsi R).expand 5 (by decide) * (rogersH R).expand 2 (by decide)

/-- Deferred statement (ref: LN_p020_mtc_10).
Lost Notebook Book p. 20, bottom 4 (Group 1, Mock Theta Conjecture #10):
`q F₁(q) = Ψ₅(q) + q ψ(q⁵) G(q²)`. -/
def MTC10 : Prop :=
  X * F1_5 R =
    Psi5 R + X * (ramanujanPsi R).expand 5 (by decide) * (rogersG R).expand 2 (by decide)

/-! #### Ring-Transfer Lemmas from `ℤ` to Any Commutative Ring `R` -/

lemma mtc01_of_int (h : MTC01 ℤ) : MTC01 R := by
  unfold MTC01 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_phi0_5, map_fTheta, map_rogersG, map_Phi5] using hm

lemma mtc02_of_int (h : MTC02 ℤ) : MTC02 R := by
  unfold MTC02 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_neg, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_phi1_5, map_fTheta, map_rogersH, map_Psi5] using hm

lemma mtc03_of_int (h : MTC03 ℤ) : MTC03 R := by
  unfold MTC03 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand,
    map_psi0_5, map_Phi5, map_fTheta, map_rogersH] using hm

lemma mtc04_of_int (h : MTC04 ℤ) : MTC04 R := by
  unfold MTC04 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand,
    map_psi1_5, map_Psi5, map_fTheta, map_rogersG] using hm

lemma mtc05_of_int (h : MTC05 ℤ) : MTC05 R := by
  unfold MTC05 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_ofNat, map_expand, map_negSubst,
    map_f0_5, map_ramanujanPhi, map_rogersG, map_Phi5] using hm

lemma mtc06_of_int (h : MTC06 ℤ) : MTC06 R := by
  unfold MTC06 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
    map_f1_5, map_ramanujanPhi, map_rogersH, map_Psi5] using hm

lemma mtc07_of_int (h : MTC07 ℤ) : MTC07 R := by
  unfold MTC07 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_chi0_5, map_Phi5, map_fTheta, map_rogersG] using hm

lemma mtc08_of_int (h : MTC08 ℤ) : MTC08 R := by
  unfold MTC08 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X,
    map_chi1_5, map_Psi5, map_fTheta, map_rogersH] using hm

lemma mtc09_of_int (h : MTC09 ℤ) : MTC09 R := by
  unfold MTC09 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_one, PowerSeries.map_X, map_expand,
    map_F0_5, map_Phi5, map_ramanujanPsi, map_rogersH] using hm

lemma mtc10_of_int (h : MTC10 ℤ) : MTC10 R := by
  unfold MTC10 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, PowerSeries.map_X, map_expand,
    map_F1_5, map_Psi5, map_ramanujanPsi, map_rogersG] using hm

/-! #### Group 0 Andrews–Garvan (1989) Equivalences -/

private lemma expand2_expand2 (f : R⟦X⟧) :
    (f.expand 2 (by decide)).expand 2 (by decide) = f.expand 4 (by decide) :=
  expand_expand_eq R (by decide) (by decide) f

private lemma expand5_expand2 (f : R⟦X⟧) :
    (f.expand 5 (by decide)).expand 2 (by decide) = f.expand 10 (by decide) :=
  expand_expand_eq R (by decide) (by decide) f

/-- Over any commutative ring `R`, `MTC09 R → MTC05 R`. -/
theorem mtc09_imp_mtc05 (h9 : MTC09 R) : MTC05 R := by
  unfold MTC09 at h9
  unfold MTC05
  have h9e := congrArg (PowerSeries.expand 2 (by decide)) h9
  simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h9e
  have hlin := LN_p022_mt5_01 R
  have hag := ag0_a R
  linear_combination hlin - 2 * h9e - hag

/-- Over `ℤ`, `MTC05 ℤ ↔ MTC09 ℤ`. -/
theorem mtc05_iff_mtc09_int : MTC05 ℤ ↔ MTC09 ℤ := by
  refine ⟨fun h5 ↦ ?_, mtc09_imp_mtc05 ℤ⟩
  unfold MTC05 at h5
  unfold MTC09
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
  have h2 : 2 * ((F0_5 ℤ).expand 2 (by decide) - 1) =
      2 * ((Phi5 ℤ).expand 2 (by decide) -
        X ^ 2 * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide)) := by
    have hlin := LN_p022_mt5_01 ℤ
    have hag := ag0_a ℤ
    linear_combination hlin - h5 - hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC03 R ↔ MTC09 R` (no 2-cancellation needed). -/
theorem mtc03_iff_mtc09 : MTC03 R ↔ MTC09 R := by
  constructor
  · intro h3
    unfold MTC03 at h3
    unfold MTC09
    apply expand_injective R (by decide : (2 : ℕ) ≠ 0)
    simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
    have hlin := LN_p131_mt5_05 R
    have hag := ag0_b R
    linear_combination h3 - hlin + X * hag
  · intro h9
    unfold MTC09 at h9
    unfold MTC03
    have h9e := congrArg (PowerSeries.expand 2 (by decide)) h9
    simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h9e
    have hlin := LN_p131_mt5_05 R
    have hag := ag0_b R
    linear_combination hlin + h9e - X * hag

/-- Over any commutative ring `R`, `MTC01 R → MTC05 R`. -/
theorem mtc01_imp_mtc05 (h1 : MTC01 R) : MTC05 R := by
  unfold MTC01 at h1
  unfold MTC05
  have h1e := congrArg (PowerSeries.expand 2 (by decide)) h1
  have hab : ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  rw [map_sub, map_mul, expand_fTheta R (by decide : (2 : ℕ) ≠ 0) hab, map_pow, map_pow,
    PowerSeries.expand_X, ← pow_mul, ← pow_mul, expand2_expand2] at h1e
  norm_num only at h1e
  have hlin := LN_p131_mt5_04 R
  have hag := ag0_c R
  linear_combination 2 * h1e - hlin + hag

/-- Over `ℤ`, `MTC05 ℤ ↔ MTC01 ℤ`. -/
theorem mtc05_iff_mtc01_int : MTC05 ℤ ↔ MTC01 ℤ := by
  refine ⟨fun h5 ↦ ?_, mtc01_imp_mtc05 ℤ⟩
  unfold MTC05 at h5
  unfold MTC01
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  have hab : ((X : ℤ⟦X⟧) ^ 2 * (X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  rw [map_sub, map_mul, expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab, map_pow, map_pow,
    PowerSeries.expand_X, ← pow_mul, ← pow_mul, expand2_expand2]
  norm_num only
  have h2 : 2 * (negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) =
      2 * (fTheta ((X : ℤ⟦X⟧) ^ 4) ((X : ℤ⟦X⟧) ^ 6) * (rogersG ℤ).expand 4 (by decide) -
        (Phi5 ℤ).expand 2 (by decide)) := by
    have hlin := LN_p131_mt5_04 ℤ
    have hag := ag0_c ℤ
    linear_combination hlin + h5 - hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC01 R ∧ MTC09 R → MTC07 R`. -/
theorem mtc01_and_mtc09_imp_mtc07 (h1 : MTC01 R) (h9 : MTC09 R) : MTC07 R := by
  unfold MTC01 at h1
  unfold MTC09 at h9
  unfold MTC07
  have hlin := LN_p131_mt5_01 R
  have hag := ag0_d R
  linear_combination hlin - h1 + 2 * h9 - hag

/-- Over `ℤ`, `MTC05 ℤ ↔ MTC07 ℤ`. -/
theorem mtc05_iff_mtc07_int : MTC05 ℤ ↔ MTC07 ℤ := by
  constructor
  · intro h5
    exact mtc01_and_mtc09_imp_mtc07 ℤ (mtc05_iff_mtc01_int.mp h5) (mtc05_iff_mtc09_int.mp h5)
  · intro h7
    unfold MTC07 at h7
    unfold MTC05
    have hdiff : negSubst ℤ (phi0_5 ℤ) - 2 * (F0_5 ℤ - 1) =
        fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) * (rogersG ℤ).expand 2 (by decide) -
          3 * Phi5 ℤ + 2 * X * (ramanujanPsi ℤ).expand 5 (by decide) * (rogersH ℤ).expand 2 (by decide) := by
      have hlin := LN_p131_mt5_01 ℤ
      have hag := ag0_d ℤ
      linear_combination hlin - h7 - hag
    have hdiff2 := congrArg (PowerSeries.expand 2 (by decide)) hdiff
    have hab : ((X : ℤ⟦X⟧) ^ 2 * (X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat,
      expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab,
      map_pow, PowerSeries.expand_X, ← pow_mul, expand5_expand2, expand2_expand2] at hdiff2
    norm_num only at hdiff2
    have h3 : 3 * f0_5 ℤ =
        3 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersG ℤ -
          2 * (Phi5 ℤ).expand 2 (by decide)) := by
      have hlin1 := LN_p022_mt5_01 ℤ
      have hlin4 := LN_p131_mt5_04 ℤ
      have haga := ag0_a ℤ
      have hagc := ag0_c ℤ
      linear_combination 2 * hlin1 - hlin4 + 2 * hdiff2 - 2 * haga + hagc
    ext d
    have hd := congrArg (PowerSeries.coeff d) h3
    rw [show (3 : ℤ⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    omega

/-- **Andrews–Garvan (1989) Group-0 Equivalence Theorem**:
All five Group-0 Mock Theta Conjectures (`MTC01, MTC03, MTC05, MTC07, MTC09`) are mutually
equivalent over `ℤ`, and `MTC05 ℤ` implies all five over every commutative ring `R`. -/
theorem andrews_garvan_group0_equiv :
    (MTC05 ℤ ↔ MTC01 ℤ) ∧
    (MTC05 ℤ ↔ MTC03 ℤ) ∧
    (MTC05 ℤ ↔ MTC07 ℤ) ∧
    (MTC05 ℤ ↔ MTC09 ℤ) ∧
    (MTC05 ℤ → ∀ (S : Type*) [CommRing S], MTC01 S ∧ MTC03 S ∧ MTC05 S ∧ MTC07 S ∧ MTC09 S) := by
  refine ⟨mtc05_iff_mtc01_int,
    mtc05_iff_mtc09_int.trans (mtc03_iff_mtc09 ℤ).symm,
    mtc05_iff_mtc07_int,
    mtc05_iff_mtc09_int, ?_⟩
  intro h5 S _
  have h1 := mtc05_iff_mtc01_int.mp h5
  have h9 := mtc05_iff_mtc09_int.mp h5
  have h3 := (mtc03_iff_mtc09 ℤ).mpr h9
  have h7 := mtc05_iff_mtc07_int.mp h5
  exact ⟨mtc01_of_int S h1, mtc03_of_int S h3, mtc05_of_int S h5,
    mtc07_of_int S h7, mtc09_of_int S h9⟩

/-! #### Group 1 Andrews–Garvan (1989) Equivalences -/

/-- Over any commutative ring `R`, `MTC10 R → MTC06 R`. -/
theorem mtc10_imp_mtc06 (h10 : MTC10 R) : MTC06 R := by
  unfold MTC10 at h10
  unfold MTC06
  have h10e := congrArg (PowerSeries.expand 2 (by decide)) h10
  simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h10e
  have hlin := LN_p022_mt5_04 R
  have hag := ag1_a R
  linear_combination X * hlin - 2 * h10e - X * hag

/-- Over `ℤ`, `MTC06 ℤ ↔ MTC10 ℤ`. -/
theorem mtc06_iff_mtc10_int : MTC06 ℤ ↔ MTC10 ℤ := by
  refine ⟨fun h6 ↦ ?_, mtc10_imp_mtc06 ℤ⟩
  unfold MTC06 at h6
  unfold MTC10
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
  have h2 : 2 * (X ^ 2 * (F1_5 ℤ).expand 2 (by decide)) =
      2 * ((Psi5 ℤ).expand 2 (by decide) +
        X ^ 2 * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide)) := by
    have hlin := LN_p022_mt5_04 ℤ
    have hag := ag1_a ℤ
    linear_combination X * hlin - h6 - X * hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC04 R ↔ MTC10 R` (no 2-cancellation needed). -/
theorem mtc04_iff_mtc10 : MTC04 R ↔ MTC10 R := by
  constructor
  · intro h4
    unfold MTC04 at h4
    unfold MTC10
    apply expand_injective R (by decide : (2 : ℕ) ≠ 0)
    simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
    have hlin := LN_p022_mt5_06 R
    have hag := ag1_b R
    linear_combination h4 - X * hlin + X * hag
  · intro h10
    unfold MTC10 at h10
    unfold MTC04
    have h10e := congrArg (PowerSeries.expand 2 (by decide)) h10
    simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h10e
    have hlin := LN_p022_mt5_06 R
    have hag := ag1_b R
    linear_combination X * hlin + h10e - X * hag

/-- Over any commutative ring `R`, `MTC02 R → MTC06 R`. -/
theorem mtc02_imp_mtc06 (h2 : MTC02 R) : MTC06 R := by
  unfold MTC02 at h2
  unfold MTC06
  have h2e := congrArg (PowerSeries.expand 2 (by decide)) h2
  have hab : ((X : R⟦X⟧) * (X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  rw [map_neg, map_sub, map_mul, map_mul, expand_fTheta R (by decide : (2 : ℕ) ≠ 0) hab, map_pow,
    PowerSeries.expand_X, ← pow_mul, expand2_expand2] at h2e
  norm_num only at h2e
  have hlin := LN_p022_mt5_05 R
  have hag := ag1_c R
  linear_combination hlin + 2 * h2e - X * hag

/-- Over `ℤ`, `MTC06 ℤ ↔ MTC02 ℤ`. -/
theorem mtc06_iff_mtc02_int : MTC06 ℤ ↔ MTC02 ℤ := by
  refine ⟨fun h6 ↦ ?_, mtc02_imp_mtc06 ℤ⟩
  unfold MTC06 at h6
  unfold MTC02
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  have hab : ((X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  rw [map_neg, map_sub, map_mul, map_mul, expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab, map_pow,
    PowerSeries.expand_X, ← pow_mul, expand2_expand2]
  norm_num only
  have h2 : 2 * -(negSubst ℤ (phi1_5 ℤ)).expand 2 (by decide) =
      2 * (X ^ 2 * fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 8) * (rogersH ℤ).expand 4 (by decide) -
        (Psi5 ℤ).expand 2 (by decide)) := by
    have hlin := LN_p022_mt5_05 ℤ
    have hag := ag1_c ℤ
    linear_combination h6 - hlin + X * hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC02 R ∧ MTC10 R → MTC08 R`. -/
theorem mtc02_and_mtc10_imp_mtc08 (h2 : MTC02 R) (h10 : MTC10 R) : MTC08 R := by
  unfold MTC02 at h2
  unfold MTC10 at h10
  unfold MTC08
  have hlin := LN_p025_mt5_01 R
  have hag := ag1_d R
  linear_combination hlin - h2 + 2 * h10 - X * hag

/-- Over `ℤ`, `MTC06 ℤ ↔ MTC08 ℤ`. -/
theorem mtc06_iff_mtc08_int : MTC06 ℤ ↔ MTC08 ℤ := by
  constructor
  · intro h6
    exact mtc02_and_mtc10_imp_mtc08 ℤ (mtc06_iff_mtc02_int.mp h6) (mtc06_iff_mtc10_int.mp h6)
  · intro h8
    unfold MTC08 at h8
    unfold MTC06
    have hdiff : -negSubst ℤ (phi1_5 ℤ) - 2 * (X * F1_5 ℤ) =
        X * fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) * (rogersH ℤ).expand 2 (by decide) -
          3 * Psi5 ℤ - 2 * X * (ramanujanPsi ℤ).expand 5 (by decide) * (rogersG ℤ).expand 2 (by decide) := by
      have hlin := LN_p025_mt5_01 ℤ
      have hag := ag1_d ℤ
      linear_combination hlin - h8 - X * hag
    have hdiff2 := congrArg (PowerSeries.expand 2 (by decide)) hdiff
    have hab : ((X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
    simp only [map_sub, map_neg, map_mul, map_ofNat,
      expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab,
      map_pow, PowerSeries.expand_X, ← pow_mul, expand5_expand2, expand2_expand2] at hdiff2
    norm_num only at hdiff2
    have h3 : 3 * (X * f1_5 ℤ) =
        3 * (X * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersH ℤ) -
          2 * (Psi5 ℤ).expand 2 (by decide)) := by
      have hlin4 := LN_p022_mt5_04 ℤ
      have hlin5 := LN_p022_mt5_05 ℤ
      have haga := ag1_a ℤ
      have hagc := ag1_c ℤ
      linear_combination 2 * X * hlin4 + hlin5 + 2 * hdiff2 - 2 * X * haga - X * hagc
    ext d
    have hd := congrArg (PowerSeries.coeff d) h3
    rw [show (3 : ℤ⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    omega

/-- **Andrews–Garvan (1989) Group-1 Equivalence Theorem**:
All five Group-1 Mock Theta Conjectures (`MTC02, MTC04, MTC06, MTC08, MTC10`) are mutually
equivalent over `ℤ`, and `MTC06 ℤ` implies all five over every commutative ring `R`. -/
theorem andrews_garvan_group1_equiv :
    (MTC06 ℤ ↔ MTC02 ℤ) ∧
    (MTC06 ℤ ↔ MTC04 ℤ) ∧
    (MTC06 ℤ ↔ MTC08 ℤ) ∧
    (MTC06 ℤ ↔ MTC10 ℤ) ∧
    (MTC06 ℤ → ∀ (S : Type*) [CommRing S], MTC02 S ∧ MTC04 S ∧ MTC06 S ∧ MTC08 S ∧ MTC10 S) := by
  refine ⟨mtc06_iff_mtc02_int,
    mtc06_iff_mtc10_int.trans (mtc04_iff_mtc10 ℤ).symm,
    mtc06_iff_mtc08_int,
    mtc06_iff_mtc10_int, ?_⟩
  intro h6 S _
  have h2 := mtc06_iff_mtc02_int.mp h6
  have h10 := mtc06_iff_mtc10_int.mp h6
  have h4 := (mtc04_iff_mtc10 ℤ).mpr h10
  have h8 := mtc06_iff_mtc08_int.mp h6
  exact ⟨mtc02_of_int S h2, mtc04_of_int S h4, mtc06_of_int S h6,
    mtc08_of_int S h8, mtc10_of_int S h10⟩

end MockThetaConjectureEquivalences


end LostNotebook.MockTheta.FifthOrderConjectures
