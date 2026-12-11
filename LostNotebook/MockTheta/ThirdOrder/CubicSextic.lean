/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.ThirdOrder.Helpers
public import LostNotebook.MockTheta.ThirdOrder.Watson

/-!
# Third-Order Cubic & Sextic Identities (`LN_p130_mt3_03`, `LN_p015_mt3_01`, `LN_p017_mt3_02`, `_03`)

Formal proofs of the remaining four third-order mock theta identities from Watson's Appell–Lerch
representations and universal Bailey engine.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

open LostNotebook.MockTheta.ThirdOrderInternal

/-! ### Part 8: `LN_p130_mt3_03`, `LN_p015_mt3_01`, `LN_p017_mt3_02`, and `LN_p017_mt3_03` -/

section RemainingThirdOrder

variable (R : Type*) [CommRing R]

private lemma lambert_phi_neg_sq_expand3 :
    (negSubst R (ramanujanPhi R)).expand 3 (by decide) ^ 2 =
      1 + 4 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (s + 2) / 2)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1) := by
  have hord : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) *
          (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) := by ring
    rw [hre]
    have hge : 2 * (d + 1) ≤ (s + 1) * (s + 2) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  have h := congrArg (PowerSeries.expand 3 (by decide)) (lambert_phi_neg_sq R)
  rw [map_pow, map_add, map_one, map_mul, map_ofNat, expand_psSum (by decide) hord] at h
  rw [h]
  congr 2
  refine psSum_congr fun s ↦ ?_
  have hcc : (1 + (X : R⟦X⟧) ^ (s + 1)).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.succ_ne_zero s)]
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
    expand_invOfUnit_of_eq_one _ hcc, map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]

private lemma LN_p130_mt3_03_term (s : ℕ) :
    (4 : R⟦X⟧) * ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
        (1 + (X : R⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))) 1) -
      4 * ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) =
    12 * ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (s + 2) / 2)) *
      PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1) := by
  have hcc1 : (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.succ_ne_zero s), zero_pow (by omega : 2 * (s + 1) ≠ 0)]
  have hcc2 : (1 + (X : R⟦X⟧) ^ (s + 1)).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.succ_ne_zero s)]
  have hx2 : (X : R⟦X⟧) ^ (2 * (s + 1)) = ((X : R⟦X⟧) ^ (s + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have hfac : 1 + (X : R⟦X⟧) ^ (3 * (s + 1)) =
      (1 + (X : R⟦X⟧) ^ (s + 1)) * (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))) := by
    have h3 : (X : R⟦X⟧) ^ (3 * (s + 1)) = ((X : R⟦X⟧) ^ (s + 1)) ^ 3 := by
      rw [← pow_mul, mul_comm]
    rw [hx2, h3]; ring
  have hexp : (s + 1) * (3 * (s + 1) + 1) / 2 + (s + 1) = 3 * ((s + 1) * (s + 2) / 2) := by
    have h2a : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
    have h2b : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
      rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have hmul : (s + 1) * (3 * (s + 1) + 1) + 2 * (s + 1) = 3 * ((s + 1) * (s + 2)) := by ring
    omega
  rw [hfac, ← invOfUnit_mul_invOfUnit hcc2 hcc1]
  apply ((isUnit_of_constantCoeff_eq_one hcc2).mul (isUnit_of_constantCoeff_eq_one hcc1)).mul_right_cancel
  have hi1 := invOfUnit_mul_of_eq_one hcc1
  have hi2 := invOfUnit_mul_of_eq_one hcc2
  rw [← hexp, pow_add (X : R⟦X⟧) ((s + 1) * (3 * (s + 1) + 1) / 2) (s + 1), hx2]
  rw [hx2] at hi1
  have halg : ∀ (P x J1 J2 : R⟦X⟧),
      J1 * (1 - x + x ^ 2) = 1 → J2 * (1 + x) = 1 →
      (4 * (P * (1 + x) * J1) - 4 * (P * J2)) * ((1 + x) * (1 - x + x ^ 2)) =
        12 * (P * x * (J2 * J1)) * ((1 + x) * (1 - x + x ^ 2)) := by
    intro P x J1 J2 hJ1 hJ2
    linear_combination 4 * P * (1 + x) ^ 2 * hJ1 - 4 * P * (1 - x + x ^ 2) * hJ2 -
      12 * P * x * J1 * (1 - x + x ^ 2) * hJ2 - 12 * P * x * hJ1
  rw [← mul_assoc ((-1 : R⟦X⟧) ^ (s + 1)) ((X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2))]
  exact halg _ _ _ _ hi1 hi2

/-- Catalog ID: LN_p130_mt3_03
`4 χ(q) - f(q) = 3 φ_θ(-q³)² / (q; q)_∞` (cleared-denominator form over any commutative ring `R`:
`(q; q)_∞ * (4 χ(q) - f(q)) = 3 φ_θ(-q³)²`). -/
theorem LN_p130_mt3_03_cleared :
    eulerProd R * (4 * chi3 R - f3 R) =
      3 * (negSubst R (ramanujanPhi R)).expand 3 (by decide) ^ 2 := by
  have hphi3 := lambert_phi_neg_sq_expand3 R
  have hordC : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
        (1 + (X : R⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          (1 + (X : R⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + (X : R⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))) 1) *
          (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) := by ring
    rw [hre]
    have hge : 2 * (d + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  have hordF : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) *
          (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) := by ring
    rw [hre]
    have hge : 2 * (d + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  have hordP : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (s + 2) / 2)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (s + 2) / 2)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1) *
          (X : R⟦X⟧) ^ (3 * ((s + 1) * (s + 2) / 2)) := by ring
    rw [hre]
    have h2 : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
    have hge : 2 * (d + 1) ≤ 3 * ((s + 1) * (s + 2)) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  calc eulerProd R * (4 * chi3 R - f3 R)
      = 4 * (eulerProd R * chi3 R) - eulerProd R * f3 R := by ring
    _ = 3 + (4 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          (1 + (X : R⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))) 1) -
        4 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1)) := by
          rw [watson_chi3, watson_f3]; ring
    _ = 3 + 12 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (s + 2) / 2)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1) := by
          congr 1
          rw [← psSum_mul_left (4 : R⟦X⟧) hordC, ← psSum_mul_left (4 : R⟦X⟧) hordF, ← psSum_sub,
            ← psSum_mul_left (12 : R⟦X⟧) hordP]
          exact psSum_congr (LN_p130_mt3_03_term R)
    _ = 3 * (negSubst R (ramanujanPhi R)).expand 3 (by decide) ^ 2 := by rw [hphi3]; ring

/-- Catalog ID: LN_p130_mt3_03
`4 χ(q) - f(q) = 3 φ_θ(-q³)² / (q; q)_∞` over any field `K`. -/
theorem LN_p130_mt3_03 {K : Type*} [Field K] :
    4 * chi3 K - f3 K =
      3 * (negSubst K (ramanujanPhi K)).expand 3 (by decide) ^ 2 * (eulerProd K)⁻¹ := by
  apply (isUnit_eulerProd K).mul_left_cancel
  rw [LN_p130_mt3_03_cleared K, ← invOfUnit_eq_inv (constantCoeff_eulerProd K)]
  have hi := mul_invOfUnit_of_eq_one (constantCoeff_eulerProd K)
  calc 3 * (negSubst K (ramanujanPhi K)).expand 3 (by decide) ^ 2
      = (eulerProd K * PowerSeries.invOfUnit (eulerProd K) 1) *
          (3 * (negSubst K (ramanujanPhi K)).expand 3 (by decide) ^ 2) := by rw [hi, one_mul]
    _ = _ := by ring

/-- Bridge: Ramanujan's `f(-q³, -q⁹) = ψ_θ(-q³) = jtpPowSeries R 12 3`. -/
theorem negSubst_ramanujanPsi_eq_jtpPowSeries_four_one :
    negSubst R (ramanujanPsi R) = jtpPowSeries R 4 1 := by
  have h1 := congrArg (negSubst R) (ramanujanPsi_mul_qPochhammerInf R)
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 2) ^ 2 = (X : R⟦X⟧) ^ 4 := by ring
  have hev2 : negSubst R (eulerProdPow R 2) = eulerProdPow R 2 := by
    rw [eulerProdPow_eq_expand R (by decide)]
    simpa using negSubst_expand_two_mul R (k := 1) one_ne_zero (eulerProd R)
  rw [map_mul, negSubst_qPochhammerInf, negSubst_X, map_pow, negSubst_X, neg_sq, hev2] at h1
  have h2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * negSubst R (ramanujanPsi R) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * jtpPowSeries R 4 1 := by
    have hp := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 2) hq2
    rw [hX4] at hp
    have hsplit2 : eulerProdPow R 2 =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * eulerProdPow R 4 := by
      have h := qPochhammerInf_split_even_odd (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2) hq2
      rw [hX4, show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring] at h
      exact h
    have hsplitX : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 4) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 4) := by
      have h := qPochhammerInf_split_even_odd (a := (X : R⟦X⟧)) (q := X ^ 2) hq2
      rw [hX4, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring] at h
      exact h
    have hjtp := jacobi_triple_product_pow R (k := 4) (r := 1) (by decide) (by decide)
    rw [show (4 : ℕ) - 1 = 3 by rfl, pow_one] at hjtp
    calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * negSubst R (ramanujanPsi R)
        = qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * negSubst R (ramanujanPsi R)) := by
            rw [← hp, mul_assoc]
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * eulerProdPow R 2 := by rw [h1]
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
            (eulerProdPow R 4 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 4) *
              qPochhammerInf (X : R⟦X⟧) (X ^ 4)) := by
            rw [hsplit2, hsplitX]; ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * jtpPowSeries R 4 1 := by
            rw [← hjtp]
  exact (isUnit_qPochhammerInf (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0)).mul_left_cancel h2

/-- Positive-argument form of `LN_p015_mt3_01` (Watson): `(q²; q²)_∞ * (2 ρ(q) + ω(q)) = 3 ψ_θ(q³)²`. -/
theorem watson_two_rho3_add_omega3 :
    eulerProdPow R 2 * (2 * rho3 R + omega3 R) =
      3 * (ramanujanPsi R).expand 3 (by decide) ^ 2 := by
  have hpsi3 : (ramanujanPsi R).expand 3 (by decide) ^ 2 =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * (m * (m + 1))) *
        (1 + (X : R⟦X⟧) ^ (3 * (2 * m + 1))) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1))) 1) := by
    have hord : ∀ m d, d < m →
        ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1).coeff d = 0 := by
      intro m d hd
      have hre : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1 =
          ((-1 : R⟦X⟧) ^ m * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) *
            (X : R⟦X⟧) ^ (m * (m + 1)) := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    have h := congrArg (PowerSeries.expand 3 (by decide)) (lambert_psi_sq R)
    rw [map_pow, expand_psSum (by decide) hord] at h
    rw [h]
    refine psSum_congr fun m ↦ ?_
    have hcc : (1 - (X : R⟦X⟧) ^ (2 * m + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0)]
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X,
      ← pow_mul, map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one _ hcc, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hordR : ∀ m d, d < m →
      ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) * (1 - (X : R⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (2 * m + 1) + (X : R⟦X⟧) ^ (4 * m + 2)) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) * (1 - (X : R⟦X⟧) ^ (4 * m + 2)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (2 * m + 1) + (X : R⟦X⟧) ^ (4 * m + 2)) 1 =
        ((-1 : R⟦X⟧) ^ m * (1 - (X : R⟦X⟧) ^ (4 * m + 2)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (2 * m + 1) + (X : R⟦X⟧) ^ (4 * m + 2)) 1) *
          (X : R⟦X⟧) ^ (3 * m * m + 3 * m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hordP : ∀ m d, d < m →
      ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * (m * (m + 1))) * (1 + (X : R⟦X⟧) ^ (3 * (2 * m + 1))) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1))) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * (m * (m + 1))) *
          (1 + (X : R⟦X⟧) ^ (3 * (2 * m + 1))) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1))) 1 =
        ((-1 : R⟦X⟧) ^ m * (1 + (X : R⟦X⟧) ^ (3 * (2 * m + 1))) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1))) 1) *
          (X : R⟦X⟧) ^ (3 * (m * (m + 1))) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [show eulerProdPow R 2 * (2 * rho3 R + omega3 R) =
      2 * (eulerProdPow R 2 * rho3 R) + eulerProdPow R 2 * omega3 R by ring,
    watson_rho3, watson_omega3, hpsi3, ← psSum_mul_left (2 : R⟦X⟧) hordR, ← psSum_add,
    ← psSum_mul_left (3 : R⟦X⟧) hordP]
  refine psSum_congr fun m ↦ ?_
  have hcc1 : (1 + (X : R⟦X⟧) ^ (2 * m + 1) + (X : R⟦X⟧) ^ (4 * m + 2)).constantCoeff = 1 := by
    simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0), zero_pow (by omega : 4 * m + 2 ≠ 0)]
  have hcc2 : (1 - (X : R⟦X⟧) ^ (2 * m + 1)).constantCoeff = 1 := by
    simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0)]
  have hx2 : (X : R⟦X⟧) ^ (4 * m + 2) = ((X : R⟦X⟧) ^ (2 * m + 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  have hx3 : (X : R⟦X⟧) ^ (3 * (2 * m + 1)) = ((X : R⟦X⟧) ^ (2 * m + 1)) ^ 3 := by
    rw [← pow_mul, mul_comm]
  have hfac : 1 - (X : R⟦X⟧) ^ (3 * (2 * m + 1)) =
      (1 - (X : R⟦X⟧) ^ (2 * m + 1)) * (1 + (X : R⟦X⟧) ^ (2 * m + 1) + (X : R⟦X⟧) ^ (4 * m + 2)) := by
    rw [hx2, hx3]; ring
  rw [hfac, ← invOfUnit_mul_invOfUnit hcc2 hcc1, show 3 * (m * (m + 1)) = 3 * m * m + 3 * m by ring]
  apply ((isUnit_of_constantCoeff_eq_one hcc2).mul (isUnit_of_constantCoeff_eq_one hcc1)).mul_right_cancel
  have hi1 := invOfUnit_mul_of_eq_one hcc1
  have hi2 := invOfUnit_mul_of_eq_one hcc2
  set x := (X : R⟦X⟧) ^ (2 * m + 1)
  set P := (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m)
  set J1 := PowerSeries.invOfUnit (1 + x + X ^ (4 * m + 2)) 1
  set J2 := PowerSeries.invOfUnit (1 - x) 1
  have hJ1 : J1 * (1 + x + x ^ 2) = 1 := by simpa [x, hx2] using hi1
  have hJ2 : J2 * (1 - x) = 1 := hi2
  rw [hx2, hx3, add_mul]
  calc 2 * (P * (1 - x ^ 2) * J1) * ((1 - x) * (1 + x + x ^ 2)) +
        P * (1 + x) * J2 * ((1 - x) * (1 + x + x ^ 2))
      = 2 * P * (1 - x ^ 2) * (1 - x) * (J1 * (1 + x + x ^ 2)) +
        P * (1 + x) * (1 + x + x ^ 2) * (J2 * (1 - x)) := by ring
    _ = 3 * P * (1 + x ^ 3) := by rw [hJ1, hJ2]; ring
    _ = 3 * (P * (1 + x ^ 3)) * ((J2 * (1 - x)) * (J1 * (1 + x + x ^ 2))) := by
        rw [hJ1, hJ2]; ring
    _ = _ := by ring

/-- Catalog ID: LN_p015_mt3_01
`(2/3) ρ(-q) + (1/3) ω(-q) = f(-q³, -q⁹)² / (q²; q²)_∞` (cleared-denominator form over any
commutative ring `R`: `(q²; q²)_∞ * (2 ρ(-q) + ω(-q)) = 3 ψ_θ(-q³)²`, where
`ψ_θ(-q³) = f(-q³, -q⁹)` by `negSubst_ramanujanPsi_eq_jtpPowSeries_four_one`). -/
theorem LN_p015_mt3_01_cleared :
    eulerProdPow R 2 * (2 * negSubst R (rho3 R) + negSubst R (omega3 R)) =
      3 * (negSubst R (ramanujanPsi R)).expand 3 (by decide) ^ 2 := by
  have h := congrArg (negSubst R) (watson_two_rho3_add_omega3 R)
  have hev2 : negSubst R (eulerProdPow R 2) = eulerProdPow R 2 := by
    rw [eulerProdPow_eq_expand R (by decide)]
    simpa using negSubst_expand_two_mul R (k := 1) one_ne_zero (eulerProd R)
  have hodd3 : negSubst R ((ramanujanPsi R).expand 3 (by decide)) =
      (negSubst R (ramanujanPsi R)).expand 3 (by decide) := by
    ext n
    by_cases hdiv : 3 ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      rw [coeff_negSubst, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
        coeff_negSubst, show 3 * m = 2 * m + m by ring, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul]
    · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hdiv,
        PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hdiv, mul_zero]
  simpa [map_mul, map_add, map_pow, map_ofNat, hev2, hodd3] using h

/-- Catalog ID: LN_p015_mt3_01
`(2/3) ρ(-q) + (1/3) ω(-q) = f(-q³, -q⁹)² / (q²; q²)_∞` over any field `K` of characteristic `0`. -/
theorem LN_p015_mt3_01 {K : Type*} [Field K] [CharZero K] :
    PowerSeries.C (2 / 3 : K) * negSubst K (rho3 K) +
        PowerSeries.C (3⁻¹ : K) * negSubst K (omega3 K) =
      (negSubst K (ramanujanPsi K)).expand 3 (by decide) ^ 2 * (eulerProdPow K 2)⁻¹ := by
  have hcc := constantCoeff_eulerProdPow K (k := 2) (by decide)
  have h3 : PowerSeries.C (3⁻¹ : K) * (3 : K⟦X⟧) = 1 := by
    rw [show (3 : K⟦X⟧) = PowerSeries.C (3 : K) by rw [map_ofNat], ← map_mul,
      inv_mul_cancel₀ (by norm_num : (3 : K) ≠ 0), map_one]
  have h23 : PowerSeries.C (2 / 3 : K) = PowerSeries.C (3⁻¹ : K) * (2 : K⟦X⟧) := by
    rw [show (2 : K⟦X⟧) = PowerSeries.C (2 : K) by rw [map_ofNat], ← map_mul, div_eq_inv_mul,
      mul_comm]
  apply (isUnit_eulerProdPow K (k := 2) (by decide)).mul_left_cancel
  have h := congrArg (PowerSeries.C (3⁻¹ : K) * ·) (LN_p015_mt3_01_cleared K)
  rw [← invOfUnit_eq_inv hcc]
  have hi := mul_invOfUnit_of_eq_one hcc
  calc eulerProdPow K 2 * (PowerSeries.C (2 / 3 : K) * negSubst K (rho3 K) +
        PowerSeries.C (3⁻¹ : K) * negSubst K (omega3 K))
      = PowerSeries.C (3⁻¹ : K) * (eulerProdPow K 2 *
          (2 * negSubst K (rho3 K) + negSubst K (omega3 K))) := by rw [h23]; ring
    _ = (PowerSeries.C (3⁻¹ : K) * (3 : K⟦X⟧)) *
          (negSubst K (ramanujanPsi K)).expand 3 (by decide) ^ 2 := by rw [h]; ring
    _ = (eulerProdPow K 2 * PowerSeries.invOfUnit (eulerProdPow K 2) 1) *
          (negSubst K (ramanujanPsi K)).expand 3 (by decide) ^ 2 := by rw [h3, hi]
    _ = _ := by ring

/-- The cubic mock-theta series from Lost Notebook p. 17, line 3 (under `q ↦ q³`):
`∑_{n ≥ 0} q^{3n²} / ((-q; q³)_{n+1} (-q²; q³)_n)`. -/
noncomputable def mockThetaCubicSeries : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (3 * n * n) *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 3) (n + 1) *
      qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 3) n) 1

/-- Catalog ID: LN_p017_mt3_02
`∑_{n ≥ 0} q^{3n²} / ((-q; q³)_{n+1} (-q²; q³)_n) = 1 - (1/4) f(q³) + (1/4) φ_θ(-q)² / (q³; q³)_∞`
(cleared-denominator form over any commutative ring `R`:
`(q³; q³)_∞ * (4 C₃(q) + f(q³) - 4) = φ_θ(-q)²`). -/
theorem LN_p017_mt3_02_cleared :
    eulerProdPow R 3 * (4 * mockThetaCubicSeries R + (f3 R).expand 3 (by decide) - 4) =
      negSubst R (ramanujanPhi R) ^ 2 := by
  have hq3 : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have h1X : (1 + (X : R⟦X⟧)).constantCoeff = 1 := by simp
  -- Step 1: Apply `universalMaster` at `z = -X, w = -X², q = X³`
  have hm := universalMaster (R := R) (z := (-X : R⟦X⟧)) (w := (-((X : R⟦X⟧) ^ 2)))
    (q := ((X : R⟦X⟧) ^ 3)) (by simp) hq3 (by ring)
    (isBaileyPair_unit_expand (R := R) (k := 3) (by decide))
  have hLHS : psSum (fun n ↦ ((X : R⟦X⟧) ^ 3) ^ (n * n) *
      PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 3)) (X ^ 3) n *
        qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 3) n) 1) =
      (1 + (X : R⟦X⟧)) * mockThetaCubicSeries R := by
    have hord : ∀ n d, d < n →
        ((X : R⟦X⟧) ^ (3 * n * n) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 3) (n + 1) *
            qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 3) n) 1).coeff d = 0 := by
      intro n d hd
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith)]
    rw [mockThetaCubicSeries, ← psSum_mul_left (1 + (X : R⟦X⟧)) hord]
    refine psSum_congr fun n ↦ ?_
    have hsplit : qPochhammer (-X : R⟦X⟧) (X ^ 3) (n + 1) =
        (1 + (X : R⟦X⟧)) * qPochhammer ((-X : R⟦X⟧) * (X ^ 3)) (X ^ 3) n := by
      simpa [sub_neg_eq_add] using qPochhammer_succ' (-X : R⟦X⟧) (X ^ 3) n
    have hcc1 := constantCoeff_qPochhammer_mul_eq_one (a := (-X : R⟦X⟧)) hq3 n
    have hcc2 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 3))
      (by simp : (-((X : R⟦X⟧) ^ 2)).constantCoeff = 0) n
    rw [hsplit,
      show (1 + (X : R⟦X⟧)) * qPochhammer ((-X : R⟦X⟧) * (X ^ 3)) (X ^ 3) n *
          qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 3) n =
        (1 + (X : R⟦X⟧)) * (qPochhammer ((-X : R⟦X⟧) * (X ^ 3)) (X ^ 3) n *
          qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 3) n) by ring,
      ← invOfUnit_mul_invOfUnit h1X (by rw [map_mul, hcc1, hcc2, mul_one]), ← pow_mul,
      show 3 * (n * n) = 3 * n * n by ring]
    have hi := mul_invOfUnit_of_eq_one h1X
    calc (X : R⟦X⟧) ^ (3 * n * n) *
          PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 3)) (X ^ 3) n *
            qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 3) n) 1
        = ((1 + (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1) *
            ((X : R⟦X⟧) ^ (3 * n * n) *
              PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 3)) (X ^ 3) n *
                qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 3) n) 1) := by rw [hi, one_mul]
      _ = _ := by ring
  rw [hLHS] at hm
  -- Step 2: Cancel `1 + X` and partial-fraction
  have hord_s : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
        (1 + ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
          (1 - (-((X : R⟦X⟧) ^ 2)) * ((X : R⟦X⟧) ^ 3) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
            (1 - (-((X : R⟦X⟧) ^ 2)) * ((X : R⟦X⟧) ^ 3) ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
            (1 - (-((X : R⟦X⟧) ^ 2)) * ((X : R⟦X⟧) ^ 3) ^ s)) 1) *
          ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
    rw [hre]
    have hge : 2 * (d + 2) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt hq3 (by omega)
  have hpf : ∀ s : ℕ, ((X : R⟦X⟧) ^ 3 - (-((X : R⟦X⟧) ^ 2))) * (1 + ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
      PowerSeries.invOfUnit ((1 - (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ (s + 1)) *
        (1 - (-((X : R⟦X⟧) ^ 2)) * ((X : R⟦X⟧) ^ 3) ^ s)) 1 =
      (X : R⟦X⟧) ^ 3 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 +
        (X : R⟦X⟧) ^ 2 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1 := by
    intro s
    have h1 : 1 - (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ (s + 1) = 1 + X ^ (3 * s + 4) := by
      rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']; rfl
    have h2 : 1 - (-((X : R⟦X⟧) ^ 2)) * ((X : R⟦X⟧) ^ 3) ^ s = 1 + X ^ (3 * s + 2) := by
      rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]; congr 2; ring
    have h3 : ((X : R⟦X⟧) ^ 3) ^ (s + 1) = X ^ (3 * s + 3) := by rw [← pow_mul]; rfl
    have hcc1 : (1 + (X : R⟦X⟧) ^ (3 * s + 4)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 3 * s + 4 ≠ 0)]
    have hcc2 : (1 + (X : R⟦X⟧) ^ (3 * s + 2)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 3 * s + 2 ≠ 0)]
    rw [h1, h2, h3, sub_neg_eq_add, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    apply ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2)).mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one hcc1
    have hi2 := invOfUnit_mul_of_eq_one hcc2
    have hx1 : (X : R⟦X⟧) ^ 3 * X ^ (3 * s + 2) = X ^ 2 * X ^ (3 * s + 3) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hx2 : (X : R⟦X⟧) ^ 2 * X ^ (3 * s + 4) = X ^ 3 * X ^ (3 * s + 3) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    calc ((X : R⟦X⟧) ^ 3 + X ^ 2) * (1 + X ^ (3 * s + 3)) *
          (PowerSeries.invOfUnit (1 + X ^ (3 * s + 4)) 1 * PowerSeries.invOfUnit (1 + X ^ (3 * s + 2)) 1) *
          ((1 + X ^ (3 * s + 4)) * (1 + X ^ (3 * s + 2)))
        = ((X : R⟦X⟧) ^ 3 + X ^ 2) * (1 + X ^ (3 * s + 3)) *
            ((PowerSeries.invOfUnit (1 + X ^ (3 * s + 4)) 1 * (1 + X ^ (3 * s + 4))) *
              (PowerSeries.invOfUnit (1 + X ^ (3 * s + 2)) 1 * (1 + X ^ (3 * s + 2)))) := by ring
      _ = (X : R⟦X⟧) ^ 3 * (1 + X ^ (3 * s + 2)) + X ^ 2 * (1 + X ^ (3 * s + 4)) := by
            rw [hi1, hi2, mul_one, mul_one]; linear_combination -hx1 - hx2
      _ = (X : R⟦X⟧) ^ 3 * (PowerSeries.invOfUnit (1 + X ^ (3 * s + 4)) 1 * (1 + X ^ (3 * s + 4))) *
            (1 + X ^ (3 * s + 2)) +
          X ^ 2 * (PowerSeries.invOfUnit (1 + X ^ (3 * s + 2)) 1 * (1 + X ^ (3 * s + 2))) *
            (1 + X ^ (3 * s + 4)) := by rw [hi1, hi2]; ring
      _ = _ := by ring
  -- Step 3: Split off `eulerProdPow R 3` from `eulerProdPow R 3 * mockThetaCubicSeries R`
  have hC3 : eulerProdPow R 3 * mockThetaCubicSeries R =
      eulerProdPow R 3 -
        (X : R⟦X⟧) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 -
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 4) * (3 * s + 5) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 +
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1) := by
    have hdiv : eulerProdPow R 3 * mockThetaCubicSeries R =
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 +
          psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) *
            ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
            ((X : R⟦X⟧) ^ 3 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 +
              (X : R⟦X⟧) ^ 2 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1)) := by
      apply (isUnit_of_constantCoeff_eq_one h1X).mul_left_cancel
      rw [show (1 + (X : R⟦X⟧)) * (eulerProdPow R 3 * mockThetaCubicSeries R) =
        qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 3) * ((1 + X) * mockThetaCubicSeries R) by
          rw [eulerProdPow]; ring, hm, mul_add, mul_invOfUnit_of_eq_one h1X, sub_neg_eq_add]
      congr 1
      rw [mul_assoc, ← psSum_mul_left ((X : R⟦X⟧) ^ 3 - (-((X : R⟦X⟧) ^ 2))) hord_s]
      congr 1
      refine psSum_congr fun s ↦ ?_
      rw [← hpf s]; ring
    rw [hdiv, eulerProdPow_eq_pentagonal_psSum (R := R) (k := 3) (by decide)]
    have hinv1 : PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 =
        1 - (X : R⟦X⟧) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one h1X).mul_left_cancel
      have hi := mul_invOfUnit_of_eq_one h1X
      linear_combination (1 + X) * hi
    conv_lhs => rw [hinv1]
    have hsub_eq : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) *
          ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          ((X : R⟦X⟧) ^ 3 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 +
            (X : R⟦X⟧) ^ 2 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1)) =
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 3) ^ ((s + 1) * (3 * (s + 1) - 1) / 2) *
          (1 + ((X : R⟦X⟧) ^ 3) ^ (s + 1))) -
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 4) * (3 * s + 5) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 +
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1) := by
      rw [← psSum_sub]
      refine psSum_congr fun s ↦ ?_
      have hcc1 : (1 + (X : R⟦X⟧) ^ (3 * s + 4)).constantCoeff = 1 := by
        simp [map_pow, zero_pow (by omega : 3 * s + 4 ≠ 0)]
      have hcc2 : (1 + (X : R⟦X⟧) ^ (3 * s + 2)).constantCoeff = 1 := by
        simp [map_pow, zero_pow (by omega : 3 * s + 2 ≠ 0)]
      have h2a : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
        rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
        · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      have h2b : 2 ∣ (s + 1) * (3 * (s + 1) - 1) := by
        rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact ⟨t * (3 * (t + t) - 1), by ring⟩
        · rw [ht, show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]
          exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
      have h2c : 2 ∣ (3 * s + 4) * (3 * s + 5) := (Nat.even_mul_succ_self (3 * s + 4)).two_dvd
      have h2d : 2 ∣ (3 * s + 2) * (3 * s + 3) := (Nat.even_mul_succ_self (3 * s + 2)).two_dvd
      have hge : 2 ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
      have he1 : 3 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 3 =
          3 * ((s + 1) * (3 * (s + 1) - 1) / 2) + 3 * (s + 1) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (s + 1) * (3 * (s + 1) + 1) = (s + 1) * (3 * s + 2) + 2 * (s + 1) := by ring
        rw [h3] at h2b ⊢; omega
      have he2 : 3 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 2 =
          3 * ((s + 1) * (3 * (s + 1) - 1) / 2) + (3 * s + 2) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (s + 1) * (3 * (s + 1) + 1) = (s + 1) * (3 * s + 2) + 2 * (s + 1) := by ring
        rw [h3] at h2b ⊢; omega
      have he3 : (3 * s + 4) * (3 * s + 5) / 2 =
          3 * ((s + 1) * (3 * (s + 1) - 1) / 2) + 3 * (s + 1) + (3 * s + 4) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (3 * s + 4) * (3 * s + 5) = 3 * ((s + 1) * (3 * s + 2)) + 6 * (s + 1) + 2 * (3 * s + 4) := by ring
        rw [h3] at h2b ⊢; omega
      have he4 : (3 * s + 2) * (3 * s + 3) / 2 = 3 * ((s + 1) * (3 * (s + 1) - 1) / 2) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (3 * s + 2) * (3 * s + 3) = 3 * ((s + 1) * (3 * s + 2)) := by ring
        rw [h3] at h2b ⊢; omega
      have hJ1 : (1 + (X : R⟦X⟧) ^ (3 * s + 4)) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 = 1 :=
        mul_invOfUnit_of_eq_one hcc1
      have hJ2 : (1 + (X : R⟦X⟧) ^ (3 * s + 2)) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1 = 1 :=
        mul_invOfUnit_of_eq_one hcc2
      rw [← pow_mul (X : R⟦X⟧) 3, ← pow_mul (X : R⟦X⟧) 3, ← pow_mul (X : R⟦X⟧) 3,
        mul_add,
        show (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) *
          ((X : R⟦X⟧) ^ 3 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1) =
          (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X ^ 3) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 by ring,
        ← pow_add, he1,
        show (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) *
          ((X : R⟦X⟧) ^ 2 * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1) =
          (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X ^ 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1 by ring,
        ← pow_add, he2, he3, he4,
        pow_add (X : R⟦X⟧) (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) (3 * (s + 1)),
        pow_add (X : R⟦X⟧) (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) (3 * s + 2),
        pow_add (X : R⟦X⟧) (3 * ((s + 1) * (3 * (s + 1) - 1) / 2) + 3 * (s + 1)) (3 * s + 4),
        pow_add (X : R⟦X⟧) (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) (3 * (s + 1))]
      have halg : ∀ (A u v1 v2 J1 J2 : R⟦X⟧),
          (1 + v1) * J1 = 1 → (1 + v2) * J2 = 1 →
          A * u * J1 + A * v2 * J2 = A * (1 + u) - (A * u * v1 * J1 + A * J2) := by
        intro A u v1 v2 J1 J2 h1 h2
        linear_combination A * u * h1 + A * h2
      have hre1 : (-1 : R⟦X⟧) ^ (s + 1) *
            ((X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) * X ^ (3 * (s + 1))) =
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) *
            X ^ (3 * (s + 1)) := (mul_assoc _ _ _).symm
      have hre2 : (-1 : R⟦X⟧) ^ (s + 1) *
            ((X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) * X ^ (3 * s + 2)) =
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) *
            X ^ (3 * s + 2) := (mul_assoc _ _ _).symm
      have hre3 : (-1 : R⟦X⟧) ^ (s + 1) *
            ((X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) * X ^ (3 * (s + 1)) * X ^ (3 * s + 4)) =
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) - 1) / 2)) *
            X ^ (3 * (s + 1)) * X ^ (3 * s + 4) := by ring
      rw [hre1, hre2, hre3]
      exact halg _ _ _ _ _ _ hJ1 hJ2
    rw [hsub_eq]; ring
  -- Step 4: Combine `4 * hC3` + `(f3 R).expand 3` and match `lambert_phi_neg_sq` via `psSum_mod_three`!
  have hf3_exp : eulerProdPow R 3 * (f3 R).expand 3 (by decide) =
      1 + 4 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) + 1) / 2)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1) := by
    have hord : ∀ s d, d < s →
        ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1).coeff d = 0 := by
      intro s d hd
      have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
            PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1 =
          ((-1 : R⟦X⟧) ^ (s + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) *
            (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) := by ring
      rw [hre]
      have hge : 2 * (d + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
    have h := congrArg (PowerSeries.expand 3 (by decide)) (watson_f3 R)
    rw [map_mul, ← eulerProdPow_eq_expand R (by decide), map_add, map_one, map_mul, map_ofNat,
      expand_psSum (by decide) hord] at h
    rw [h]; congr 2; refine psSum_congr fun s ↦ ?_
    have hcc : (1 + (X : R⟦X⟧) ^ (s + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero s)]
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one _ hcc, map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hlam : negSubst R (ramanujanPhi R) ^ 2 =
      1 + 4 * (-(X : R⟦X⟧) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 -
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 4) * (3 * s + 5) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1 +
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1) +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) + 1) / 2)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1)) := by
    rw [lambert_phi_neg_sq]
    congr 2
    have hordL : ∀ s d, d < s →
        ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1).coeff d = 0 := by
      intro s d hd
      have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
            PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1 =
          ((-1 : R⟦X⟧) ^ (s + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) *
            (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) := by ring
      rw [hre]
      have hge : 2 * (d + 1) ≤ (s + 1) * (s + 2) := by nlinarith
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
    rw [psSum_mod_three hordL]
    have hord0 : ∀ k d, d < k →
        ((-1 : R⟦X⟧) ^ (3 * k + 1) * (X : R⟦X⟧) ^ ((3 * k + 1) * (3 * k + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * k + 1)) 1).coeff d = 0 :=
      fun k d hd ↦ hordL (3 * k) d (by omega)
    rw [psSum_succ hord0]
    have h0 : (-1 : R⟦X⟧) ^ (3 * 0 + 1) * (X : R⟦X⟧) ^ ((3 * 0 + 1) * (3 * 0 + 2) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * 0 + 1)) 1 =
        -(X : R⟦X⟧) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 := by simp
    have hS0 : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (3 * (s + 1) + 1) *
          (X : R⟦X⟧) ^ ((3 * (s + 1) + 1) * (3 * (s + 1) + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1) + 1)) 1) =
        -psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 4) * (3 * s + 5) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 4)) 1) := by
      rw [← psSum_neg]; refine psSum_congr fun s ↦ ?_
      have hpow : (-1 : R⟦X⟧) ^ (3 * (s + 1) + 1) = -((-1 : R⟦X⟧) ^ (s + 1)) := by
        rw [show 3 * (s + 1) + 1 = 2 * (s + 1) + (s + 1) + 1 by ring, pow_succ, pow_add,
          pow_mul, neg_one_sq, one_pow]; ring
      rw [hpow, show 3 * (s + 1) + 1 = 3 * s + 4 by ring, show 3 * (s + 1) + 2 = 3 * s + 5 by ring]
      ring
    have hS1 : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (3 * s + 1 + 1) *
          (X : R⟦X⟧) ^ ((3 * s + 1 + 1) * (3 * s + 1 + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 1 + 1)) 1) =
        -psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2)) 1) := by
      rw [← psSum_neg]; refine psSum_congr fun s ↦ ?_
      have hpow : (-1 : R⟦X⟧) ^ (3 * s + 1 + 1) = -((-1 : R⟦X⟧) ^ (s + 1)) := by
        rw [show 3 * s + 1 + 1 = 2 * s + (s + 1) + 1 by ring, pow_succ, pow_add,
          pow_mul, neg_one_sq, one_pow]; ring
      rw [hpow, show 3 * s + 1 + 1 = 3 * s + 2 by ring, show 3 * s + 1 + 2 = 3 * s + 3 by ring]
      ring
    have hS2 : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (3 * s + 2 + 1) *
          (X : R⟦X⟧) ^ ((3 * s + 2 + 1) * (3 * s + 2 + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * s + 2 + 1)) 1) =
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * ((s + 1) * (3 * (s + 1) + 1) / 2)) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (3 * (s + 1))) 1) := by
      refine psSum_congr fun s ↦ ?_
      have hpow : (-1 : R⟦X⟧) ^ (3 * s + 2 + 1) = (-1 : R⟦X⟧) ^ (s + 1) := by
        rw [show 3 * s + 2 + 1 = 2 * (s + 1) + (s + 1) by ring, pow_add,
          pow_mul, neg_one_sq, one_pow, one_mul]
      have hexp : (3 * s + 2 + 1) * (3 * s + 2 + 2) / 2 = 3 * ((s + 1) * (3 * (s + 1) + 1) / 2) := by
        have h2a : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
          rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
        have hmul : (3 * s + 2 + 1) * (3 * s + 2 + 2) = 3 * ((s + 1) * (3 * (s + 1) + 1)) := by ring
        omega
      rw [hpow, hexp, show 3 * s + 2 + 1 = 3 * (s + 1) by ring]
    rw [h0, hS0, hS1, hS2, psSum_add]; ring
  rw [hlam]
  linear_combination 4 * hC3 + hf3_exp

/-- Catalog ID: LN_p017_mt3_02
`∑_{n ≥ 0} q^{3n²} / ((-q; q³)_{n+1} (-q²; q³)_n) = 1 - (1/4) f(q³) + (1/4) φ_θ(-q)² / (q³; q³)_∞`
over any field `K` of characteristic `0`. -/
theorem LN_p017_mt3_02 {K : Type*} [Field K] [CharZero K] :
    mockThetaCubicSeries K =
      1 - PowerSeries.C (4⁻¹ : K) * (f3 K).expand 3 (by decide) +
        PowerSeries.C (4⁻¹ : K) * (negSubst K (ramanujanPhi K) ^ 2 * (eulerProdPow K 3)⁻¹) := by
  have hcc := constantCoeff_eulerProdPow K (k := 3) (by decide)
  have h4 : PowerSeries.C (4⁻¹ : K) * (4 : K⟦X⟧) = 1 := by
    rw [show (4 : K⟦X⟧) = PowerSeries.C (4 : K) by rw [map_ofNat], ← map_mul,
      inv_mul_cancel₀ (by norm_num : (4 : K) ≠ 0), map_one]
  apply (isUnit_eulerProdPow K (k := 3) (by decide)).mul_left_cancel
  have h := congrArg (PowerSeries.C (4⁻¹ : K) * ·) (LN_p017_mt3_02_cleared K)
  have hcancel : eulerProdPow K 3 * (negSubst K (ramanujanPhi K) ^ 2 * (eulerProdPow K 3)⁻¹) =
      negSubst K (ramanujanPhi K) ^ 2 := by
    rw [← invOfUnit_eq_inv hcc, mul_comm (negSubst K (ramanujanPhi K) ^ 2), ← mul_assoc,
      mul_invOfUnit_of_eq_one hcc, one_mul]
  rw [mul_add, mul_sub, mul_one,
    show eulerProdPow K 3 *
        (PowerSeries.C (4⁻¹ : K) * (negSubst K (ramanujanPhi K) ^ 2 * (eulerProdPow K 3)⁻¹)) =
      PowerSeries.C (4⁻¹ : K) *
        (eulerProdPow K 3 * (negSubst K (ramanujanPhi K) ^ 2 * (eulerProdPow K 3)⁻¹)) by ring,
    hcancel]
  linear_combination h - (eulerProdPow K 3 * mockThetaCubicSeries K - eulerProdPow K 3) * h4

/-- The sextic mock-theta series from Lost Notebook p. 17, line 4 (under `q ↦ q⁶`):
`∑_{n ≥ 0} q^{6n²} / ((q; q⁶)_{n+1} (q⁵; q⁶)_n)`. -/
noncomputable def mockThetaSexticSeries : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (6 * n * n) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 6) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ 5) (X ^ 6) n) 1

/-- Catalog ID: LN_p017_mt3_03
`∑_{n ≥ 0} q^{6n²} / ((q; q⁶)_{n+1} (q⁵; q⁶)_n) = 1/2 + (1/2) q² ω(q³) + (1/2) ψ_θ(q)² / (q⁶; q⁶)_∞`
(cleared-denominator form over any commutative ring `R`:
`(q⁶; q⁶)_∞ * (2 C₆(q) - q² ω(q³) - 1) = ψ_θ(q)²`). -/
theorem LN_p017_mt3_03_cleared :
    eulerProdPow R 6 * (2 * mockThetaSexticSeries R - X ^ 2 * (omega3 R).expand 3 (by decide) - 1) =
      ramanujanPsi R ^ 2 := by
  have hq6 : ((X : R⟦X⟧) ^ 6).constantCoeff = 0 := by simp
  have hq5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  -- Step 1: Apply `universalMaster` at `z = X, w = X⁵, q = X⁶`
  have hm := universalMaster (R := R) (z := (X : R⟦X⟧)) (w := ((X : R⟦X⟧) ^ 5))
    (q := ((X : R⟦X⟧) ^ 6)) hq5 hq6 (by ring)
    (isBaileyPair_unit_expand (R := R) (k := 6) (by decide))
  have hLHS : psSum (fun n ↦ ((X : R⟦X⟧) ^ 6) ^ (n * n) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 6)) (X ^ 6) n *
        qPochhammer ((X : R⟦X⟧) ^ 5) (X ^ 6) n) 1) =
      (1 - (X : R⟦X⟧)) * mockThetaSexticSeries R := by
    have hord : ∀ n d, d < n →
        ((X : R⟦X⟧) ^ (6 * n * n) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 6) (n + 1) *
            qPochhammer ((X : R⟦X⟧) ^ 5) (X ^ 6) n) 1).coeff d = 0 := by
      intro n d hd
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith)]
    rw [mockThetaSexticSeries, ← psSum_mul_left (1 - (X : R⟦X⟧)) hord]
    refine psSum_congr fun n ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) (X ^ 6) (n + 1) =
        (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) * (X ^ 6)) (X ^ 6) n :=
      qPochhammer_succ' (X : R⟦X⟧) (X ^ 6) n
    have hcc1 := constantCoeff_qPochhammer_mul_eq_one (a := (X : R⟦X⟧)) hq6 n
    have hcc2 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 6)) hq5 n
    rw [hsplit,
      show (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) * (X ^ 6)) (X ^ 6) n *
          qPochhammer ((X : R⟦X⟧) ^ 5) (X ^ 6) n =
        (1 - (X : R⟦X⟧)) * (qPochhammer ((X : R⟦X⟧) * (X ^ 6)) (X ^ 6) n *
          qPochhammer ((X : R⟦X⟧) ^ 5) (X ^ 6) n) by ring,
      ← invOfUnit_mul_invOfUnit h1X (by simp [hcc1, hcc2]), ← pow_mul,
      show 6 * (n * n) = 6 * n * n by ring]
    have hi := mul_invOfUnit_of_eq_one h1X
    calc (X : R⟦X⟧) ^ (6 * n * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 6)) (X ^ 6) n *
            qPochhammer ((X : R⟦X⟧) ^ 5) (X ^ 6) n) 1
        = ((1 - (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1) *
            ((X : R⟦X⟧) ^ (6 * n * n) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 6)) (X ^ 6) n *
                qPochhammer ((X : R⟦X⟧) ^ 5) (X ^ 6) n) 1) := by rw [hi, one_mul]
      _ = _ := by ring
  rw [hLHS] at hm
  -- Step 2: Cancel `1 - X` and partial-fraction
  have hord_s : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
        (1 + ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
          (1 - ((X : R⟦X⟧) ^ 5) * ((X : R⟦X⟧) ^ 6) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
            (1 - ((X : R⟦X⟧) ^ 5) * ((X : R⟦X⟧) ^ 6) ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
            (1 - ((X : R⟦X⟧) ^ 5) * ((X : R⟦X⟧) ^ 6) ^ s)) 1) *
          ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
    rw [hre]
    have hge : 2 * (d + 2) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt hq6 (by omega)
  have hpf : ∀ s : ℕ, ((X : R⟦X⟧) ^ 6 - (X : R⟦X⟧) ^ 5) * (1 + ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
      PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ (s + 1)) *
        (1 - ((X : R⟦X⟧) ^ 5) * ((X : R⟦X⟧) ^ 6) ^ s)) 1 =
      (X : R⟦X⟧) ^ 6 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
        (X : R⟦X⟧) ^ 5 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1 := by
    intro s
    have h1 : 1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 6) ^ (s + 1) = 1 - X ^ (6 * s + 7) := by
      rw [← pow_mul, ← pow_succ']; rfl
    have h2 : 1 - ((X : R⟦X⟧) ^ 5) * ((X : R⟦X⟧) ^ 6) ^ s = 1 - X ^ (6 * s + 5) := by
      rw [← pow_mul, ← pow_add]; congr 2; ring
    have h3 : ((X : R⟦X⟧) ^ 6) ^ (s + 1) = X ^ (6 * s + 6) := by rw [← pow_mul]; rfl
    have hcc1 : (1 - (X : R⟦X⟧) ^ (6 * s + 7)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 6 * s + 7 ≠ 0)]
    have hcc2 : (1 - (X : R⟦X⟧) ^ (6 * s + 5)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 6 * s + 5 ≠ 0)]
    rw [h1, h2, h3, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    apply ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2)).mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one hcc1
    have hi2 := invOfUnit_mul_of_eq_one hcc2
    have hx1 : (X : R⟦X⟧) ^ 6 * X ^ (6 * s + 5) = X ^ 5 * X ^ (6 * s + 6) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hx2 : (X : R⟦X⟧) ^ 5 * X ^ (6 * s + 7) = X ^ 6 * X ^ (6 * s + 6) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    calc ((X : R⟦X⟧) ^ 6 - X ^ 5) * (1 + X ^ (6 * s + 6)) *
          (PowerSeries.invOfUnit (1 - X ^ (6 * s + 7)) 1 * PowerSeries.invOfUnit (1 - X ^ (6 * s + 5)) 1) *
          ((1 - X ^ (6 * s + 7)) * (1 - X ^ (6 * s + 5)))
        = ((X : R⟦X⟧) ^ 6 - X ^ 5) * (1 + X ^ (6 * s + 6)) *
            ((PowerSeries.invOfUnit (1 - X ^ (6 * s + 7)) 1 * (1 - X ^ (6 * s + 7))) *
              (PowerSeries.invOfUnit (1 - X ^ (6 * s + 5)) 1 * (1 - X ^ (6 * s + 5)))) := by ring
      _ = (X : R⟦X⟧) ^ 6 * (1 - X ^ (6 * s + 5)) - X ^ 5 * (1 - X ^ (6 * s + 7)) := by
            rw [hi1, hi2, mul_one, mul_one]; linear_combination hx1 - hx2
      _ = (X : R⟦X⟧) ^ 6 * (PowerSeries.invOfUnit (1 - X ^ (6 * s + 7)) 1 * (1 - X ^ (6 * s + 7))) *
            (1 - X ^ (6 * s + 5)) -
          X ^ 5 * (PowerSeries.invOfUnit (1 - X ^ (6 * s + 5)) 1 * (1 - X ^ (6 * s + 5))) *
            (1 - X ^ (6 * s + 7)) := by rw [hi1, hi2]; ring
      _ = _ := by ring
  -- Step 3: Split off `eulerProdPow R 6` from `eulerProdPow R 6 * (2 * mockThetaSexticSeries R)`
  have hC6 : eulerProdPow R 6 * (2 * mockThetaSexticSeries R) =
      eulerProdPow R 6 +
        (1 + (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 3) * (3 * s + 4)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 7)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 5)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1) := by
    have hdiv : eulerProdPow R 6 * mockThetaSexticSeries R =
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
          psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) *
            ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
            ((X : R⟦X⟧) ^ 6 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
              (X : R⟦X⟧) ^ 5 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1)) := by
      apply (isUnit_of_constantCoeff_eq_one h1X).mul_left_cancel
      rw [show (1 - (X : R⟦X⟧)) * (eulerProdPow R 6 * mockThetaSexticSeries R) =
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6) * ((1 - X) * mockThetaSexticSeries R) by
          rw [eulerProdPow]; ring, hm, mul_add, mul_invOfUnit_of_eq_one h1X]
      congr 1
      rw [mul_assoc, ← psSum_mul_left ((X : R⟦X⟧) ^ 6 - (X : R⟦X⟧) ^ 5) hord_s]
      congr 1
      refine psSum_congr fun s ↦ ?_
      rw [← hpf s]; ring
    have hord_d : ∀ s d, d < s →
        ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          ((X : R⟦X⟧) ^ 6 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
            (X : R⟦X⟧) ^ 5 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1)).coeff d = 0 := by
      intro s d hd
      have hre : (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
            ((X : R⟦X⟧) ^ 6 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
              (X : R⟦X⟧) ^ 5 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1) =
          ((-1 : R⟦X⟧) ^ (s + 1) *
            ((X : R⟦X⟧) ^ 6 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
              (X : R⟦X⟧) ^ 5 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1)) *
            ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
      rw [hre]
      have hge : 2 * (d + 2) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
      exact coeff_mul_pow_eq_zero_of_lt hq6 (by omega)
    have hinv2 : 2 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 =
        1 + (1 + (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one h1X).mul_left_cancel
      have hi := mul_invOfUnit_of_eq_one h1X
      linear_combination (1 - X) * hi
    rw [show eulerProdPow R 6 * (2 * mockThetaSexticSeries R) =
      2 * (eulerProdPow R 6 * mockThetaSexticSeries R) by ring, hdiv, mul_add, hinv2,
      eulerProdPow_eq_pentagonal_psSum (R := R) (k := 6) (by decide),
      ← psSum_mul_left (2 : R⟦X⟧) hord_d]
    have hsum_eq : psSum (fun s ↦ (2 : R⟦X⟧) * ((-1 : R⟦X⟧) ^ (s + 1) *
          ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          ((X : R⟦X⟧) ^ 6 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
            (X : R⟦X⟧) ^ 5 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1))) =
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 6) ^ ((s + 1) * (3 * (s + 1) - 1) / 2) *
          (1 + ((X : R⟦X⟧) ^ 6) ^ (s + 1))) +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 3) * (3 * s + 4)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 7)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 5)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1) := by
      rw [← psSum_add]
      refine psSum_congr fun s ↦ ?_
      have hcc1 : (1 - (X : R⟦X⟧) ^ (6 * s + 7)).constantCoeff = 1 := by
        simp [map_pow, zero_pow (by omega : 6 * s + 7 ≠ 0)]
      have hcc2 : (1 - (X : R⟦X⟧) ^ (6 * s + 5)).constantCoeff = 1 := by
        simp [map_pow, zero_pow (by omega : 6 * s + 5 ≠ 0)]
      have h2a : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
        rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
        · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      have h2b : 2 ∣ (s + 1) * (3 * (s + 1) - 1) := by
        rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact ⟨t * (3 * (t + t) - 1), by ring⟩
        · rw [ht, show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]
          exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
      have hge : 2 ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
      have he1 : 6 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 6 =
          6 * ((s + 1) * (3 * (s + 1) - 1) / 2) + 6 * (s + 1) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (s + 1) * (3 * (s + 1) + 1) = (s + 1) * (3 * s + 2) + 2 * (s + 1) := by ring
        rw [h3] at h2b ⊢; omega
      have he2 : 6 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 5 =
          6 * ((s + 1) * (3 * (s + 1) - 1) / 2) + (6 * s + 5) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (s + 1) * (3 * (s + 1) + 1) = (s + 1) * (3 * s + 2) + 2 * (s + 1) := by ring
        rw [h3] at h2b ⊢; omega
      have he3 : (3 * s + 3) * (3 * s + 4) = 6 * ((s + 1) * (3 * (s + 1) - 1) / 2) + 6 * (s + 1) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (3 * s + 3) * (3 * s + 4) = 3 * ((s + 1) * (3 * s + 2)) + 6 * (s + 1) := by ring
        rw [h3] at h2b ⊢; omega
      have he4 : (3 * s + 2) * (3 * s + 3) = 6 * ((s + 1) * (3 * (s + 1) - 1) / 2) := by
        have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
        have hmul : (3 * s + 2) * (3 * s + 3) = 3 * ((s + 1) * (3 * s + 2)) := by ring
        rw [h3] at h2b ⊢; omega
      have hJ1 : (1 - (X : R⟦X⟧) ^ (6 * s + 7)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 = 1 :=
        mul_invOfUnit_of_eq_one hcc1
      have hJ2 : (1 - (X : R⟦X⟧) ^ (6 * s + 5)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1 = 1 :=
        mul_invOfUnit_of_eq_one hcc2
      rw [← pow_mul (X : R⟦X⟧) 6, ← pow_mul (X : R⟦X⟧) 6, ← pow_mul (X : R⟦X⟧) 6,
        mul_sub, mul_sub,
        show (2 : R⟦X⟧) * ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (6 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) *
          ((X : R⟦X⟧) ^ 6 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1)) =
          2 * (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (6 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X ^ 6) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 by ring,
        show (2 : R⟦X⟧) * ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (6 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) *
          ((X : R⟦X⟧) ^ 5 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1)) =
          2 * (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (6 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X ^ 5) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1 by ring,
        ← pow_add, he1, ← pow_add, he2, he3, he4, pow_add, pow_add]
      set A := (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (6 * ((s + 1) * (3 * (s + 1) - 1) / 2))
      set u := (X : R⟦X⟧) ^ (6 * (s + 1))
      set v1 := (X : R⟦X⟧) ^ (6 * s + 7)
      set v2 := (X : R⟦X⟧) ^ (6 * s + 5)
      set J1 := PowerSeries.invOfUnit (1 - v1) 1
      set J2 := PowerSeries.invOfUnit (1 - v2) 1
      have h1 : (1 - v1) * J1 = 1 := hJ1
      have h2 : (1 - v2) * J2 = 1 := hJ2
      linear_combination A * u * h1 + A * h2
    rw [hsum_eq]; ring
  -- Step 4: Expand `watson_omega3` by 3 and combine via `psSum_mod_three` on `lambert_psi_sq`!
  have hom3 : eulerProdPow R 6 * (X ^ 2 * (omega3 R).expand 3 (by decide)) =
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ s * (X : R⟦X⟧) ^ ((3 * s + 1) * (3 * s + 2)) *
        (1 + (X : R⟦X⟧) ^ (6 * s + 3)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 3)) 1) := by
    have hordW : ∀ m d, d < m →
        ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1).coeff d = 0 := by
      intro m d hd
      have hre : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1 =
          ((-1 : R⟦X⟧) ^ m * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) *
            (X : R⟦X⟧) ^ (3 * m * m + 3 * m) := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    have hordW3 : ∀ s d, d < s →
        (((-1 : R⟦X⟧) ^ s * (X : R⟦X⟧) ^ (3 * s * s + 3 * s) * (1 + (X : R⟦X⟧) ^ (2 * s + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1).expand 3 (by decide)).coeff d = 0 := by
      intro s d hd
      by_cases hdiv : 3 ∣ d
      · obtain ⟨k, rfl⟩ := hdiv
        rw [PowerSeries.coeff_expand_mul]
        exact hordW s k (by omega)
      · exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hdiv
    have h := congrArg (PowerSeries.expand 3 (by decide)) (watson_omega3 R)
    rw [map_mul, expand_eulerProdPow' (by decide) (by decide), expand_psSum (by decide) hordW] at h
    rw [show eulerProdPow R 6 * (X ^ 2 * (omega3 R).expand 3 (by decide)) =
      X ^ 2 * (eulerProdPow R 6 * (omega3 R).expand 3 (by decide)) by ring, h,
      ← psSum_mul_left ((X : R⟦X⟧) ^ 2) hordW3]
    refine psSum_congr fun s ↦ ?_
    have hcc : (1 - (X : R⟦X⟧) ^ (2 * s + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * s + 1 ≠ 0)]
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.expand_X,
      ← pow_mul, map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_invOfUnit_of_eq_one _ hcc, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
      show 3 * (2 * s + 1) = 6 * s + 3 by ring]
    calc (X : R⟦X⟧) ^ 2 * ((-1 : R⟦X⟧) ^ s * (X : R⟦X⟧) ^ (3 * (3 * s * s + 3 * s)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 3)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 3)) 1)
        = (-1 : R⟦X⟧) ^ s * ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ (3 * (3 * s * s + 3 * s))) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 3)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 3)) 1 := by ring
      _ = _ := by rw [← pow_add, show 2 + 3 * (3 * s * s + 3 * s) = (3 * s + 1) * (3 * s + 2) by ring]
  have hlam : ramanujanPsi R ^ 2 =
      (1 + (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 3) * (3 * s + 4)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 7)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1 -
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 5)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1) -
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ s * (X : R⟦X⟧) ^ ((3 * s + 1) * (3 * s + 2)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 3)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 3)) 1) := by
    rw [lambert_psi_sq]
    have hordL : ∀ m d, d < m →
        ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1).coeff d = 0 := by
      intro m d hd
      have hre : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1 =
          ((-1 : R⟦X⟧) ^ m * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) *
            (X : R⟦X⟧) ^ (m * (m + 1)) := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    rw [psSum_mod_three hordL]
    have hord0 : ∀ k d, d < k →
        ((-1 : R⟦X⟧) ^ (3 * k) * (X : R⟦X⟧) ^ (3 * k * (3 * k + 1)) * (1 + (X : R⟦X⟧) ^ (2 * (3 * k) + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (3 * k) + 1)) 1).coeff d = 0 :=
      fun k d hd ↦ hordL (3 * k) d (by omega)
    rw [psSum_succ hord0]
    have h0 : (-1 : R⟦X⟧) ^ (3 * 0) * (X : R⟦X⟧) ^ (3 * 0 * (3 * 0 + 1)) *
        (1 + (X : R⟦X⟧) ^ (2 * (3 * 0) + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (3 * 0) + 1)) 1 =
        (1 + (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 := by simp
    have hS0 : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (3 * (s + 1)) *
          (X : R⟦X⟧) ^ (3 * (s + 1) * (3 * (s + 1) + 1)) *
          (1 + (X : R⟦X⟧) ^ (2 * (3 * (s + 1)) + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (3 * (s + 1)) + 1)) 1) =
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 3) * (3 * s + 4)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 7)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 7)) 1) := by
      refine psSum_congr fun s ↦ ?_
      have hpow : (-1 : R⟦X⟧) ^ (3 * (s + 1)) = (-1 : R⟦X⟧) ^ (s + 1) := by
        rw [show 3 * (s + 1) = 2 * (s + 1) + (s + 1) by ring, pow_add, pow_mul, neg_one_sq,
          one_pow, one_mul]
      rw [hpow, show 3 * (s + 1) = 3 * s + 3 by ring, show 3 * s + 3 + 1 = 3 * s + 4 by ring,
        show 2 * (3 * s + 3) + 1 = 6 * s + 7 by ring]
    have hS1 : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (3 * s + 1) *
          (X : R⟦X⟧) ^ ((3 * s + 1) * (3 * s + 1 + 1)) *
          (1 + (X : R⟦X⟧) ^ (2 * (3 * s + 1) + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (3 * s + 1) + 1)) 1) =
        -psSum (fun s ↦ (-1 : R⟦X⟧) ^ s * (X : R⟦X⟧) ^ ((3 * s + 1) * (3 * s + 2)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 3)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 3)) 1) := by
      rw [← psSum_neg]; refine psSum_congr fun s ↦ ?_
      have hpow : (-1 : R⟦X⟧) ^ (3 * s + 1) = -((-1 : R⟦X⟧) ^ s) := by
        rw [show 3 * s + 1 = 2 * s + s + 1 by ring, pow_succ, pow_add, pow_mul, neg_one_sq,
          one_pow]; ring
      rw [hpow, show 3 * s + 1 + 1 = 3 * s + 2 by ring, show 2 * (3 * s + 1) + 1 = 6 * s + 3 by ring]
      ring
    have hS2 : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (3 * s + 2) *
          (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 2 + 1)) *
          (1 + (X : R⟦X⟧) ^ (2 * (3 * s + 2) + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * (3 * s + 2) + 1)) 1) =
        -psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((3 * s + 2) * (3 * s + 3)) *
          (1 + (X : R⟦X⟧) ^ (6 * s + 5)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (6 * s + 5)) 1) := by
      rw [← psSum_neg]; refine psSum_congr fun s ↦ ?_
      have hpow : (-1 : R⟦X⟧) ^ (3 * s + 2) = -((-1 : R⟦X⟧) ^ (s + 1)) := by
        rw [show 3 * s + 2 = 2 * s + (s + 1) + 1 by ring, pow_succ, pow_add, pow_mul, neg_one_sq,
          one_pow]; ring
      rw [hpow, show 3 * s + 2 + 1 = 3 * s + 3 by ring, show 2 * (3 * s + 2) + 1 = 6 * s + 5 by ring]
      ring
    rw [h0, hS0, hS1, hS2, psSum_sub]; ring
  rw [hlam]
  linear_combination hC6 - hom3

/-- Catalog ID: LN_p017_mt3_03
`∑_{n ≥ 0} q^{6n²} / ((q; q⁶)_{n+1} (q⁵; q⁶)_n) = 1/2 + (1/2) q² ω(q³) + (1/2) ψ_θ(q)² / (q⁶; q⁶)_∞`
over any field `K` of characteristic `0`. -/
theorem LN_p017_mt3_03 {K : Type*} [Field K] [CharZero K] :
    mockThetaSexticSeries K =
      PowerSeries.C (2⁻¹ : K) +
        PowerSeries.C (2⁻¹ : K) * (X ^ 2 * (omega3 K).expand 3 (by decide)) +
        PowerSeries.C (2⁻¹ : K) * (ramanujanPsi K ^ 2 * (eulerProdPow K 6)⁻¹) := by
  have hcc := constantCoeff_eulerProdPow K (k := 6) (by decide)
  have h2 : PowerSeries.C (2⁻¹ : K) * (2 : K⟦X⟧) = 1 := by
    rw [show (2 : K⟦X⟧) = PowerSeries.C (2 : K) by rw [map_ofNat], ← map_mul,
      inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one]
  apply (isUnit_eulerProdPow K (k := 6) (by decide)).mul_left_cancel
  have h := congrArg (PowerSeries.C (2⁻¹ : K) * ·) (LN_p017_mt3_03_cleared K)
  have hcancel : eulerProdPow K 6 * (ramanujanPsi K ^ 2 * (eulerProdPow K 6)⁻¹) =
      ramanujanPsi K ^ 2 := by
    rw [← invOfUnit_eq_inv hcc, mul_comm (ramanujanPsi K ^ 2), ← mul_assoc,
      mul_invOfUnit_of_eq_one hcc, one_mul]
  rw [mul_add, mul_add,
    show eulerProdPow K 6 *
        (PowerSeries.C (2⁻¹ : K) * (ramanujanPsi K ^ 2 * (eulerProdPow K 6)⁻¹)) =
      PowerSeries.C (2⁻¹ : K) *
        (eulerProdPow K 6 * (ramanujanPsi K ^ 2 * (eulerProdPow K 6)⁻¹)) by ring,
    hcancel]
  linear_combination h - (eulerProdPow K 6 * mockThetaSexticSeries K) * h2

end RemainingThirdOrder


end LostNotebook
