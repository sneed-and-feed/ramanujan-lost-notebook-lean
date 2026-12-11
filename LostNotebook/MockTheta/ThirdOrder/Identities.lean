/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.ThirdOrder.Helpers

/-!
# Third-Order Mock Theta Triad (`f, φ, ψ`) and `ν`/`ω` Relation

Formal proofs of `LN_p130_mt3_01`, `LN_p130_mt3_02`, `LN_p031_mt3_01`, and `LN_p031_mt3_03`
via the Heine–Euler limit transformation and q-binomial swap.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

open LostNotebook.MockTheta.ThirdOrderInternal

/-! ### Part 5: Third-Order `f, φ, ψ` Triad (`LN_p130_mt3_01`, `LN_p130_mt3_02`, `LN_p031_mt3_01`) -/

section MockThetaTriad

variable (R : Type*) [CommRing R]

private lemma neg_one_pow_sq (n : ℕ) : (-1 : R⟦X⟧) ^ (n * n) = (-1 : R⟦X⟧) ^ n := by
  have hev : Even (n * (n - 1)) := by
    cases n with
    | zero => simp
    | succ k => simpa [mul_comm] using Nat.even_mul_succ_self k
  obtain ⟨t, ht⟩ := hev
  have hsq : n * n = n + 2 * t := by
    cases n with
    | zero => simp at ht; omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at ht
      have : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by ring
      omega
  rw [hsq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Unified term `T_k = (-1; q)_k (-q^{k+1}; q²)_∞ / (q; q)_k * q^k` whose even and odd sums
give `(-q; q)_∞ / (q; q)_∞ * φ(-q)` and `-2 * (-q; q)_∞ / (q; q)_∞ * ψ(-q)` respectively. -/
private noncomputable def triadTerm (k : ℕ) : R⟦X⟧ :=
  qPochhammer (-1 : R⟦X⟧) X k * qPochhammerInf (-((X : R⟦X⟧) ^ (k + 1))) (X ^ 2) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 * (X : R⟦X⟧) ^ k

private lemma coeff_triadTerm_eq_zero_of_lt (k d : ℕ) (hd : d < k) :
    (triadTerm R k).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd

/-- Heine–Euler representation of `(-q; q)_∞ * φ(-q)` as `(q; q)_∞ * ∑_{m ≥ 0} T_{2m}`. -/
private lemma negPoch_mul_phi3_neg_eq_triadEven :
    qPochhammerInf (-X : R⟦X⟧) X * negSubst R (phi3 R) =
      eulerProd R * psSum (fun m ↦ triadTerm R (2 * m)) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hphi_neg : negSubst R (phi3 R) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) * (X : R⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer (-1 * ((X : R⟦X⟧) ^ 2)) (X ^ 2) n) 1) := by
    rw [phi3, negSubst_psSum]
    refine psSum_congr fun n ↦ ?_
    have hcc : (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) n
    rw [map_mul, map_pow, negSubst_X, negSubst_invOfUnit_of_eq_one hcc, negSubst_qPochhammer,
      map_neg, map_pow, negSubst_X, neg_sq, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow,
      neg_one_pow_sq, neg_one_mul]
    have hexp : 2 * (n * (n - 1) / 2) + n = n * n := by
      have h2 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have hmul : n * (n - 1) + n = n * n := by
        cases n with
        | zero => simp
        | succ k => simp; ring
      omega
    rw [← pow_mul, ← hexp, pow_add]
    ring
  have hhe := heine_limit_euler (d := (-1 : R⟦X⟧)) hq2 PowerSeries.constantCoeff_X
  rw [← hphi_neg, neg_one_mul] at hhe
  have hsplit_neg : qPochhammerInf (-X : R⟦X⟧) X =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) := by
    simpa [sq, neg_mul] using qPochhammerInf_split_even_odd (a := (-X : R⟦X⟧)) (q := X)
      PowerSeries.constantCoeff_X
  have hord_m : ∀ m d, d < m →
      (qPochhammer (-1 : R⟦X⟧) (X ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          qPochhammer (X : R⟦X⟧) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ 2) ^ m).coeff d = 0 :=
    fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hq2 hd
  calc qPochhammerInf (-X : R⟦X⟧) X * negSubst R (phi3 R)
      = qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) * negSubst R (phi3 R)) := by
          rw [hsplit_neg, mul_assoc]
    _ = qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
          (eulerProdPow R 2 * qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
            psSum (fun m ↦ qPochhammer (-1 : R⟦X⟧) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                qPochhammer (X : R⟦X⟧) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ 2) ^ m)) := by
          rw [hhe]; rfl
    _ = eulerProd R *
          (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
            psSum (fun m ↦ qPochhammer (-1 : R⟦X⟧) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                qPochhammer (X : R⟦X⟧) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ 2) ^ m)) := by
          rw [eulerProd_split_even_odd]; ring
    _ = eulerProd R * psSum (fun m ↦ triadTerm R (2 * m)) := by
          congr 1
          rw [← psSum_mul_left _ hord_m]
          refine psSum_congr fun m ↦ ?_
          have hshift := qPochhammerInf_eq_qPochhammer_mul_shift (a := (-X : R⟦X⟧)) hq2 m
          have hnegX : (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ m = -((X : R⟦X⟧) ^ (2 * m + 1)) := by
            rw [← pow_mul, neg_mul, ← pow_succ']
          have h2m_num : qPochhammer (-1 : R⟦X⟧) X (2 * m) =
              qPochhammer (-1 : R⟦X⟧) (X ^ 2) m * qPochhammer (-X : R⟦X⟧) (X ^ 2) m := by
            simpa [neg_one_mul] using qPochhammer_mul_two (-1 : R⟦X⟧) (X : R⟦X⟧) m
          have h2m_den : qPochhammer (X : R⟦X⟧) X (2 * m) =
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m * qPochhammer (X : R⟦X⟧) (X ^ 2) m := by
            rw [qPochhammer_mul_two, sq, mul_comm]
          rw [triadTerm, hshift, hnegX, h2m_num, h2m_den, ← pow_mul]
          ring

/-- Heine–Euler representation of `-2 * (-q; q)_∞ * ψ(-q)` as `(q; q)_∞ * ∑_{m ≥ 0} T_{2m+1}`. -/
private lemma neg_two_mul_negPoch_mul_psi3_neg_eq_triadOdd :
    -(2 : R⟦X⟧) * (qPochhammerInf (-X : R⟦X⟧) X * negSubst R (psi3 R)) =
      eulerProd R * psSum (fun m ↦ triadTerm R (2 * m + 1)) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq3 : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have h1nX : (1 + (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hpsi_neg : (1 + (X : R⟦X⟧)) * negSubst R (psi3 R) =
      -(X : R⟦X⟧) *
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) *
          ((X : R⟦X⟧) ^ 3) ^ n *
          PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1) := by
    have hord_n : ∀ n d, d < n →
        ((-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) * ((X : R⟦X⟧) ^ 3) ^ n *
          PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1).coeff d = 0 := by
      intro n d hd
      have hre : (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) * ((X : R⟦X⟧) ^ 3) ^ n *
            PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1 =
          ((-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1) *
            ((X : R⟦X⟧) ^ 3) ^ n := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt hq3 hd
    have hord_psi : ∀ n d, d < n →
        (negSubst R ((X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1)).coeff d = 0 := by
      intro n d hd
      rw [coeff_negSubst, PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith), mul_zero]
    rw [psi3, negSubst_psSum, ← psSum_mul_left (1 + (X : R⟦X⟧)) hord_psi,
      ← psSum_mul_left (-(X : R⟦X⟧)) hord_n]
    refine psSum_congr fun n ↦ ?_
    have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
    rw [map_mul, map_pow, negSubst_X, negSubst_invOfUnit_of_eq_one hcc, negSubst_qPochhammer,
      negSubst_X, map_pow, negSubst_X, neg_sq,
      qPochhammer_succ' (-X : R⟦X⟧) (X ^ 2) n, sub_neg_eq_add,
      ← invOfUnit_mul_invOfUnit h1nX (constantCoeff_qPochhammer_mul_eq_one hq2 n)]
    have hinv1 := mul_invOfUnit_of_eq_one h1nX
    have hexp : 2 * (n * (n - 1) / 2) + 3 * n + 1 = (n + 1) * (n + 1) := by
      have h2 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have hmul : n * (n - 1) + 3 * n + 1 = (n + 1) * (n + 1) := by
        cases n with
        | zero => simp
        | succ k => simp; ring
      omega
    have hpow : (-X : R⟦X⟧) ^ ((n + 1) * (n + 1)) =
        -(X : R⟦X⟧) * ((-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) * ((X : R⟦X⟧) ^ 3) ^ n) := by
      rw [show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, neg_one_pow_sq, pow_succ,
        ← pow_mul, ← pow_mul, ← hexp, pow_add, pow_add, pow_one]
      ring
    calc (1 + (X : R⟦X⟧)) *
          ((-X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
            (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1))
        = ((1 + (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1) *
            ((-X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1) := by ring
      _ = _ := by rw [hinv1, one_mul, hpow]; ring
  have hhe := heine_limit_euler (d := (-X : R⟦X⟧)) hq2 hq3
  have hshift_nX : qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      (1 + (X : R⟦X⟧)) * qPochhammerInf ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) := by
    simpa [sub_neg_eq_add] using qPochhammerInf_shift (a := (-X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) hq2
  have hsplit_neg : qPochhammerInf (-X : R⟦X⟧) X =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) := by
    simpa [sq, neg_mul] using qPochhammerInf_split_even_odd (a := (-X : R⟦X⟧)) (q := X)
      PowerSeries.constantCoeff_X
  have hshift_X : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) := by
    simpa [pow_succ'] using qPochhammerInf_shift (a := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) hq2
  have hord_m : ∀ m d, d < m →
      (qPochhammer (-X : R⟦X⟧) (X ^ 2) m *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
          qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ 2) ^ m).coeff d = 0 :=
    fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hq2 hd
  -- Multiply by `(1 - X)` (a unit) to clear the `(1 - X)` factor cleanly
  apply (isUnit_of_constantCoeff_eq_one h1X).mul_left_cancel
  calc (1 - (X : R⟦X⟧)) * (-(2 : R⟦X⟧) * (qPochhammerInf (-X : R⟦X⟧) X * negSubst R (psi3 R)))
      = (1 - (X : R⟦X⟧)) * (-(2 : R⟦X⟧) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
          (qPochhammerInf ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) * ((1 + (X : R⟦X⟧)) * negSubst R (psi3 R)))) := by
          rw [hsplit_neg, hshift_nX]; ring
    _ = (1 - (X : R⟦X⟧)) * ((2 : R⟦X⟧) * (X : R⟦X⟧) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
          (qPochhammerInf ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) *
            psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) *
              ((X : R⟦X⟧) ^ 3) ^ n *
              PowerSeries.invOfUnit (qPochhammer ((-X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1))) := by
          rw [hpsi_neg]; ring
    _ = (1 - (X : R⟦X⟧)) * ((2 : R⟦X⟧) * (X : R⟦X⟧) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
          (eulerProdPow R 2 * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 2) *
            psSum (fun m ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ 2) ^ m))) := by
          rw [hhe]; rfl
    _ = eulerProd R *
          ((2 : R⟦X⟧) * (X : R⟦X⟧) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
            psSum (fun m ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) m *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ 2) ^ m)) := by
          rw [eulerProd_split_even_odd, hshift_X]; ring
    _ = (1 - (X : R⟦X⟧)) * (eulerProd R * psSum (fun m ↦ triadTerm R (2 * m + 1))) := by
          have hsum_eq : (2 : R⟦X⟧) * (X : R⟦X⟧) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) *
              psSum (fun m ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) m *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                  qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ 2) ^ m) =
              (1 - (X : R⟦X⟧)) * psSum (fun m ↦ triadTerm R (2 * m + 1)) := by
            rw [← psSum_mul_left _ hord_m,
              ← psSum_mul_left (1 - (X : R⟦X⟧)) (fun m d hd ↦ coeff_triadTerm_eq_zero_of_lt R (2 * m + 1) d (by omega))]
            refine psSum_congr fun m ↦ ?_
            have hshift := qPochhammerInf_eq_qPochhammer_mul_shift (a := (-((X : R⟦X⟧) ^ 2))) hq2 m
            have hnegX2 : (-((X : R⟦X⟧) ^ 2)) * ((X : R⟦X⟧) ^ 2) ^ m = -((X : R⟦X⟧) ^ (2 * m + 2)) := by
              rw [← pow_mul, neg_mul, ← pow_add]; congr 2; ring
            have hnum : qPochhammer (-1 : R⟦X⟧) X (2 * m + 1) =
                (2 : R⟦X⟧) * qPochhammer (-X : R⟦X⟧) (X ^ 2) m * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m := by
              rw [qPochhammer_succ', sub_neg_eq_add, neg_one_mul,
                show (1 : R⟦X⟧) + 1 = 2 by norm_num, qPochhammer_mul_two, neg_mul, sq]
              ring
            have hden : qPochhammer (X : R⟦X⟧) X (2 * m + 1) =
                (1 - (X : R⟦X⟧)) * (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                  qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m) := by
              rw [qPochhammer_succ', qPochhammer_mul_two, sq, show (X : R⟦X⟧) * X * X = X ^ 3 by ring]
            have hcc_m : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m).constantCoeff = 1 := by
              simp [constantCoeff_qPochhammer_eq_one hq2, constantCoeff_qPochhammer_eq_one hq3]
            have hinv1 := mul_invOfUnit_of_eq_one h1X
            rw [triadTerm, hshift, hnegX2, hnum, hden, ← invOfUnit_mul_invOfUnit h1X hcc_m,
              show 2 * m + 1 + 1 = 2 * m + 2 by omega, ← pow_mul, pow_succ]
            calc (2 : R⟦X⟧) * (X : R⟦X⟧) *
                  (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m * qPochhammerInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2)) *
                  (qPochhammer (-X : R⟦X⟧) (X ^ 2) m *
                    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                      qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 * (X : R⟦X⟧) ^ (2 * m))
                = ((1 - (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1) *
                    ((2 : R⟦X⟧) * qPochhammer (-X : R⟦X⟧) (X ^ 2) m *
                      qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m *
                      qPochhammerInf (-((X : R⟦X⟧) ^ (2 * m + 2))) (X ^ 2) *
                      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m *
                        qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) m) 1 * ((X : R⟦X⟧) ^ (2 * m) * X)) := by
                    rw [hinv1, one_mul]; ring
              _ = _ := by ring_nf
          rw [hsum_eq]; ring

/-- Unified Euler + q-binomial swap evaluation of `∑_{k ≥ 0} ε^k * triadTerm R k`:
`∑_{k ≥ 0} ε^k T_k = ∑_{m ≥ 0} X^{m²} / (X²; X²)_m * (-ε X^{m+1}; X)_∞ / (ε X^{m+1}; X)_∞`. -/
private lemma psSum_eps_triadTerm (ε : R⟦X⟧) :
    psSum (fun k ↦ ε ^ k * triadTerm R k) =
      psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        qPochhammerInf (-ε * (X : R⟦X⟧) ^ (m + 1)) X *
        PowerSeries.invOfUnit (qPochhammerInf (ε * (X : R⟦X⟧) ^ (m + 1)) X) 1) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  let F : ℕ → ℕ → R⟦X⟧ := fun k m ↦
    qPochhammer (-1 : R⟦X⟧) X k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
      (ε * X) ^ k *
      ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        X ^ (k * m))
  have hLHS : psSum (fun k ↦ ε ^ k * triadTerm R k) = psSum (fun k ↦ psSum (fun m ↦ F k m)) := by
    refine psSum_congr fun k ↦ ?_
    have hzk : (-((X : R⟦X⟧) ^ (k + 1))).constantCoeff = 0 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero k)]
    have he2 := euler_qBinom_alt hq2 hzk
    have hord_m : ∀ m d, d < m →
        ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          X ^ (k * m)).coeff d = 0 := by
      intro m d hd
      have hre : (X : R⟦X⟧) ^ (m * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * X ^ (k * m) =
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * X ^ (k * m)) *
            X ^ (m * m) := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
    have he2' : qPochhammerInf (-((X : R⟦X⟧) ^ (k + 1))) (X ^ 2) =
        psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * X ^ (k * m)) := by
      rw [← he2]
      refine psSum_congr fun m ↦ ?_
      have hexp : 2 * (m * (m - 1) / 2) + (k + 1) * m = m * m + k * m := by
        have h2 : 2 ∣ m * (m - 1) := by
          cases m with
          | zero => simp
          | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
        have hmul : m * (m - 1) + (k + 1) * m = m * m + k * m := by
          cases m with
          | zero => simp
          | succ t => simp; ring
        omega
      rw [show (-((X : R⟦X⟧) ^ (k + 1))) = (-1 : R⟦X⟧) * X ^ (k + 1) by ring, mul_pow, ← pow_mul,
        ← pow_mul]
      calc (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (2 * (m * (m - 1) / 2)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
            ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((k + 1) * m))
          = ((-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ m) *
              ((X : R⟦X⟧) ^ (2 * (m * (m - 1) / 2)) * (X : R⟦X⟧) ^ ((k + 1) * m)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 := by ring
        _ = _ := by
              rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← pow_add, hexp, pow_add]; ring
    rw [triadTerm, he2', show ε ^ k *
        (qPochhammer (-1 : R⟦X⟧) X k *
          psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * X ^ (k * m)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 * (X : R⟦X⟧) ^ k) =
        (qPochhammer (-1 : R⟦X⟧) X k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          (ε * X) ^ k) *
          psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 * X ^ (k * m)) by
          rw [mul_pow]; ring,
      ← psSum_mul_left _ hord_m]
  rw [hLHS, psSum_swap]
  refine psSum_congr fun m ↦ ?_
  have hzm : (ε * (X : R⟦X⟧) ^ (m + 1)).constantCoeff = 0 := by
    simp [map_pow, zero_pow (Nat.succ_ne_zero m)]
  have hqbin := qBinom_eq (-1 : R⟦X⟧) PowerSeries.constantCoeff_X hzm
  have hinner : psSum (fun k ↦ F k m) =
      (X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        qBinomSeries (-1 : R⟦X⟧) X (ε * (X : R⟦X⟧) ^ (m + 1)) := by
    rw [qBinomSeries, ← psSum_mul_left _ (coeff_qBinomTerm_eq_zero_of_lt (-1) X hzm)]
    refine psSum_congr fun k ↦ ?_
    dsimp only [F, qBinomTerm]
    rw [mul_pow, mul_pow, ← pow_mul, show (m + 1) * k = k + k * m by ring, pow_add]
    ring
  rw [hinner, hqbin, show (-1 : R⟦X⟧) * (ε * (X : R⟦X⟧) ^ (m + 1)) = -ε * (X : R⟦X⟧) ^ (m + 1) by ring]
  ring

/-- `T_even + T_odd`: `(q; q)_∞ * (T_even + T_odd) = (-q; q)_∞ * f(q)`. -/
private lemma triad_add_eq :
    eulerProd R * (psSum (fun m ↦ triadTerm R (2 * m)) + psSum (fun m ↦ triadTerm R (2 * m + 1))) =
      qPochhammerInf (-X : R⟦X⟧) X * f3 R := by
  rw [← psSum_even_odd (coeff_triadTerm_eq_zero_of_lt R)]
  have h1 := psSum_eps_triadTerm R (1 : R⟦X⟧)
  simp only [one_pow, one_mul, neg_mul] at h1
  rw [h1]
  have hord_f : ∀ m d, d < m →
      ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m ^ 2) 1).coeff d = 0 := by
    intro m d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hord_L : ∀ m d, d < m →
      ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X) 1).coeff d = 0 := by
    intro m d hd
    have hre : (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X) 1 =
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X) 1) *
          (X : R⟦X⟧) ^ (m * m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [f3, ← psSum_mul_left (eulerProd R) hord_L, ← psSum_mul_left (qPochhammerInf (-X : R⟦X⟧) X) hord_f]
  refine psSum_congr fun m ↦ ?_
  have hshX := qPochhammerInf_eq_qPochhammer_mul_shift (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X m
  have hshnX := qPochhammerInf_eq_qPochhammer_mul_shift (a := (-X : R⟦X⟧)) PowerSeries.constantCoeff_X m
  have hX1 : (X : R⟦X⟧) * X ^ m = X ^ (m + 1) := (pow_succ' _ _).symm
  have hnX1 : (-X : R⟦X⟧) * X ^ m = -((X : R⟦X⟧) ^ (m + 1)) := by rw [neg_mul, ← pow_succ']
  rw [hX1] at hshX; rw [hnX1] at hshnX
  have hccX := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) PowerSeries.constantCoeff_X m
  have hccnX := constantCoeff_qPochhammer_eq_one (a := (-X : R⟦X⟧)) (q := X) (by simp) m
  have hccInf : (qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp [map_pow, zero_pow (Nat.succ_ne_zero m)])
  have hneg_mul : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m =
      qPochhammer (X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m := (qPochhammer_neg_mul X X m).symm
  rw [hneg_mul, ← invOfUnit_mul_invOfUnit hccX hccnX, sq, ← invOfUnit_mul_invOfUnit hccnX hccnX]
  have hiX := mul_invOfUnit_of_eq_one hccX
  have hinX := mul_invOfUnit_of_eq_one hccnX
  have hiInf := mul_invOfUnit_of_eq_one hccInf
  rw [show eulerProd R = qPochhammer (X : R⟦X⟧) X m * qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X from hshX,
    hshnX]
  calc (qPochhammer (X : R⟦X⟧) X m * qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X) *
        ((X : R⟦X⟧) ^ (m * m) *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m) 1) *
          qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X) 1)
      = (qPochhammer (X : R⟦X⟧) X m * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1) *
          (qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X) 1) *
          ((X : R⟦X⟧) ^ (m * m) * qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m) 1) := by ring
    _ = (qPochhammer (-X : R⟦X⟧) X m * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m) 1) *
          ((X : R⟦X⟧) ^ (m * m) * qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m) 1) := by
          rw [hiX, hiInf, hinX]; ring
    _ = _ := by ring

/-- `T_even - T_odd`: `(-q; q)_∞ * (T_even - T_odd) = 1`. -/
private lemma triad_sub_eq :
    qPochhammerInf (-X : R⟦X⟧) X *
        (psSum (fun m ↦ triadTerm R (2 * m)) - psSum (fun m ↦ triadTerm R (2 * m + 1))) = 1 := by
  have hsplit : psSum (fun k ↦ (-1 : R⟦X⟧) ^ k * triadTerm R k) =
      psSum (fun m ↦ triadTerm R (2 * m)) - psSum (fun m ↦ triadTerm R (2 * m + 1)) := by
    rw [psSum_even_odd (fun k d hd ↦ by
      rw [show (-1 : R⟦X⟧) ^ k * triadTerm R k = triadTerm R k * (-1 : R⟦X⟧) ^ k by ring]
      exact coeff_mul_eq_zero_of_right_forall_le (f := (-1 : R⟦X⟧) ^ k) (g := triadTerm R k)
        (fun j hj ↦ coeff_triadTerm_eq_zero_of_lt R k j (by omega)) |> fun h ↦ by
          simpa [mul_comm] using h)]
    have hev : psSum (fun m ↦ (-1 : R⟦X⟧) ^ (2 * m) * triadTerm R (2 * m)) =
        psSum (fun m ↦ triadTerm R (2 * m)) :=
      psSum_congr fun m ↦ by rw [pow_mul, neg_one_sq, one_pow, one_mul]
    have hodd : psSum (fun m ↦ (-1 : R⟦X⟧) ^ (2 * m + 1) * triadTerm R (2 * m + 1)) =
        -psSum (fun m ↦ triadTerm R (2 * m + 1)) := by
      rw [← psSum_neg]
      exact psSum_congr fun m ↦ by rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    rw [hev, hodd, sub_eq_add_neg]
  rw [← hsplit, psSum_eps_triadTerm R (-1 : R⟦X⟧)]
  have hord_D : ∀ m d, d < m →
      ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m ^ 2) 1).coeff d = 0 := by
    intro m d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hord_L : ∀ m d, d < m →
      ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        qPochhammerInf (-(-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X *
        PowerSeries.invOfUnit (qPochhammerInf ((-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X) 1).coeff d = 0 := by
    intro m d hd
    have hre : (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          qPochhammerInf (-(-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X *
          PowerSeries.invOfUnit (qPochhammerInf ((-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X) 1 =
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          qPochhammerInf (-(-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X *
          PowerSeries.invOfUnit (qPochhammerInf ((-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X) 1) *
          (X : R⟦X⟧) ^ (m * m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hstep : qPochhammerInf (-X : R⟦X⟧) X *
      psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        qPochhammerInf (-(-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X *
        PowerSeries.invOfUnit (qPochhammerInf ((-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (m + 1)) X) 1) =
      eulerProd R *
        psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m ^ 2) 1) := by
    rw [← psSum_mul_left _ hord_L, ← psSum_mul_left (eulerProd R) hord_D]
    refine psSum_congr fun m ↦ ?_
    have hshX := qPochhammerInf_eq_qPochhammer_mul_shift (a := (X : R⟦X⟧)) PowerSeries.constantCoeff_X m
    have hshnX := qPochhammerInf_eq_qPochhammer_mul_shift (a := (-X : R⟦X⟧)) PowerSeries.constantCoeff_X m
    have hX1 : (X : R⟦X⟧) * X ^ m = X ^ (m + 1) := (pow_succ' _ _).symm
    have hnX1 : (-X : R⟦X⟧) * X ^ m = -((X : R⟦X⟧) ^ (m + 1)) := by rw [neg_mul, ← pow_succ']
    rw [hX1] at hshX; rw [hnX1] at hshnX
    have hccX := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) PowerSeries.constantCoeff_X m
    have hccnX := constantCoeff_qPochhammer_eq_one (a := (-X : R⟦X⟧)) (q := X) (by simp) m
    have hccInf : (qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one (by simp [map_pow, zero_pow (Nat.succ_ne_zero m)])
    have hneg_mul : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m =
        qPochhammer (X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m := (qPochhammer_neg_mul X X m).symm
    rw [neg_neg, one_mul, neg_one_mul, hneg_mul, ← invOfUnit_mul_invOfUnit hccX hccnX, sq,
      ← invOfUnit_mul_invOfUnit hccX hccX]
    have hiX := mul_invOfUnit_of_eq_one hccX
    have hinX := mul_invOfUnit_of_eq_one hccnX
    have hiInf := mul_invOfUnit_of_eq_one hccInf
    rw [show eulerProd R = qPochhammer (X : R⟦X⟧) X m * qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X from hshX,
      hshnX]
    calc (qPochhammer (-X : R⟦X⟧) X m * qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X) *
          ((X : R⟦X⟧) ^ (m * m) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
              PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m) 1) *
            qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X *
            PowerSeries.invOfUnit (qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X) 1)
        = (qPochhammer (-X : R⟦X⟧) X m * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m) 1) *
            (qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X *
              PowerSeries.invOfUnit (qPochhammerInf (-((X : R⟦X⟧) ^ (m + 1))) X) 1) *
            ((X : R⟦X⟧) ^ (m * m) * qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1) := by ring
      _ = (qPochhammer (X : R⟦X⟧) X m * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1) *
            ((X : R⟦X⟧) ^ (m * m) * qPochhammerInf ((X : R⟦X⟧) ^ (m + 1)) X *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1) := by
            rw [hinX, hiInf, hiX]; ring
      _ = _ := by ring
  rw [hstep]
  simpa [eulerProdPow_one, pow_one] using euler_durfee_square (R := R) (k := 1) one_ne_zero

/-- Core algebraic relation `φ(-q) - 2 ψ(-q) = f(q)` over any `CommRing R`. -/
theorem phi3_neg_sub_two_psi3_neg :
    negSubst R (phi3 R) - 2 * negSubst R (psi3 R) = f3 R := by
  have h1 := negPoch_mul_phi3_neg_eq_triadEven R
  have h2 := neg_two_mul_negPoch_mul_psi3_neg_eq_triadOdd R
  have h3 := triad_add_eq R
  have hmul : qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (phi3 R) - 2 * negSubst R (psi3 R)) =
      qPochhammerInf (-X : R⟦X⟧) X * f3 R := by
    calc qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (phi3 R) - 2 * negSubst R (psi3 R))
        = qPochhammerInf (-X : R⟦X⟧) X * negSubst R (phi3 R) +
            (-(2 : R⟦X⟧) * (qPochhammerInf (-X : R⟦X⟧) X * negSubst R (psi3 R))) := by ring
      _ = eulerProd R *
            (psSum (fun m ↦ triadTerm R (2 * m)) + psSum (fun m ↦ triadTerm R (2 * m + 1))) := by
            rw [h1, h2]; ring
      _ = qPochhammerInf (-X : R⟦X⟧) X * f3 R := h3
  exact (isUnit_qPochhammerInf (by simp : (-X : R⟦X⟧).constantCoeff = 0)).mul_left_cancel hmul

/-- Core algebraic relation `(-q; q)_∞ * (φ(-q) + 2 ψ(-q)) = φ_θ(-q)` over any `CommRing R`. -/
theorem negPoch_mul_phi3_neg_add_two_psi3_neg :
    qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (phi3 R) + 2 * negSubst R (psi3 R)) =
      negSubst R (ramanujanPhi R) := by
  have h1 := negPoch_mul_phi3_neg_eq_triadEven R
  have h2 := neg_two_mul_negPoch_mul_psi3_neg_eq_triadOdd R
  have h3 := triad_sub_eq R
  have hmul : qPochhammerInf (-X : R⟦X⟧) X *
      (qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (phi3 R) + 2 * negSubst R (psi3 R))) =
      qPochhammerInf (-X : R⟦X⟧) X * negSubst R (ramanujanPhi R) := by
    calc qPochhammerInf (-X : R⟦X⟧) X *
          (qPochhammerInf (-X : R⟦X⟧) X * (negSubst R (phi3 R) + 2 * negSubst R (psi3 R)))
        = qPochhammerInf (-X : R⟦X⟧) X *
            (qPochhammerInf (-X : R⟦X⟧) X * negSubst R (phi3 R) -
              (-(2 : R⟦X⟧) * (qPochhammerInf (-X : R⟦X⟧) X * negSubst R (psi3 R)))) := by ring
      _ = eulerProd R *
            (qPochhammerInf (-X : R⟦X⟧) X *
              (psSum (fun m ↦ triadTerm R (2 * m)) - psSum (fun m ↦ triadTerm R (2 * m + 1)))) := by
            rw [h1, h2]; ring
      _ = eulerProd R := by rw [h3, mul_one]
      _ = eulerProd R * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) := by
            rw [euler_odd_distinct, mul_one]
      _ = qPochhammerInf (-X : R⟦X⟧) X * negSubst R (ramanujanPhi R) := by
            rw [negSubst_ramanujanPhi_eq_prod]; ring
  exact (isUnit_qPochhammerInf (by simp : (-X : R⟦X⟧).constantCoeff = 0)).mul_left_cancel hmul

/-- Catalog ID: LN_p130_mt3_01
`2 φ(-q) - f(q) = φ_θ(-q) / (-q; q)_∞` (cleared-denominator form over any commutative ring `R`:
`(-q; q)_∞ * (2 φ(-q) - f(q)) = φ_θ(-q)`). -/
theorem LN_p130_mt3_01_cleared :
    qPochhammerInf (-X : R⟦X⟧) X * (2 * negSubst R (phi3 R) - f3 R) =
      negSubst R (ramanujanPhi R) := by
  have h1 := phi3_neg_sub_two_psi3_neg R
  have h2 := negPoch_mul_phi3_neg_add_two_psi3_neg R
  rw [← h1]
  convert h2 using 2
  ring

/-- Catalog ID: LN_p130_mt3_01
`2 φ(-q) - f(q) = φ_θ(-q) / (-q; q)_∞` over any field `K`. -/
theorem LN_p130_mt3_01 {K : Type*} [Field K] :
    2 * negSubst K (phi3 K) - f3 K =
      negSubst K (ramanujanPhi K) * (qPochhammerInf (-X : K⟦X⟧) X)⁻¹ := by
  have hu : IsUnit (qPochhammerInf (-X : K⟦X⟧) X) :=
    isUnit_qPochhammerInf (by simp)
  apply hu.mul_left_cancel
  rw [LN_p130_mt3_01_cleared K, ← invOfUnit_eq_inv (constantCoeff_qPochhammerInf_eq_one (by simp)),
    mul_comm (negSubst K (ramanujanPhi K)), ← mul_assoc,
    mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp)), one_mul]

/-- Catalog ID: LN_p130_mt3_02
`f(q) + 4 ψ(-q) = φ_θ(-q) / (-q; q)_∞` (cleared-denominator form over any commutative ring `R`:
`(-q; q)_∞ * (f(q) + 4 ψ(-q)) = φ_θ(-q)`). -/
theorem LN_p130_mt3_02_cleared :
    qPochhammerInf (-X : R⟦X⟧) X * (f3 R + 4 * negSubst R (psi3 R)) =
      negSubst R (ramanujanPhi R) := by
  have h1 := phi3_neg_sub_two_psi3_neg R
  have h2 := negPoch_mul_phi3_neg_add_two_psi3_neg R
  rw [← h1]
  convert h2 using 2
  ring

/-- Catalog ID: LN_p130_mt3_02
`f(q) + 4 ψ(-q) = φ_θ(-q) / (-q; q)_∞` over any field `K`. -/
theorem LN_p130_mt3_02 {K : Type*} [Field K] :
    f3 K + 4 * negSubst K (psi3 K) =
      negSubst K (ramanujanPhi K) * (qPochhammerInf (-X : K⟦X⟧) X)⁻¹ := by
  have hu : IsUnit (qPochhammerInf (-X : K⟦X⟧) X) :=
    isUnit_qPochhammerInf (by simp)
  apply hu.mul_left_cancel
  rw [LN_p130_mt3_02_cleared K, ← invOfUnit_eq_inv (constantCoeff_qPochhammerInf_eq_one (by simp)),
    mul_comm (negSubst K (ramanujanPhi K)), ← mul_assoc,
    mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one (by simp)), one_mul]

/-- Catalog ID: LN_p031_mt3_01
`φ(-q) = (1/2) f(q) + (1/2) (q; q²)_∞³ (q²; q²)_∞` (cleared-denominator form over any
commutative ring `R`: `2 φ(-q) = f(q) + (q; q²)_∞³ (q²; q²)_∞`). -/
theorem LN_p031_mt3_01_cleared :
    2 * negSubst R (phi3 R) =
      f3 R + qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 3 * eulerProdPow R 2 := by
  have h := congrArg (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ·) (LN_p130_mt3_01_cleared R)
  rw [← mul_assoc, euler_odd_distinct, one_mul, negSubst_ramanujanPhi_eq_prod,
    eulerProd_split_even_odd] at h
  linear_combination h

/-- Catalog ID: LN_p031_mt3_01
`φ(-q) = (1/2) f(q) + (1/2) (q; q²)_∞³ (q²; q²)_∞` over any field `K` of characteristic `0`. -/
theorem LN_p031_mt3_01 {K : Type*} [Field K] [CharZero K] :
    negSubst K (phi3 K) =
      PowerSeries.C (2⁻¹ : K) * f3 K +
        PowerSeries.C (2⁻¹ : K) * (qPochhammerInf (X : K⟦X⟧) (X ^ 2) ^ 3 * eulerProdPow K 2) := by
  have h := congrArg (PowerSeries.C (2⁻¹ : K) * ·) (LN_p031_mt3_01_cleared K)
  have h2 : PowerSeries.C (2⁻¹ : K) * (2 : K⟦X⟧) = 1 := by
    rw [show (2 : K⟦X⟧) = PowerSeries.C (2 : K) by rw [map_ofNat], ← map_mul,
      inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one]
  calc negSubst K (phi3 K) = (PowerSeries.C (2⁻¹ : K) * (2 : K⟦X⟧)) * negSubst K (phi3 K) := by
        rw [h2, one_mul]
    _ = PowerSeries.C (2⁻¹ : K) * (2 * negSubst K (phi3 K)) := by ring
    _ = _ := by rw [h, mul_add]

end MockThetaTriad

/-! ### Part 6: Third-Order `ν` and `ω` Relation (`LN_p031_mt3_03`) -/

section MockThetaNuOmega

variable (R : Type*) [CommRing R]

private lemma nu3_neg_step2 :
    qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * negSubst R (nu3 R) =
      eulerProdPow R 4 *
        psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 4)) 1) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 2) ^ 2 = (X : R⟦X⟧) ^ 4 := by ring
  have hnu_neg : (1 - (X : R⟦X⟧)) * negSubst R (nu3 R) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) *
        (-((X : R⟦X⟧) ^ 2)) ^ n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1) := by
    have hord_nu : ∀ n d, d < n →
        (negSubst R ((X : R⟦X⟧) ^ (n * (n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1)).coeff d = 0 := by
      intro n d hd
      rw [coeff_negSubst, PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith), mul_zero]
    rw [nu3, negSubst_psSum, ← psSum_mul_left (1 - (X : R⟦X⟧)) hord_nu]
    refine psSum_congr fun n ↦ ?_
    have hcc : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one (by simp) (n + 1)
    rw [map_mul, map_pow, negSubst_X, negSubst_invOfUnit_of_eq_one hcc, negSubst_qPochhammer,
      map_neg, negSubst_X, neg_neg, map_pow, negSubst_X, neg_sq,
      qPochhammer_succ' (X : R⟦X⟧) (X ^ 2) n,
      ← invOfUnit_mul_invOfUnit h1X (constantCoeff_qPochhammer_mul_eq_one hq2 n)]
    have hinv1 := mul_invOfUnit_of_eq_one h1X
    have hev : Even (n * (n + 1)) := Nat.even_mul_succ_self n
    obtain ⟨t, ht⟩ := hev
    have hpow1 : (-X : R⟦X⟧) ^ (n * (n + 1)) = (X : R⟦X⟧) ^ (n * (n + 1)) := by
      rw [show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, ht, show t + t = 2 * t by ring,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have hpow2 : (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * (n - 1) / 2) * (-((X : R⟦X⟧) ^ 2)) ^ n =
        (X : R⟦X⟧) ^ (n * (n + 1)) := by
      have hexp : 2 * (n * (n - 1) / 2) + 2 * n = n * (n + 1) := by
        have h2 : 2 ∣ n * (n - 1) := by
          cases n with
          | zero => simp
          | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
        have hmul : n * (n - 1) + 2 * n = n * (n + 1) := by
          cases n with
          | zero => simp
          | succ k => simp; ring
        omega
      rw [show (-((X : R⟦X⟧) ^ 2)) = (-1 : R⟦X⟧) * X ^ 2 by ring, mul_pow, ← pow_mul, ← pow_mul]
      calc (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * (n * (n - 1) / 2)) *
            ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (2 * n))
          = ((-1 : R⟦X⟧) ^ n * (-1 : R⟦X⟧) ^ n) *
              ((X : R⟦X⟧) ^ (2 * (n * (n - 1) / 2)) * (X : R⟦X⟧) ^ (2 * n)) := by ring
        _ = (X : R⟦X⟧) ^ (n * (n + 1)) := by
              rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← pow_add, hexp]
    rw [hpow1, hpow2]
    calc (1 - (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ (n * (n + 1)) *
          (PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1))
        = ((1 - (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1) *
            ((X : R⟦X⟧) ^ (n * (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) 1) := by ring
      _ = _ := by rw [hinv1, one_mul]
  have hhe := heine_limit_euler (d := (X : R⟦X⟧)) hq2 (by simp : (-((X : R⟦X⟧) ^ 2)).constantCoeff = 0)
  rw [← hnu_neg] at hhe
  have hshift_X : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) :=
    qPochhammerInf_shift hq2
  have hpair24 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 2) hq2
    rwa [hX4] at h
  have hpair44 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = eulerProdPow R 4 := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2) hq2
    rwa [hX4] at h
  have hord_n : ∀ n d, d < n →
      (qPochhammer (X : R⟦X⟧) (X ^ 2) n *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
          qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n) 1 * ((X : R⟦X⟧) ^ 2) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hq2 hd
  let F : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
      ((X : R⟦X⟧) ^ 2) ^ n *
      ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        ((X : R⟦X⟧) ^ (2 * n)) ^ m)
  have hmul : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * negSubst R (nu3 R) =
      eulerProdPow R 4 * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
    calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * negSubst R (nu3 R)
        = qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
            (qPochhammerInf ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) *
              ((1 - (X : R⟦X⟧)) * negSubst R (nu3 R))) := by
            rw [← hpair24, hshift_X]; ring
      _ = eulerProdPow R 4 *
            (qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
              psSum (fun n ↦ qPochhammer (X : R⟦X⟧) (X ^ 2) n *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
                  qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n) 1 * ((X : R⟦X⟧) ^ 2) ^ n)) := by
            rw [hhe, ← hpair44]; ring
      _ = eulerProdPow R 4 * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
            congr 1
            rw [← psSum_mul_left _ hord_n]
            refine psSum_congr fun n ↦ ?_
            have hsh := qPochhammerInf_eq_qPochhammer_mul_shift (a := (-X : R⟦X⟧)) hq2 n
            have hzn : (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ n = -((X : R⟦X⟧) ^ (2 * n + 1)) := by
              rw [← pow_mul, neg_mul, ← pow_succ']
            rw [hzn] at hsh
            have he2 := euler_qBinom_alt hq2
              (by simp [map_pow, zero_pow (Nat.succ_ne_zero (2 * n))] :
                (-((X : R⟦X⟧) ^ (2 * n + 1))).constantCoeff = 0)
            have hord_m : ∀ m d, d < m →
                ((X : R⟦X⟧) ^ (m * m) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
                  ((X : R⟦X⟧) ^ (2 * n)) ^ m).coeff d = 0 := by
              intro m d hd
              have hre : (X : R⟦X⟧) ^ (m * m) *
                    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
                    ((X : R⟦X⟧) ^ (2 * n)) ^ m =
                  (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
                    ((X : R⟦X⟧) ^ (2 * n)) ^ m) * (X : R⟦X⟧) ^ (m * m) := by ring
              rw [hre]
              exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
            have he2' : qPochhammerInf (-((X : R⟦X⟧) ^ (2 * n + 1))) (X ^ 2) =
                psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
                  ((X : R⟦X⟧) ^ (2 * n)) ^ m) := by
              rw [← he2]
              refine psSum_congr fun m ↦ ?_
              have hexp : 2 * (m * (m - 1) / 2) + (2 * n + 1) * m = m * m + 2 * n * m := by
                have h2 : 2 ∣ m * (m - 1) := by
                  cases m with
                  | zero => simp
                  | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
                have hmul : m * (m - 1) + (2 * n + 1) * m = m * m + 2 * n * m := by
                  cases m with
                  | zero => simp
                  | succ t => simp; ring
                omega
              rw [show (-((X : R⟦X⟧) ^ (2 * n + 1))) = (-1 : R⟦X⟧) * X ^ (2 * n + 1) by ring,
                mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              calc (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (2 * (m * (m - 1) / 2)) *
                    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
                    ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((2 * n + 1) * m))
                  = ((-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ m) *
                      ((X : R⟦X⟧) ^ (2 * (m * (m - 1) / 2)) * (X : R⟦X⟧) ^ ((2 * n + 1) * m)) *
                      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 := by ring
                _ = _ := by
                      rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← pow_add, hexp,
                        pow_add]; ring
            have hp24 : qPochhammer (X : R⟦X⟧) (X ^ 2) n * qPochhammer (-X : R⟦X⟧) (X ^ 2) n =
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n := by
              have h := qPochhammer_neg_mul (X : R⟦X⟧) (X ^ 2) n
              rwa [hX4] at h
            have hp44 : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
                qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n =
                qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n := by
              have h := qPochhammer_neg_mul ((X : R⟦X⟧) ^ 2) (X ^ 2) n
              rwa [hX4] at h
            rw [hsh, he2', hp44]
            have hfac : qPochhammer (-X : R⟦X⟧) (X ^ 2) n *
                  psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
                    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
                    ((X : R⟦X⟧) ^ (2 * n)) ^ m) *
                  (qPochhammer (X : R⟦X⟧) (X ^ 2) n *
                    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
                    ((X : R⟦X⟧) ^ 2) ^ n) =
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) n *
                  PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 *
                  ((X : R⟦X⟧) ^ 2) ^ n) *
                  psSum (fun m ↦ (X : R⟦X⟧) ^ (m * m) *
                    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
                    ((X : R⟦X⟧) ^ (2 * n)) ^ m) := by
              rw [← hp24]; ring
            rw [hfac, ← psSum_mul_left _ hord_m]
  rw [hmul, psSum_swap]
  congr 1
  refine psSum_congr fun m ↦ ?_
  have hzm : ((X : R⟦X⟧) ^ (2 * m + 2)).constantCoeff = 0 := by
    simp [map_pow, zero_pow (by omega : 2 * m + 2 ≠ 0)]
  have hqbin := qBinom_eq ((X : R⟦X⟧) ^ 2) hq4 hzm
  have hinner : psSum (fun n ↦ F n m) =
      (X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        qBinomSeries ((X : R⟦X⟧) ^ 2) (X ^ 4) ((X : R⟦X⟧) ^ (2 * m + 2)) := by
    rw [qBinomSeries, ← psSum_mul_left _ (coeff_qBinomTerm_eq_zero_of_lt _ _ hzm)]
    refine psSum_congr fun n ↦ ?_
    dsimp only [F, qBinomTerm]
    rw [← pow_mul, ← pow_mul, ← pow_mul, show (2 * m + 2) * n = 2 * n + 2 * n * m by ring,
      pow_add]
    ring
  rw [hinner, hqbin, ← pow_add, show 2 + (2 * m + 2) = 2 * m + 4 by ring]
  ring

private lemma nu3_neg_even :
    eulerProdPow R 4 *
      psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * (2 * k)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1 *
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1) =
      (ramanujanPsi R).expand 2 (by decide) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 2) ^ 2 = (X : R⟦X⟧) ^ 4 := by ring
  have hpsi2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (ramanujanPsi R).expand 2 (by decide) =
      eulerProdPow R 4 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
    rw [map_mul, expand_qPochhammerInf (by decide) hq2, PowerSeries.expand_X, map_pow,
      PowerSeries.expand_X, hX4, expand_eulerProdPow' (by decide) (by decide)] at h
    exact h
  apply (isUnit_qPochhammerInf (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0)).mul_left_cancel
  rw [hpsi2]
  have hord_D : ∀ k d, d < k →
      (((X : R⟦X⟧) ^ 4) ^ (k * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k ^ 2) 1).coeff d = 0 := by
    intro k d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hq4 (by nlinarith)
  have hord_E : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ (2 * k * (2 * k)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1 *
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1).coeff d = 0 := by
    intro k d hd
    have hre : (X : R⟦X⟧) ^ (2 * k * (2 * k)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1 =
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1) *
          (X : R⟦X⟧) ^ (2 * k * (2 * k)) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hrew : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * (2 * k)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1 *
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1) =
      eulerProdPow R 4 *
        psSum (fun k ↦ ((X : R⟦X⟧) ^ 4) ^ (k * k) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k ^ 2) 1) := by
    rw [← psSum_mul_left _ hord_E, ← psSum_mul_left (eulerProdPow R 4) hord_D]
    refine psSum_congr fun k ↦ ?_
    have hsh2 := qPochhammerInf_eq_qPochhammer_mul_shift (a := ((X : R⟦X⟧) ^ 2)) hq4 k
    have hsh4 := qPochhammerInf_eq_qPochhammer_mul_shift (a := ((X : R⟦X⟧) ^ 4)) hq4 k
    have he2 : (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 4) ^ k = X ^ (2 * (2 * k) + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have he4 : (X : R⟦X⟧) ^ 4 * ((X : R⟦X⟧) ^ 4) ^ k = X ^ (2 * (2 * k) + 4) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [he2] at hsh2; rw [he4] at hsh4
    have h2k : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k) =
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k := by
      have h := qPochhammer_mul_two ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 2) k
      rwa [hX4, show (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 by ring] at h
    have hcc2 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 4)) hq2 k
    have hcc4 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 4)) hq4 k
    have hccInf : (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)).constantCoeff = 1 :=
      constantCoeff_qPochhammerInf_eq_one (by simp [map_pow, zero_pow (by omega : 2 * (2 * k) + 2 ≠ 0)])
    rw [h2k, ← invOfUnit_mul_invOfUnit hcc2 hcc4,
      sq (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k), ← invOfUnit_mul_invOfUnit hcc4 hcc4,
      ← pow_mul, show 4 * (k * k) = 2 * k * (2 * k) by ring]
    have hi2 := mul_invOfUnit_of_eq_one hcc2
    have hi4 := mul_invOfUnit_of_eq_one hcc4
    have hiInf := mul_invOfUnit_of_eq_one hccInf
    rw [hsh2, show eulerProdPow R 4 =
      qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k * qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) from hsh4]
    calc (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) *
          ((X : R⟦X⟧) ^ (2 * k * (2 * k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) *
            qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1)
        = (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) k) 1) *
          (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4) *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1) *
          ((X : R⟦X⟧) ^ (2 * k * (2 * k)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1 *
            qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4)) := by ring
      _ = (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) *
          ((X : R⟦X⟧) ^ (2 * k * (2 * k)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1 *
            qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4)) := by
          rw [hi2, hiInf, hi4]; ring
      _ = _ := by ring
  calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
        (eulerProdPow R 4 *
          psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * (2 * k)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1 *
            qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
            PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1))
      = eulerProdPow R 4 *
          (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
            psSum (fun k ↦ (X : R⟦X⟧) ^ (2 * k * (2 * k)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k)) 1 *
              qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 4)) (X ^ 4) *
              PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k) + 2)) (X ^ 4)) 1)) := by
          ring
    _ = eulerProdPow R 4 *
          (eulerProdPow R 4 *
            psSum (fun k ↦ ((X : R⟦X⟧) ^ 4) ^ (k * k) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k ^ 2) 1)) := by
          rw [hrew]
    _ = eulerProdPow R 4 := by rw [euler_durfee_square (R := R) (by decide), mul_one]

private lemma nu3_neg_odd :
    eulerProdPow R 4 *
      psSum (fun k ↦ (X : R⟦X⟧) ^ ((2 * k + 1) * (2 * k + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k + 1)) 1 *
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 4)) (X ^ 4) *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)) 1) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * (X * (omega3 R).expand 2 (by decide)) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 2) ^ 2 = (X : R⟦X⟧) ^ 4 := by ring
  have hord_om : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ (2 * k * (k + 1)) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1) ^ 2) 1).coeff d = 0 := by
    intro k d hd
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith)]
  have hom2 : (omega3 R).expand 2 (by decide) =
      psSum (fun k ↦ (X : R⟦X⟧) ^ (4 * k * (k + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1) ^ 2) 1) := by
    rw [omega3, expand_psSum (by decide) hord_om]
    refine psSum_congr fun k ↦ ?_
    have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (k + 1) ^ 2).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, expand_invOfUnit_of_eq_one _ hcc,
      map_pow, expand_qPochhammer, PowerSeries.expand_X, map_pow, PowerSeries.expand_X,
      hX4, show 2 * (2 * k * (k + 1)) = 4 * k * (k + 1) by ring]
  have hord_om2 : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ (4 * k * (k + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1) ^ 2) 1).coeff d = 0 := by
    intro k d hd
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by nlinarith)]
  have hord_O : ∀ k d, d < k →
      ((X : R⟦X⟧) ^ ((2 * k + 1) * (2 * k + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k + 1)) 1 *
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 4)) (X ^ 4) *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)) 1).coeff d = 0 := by
    intro k d hd
    have hre : (X : R⟦X⟧) ^ ((2 * k + 1) * (2 * k + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k + 1)) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)) 1 =
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k + 1)) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)) 1) *
          (X : R⟦X⟧) ^ ((2 * k + 1) * (2 * k + 1)) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [hom2, ← mul_assoc, ← psSum_mul_left (eulerProdPow R 4) hord_O,
    ← psSum_mul_left (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * X) hord_om2]
  refine psSum_congr fun k ↦ ?_
  have hsh2 := qPochhammerInf_eq_qPochhammer_mul_shift (a := ((X : R⟦X⟧) ^ 2)) hq4 (k + 1)
  have hsh4 := qPochhammerInf_eq_qPochhammer_mul_shift (a := ((X : R⟦X⟧) ^ 4)) hq4 k
  have he2 : (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 4) ^ (k + 1) = X ^ (2 * (2 * k + 1) + 4) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have he4 : (X : R⟦X⟧) ^ 4 * ((X : R⟦X⟧) ^ 4) ^ k = X ^ (2 * (2 * k + 1) + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [he2] at hsh2; rw [he4] at hsh4
  have h2k1 : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (2 * k + 1) =
      qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1) * qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k := by
    rw [qPochhammer_succ, qPochhammer_mul_two, qPochhammer_succ]
    have h2 : (X : R⟦X⟧) ^ 2 * X ^ 2 = X ^ 4 := by ring
    have h3 : ((X : R⟦X⟧) ^ 2) ^ (2 * k) = ((X : R⟦X⟧) ^ 4) ^ k := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hX4, h2, h3]; ring
  have hcc2 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 4)) hq2 (k + 1)
  have hcc4 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 4)) hq4 k
  have hccInf : (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one
      (by simp [map_pow, zero_pow (by omega : 2 * (2 * k + 1) + 2 ≠ 0)])
  rw [h2k1, ← invOfUnit_mul_invOfUnit hcc2 hcc4,
    sq (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1)), ← invOfUnit_mul_invOfUnit hcc2 hcc2]
  have hi2 := mul_invOfUnit_of_eq_one hcc2
  have hi4 := mul_invOfUnit_of_eq_one hcc4
  have hiInf := mul_invOfUnit_of_eq_one hccInf
  have hexp : (2 * k + 1) * (2 * k + 1) = 4 * k * (k + 1) + 1 := by ring
  rw [hsh2, show eulerProdPow R 4 =
    qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k *
      qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4) from hsh4, hexp, pow_succ]
  calc (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k *
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)) *
        ((X : R⟦X⟧) ^ (4 * k * (k + 1)) * X *
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1)) 1 *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)) 1)
      = (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) *
        (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 2)) (X ^ 4)) 1) *
        ((X : R⟦X⟧) ^ (4 * k * (k + 1)) * X *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1)) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 4)) (X ^ 4)) := by ring
    _ = (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1)) 1) *
        ((X : R⟦X⟧) ^ (4 * k * (k + 1)) * X *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (k + 1)) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * (2 * k + 1) + 4)) (X ^ 4)) := by
        rw [hi4, hiInf, hi2]; ring
    _ = _ := by ring_nf

/-- Catalog ID: LN_p031_mt3_03
`ν(-q) = q ω(q²) + ψ_θ(q²) / (q²; q⁴)_∞` (cleared-denominator form over any commutative ring `R`:
`(q²; q⁴)_∞ * (ν(-q) - q ω(q²)) = ψ_θ(q²)`). -/
theorem LN_p031_mt3_03_cleared :
    qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
        (negSubst R (nu3 R) - X * (omega3 R).expand 2 (by decide)) =
      (ramanujanPsi R).expand 2 (by decide) := by
  have hord_m : ∀ m d, d < m →
      ((X : R⟦X⟧) ^ (m * m) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 4)) (X ^ 4) *
        PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 4)) 1).coeff d = 0 := by
    intro m d hd
    have hre : (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 4)) 1 =
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) 1 *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 4)) (X ^ 4) *
          PowerSeries.invOfUnit (qPochhammerInf ((X : R⟦X⟧) ^ (2 * m + 2)) (X ^ 4)) 1) *
          (X : R⟦X⟧) ^ (m * m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hstep2 := nu3_neg_step2 R
  rw [psSum_even_odd hord_m, mul_add, nu3_neg_even R, nu3_neg_odd R] at hstep2
  linear_combination hstep2

/-- Catalog ID: LN_p031_mt3_03
`ν(-q) = q ω(q²) + ψ_θ(q²) / (q²; q⁴)_∞` over any field `K`. -/
theorem LN_p031_mt3_03 {K : Type*} [Field K] :
    negSubst K (nu3 K) =
      X * (omega3 K).expand 2 (by decide) +
        (ramanujanPsi K).expand 2 (by decide) * (qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4))⁻¹ := by
  have hcc : (qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)).constantCoeff = 1 :=
    constantCoeff_qPochhammerInf_eq_one (by simp)
  have hu : IsUnit (qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4)) :=
    isUnit_of_constantCoeff_eq_one hcc
  apply hu.mul_left_cancel
  have h := LN_p031_mt3_03_cleared K
  have hcancel : qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4) *
      ((ramanujanPsi K).expand 2 (by decide) * (qPochhammerInf ((X : K⟦X⟧) ^ 2) (X ^ 4))⁻¹) =
      (ramanujanPsi K).expand 2 (by decide) := by
    rw [← invOfUnit_eq_inv hcc, mul_comm ((ramanujanPsi K).expand 2 (by decide)), ← mul_assoc,
      mul_invOfUnit_of_eq_one hcc, one_mul]
  rw [mul_add, hcancel]
  linear_combination h

end MockThetaNuOmega


end LostNotebook
