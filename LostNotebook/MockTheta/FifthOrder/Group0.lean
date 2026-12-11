/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrder.Helpers

/-!
# Slater's Four Series `S₁, S₂, S₃, S₄` and Pure Theta/RR Dissections (Fifth-Order)

Pure theta and Rogers–Ramanujan dissections supporting the Group 0 and Group 1 fifth-order
mock theta identities.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial

namespace LostNotebook.MockTheta

/-! ### Part 4: Slater's Four Series `S₁, S₂, S₃, S₄` and Pure Theta/RR Dissections -/

section SlaterAndTheta

variable (R : Type*) [CommRing R]

/-- Master Cauchy-product extraction lemma for `euler_qBinom_zero`:
if `(a Z; q)_∞ * (b Z; q)_∞ = (c Z; r)_∞` (all in `(Polynomial R)⟦X⟧` at `Z = C Polynomial.X * X`),
then for every `m : ℕ`:
`∑_{k=0}^m a^{m-k} b^k / ((q; q)_{m-k} (q; q)_k) = c^m / (r; r)_m`. -/
private lemma qEuler_cauchy_prod {R : Type*} [CommRing R] {a b c q r : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hr : r.constantCoeff = 0)
    (hprod : ∀ Z : (Polynomial R)⟦X⟧, Z.constantCoeff = 0 →
      qPochhammerInf (PowerSeries.map Polynomial.C a * Z) (PowerSeries.map Polynomial.C q) *
        qPochhammerInf (PowerSeries.map Polynomial.C b * Z) (PowerSeries.map Polynomial.C q) =
      qPochhammerInf (PowerSeries.map Polynomial.C c * Z) (PowerSeries.map Polynomial.C r))
    (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        a ^ (m - k) * b ^ k *
          PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer q q k) 1 =
      c ^ m * PowerSeries.invOfUnit (qPochhammer r r m) 1 := by
  let Cmap : R⟦X⟧ →+* (Polynomial R)⟦X⟧ := PowerSeries.map Polynomial.C
  let Z : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X * X
  have hZ : Z.constantCoeff = 0 := by simp [Z]
  have hQ : (Cmap q).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hq, map_zero]
  have hR : (Cmap r).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hr, map_zero]
  have haZ : (Cmap a * Z).constantCoeff = 0 := by simp [hZ]
  have hbZ : (Cmap b * Z).constantCoeff = 0 := by simp [hZ]
  have hcZ : (Cmap c * Z).constantCoeff = 0 := by simp [hZ]
  have hE : psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k) =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n) := by
    rw [euler_qBinom_zero_inv hQ haZ, euler_qBinom_zero_inv hQ hbZ, euler_qBinom_zero_inv hR hcZ,
      invOfUnit_mul_invOfUnit (constantCoeff_qPochhammerInf_eq_one haZ)
        (constantCoeff_qPochhammerInf_eq_one hbZ), hprod Z hZ]
  have hcoeff_Cmap_Zpow : ∀ (f : R⟦X⟧) (s d : ℕ),
      ((Cmap f * Z ^ s).coeff d).coeff m = if s = m then (f * X ^ m).coeff d else 0 := by
    intro f s d
    have hZs : Z ^ s = PowerSeries.C (Polynomial.X ^ s) * (X : (Polynomial R)⟦X⟧) ^ s := by
      simp [Z, mul_pow]
    rw [hZs, show Cmap f * (PowerSeries.C (Polynomial.X ^ s) * X ^ s) =
        PowerSeries.C (Polynomial.X ^ s) * (Cmap f * X ^ s) by ring, PowerSeries.coeff_C_mul]
    have hCmapX : Cmap f * (X : (Polynomial R)⟦X⟧) ^ s = Cmap (f * X ^ s) := by
      simp [Cmap, map_mul, map_pow]
    rw [hCmapX, PowerSeries.coeff_map, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : s = m
    · subst h; simp
    · simp [h, Ne.symm h]
  ext d
  set D := d + m
  have hEq : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D).coeff m =
      ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n)).coeff D).coeff m := by
    rw [hE]
  have hRHS : ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n)).coeff D).coeff m =
      (c ^ m * PowerSeries.invOfUnit (qPochhammer r r m) 1).coeff d := by
    rw [coeff_psSum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ n ∈ Finset.range (D + 1),
        ((PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n).coeff D).coeff m =
        if n = m then (c ^ m * PowerSeries.invOfUnit (qPochhammer r r m) 1 * X ^ m).coeff D else 0 := by
      intro n _
      have hcc := constantCoeff_qPochhammer_eq_one (q := r) hr n
      have hre : PowerSeries.invOfUnit (qPochhammer (Cmap r) (Cmap r) n) 1 * (Cmap c * Z) ^ n =
          Cmap (c ^ n * PowerSeries.invOfUnit (qPochhammer r r n) 1) * Z ^ n := by
        rw [mul_pow]
        simp only [Cmap, map_mul, map_pow, map_qPochhammer, map_invOfUnit_of_eq_one _ hcc]
        ring
      rw [hre, hcoeff_Cmap_Zpow]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
      mul_comm, PowerSeries.coeff_X_pow_mul']
    simp [D]
  have hLHS : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D).coeff m =
      (∑ k ∈ Finset.range (m + 1),
        a ^ (m - k) * b ^ k *
          PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer q q k) 1).coeff d := by
    have htrunc : (psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
        psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D =
        ((∑ j ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
          (∑ k ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D :=
      coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ coeff_psSum_eq_sum (fun j s hs ↦ coeff_mul_pow_eq_zero_of_lt haZ hs) (by omega))
        (fun t ht ↦ coeff_psSum_eq_sum (fun k s hs ↦ coeff_mul_pow_eq_zero_of_lt hbZ hs) (by omega))
    rw [htrunc, Finset.sum_mul_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hinner : ∀ j ∈ Finset.range (D + 1),
        ((∑ k ∈ Finset.range (D + 1),
          (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
          (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k)).coeff D).coeff m =
        ∑ k ∈ Finset.range (D + 1),
          if j + k = m then
            (a ^ j * b ^ k * PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q k) 1 * X ^ m).coeff D
          else 0 := by
      intro j _
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hccj := constantCoeff_qPochhammer_eq_one (q := q) hq j
      have hcck := constantCoeff_qPochhammer_eq_one (q := q) hq k
      have hre : (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) j) 1 * (Cmap a * Z) ^ j) *
            (PowerSeries.invOfUnit (qPochhammer (Cmap q) (Cmap q) k) 1 * (Cmap b * Z) ^ k) =
          Cmap (a ^ j * b ^ k *
            PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q k) 1) * Z ^ (j + k) := by
        rw [mul_pow, mul_pow, pow_add, ← invOfUnit_mul_invOfUnit hccj hcck]
        simp only [Cmap, map_mul, map_pow, map_qPochhammer, map_invOfUnit_of_eq_one _ hccj,
          map_invOfUnit_of_eq_one _ hcck]
        ring
      rw [hre, hcoeff_Cmap_Zpow]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hcollapse : ∀ k ∈ Finset.range (D + 1),
        (∑ j ∈ Finset.range (D + 1),
          if j + k = m then
            (a ^ j * b ^ k * PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q k) 1 * X ^ m).coeff D
          else 0) =
        if k ≤ m then
          (a ^ (m - k) * b ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (m - k) * qPochhammer q q k) 1).coeff d
        else 0 := by
      intro k _
      by_cases hk : k ≤ m
      · rw [ite_eq_left hk, Finset.sum_eq_single (m - k)]
        · rw [ite_eq_left (Nat.sub_add_cancel hk), mul_comm, PowerSeries.coeff_X_pow_mul']
          simp [D]
        · intro j _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hcollapse, map_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ D + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [← hLHS, hEq, hRHS]

/-- Cauchy product for `E(1, Z) * E(-1, Z) = 1 / (Z²; q⁴)_∞`:
`∑_{k=0}^m (-1)^k / ((q²; q²)_{m-k} (q²; q²)_k) = if 2 ∣ m then 1/(q⁴; q⁴)_{m/2} else 0`. -/
private lemma qEuler_cauchy_alt {R : Type*} [CommRing R] (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
      if 2 ∣ m then PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0 := by
  let Cmap : R⟦X⟧ →+* (Polynomial R)⟦X⟧ := PowerSeries.map Polynomial.C
  let Z : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X * X
  let Q2 : (Polynomial R)⟦X⟧ := Cmap ((X : R⟦X⟧) ^ 2)
  let Q4 : (Polynomial R)⟦X⟧ := Cmap ((X : R⟦X⟧) ^ 4)
  have hZ : Z.constantCoeff = 0 := by simp [Z]
  have hnegZ : (-Z).constantCoeff = 0 := by simp [hZ]
  have hZ2 : (Z ^ 2).constantCoeff = 0 := by simp [hZ]
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hQ2 : Q2.constantCoeff = 0 := by simp [Q2, Cmap]
  have hQ4 : Q4.constantCoeff = 0 := by simp [Q4, Cmap]
  have hQ2sq : Q2 ^ 2 = Q4 := by
    simp only [Q2, Q4, Cmap, ← map_pow, ← pow_mul]
  have hprod : qPochhammerInf Z Q2 * qPochhammerInf (-Z) Q2 = qPochhammerInf (Z ^ 2) Q4 := by
    rw [← hQ2sq]; exact qPochhammerInf_neg_mul hQ2
  have hE : psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k) =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n) := by
    rw [euler_qBinom_zero_inv hQ2 hZ, euler_qBinom_zero_inv hQ2 hnegZ, euler_qBinom_zero_inv hQ4 hZ2,
      invOfUnit_mul_invOfUnit (constantCoeff_qPochhammerInf_eq_one hZ)
        (constantCoeff_qPochhammerInf_eq_one hnegZ), hprod]
  have hcoeff_Cmap_Zpow : ∀ (f : R⟦X⟧) (s d : ℕ),
      ((Cmap f * Z ^ s).coeff d).coeff m = if s = m then (f * X ^ m).coeff d else 0 := by
    intro f s d
    have hZs : Z ^ s = PowerSeries.C (Polynomial.X ^ s) * (X : (Polynomial R)⟦X⟧) ^ s := by
      simp [Z, mul_pow]
    rw [hZs, show Cmap f * (PowerSeries.C (Polynomial.X ^ s) * X ^ s) =
        PowerSeries.C (Polynomial.X ^ s) * (Cmap f * X ^ s) by ring, PowerSeries.coeff_C_mul]
    have hCmapX : Cmap f * (X : (Polynomial R)⟦X⟧) ^ s = Cmap (f * X ^ s) := by
      simp [Cmap, map_mul, map_pow]
    rw [hCmapX, PowerSeries.coeff_map, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : s = m
    · subst h; simp
    · simp [h, Ne.symm h]
  ext d
  set D := d + m
  have hEq : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D).coeff m =
      ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n)).coeff D).coeff m := by
    rw [hE]
  have hRHS : ((psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n)).coeff D).coeff m =
      (if 2 ∣ m then PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0).coeff d := by
    rw [coeff_psSum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ n ∈ Finset.range (D + 1),
        ((PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n).coeff D).coeff m =
        if 2 * n = m then
          (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1 * X ^ m).coeff D
        else 0 := by
      intro n _
      have hcc := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 4) hX4 n
      have hre : PowerSeries.invOfUnit (qPochhammer Q4 Q4 n) 1 * (Z ^ 2) ^ n =
          Cmap (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1) * Z ^ (2 * n) := by
        rw [← pow_mul]
        simp only [Q4, Cmap, map_qPochhammer, map_invOfUnit_of_eq_one _ hcc]
      rw [hre, hcoeff_Cmap_Zpow]
    rw [Finset.sum_congr rfl hterm]
    by_cases h2 : 2 ∣ m
    · rw [ite_eq_left h2, Finset.sum_eq_single (m / 2)]
      · rw [ite_eq_left (Nat.mul_div_cancel' h2), mul_comm, PowerSeries.coeff_X_pow_mul']
        simp [D]
      · intro n _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right h2, map_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [ite_eq_right (fun h ↦ h2 ⟨n, h.symm⟩)]
  have hLHS : ((psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
      psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D).coeff m =
      (∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff d := by
    have htrunc : (psSum (fun j ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
        psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D =
        ((∑ j ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
          (∑ k ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D :=
      coeff_mul_eq_of_forall_coeff_eq
        (fun t ht ↦ coeff_psSum_eq_sum (fun j s hs ↦ coeff_mul_pow_eq_zero_of_lt hZ hs) (by omega))
        (fun t ht ↦ coeff_psSum_eq_sum (fun k s hs ↦ coeff_mul_pow_eq_zero_of_lt hnegZ hs) (by omega))
    rw [htrunc, Finset.sum_mul_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hinner : ∀ j ∈ Finset.range (D + 1),
        ((∑ k ∈ Finset.range (D + 1),
          (PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
          (PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k)).coeff D).coeff m =
        ∑ k ∈ Finset.range (D + 1),
          if j + k = m then
            ((-1 : R⟦X⟧) ^ k *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
              X ^ m).coeff D
          else 0 := by
      intro j _
      rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hccj := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 j
      have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
      have hre : (PowerSeries.invOfUnit (qPochhammer Q2 Q2 j) 1 * Z ^ j) *
            (PowerSeries.invOfUnit (qPochhammer Q2 Q2 k) 1 * (-Z) ^ k) =
          Cmap ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) * Z ^ (j + k) := by
        rw [show -Z = (-1 : (Polynomial R)⟦X⟧) * Z by ring, mul_pow, pow_add,
          ← invOfUnit_mul_invOfUnit hccj hcck]
        simp only [Q2, Cmap, map_mul, map_pow, map_neg, map_one, map_qPochhammer,
          map_invOfUnit_of_eq_one _ hccj, map_invOfUnit_of_eq_one _ hcck]
        ring
      rw [hre, hcoeff_Cmap_Zpow]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hcollapse : ∀ k ∈ Finset.range (D + 1),
        (∑ j ∈ Finset.range (D + 1),
          if j + k = m then
            ((-1 : R⟦X⟧) ^ k *
              PowerSeries.invOfUnit
                (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) j * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
              X ^ m).coeff D
          else 0) =
        if k ≤ m then
          ((-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1).coeff d
        else 0 := by
      intro k _
      by_cases hk : k ≤ m
      · rw [ite_eq_left hk, Finset.sum_eq_single (m - k)]
        · rw [ite_eq_left (Nat.sub_add_cancel hk), mul_comm, PowerSeries.coeff_X_pow_mul']
          simp [D]
        · intro j _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hcollapse, map_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ D + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [← hLHS, hEq, hRHS]

/-- Slater's series `S₃`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{r²} / (q; q)_{2r} = G(q⁴)`. -/
lemma slater_S3 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
      (rogersG R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k) * (r + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX r
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 r
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (r * r) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ (r * r) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hk1 : k * (k - 1) + k = k * k := by
        cases k with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck]
    calc (X : R⟦X⟧) ^ (r * r) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ (r * r) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ by
    have hre : (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k) * (r + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) * ((-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
      ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hdiag : psSum (fun m ↦ ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      psSum (fun m ↦ if 2 ∣ m then
        (X : R⟦X⟧) ^ (m * m) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0) := by
    refine psSum_congr fun m ↦ ?_
    have hpull : ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ (m * m) * ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    rw [hpull, qEuler_cauchy_alt]
    split_ifs <;> simp
  rw [hdiag, psSum_even_odd (fun m d hd ↦ by
    split_ifs
    · exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
    · simp)]
  have hodd0 : psSum (fun n ↦ if 2 ∣ (2 * n + 1) then
      (X : R⟦X⟧) ^ ((2 * n + 1) * (2 * n + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) ((2 * n + 1) / 2)) 1 else (0 : R⟦X⟧)) = 0 := by
    ext d; simp [coeff_psSum, show ∀ n : ℕ, ¬ 2 ∣ (2 * n + 1) by intro n; omega]
  rw [hodd0, add_zero, ← rogersGSum_eq_rogersG R, rogersGSum_eq_psSum R,
    expand_psSum (by decide) (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  refine psSum_congr fun n ↦ ?_
  rw [ite_eq_left ⟨n, rfl⟩, Nat.mul_div_right n (by decide), map_mul, map_pow,
    PowerSeries.expand_X, expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX n),
    expand_qPochhammer, PowerSeries.expand_X, ← pow_mul]
  congr 2; ring

/-- Slater's series `S₂`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{(r+1)²} / (q; q)_{2r+1} = q H(q⁴)`. -/
lemma slater_S2 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
      X * (rogersH R).expand 4 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1)) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r + 1) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul_succ (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX (r + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (r + 1)
      rw [← pow_mul, ← pow_succ', show 2 * (r + 1) + 1 = 2 * r + 3 by ring] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 3)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hk1 : k * (k - 1) + k = k * k := by
        cases k with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck]
    calc (X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ ((r + 1) * (r + 1)) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ by
    have hre : (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ ((r + k + 1) * (r + k + 1)) * ((-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by
      ring
    rw [hre]
    exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hdiag : psSum (fun m ↦ ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k + 1) * (m - k + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      psSum (fun m ↦ if 2 ∣ m then
        (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) (m / 2)) 1 else 0) := by
    refine psSum_congr fun m ↦ ?_
    have hpull : ∑ k ∈ Finset.range (m + 1),
        (-1 : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ ((m - k + k + 1) * (m - k + k + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 =
        (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) * ∑ k ∈ Finset.range (m + 1),
          (-1 : R⟦X⟧) ^ k *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
                qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
    rw [hpull, qEuler_cauchy_alt]
    split_ifs <;> simp
  rw [hdiag, psSum_even_odd (fun m d hd ↦ by
    split_ifs
    · exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
    · simp)]
  have hodd0 : psSum (fun n ↦ if 2 ∣ (2 * n + 1) then
      (X : R⟦X⟧) ^ ((2 * n + 1 + 1) * (2 * n + 1 + 1)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) ((2 * n + 1) / 2)) 1 else (0 : R⟦X⟧)) = 0 := by
    ext d; simp [coeff_psSum, show ∀ n : ℕ, ¬ 2 ∣ (2 * n + 1) by intro n; omega]
  rw [hodd0, add_zero, ← rogersHSum_eq_rogersH R, rogersHSum_eq_psSum R,
    expand_psSum (by decide) (fun n d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)),
    ← psSum_mul_left X (fun n d hd ↦ by
      by_cases h4 : 4 ∣ d
      · obtain ⟨t, rfl⟩ := h4
        rw [PowerSeries.coeff_expand_mul]
        exact coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith)
      · exact PowerSeries.coeff_expand_of_not_dvd 4 (by decide) _ h4)]
  refine psSum_congr fun n ↦ ?_
  rw [ite_eq_left ⟨n, rfl⟩, Nat.mul_div_right n (by decide), map_mul, map_pow,
    PowerSeries.expand_X, expand_invOfUnit_of_eq_one (by decide) (constantCoeff_qPochhammer_eq_one hX n),
    expand_qPochhammer, PowerSeries.expand_X, ← pow_mul, ← mul_assoc, ← pow_succ']
  congr 2; ring

/-- Slater's series `S₁`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{r(r+1)} / (q; q)_{2r} = G(-q)`. -/
lemma slater_S1 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1) =
      negSubst R (rogersG R) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (r * (r + 1)) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) * ((X : R⟦X⟧) ^ r * (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1))) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX r
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 r
      rw [← pow_mul, ← pow_succ'] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (r * (r + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 1)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 1)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ (r * (r + 1)) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k) * (r + k)) * (X : R⟦X⟧) ^ r := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hk1 : k * (k - 1) + k = k * k := by
        cases k with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck]
    calc (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ (r * (r + 1)) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 1)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]; ring
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  rw [← rogersGSum_eq_rogersG R, rogersGSum_eq_psSum R, negSubst_psSum]
  refine psSum_congr fun m ↦ ?_
  have hpull : ∑ k ∈ Finset.range (m + 1),
      (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k)) * ((X : R⟦X⟧) ^ (m - k) * (-1 : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      (X : R⟦X⟧) ^ (m * m) * ∑ k ∈ Finset.range (m + 1),
        (X : R⟦X⟧) ^ (m - k) * (-1 : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hcauchy := qEuler_cauchy_prod (R := R) (a := (X : R⟦X⟧)) (b := (-1 : R⟦X⟧))
    (c := (-1 : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (r := (-X : R⟦X⟧)) hX2 hnegX (fun Z hZ ↦ by
      have h2 := qPochhammerInf_multisection (a := -Z) (q := -PowerSeries.map Polynomial.C (X : R⟦X⟧))
        (by simp) (m := 2) (by decide)
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
        pow_one, neg_sq, map_neg, map_one, neg_one_mul, map_pow] at h2 ⊢
      rw [show -Z * -PowerSeries.map Polynomial.C (X : R⟦X⟧) =
        PowerSeries.map Polynomial.C (X : R⟦X⟧) * Z by ring] at h2
      rw [mul_comm, ← h2]) m
  rw [hpull, hcauchy, map_mul, map_pow, negSubst_X,
    negSubst_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX m),
    negSubst_qPochhammer, negSubst_X, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
  rw [neg_one_pow_mul_self]; ring

/-- Slater's series `S₄`: `(q; q²)_∞ * ∑_{r ≥ 0} q^{r(r+1)} / (q; q)_{2r+1} = H(-q)`. -/
lemma slater_S4 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1) =
      negSubst R (rogersH R) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnegX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  rw [← psSum_mul_left _ (fun r d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  have hstep1 : psSum (fun r ↦ qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        ((X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * r + 1)) 1)) =
      psSum (fun r ↦ psSum (fun k ↦
        (X : R⟦X⟧) ^ ((r + k) * (r + k + 1)) * ((1 : R⟦X⟧) ^ r * (-X : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1))) := by
    refine psSum_congr fun r ↦ ?_
    have hsplit : qPochhammer (X : R⟦X⟧) X (2 * r + 1) =
        qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1) * qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r := by
      have h := qPochhammer_two_mul_succ (X : R⟦X⟧) X r; rw [← sq] at h; exact h
    have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX (r + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX2 r
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    have hshift : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 =
        qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      have h := qPochhammerInf_mul_invOfUnit_qPochhammer (a := (X : R⟦X⟧)) (q := X ^ 2) hX hX2 (r + 1)
      rw [← pow_mul, ← pow_succ', show 2 * (r + 1) + 1 = 2 * r + 3 by ring] at h; exact h
    have hre : qPochhammerInf (X : R⟦X⟧) (X ^ 2) *
          ((X : R⟦X⟧) ^ (r * (r + 1)) *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (r + 1)) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1)) =
        ((X : R⟦X⟧) ^ (r * (r + 1)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1) *
          qPochhammerInf ((X : R⟦X⟧) ^ (2 * r + 3)) (X ^ 2) := by
      rw [← hshift]; ring
    have hz : ((X : R⟦X⟧) ^ (2 * r + 3)).constantCoeff = 0 := by simp [map_pow]
    rw [hre, ← euler_qBinom_alt hX2 hz,
      ← psSum_mul_left _ (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
    refine psSum_congr fun k ↦ ?_
    have hcck := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 k
    have hexp : (X : R⟦X⟧) ^ (r * (r + 1)) *
          (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k) =
        (X : R⟦X⟧) ^ ((r + k) * (r + k + 1)) * (X : R⟦X⟧) ^ k := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ t =>
          simp only [Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
      have hk1 : k * (k - 1) + k = k * k := by
        cases k with
        | zero => rfl
        | succ t => simp only [Nat.add_sub_cancel]; ring
      nlinarith
    rw [← invOfUnit_mul_invOfUnit hcc2 hcck, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, one_pow, one_mul]
    calc (X : R⟦X⟧) ^ (r * (r + 1)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
          ((-1 : R⟦X⟧) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)
        = (-1 : R⟦X⟧) ^ k *
            ((X : R⟦X⟧) ^ (r * (r + 1)) *
              (((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * ((X : R⟦X⟧) ^ (2 * r + 3)) ^ k)) *
            (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) r) 1 *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) := by ring
      _ = _ := by rw [hexp]; ring
  rw [hstep1, psSum_diagonal (fun r k d hd ↦ coeff_X_pow_mul_eq_zero_of_lt _ (by nlinarith))]
  rw [← rogersHSum_eq_rogersH R, rogersHSum_eq_psSum R, negSubst_psSum]
  refine psSum_congr fun m ↦ ?_
  have hpull : ∑ k ∈ Finset.range (m + 1),
      (X : R⟦X⟧) ^ ((m - k + k) * (m - k + k + 1)) * ((1 : R⟦X⟧) ^ (m - k) * (-X : R⟦X⟧) ^ k *
        PowerSeries.invOfUnit
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
            qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1) =
      (X : R⟦X⟧) ^ (m * (m + 1)) * ∑ k ∈ Finset.range (m + 1),
        (1 : R⟦X⟧) ^ (m - k) * (-X : R⟦X⟧) ^ k *
          PowerSeries.invOfUnit
            (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) *
              qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hcauchy := qEuler_cauchy_prod (R := R) (a := (1 : R⟦X⟧)) (b := (-X : R⟦X⟧))
    (c := (1 : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) (r := (-X : R⟦X⟧)) hX2 hnegX (fun Z hZ ↦ by
      have h2 := qPochhammerInf_multisection (a := Z) (q := -PowerSeries.map Polynomial.C (X : R⟦X⟧))
        (by simp) (m := 2) (by decide)
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
        pow_one, neg_sq, map_neg, map_one, map_pow] at h2 ⊢
      rw [show Z * -PowerSeries.map Polynomial.C (X : R⟦X⟧) =
        -PowerSeries.map Polynomial.C (X : R⟦X⟧) * Z by ring] at h2
      exact h2.symm) m
  rw [hpull, hcauchy, one_pow, one_mul, map_mul, map_pow, negSubst_X,
    negSubst_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX m),
    negSubst_qPochhammer, negSubst_X, show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow]
  have heven : (-1 : R⟦X⟧) ^ (m * (m + 1)) = 1 := by
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
    rw [ht, pow_mul, neg_one_sq, one_pow]
  rw [heven, one_mul]

/-- Pure Rogers–Ramanujan / theta identity (T0):
`φ(q) G(-q) - φ(-q) G(q) = 2 q ψ(q²) H(q⁴)`. -/
lemma theta_T0 :
    ramanujanPhi R * negSubst R (rogersG R) - negSubst R (ramanujanPhi R) * rogersG R =
      2 * X * (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) := by
  suffices hZ : ramanujanPhi ℤ * negSubst ℤ (rogersG ℤ) - negSubst ℤ (ramanujanPhi ℤ) * rogersG ℤ =
      2 * X * (ramanujanPsi ℤ).expand 2 (by decide) * (rogersH ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
      map_ramanujanPhi, map_ramanujanPsi, map_rogersG, map_rogersH] using h
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have h2 : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) -
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      negSubst ℤ (ramanujanPhi ℤ) := by
    have h := congrArg (negSubst ℤ) h1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩] at h
    linear_combination h
  have hdet : eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
      negSubst ℤ (rogersG ℤ) * rogersH ℤ) = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := LN_p237_id01_cleared ℤ
    have hB := LN_p237_id02_cleared ℤ
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
            negSubst ℤ (rogersG ℤ) * rogersH ℤ))
        = eulerProdPow ℤ 2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) := by ring
      _ = 2 * eulerProdPow ℤ 2 := by rw [hA]; ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
      _ = _ := by ring
  linear_combination -negSubst ℤ (rogersG ℤ) * h1 + rogersG ℤ * h2 +
    X * (rogersH ℤ).expand 4 (by decide) * hdet

/-- Pure Rogers–Ramanujan / theta identity (T1):
`φ(q) H(-q) + φ(-q) H(q) = 2 ψ(q²) G(q⁴)`. -/
lemma theta_T1 :
    ramanujanPhi R * negSubst R (rogersH R) + negSubst R (ramanujanPhi R) * rogersH R =
      2 * (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) := by
  suffices hZ : ramanujanPhi ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (ramanujanPhi ℤ) * rogersH ℤ =
      2 * (ramanujanPsi ℤ).expand 2 (by decide) * (rogersG ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_ofNat, map_expand, map_negSubst,
      map_ramanujanPhi, map_ramanujanPsi, map_rogersG, map_rogersH] using h
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have h2 : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) -
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      negSubst ℤ (ramanujanPhi ℤ) := by
    have h := congrArg (negSubst ℤ) h1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩] at h
    linear_combination h
  have hdet : eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
      negSubst ℤ (rogersG ℤ) * rogersH ℤ) = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := LN_p237_id01_cleared ℤ
    have hB := LN_p237_id02_cleared ℤ
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
            negSubst ℤ (rogersG ℤ) * rogersH ℤ))
        = eulerProdPow ℤ 2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) := by ring
      _ = 2 * eulerProdPow ℤ 2 := by rw [hA]; ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
      _ = _ := by ring
  linear_combination -negSubst ℤ (rogersH ℤ) * h1 - rogersH ℤ * h2 +
    (rogersG ℤ).expand 4 (by decide) * hdet

/-- Exact 2-dissection of `G(q)` and `H(q)` (via Wave 1 `LN_p236_id02`, `LN_p236_id04`, `LN_p237_id04`):
1. `f(-q²) (G(q) - G(-q)) = 2 q f(-q⁸) H(-q⁴)`
2. `f(-q²) (H(q) + H(-q)) = 2 f(-q⁸) G(-q⁴)`
3. `f(-q²) (G(q) + G(-q)) = 2 f(-q⁸) G(q¹⁶)`
4. `f(-q²) (H(q) - H(-q)) = 2 q³ f(-q⁸) H(q¹⁶)`. -/
lemma rogersG_H_dissect_two :
    eulerProdPow R 2 * (rogersG R - negSubst R (rogersG R)) =
      2 * X * eulerProdPow R 8 * (negSubst R (rogersH R)).expand 4 (by decide) ∧
    eulerProdPow R 2 * (rogersH R + negSubst R (rogersH R)) =
      2 * eulerProdPow R 8 * (negSubst R (rogersG R)).expand 4 (by decide) ∧
    eulerProdPow R 2 * (rogersG R + negSubst R (rogersG R)) =
      2 * eulerProdPow R 8 * (rogersG R).expand 16 (by decide) ∧
    eulerProdPow R 2 * (rogersH R - negSubst R (rogersH R)) =
      2 * X ^ 3 * eulerProdPow R 8 * (rogersH R).expand 16 (by decide) := by
  suffices hZ :
      eulerProdPow ℤ 2 * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) =
        2 * X * eulerProdPow ℤ 8 * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide) ∧
      eulerProdPow ℤ 2 * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) =
        2 * eulerProdPow ℤ 8 * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) ∧
      eulerProdPow ℤ 2 * (rogersG ℤ + negSubst ℤ (rogersG ℤ)) =
        2 * eulerProdPow ℤ 8 * (rogersG ℤ).expand 16 (by decide) ∧
      eulerProdPow ℤ 2 * (rogersH ℤ - negSubst ℤ (rogersH ℤ)) =
        2 * X ^ 3 * eulerProdPow ℤ 8 * (rogersH ℤ).expand 16 (by decide) by
    rcases hZ with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h1
      simpa [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersG, map_rogersH] using h
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h2
      simpa [map_add, map_mul, map_ofNat, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersG, map_rogersH] using h
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h3
      simpa [map_add, map_mul, map_ofNat, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersG] using h
    · have h := congrArg (PowerSeries.map (Int.castRingHom R)) h4
      simpa [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
        map_eulerProdPow, map_rogersH] using h
  have hdet : eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
      negSubst ℤ (rogersG ℤ) * rogersH ℤ) = 2 * (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := LN_p237_id01_cleared ℤ
    have hB := LN_p237_id02_cleared ℤ
    have hu : IsUnit (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ))).pow 2
    apply hu.mul_left_cancel
    calc ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
          (eulerProdPow ℤ 2 * (rogersG ℤ * negSubst ℤ (rogersH ℤ) +
            negSubst ℤ (rogersG ℤ) * rogersH ℤ))
        = eulerProdPow ℤ 2 * (((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ)) := by ring
      _ = 2 * eulerProdPow ℤ 2 := by rw [hA]; ring
      _ = 2 * ((negSubst ℤ (ramanujanChi ℤ)).expand 2 (by decide)) ^ 2 *
            (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
      _ = _ := by ring
  have hchi_psi : (ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 8 =
      (ramanujanPsi ℤ).expand 2 (by decide) := by
    have hA := congrArg (PowerSeries.expand 2 (by decide))
      (ramanujanChi_mul_eulerProd_mul_eulerProdPow_four ℤ)
    rw [map_mul, map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide)] at hA
    have hB := congrArg (PowerSeries.expand 2 (by decide)) (ramanujanPsi_mul_eulerProd ℤ)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand ℤ (by decide),
      expand_eulerProdPow ℤ (by decide) (by decide)] at hB
    apply (isUnit_eulerProdPow ℤ (by decide : (2 : ℕ) ≠ 0)).mul_left_cancel
    calc eulerProdPow ℤ 2 * ((ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 8)
        = (ramanujanChi ℤ).expand 2 (by decide) * eulerProdPow ℤ 2 * eulerProdPow ℤ 8 := by ring
      _ = (eulerProdPow ℤ 4) ^ 2 := hA
      _ = eulerProdPow ℤ 2 * (ramanujanPsi ℤ).expand 2 (by decide) := hB.symm
  have hid04 := LN_p237_id04 ℤ
  have hid04_neg : rogersG ℤ * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) -
      X * (rogersH ℤ * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide)) =
      (ramanujanChi ℤ).expand 2 (by decide) := by
    have h := congrArg (negSubst ℤ) hid04
    rw [map_add, map_mul, map_mul, map_mul, negSubst_negSubst, negSubst_negSubst, negSubst_X,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩, negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩] at h
    linear_combination h
  have hu_psi2 : IsUnit ((ramanujanPsi ℤ).expand 2 (by decide)) :=
    (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_ramanujanPsi ℤ)
  have h1 : eulerProdPow ℤ 2 * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) =
      2 * X * eulerProdPow ℤ 8 * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide) := by
    apply hu_psi2.mul_left_cancel
    have hlin : (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) *
        (X * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide)) =
        (ramanujanChi ℤ).expand 2 (by decide) * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) := by
      linear_combination rogersG ℤ * hid04 - negSubst ℤ (rogersG ℤ) * hid04_neg
    linear_combination -eulerProdPow ℤ 2 * (rogersG ℤ - negSubst ℤ (rogersG ℤ)) * hchi_psi -
      eulerProdPow ℤ 2 * eulerProdPow ℤ 8 * hlin +
      X * eulerProdPow ℤ 8 * (negSubst ℤ (rogersH ℤ)).expand 4 (by decide) * hdet
  have h2 : eulerProdPow ℤ 2 * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) =
      2 * eulerProdPow ℤ 8 * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) := by
    apply hu_psi2.mul_left_cancel
    have hlin : (rogersG ℤ * negSubst ℤ (rogersH ℤ) + negSubst ℤ (rogersG ℤ) * rogersH ℤ) *
        (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) =
        (ramanujanChi ℤ).expand 2 (by decide) * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) := by
      linear_combination rogersH ℤ * hid04 + negSubst ℤ (rogersH ℤ) * hid04_neg
    linear_combination -eulerProdPow ℤ 2 * (rogersH ℤ + negSubst ℤ (rogersH ℤ)) * hchi_psi -
      eulerProdPow ℤ 2 * eulerProdPow ℤ 8 * hlin +
      eulerProdPow ℤ 8 * (negSubst ℤ (rogersG ℤ)).expand 4 (by decide) * hdet
  -- Now prove h3 and h4 simultaneously using `LN_p236_id02` and `LN_p236_id04`!
  have hphi_even : ramanujanPhi ℤ + negSubst ℤ (ramanujanPhi ℤ) =
      2 * (ramanujanPhi ℤ).expand 4 (by decide) := by
    have h := ramanujanPhi_dissect_two ℤ
    have h1' : ramanujanPhi ℤ = (ramanujanPhi ℤ).expand 4 (by decide) +
        2 * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
      ext d
      have hd := congrArg (PowerSeries.coeff d) h
      simpa [two_mul, two_smul] using hd
    have h2' : negSubst ℤ (ramanujanPhi ℤ) = (ramanujanPhi ℤ).expand 4 (by decide) -
        2 * (X * (ramanujanPsi ℤ).expand 8 (by decide)) := by
      have hneg := congrArg (negSubst ℤ) h1'
      rw [map_add, map_mul, map_ofNat, map_mul, negSubst_X,
        negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
        negSubst_expand_even ℤ (by decide) ⟨4, rfl⟩] at hneg
      linear_combination hneg
    linear_combination h1' + h2'
  have hA1 : eulerProdPow ℤ 2 * (rogersG ℤ * (rogersG ℤ).expand 4 (by decide) +
      X * (rogersH ℤ * (rogersH ℤ).expand 4 (by decide))) = ramanujanPhi ℤ := by
    rw [LN_p236_id02 ℤ, LN_p236_id03_cleared ℤ]
  have hA1_neg : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) -
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      negSubst ℤ (ramanujanPhi ℤ) := by
    have h := congrArg (negSubst ℤ) hA1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩] at h
    linear_combination h
  have hA1_4 : eulerProdPow ℤ 8 * ((rogersG ℤ).expand 4 (by decide) * (rogersG ℤ).expand 16 (by decide) +
      X ^ 4 * ((rogersH ℤ).expand 4 (by decide) * (rogersH ℤ).expand 16 (by decide))) =
      (ramanujanPhi ℤ).expand 4 (by decide) := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) hA1
    rw [map_mul, map_add, map_mul, map_mul, map_mul, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (by decide) (by decide),
      expand_expand_eq, expand_expand_eq] at h
    exact h
  have hA2 := LN_p236_id04_cleared ℤ
  have hA2_neg : eulerProdPow ℤ 2 * (negSubst ℤ (rogersG ℤ) * (rogersG ℤ).expand 4 (by decide) +
      X * (negSubst ℤ (rogersH ℤ) * (rogersH ℤ).expand 4 (by decide))) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) := by
    have h := congrArg (negSubst ℤ) hA2
    have hodd5 : negSubst ℤ ((ramanujanPhi ℤ).expand 5 (by decide)) =
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) :=
      negSubst_expand_odd ℤ (by decide) ⟨2, rfl⟩ (ramanujanPhi ℤ)
    rw [map_mul, map_sub, map_mul, map_mul, map_mul, negSubst_X,
      eulerProdPow_eq_expand ℤ (by decide), negSubst_expand_even ℤ (by decide) ⟨1, rfl⟩,
      ← eulerProdPow_eq_expand ℤ (by decide),
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      negSubst_expand_even ℤ (by decide) ⟨2, rfl⟩,
      hodd5] at h
    linear_combination h
  have hA2_4 : eulerProdPow ℤ 8 * ((rogersG ℤ).expand 4 (by decide) * (rogersG ℤ).expand 16 (by decide) -
      X ^ 4 * ((rogersH ℤ).expand 4 (by decide) * (rogersH ℤ).expand 16 (by decide))) =
      (ramanujanPhi ℤ).expand 20 (by decide) := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) hA2
    rw [map_mul, map_sub, map_mul, map_mul, map_mul, PowerSeries.expand_X,
      expand_eulerProdPow ℤ (by decide) (by decide),
      expand_expand_eq, expand_expand_eq, expand_expand_eq] at h
    exact h
  have hphi5_even : (ramanujanPhi ℤ).expand 5 (by decide) +
      (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) =
      2 * (ramanujanPhi ℤ).expand 20 (by decide) := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hphi_even
    rw [map_add, map_mul, map_ofNat, expand_expand_eq] at h
    exact h
  set U := eulerProdPow ℤ 2 * (rogersG ℤ + negSubst ℤ (rogersG ℤ)) -
    2 * eulerProdPow ℤ 8 * (rogersG ℤ).expand 16 (by decide)
  set V := eulerProdPow ℤ 2 * (rogersH ℤ - negSubst ℤ (rogersH ℤ)) -
    2 * X ^ 3 * eulerProdPow ℤ 8 * (rogersH ℤ).expand 16 (by decide)
  have hUV1 : U * (rogersG ℤ).expand 4 (by decide) + X * V * (rogersH ℤ).expand 4 (by decide) = 0 := by
    dsimp only [U, V]
    linear_combination hA1 + hA1_neg + hphi_even - 2 * hA1_4
  have hUV2 : U * (rogersG ℤ).expand 4 (by decide) - X * V * (rogersH ℤ).expand 4 (by decide) = 0 := by
    dsimp only [U, V]
    linear_combination hA2 + hA2_neg + hphi5_even - 2 * hA2_4
  have hU0 : U = 0 := by
    have h2U : 2 * (U * (rogersG ℤ).expand 4 (by decide)) = 0 := by linear_combination hUV1 + hUV2
    have hU' : U * (rogersG ℤ).expand 4 (by decide) = 0 := by
      ext d
      have hd := congrArg (PowerSeries.coeff d) h2U
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_zero] at hd
      rw [map_zero]; omega
    have huG : IsUnit ((rogersG ℤ).expand 4 (by decide)) :=
      (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersG ℤ)
    exact huG.mul_right_cancel (by simpa using hU')
  have hV0 : V = 0 := by
    have h2V : 2 * (X * (V * (rogersH ℤ).expand 4 (by decide))) = 0 := by
      linear_combination hUV1 - hUV2
    have hXV : X * (V * (rogersH ℤ).expand 4 (by decide)) = 0 := by
      ext d
      have hd := congrArg (PowerSeries.coeff d) h2V
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_zero] at hd
      rw [map_zero]; omega
    have hV' : V * (rogersH ℤ).expand 4 (by decide) = 0 :=
      X_pow_mul_left_cancel (k := 1) (by simpa [pow_one] using hXV)
    have huH : IsUnit ((rogersH ℤ).expand 4 (by decide)) :=
      (isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersH ℤ)
    exact huH.mul_right_cancel (by simpa using hV')
  exact ⟨h1, h2, sub_eq_zero.mp hU0, sub_eq_zero.mp hV0⟩

/-- Pure Rogers–Ramanujan / theta identity (T0_even):
`f(-q²) (φ(q) G(-q) + φ(-q) G(q)) = 2 f(-q⁸) (φ(q⁴) G(q¹⁶) - 2 q² ψ(q⁸) H(-q⁴))`. -/
lemma theta_T0_even :
    eulerProdPow R 2 *
        (ramanujanPhi R * negSubst R (rogersG R) + negSubst R (ramanujanPhi R) * rogersG R) =
      2 * eulerProdPow R 8 *
        ((ramanujanPhi R).expand 4 (by decide) * (rogersG R).expand 16 (by decide) -
          2 * X ^ 2 * (ramanujanPsi R).expand 8 (by decide) *
            (negSubst R (rogersH R)).expand 4 (by decide)) := by
  have hphi := ramanujanPhi_dissect_two R
  have hphi1 : ramanujanPhi R = (ramanujanPhi R).expand 4 (by decide) +
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    conv_lhs => rw [hphi]
    rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]; ring
  have hphi2 : negSubst R (ramanujanPhi R) = (ramanujanPhi R).expand 4 (by decide) -
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    have h := congrArg (negSubst R) hphi1
    rw [map_add, map_mul, map_mul, map_ofNat, negSubst_X,
      negSubst_expand_even R (by decide) ⟨2, rfl⟩,
      negSubst_expand_even R (by decide) ⟨4, rfl⟩] at h
    linear_combination h
  rcases rogersG_H_dissect_two R with ⟨h1, _, h3, _⟩
  linear_combination negSubst R (rogersG R) * eulerProdPow R 2 * hphi1 +
    rogersG R * eulerProdPow R 2 * hphi2 +
    (ramanujanPhi R).expand 4 (by decide) * h3 -
    2 * X * (ramanujanPsi R).expand 8 (by decide) * h1

/-- Pure Rogers–Ramanujan / theta identity (T1_odd):
`f(-q²) (φ(q) H(-q) - φ(-q) H(q)) = 2 q f(-q⁸) (2 ψ(q⁸) G(-q⁴) - q² φ(q⁴) H(q¹⁶))`. -/
lemma theta_T1_odd :
    eulerProdPow R 2 *
        (ramanujanPhi R * negSubst R (rogersH R) - negSubst R (ramanujanPhi R) * rogersH R) =
      2 * X * eulerProdPow R 8 *
        (2 * (ramanujanPsi R).expand 8 (by decide) * (negSubst R (rogersG R)).expand 4 (by decide) -
          X ^ 2 * (ramanujanPhi R).expand 4 (by decide) * (rogersH R).expand 16 (by decide)) := by
  have hphi := ramanujanPhi_dissect_two R
  have hphi1 : ramanujanPhi R = (ramanujanPhi R).expand 4 (by decide) +
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    conv_lhs => rw [hphi]
    rw [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]; ring
  have hphi2 : negSubst R (ramanujanPhi R) = (ramanujanPhi R).expand 4 (by decide) -
      2 * X * (ramanujanPsi R).expand 8 (by decide) := by
    have h := congrArg (negSubst R) hphi1
    rw [map_add, map_mul, map_mul, map_ofNat, negSubst_X,
      negSubst_expand_even R (by decide) ⟨2, rfl⟩,
      negSubst_expand_even R (by decide) ⟨4, rfl⟩] at h
    linear_combination h
  rcases rogersG_H_dissect_two R with ⟨_, h2, _, h4⟩
  linear_combination negSubst R (rogersH R) * eulerProdPow R 2 * hphi1 -
    rogersH R * eulerProdPow R 2 * hphi2 -
    (ramanujanPhi R).expand 4 (by decide) * h4 +
    2 * X * (ramanujanPsi R).expand 8 (by decide) * h2

end SlaterAndTheta


end LostNotebook.MockTheta
