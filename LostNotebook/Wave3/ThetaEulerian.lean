/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch

/-!
# Book p. 34 Theta-Quotient Eulerian Series (`LN_p034_qs_01`–`LN_p034_qs_04`)

Formal proofs of Ramanujan's four Eulerian expansions for the Jacobi theta quotients
`φ(-q^3)/φ(-q)`, `φ(-q^2)/φ(-q)`, `φ(-q^4)/φ(-q)`, and `φ(q)/φ(-q)` from Book p. 34
of the Lost Notebook (Andrews & Berndt, Part II, Ch. 7), over any commutative ring `R`
(cleared-denominator form) and any field `K` (division form with `⁻¹`).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook.Wave3.ThetaEulerian

open LostNotebook

/-! ### Section 1: Helpers, Gaussian Integers `ℤ[i]`, and Expanded Unit Bailey Pair -/

section Helpers

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma eq_mul_inv_of_mul_eq {K : Type*} [Field K] {u a b : K⟦X⟧}
    (hu : IsUnit u) (h : a * u = b) : a = b * u⁻¹ := by
  have hc : u.constantCoeff ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
  rw [← h, mul_assoc, PowerSeries.mul_inv_cancel u hc, mul_one]

private lemma isUnit_negSubst_ramanujanPhi (R : Type*) [CommRing R] :
    IsUnit (negSubst R (ramanujanPhi R)) := by
  apply isUnit_of_constantCoeff_eq_one
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_ramanujanPhi]

private lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk = PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have hku : (u.expand k hk).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, hu]
  apply (isUnit_of_constantCoeff_eq_one hku).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hku]

private lemma expand_qPochhammer {k : ℕ} (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer, map_prod]

private lemma map_negSubst (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_map, coeff_negSubst]

private lemma map_expand (φ : R →+* S) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext n; by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv; simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

private lemma qPochhammer_neg_one_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer (-1 : R⟦X⟧) q (n + 1) = (2 : R⟦X⟧) * qPochhammer (-q) q n := by
  rw [qPochhammer_succ', show (1 : R⟦X⟧) - (-1) = 2 by ring, neg_one_mul]

private lemma qPochhammer_self_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by rw [qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_odd_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer q (q ^ 2) (n + 1) = qPochhammer q (q ^ 2) n * (1 - q ^ (2 * n + 1)) := by
  rw [qPochhammer_succ, ← pow_mul, ← pow_succ']

private lemma qPochhammer_sq_succ (q : R⟦X⟧) (n : ℕ) :
    qPochhammer (q ^ 2) (q ^ 2) (n + 1) = qPochhammer (q ^ 2) (q ^ 2) n * (1 - q ^ (2 * n + 2)) := by
  rw [qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 2 * n = 2 * n + 2 by omega]

private lemma qPochhammer_neg_one_div_neg {q : R⟦X⟧} (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammer (-1 : R⟦X⟧) q (n + 1) * PowerSeries.invOfUnit (qPochhammer (-q) q (n + 1)) 1 =
      (2 : R⟦X⟧) * PowerSeries.invOfUnit (1 + q ^ (n + 1)) 1 := by
  have hcc1 : (qPochhammer (-q) q (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [hq]) _
  have hcc2 : (1 + q ^ (n + 1)).constantCoeff = 1 := by
    simp [map_pow, hq, zero_pow (Nat.succ_ne_zero n)]
  have hcc12 : (qPochhammer (-q) q (n + 1) * (1 + q ^ (n + 1))).constantCoeff = 1 := by
    rw [map_mul, hcc1, hcc2, mul_one]
  apply (isUnit_of_constantCoeff_eq_one hcc12).mul_right_cancel
  have hinv1 := invOfUnit_mul_of_eq_one hcc1
  have hinv2 := invOfUnit_mul_of_eq_one hcc2
  have hden : qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']
  rw [qPochhammer_neg_one_succ]
  calc 2 * qPochhammer (-q) q n * PowerSeries.invOfUnit (qPochhammer (-q) q (n + 1)) 1 *
        (qPochhammer (-q) q (n + 1) * (1 + q ^ (n + 1)))
      = 2 * (qPochhammer (-q) q n * (1 + q ^ (n + 1))) *
        (PowerSeries.invOfUnit (qPochhammer (-q) q (n + 1)) 1 * qPochhammer (-q) q (n + 1)) := by ring
    _ = 2 * qPochhammer (-q) q (n + 1) *
        (PowerSeries.invOfUnit (1 + q ^ (n + 1)) 1 * (1 + q ^ (n + 1))) := by rw [hinv1, hinv2, hden]
    _ = _ := by ring

private lemma coeff_mul_X_pow_mul_zero {a b : R⟦X⟧} {k d : ℕ} (h : d < k) :
    (a * (X : R⟦X⟧) ^ k * b).coeff d = 0 := by
  rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X h

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with | zero => simp | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd

/-- Minimal concrete Gaussian integers `ℤ[i]` (`i² = -1`). -/
private structure GaussianInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace GaussianInt
@[ext] private lemma ext {x y : GaussianInt} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr
private instance : Zero GaussianInt := ⟨⟨0, 0⟩⟩
private instance : One GaussianInt := ⟨⟨1, 0⟩⟩
private instance : Add GaussianInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg GaussianInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
private instance : Sub GaussianInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul GaussianInt := ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance : NatCast GaussianInt := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance : IntCast GaussianInt := ⟨fun n ↦ ⟨n, 0⟩⟩
@[simp] private lemma zero_re : (0 : GaussianInt).re = 0 := rfl
@[simp] private lemma zero_im : (0 : GaussianInt).im = 0 := rfl
@[simp] private lemma one_re : (1 : GaussianInt).re = 1 := rfl
@[simp] private lemma one_im : (1 : GaussianInt).im = 0 := rfl
@[simp] private lemma add_re (a b : GaussianInt) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma add_im (a b : GaussianInt) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma neg_re (a : GaussianInt) : (-a).re = -a.re := rfl
@[simp] private lemma neg_im (a : GaussianInt) : (-a).im = -a.im := rfl
@[simp] private lemma sub_re (a b : GaussianInt) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma sub_im (a b : GaussianInt) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma mul_re (a b : GaussianInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] private lemma mul_im (a b : GaussianInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] private lemma natCast_re (n : ℕ) : (n : GaussianInt).re = n := rfl
@[simp] private lemma natCast_im (n : ℕ) : (n : GaussianInt).im = 0 := rfl
@[simp] private lemma intCast_re (n : ℤ) : (n : GaussianInt).re = n := rfl
@[simp] private lemma intCast_im (n : ℤ) : (n : GaussianInt).im = 0 := rfl
private instance : CommRing GaussianInt where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> simp; omega
private def I : GaussianInt := ⟨0, 1⟩
private lemma I_mul_neg_I : I * (-I) = 1 := by decide
private lemma I_sq : I ^ 2 = -1 := by decide
private lemma intCast_inj : Function.Injective (Int.castRingHom GaussianInt) := fun _ _ h ↦ congrArg GaussianInt.re h
end GaussianInt

private noncomputable def unitBaileyAlphaQ (q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n / 2) * (1 + q ^ (n + 1))

private noncomputable def unitBaileyBetaQ : ℕ → R⟦X⟧
  | 0 => 1
  | _ + 1 => 0

private lemma isBaileyPair_unit_expand {k : ℕ} (hk : k ≠ 0) :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ k)
      (unitBaileyAlphaQ ((X : R⟦X⟧) ^ k)) unitBaileyBetaQ := by
  intro n
  have h := congrArg (PowerSeries.expand k hk) (unitBaileyPair R n)
  have hbeta : (unitBaileyBeta R n).expand k hk = unitBaileyBetaQ n := by
    cases n <;> simp [unitBaileyBeta, unitBaileyBetaQ]
  have halpha : ∀ r, (unitBaileyAlpha R r).expand k hk = unitBaileyAlphaQ ((X : R⟦X⟧) ^ k) r :=
    fun r ↦ by cases r <;> simp [unitBaileyAlpha, unitBaileyAlphaQ]
  rw [hbeta, map_sum] at h; rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (1 * X) X (n + r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
  rw [map_mul, halpha r, expand_invOfUnit_of_eq_one hk hcc, map_mul,
    expand_qPochhammer hk, expand_qPochhammer hk, map_mul, map_one, PowerSeries.expand_X]

end Helpers

/-! ### Section 2: Lebesgue's Identity and `LN_p034_qs_02` (`φ(-q²)/φ(-q)`) -/

section LebesgueAndQS02

variable {R : Type*} [CommRing R]

private lemma qBinom_finite_alt (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 =
      qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 := by
  induction n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n ih =>
    have h1q : (1 - q ^ (n + 1)).constantCoeff = 1 := by
      simp [map_pow, hq, zero_pow (Nat.succ_ne_zero n)]
    apply (isUnit_of_constantCoeff_eq_one h1q).mul_left_cancel
    rw [Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (n + 2),
        (1 - q ^ (n + 1)) * ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n + 1 - k)) 1) =
        (if k ≤ n then (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 else 0) +
        (if 1 ≤ k then q ^ (n + 1 - k) * ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (k - 1) * qPochhammer q q (n + 1 - k)) 1) else 0) := by
      intro k hk
      have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hD : (qPochhammer q q k * qPochhammer q q (n + 1 - k)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      apply (isUnit_of_constantCoeff_eq_one hD).mul_right_cancel
      have hinvD := invOfUnit_mul_of_eq_one hD
      rw [show (1 - q ^ (n + 1)) * ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n + 1 - k)) 1) *
            (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          (1 - q ^ (n + 1)) * (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) by
        linear_combination ((1 - q ^ (n + 1)) * (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2)) * hinvD, add_mul]
      have hA : (if k ≤ n then (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 else 0) *
            (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          (1 - q ^ (n + 1 - k)) * (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) := by
        by_cases hkn : k ≤ n
        · rw [ite_eq_left hkn]
          have hinv1 := invOfUnit_mul_of_eq_one (u := qPochhammer q q k * qPochhammer q q (n - k))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          have hfac : qPochhammer q q (n + 1 - k) = qPochhammer q q (n - k) * (1 - q ^ (n + 1 - k)) := by
            have hs : n + 1 - k = (n - k) + 1 := by omega
            conv_lhs => rw [hs, qPochhammer_self_succ, ← hs]
          rw [hfac]; linear_combination ((1 - q ^ (n + 1 - k)) * (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2)) * hinv1
        · rw [ite_eq_right hkn, show k = n + 1 by omega]; simp
      have hB : (if 1 ≤ k then q ^ (n + 1 - k) * ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (k - 1) * qPochhammer q q (n + 1 - k)) 1) else 0) *
            (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          q ^ (n + 1 - k) * (1 - q ^ k) * (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) := by
        by_cases hk1 : 1 ≤ k
        · rw [ite_eq_left hk1]
          have hinv2 := invOfUnit_mul_of_eq_one (u := qPochhammer q q (k - 1) * qPochhammer q q (n + 1 - k))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          have hfac : qPochhammer q q k = qPochhammer q q (k - 1) * (1 - q ^ k) := by
            have hk' : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk', qPochhammer_self_succ, ← hk']
          rw [hfac]; linear_combination (q ^ (n + 1 - k) * (1 - q ^ k) * (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2)) * hinv2
        · rw [ite_eq_right hk1, show k = 0 by omega]; simp
      rw [hA, hB]
      have hqadd : q ^ (n + 1 - k) * q ^ k = q ^ (n + 1) := by rw [← pow_add, Nat.sub_add_cancel hkle]
      linear_combination ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2)) * hqadd
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.range (n + 2),
        (if k ≤ n then (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 else 0) =
        qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero, ← ih]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hsum2 : ∑ k ∈ Finset.range (n + 2),
        (if 1 ≤ k then q ^ (n + 1 - k) * ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q (k - 1) * qPochhammer q q (n + 1 - k)) 1) else 0) =
        -(a * q ^ n) * (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1) := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero, ← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hexp : (n - j) + (j + 1) * j / 2 = n + j * (j - 1) / 2 := by
        have h1 := Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self j).two_dvd)
        have h2 := Nat.mul_div_cancel' (two_dvd_mul_pred j)
        have hmul : (j + 1) * j = j * (j - 1) + 2 * j := by cases j <;> simp; ring
        omega
      rw [pow_succ (-1 : R⟦X⟧) j, pow_succ a j,
        show q ^ (n - j) * ((-1 : R⟦X⟧) ^ j * -1 * (a ^ j * a) * q ^ ((j + 1) * j / 2) *
          PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (n - j)) 1) =
          -(a * (-1 : R⟦X⟧) ^ j * a ^ j * (q ^ (n - j) * q ^ ((j + 1) * j / 2)) *
          PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (n - j)) 1) by ring,
        ← pow_add, hexp, pow_add]; ring
    rw [hsum1, hsum2]
    have hDn : (qPochhammer q q (n + 1)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
    apply (isUnit_of_constantCoeff_eq_one hDn).mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one hDn
    have hinv0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq n)
    rw [show qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 +
        -(a * q ^ n) * (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1) =
        qPochhammer a q (n + 1) * PowerSeries.invOfUnit (qPochhammer q q n) 1 by rw [qPochhammer_succ]; ring,
      show (1 - q ^ (n + 1)) * (qPochhammer a q (n + 1) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1) *
        qPochhammer q q (n + 1) = (1 - q ^ (n + 1)) * qPochhammer a q (n + 1) *
        (PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * qPochhammer q q (n + 1)) by ring,
      hinv1, mul_one, qPochhammer_self_succ]
    linear_combination ((1 - q ^ (n + 1)) * qPochhammer a q (n + 1)) * hinv0

/-- **Lebesgue's Identity** over any commutative ring `R`:
`∑_{n ≥ 0} (a; q)_n q^{n(n+1)/2} / (q; q)_n = (-q; q)_∞ (a q; q²)_∞`. -/
theorem lebesgue_identity (a : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    psSum (fun n ↦ qPochhammer a q n * q ^ triNat n *
        PowerSeries.invOfUnit (qPochhammer q q n) 1) =
      qPochhammerInf (-q) q * qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  have haq : (a * q).constantCoeff = 0 := by simp [hq]
  have hnegq : (-q).constantCoeff = 0 := by simp [hq]
  let F : ℕ → ℕ → R⟦X⟧ := fun k m ↦
    (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * (k - 1) / 2 + triNat (k + m)) *
      PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q m) 1
  have hF_ord : ∀ k m d, d < k + m → (F k m).coeff d = 0 := fun k m d hd ↦ by
    dsimp only [F]; rw [mul_right_comm]
    have htri : k + m ≤ triNat (k + m) := by have := two_mul_triNat (k + m); nlinarith
    exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hRHS : qPochhammerInf (-q) q * qPochhammerInf (a * q) (q ^ 2) =
      psSum (fun k ↦ psSum (fun m ↦ F k m)) := by
    rw [← euler_qBinom_alt hq2 haq, ← psSum_mul_left (qPochhammerInf (-q) q)
      (fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt haq hd)]
    refine psSum_congr fun k ↦ ?_
    have hcc1 : (qPochhammer q q k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq k
    have hcc2 : (qPochhammer (-q) q k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hnegq k
    have hcancel : qPochhammerInf (-q) q * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) k) 1 =
        qPochhammerInf (-q * q ^ k) q * PowerSeries.invOfUnit (qPochhammer q q k) 1 := by
      rw [qPochhammerInf_eq_qPochhammer_mul_shift (a := -q) hq k, ← qPochhammer_neg_mul q q k,
        ← invOfUnit_mul_invOfUnit hcc1 hcc2]
      linear_combination (qPochhammerInf (-q * q ^ k) q * PowerSeries.invOfUnit (qPochhammer q q k) 1) *
        mul_invOfUnit_of_eq_one hcc2
    have hnqk : (-q * q ^ k).constantCoeff = 0 := by simp [hq]
    have hexp1 : 2 * (k * (k - 1) / 2) + k = k * k := by
      have h2 := Nat.mul_div_cancel' (two_dvd_mul_pred k); cases k <;> simp at h2 ⊢; nlinarith
    have hstep1 : qPochhammerInf (-q) q *
          ((-1 : R⟦X⟧) ^ k * (q ^ 2) ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) k) 1 * (a * q) ^ k) =
        ((-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * k) * PowerSeries.invOfUnit (qPochhammer q q k) 1) *
          qPochhammerInf (-q * q ^ k) q := by
      rw [mul_pow, ← pow_mul, show qPochhammerInf (-q) q * ((-1 : R⟦X⟧) ^ k * q ^ (2 * (k * (k - 1) / 2)) *
        PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) k) 1 * (a ^ k * q ^ k)) =
        (-1 : R⟦X⟧) ^ k * a ^ k * (q ^ (2 * (k * (k - 1) / 2)) * q ^ k) *
        (qPochhammerInf (-q) q * PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) k) 1) by ring,
        hcancel, ← pow_add, hexp1]; ring
    rw [hstep1, ← euler_qBinom_alt hq hnqk, ← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hnqk hd)]
    refine psSum_congr fun m ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ m * (-q * q ^ k) ^ m = (q ^ (k + 1)) ^ m := by
      rw [show -q * q ^ k = (-1 : R⟦X⟧) * q ^ (k + 1) by rw [pow_succ']; ring, mul_pow,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hexp2 : k * k + (m * (m - 1) / 2 + (k + 1) * m) = k * (k - 1) / 2 + triNat (k + m) := by
      have h2k := Nat.mul_div_cancel' (two_dvd_mul_pred k)
      have h2m := Nat.mul_div_cancel' (two_dvd_mul_pred m)
      have h2t := two_mul_triNat (k + m)
      have hkk : k * (k - 1) + k = k * k := by cases k <;> simp; ring
      have hmm : m * (m - 1) + 2 * m = m * (m + 1) := by cases m <;> simp; ring
      nlinarith
    dsimp only [F]
    rw [← invOfUnit_mul_invOfUnit hcc1 (constantCoeff_qPochhammer_eq_one hq m),
      show (-1 : R⟦X⟧) ^ k * a ^ k * q ^ (k * k) * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
        ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * PowerSeries.invOfUnit (qPochhammer q q m) 1 *
          (-q * q ^ k) ^ m) = (-1 : R⟦X⟧) ^ k * a ^ k *
        (q ^ (k * k) * (q ^ (m * (m - 1) / 2) * ((-1 : R⟦X⟧) ^ m * (-q * q ^ k) ^ m))) *
        (PowerSeries.invOfUnit (qPochhammer q q k) 1 * PowerSeries.invOfUnit (qPochhammer q q m) 1) by ring,
      hsign, ← pow_mul, ← pow_add, ← pow_add, hexp2]
  rw [hRHS]
  ext d
  rw [coeff_psSum, coeff_psSum, map_sum, map_sum]
  conv_rhs => rw [Finset.sum_congr rfl fun k _ ↦ by rw [coeff_psSum, map_sum]]
  have hLHS_exp : ∑ n ∈ Finset.range (d + 1),
      (qPochhammer a q n * q ^ triNat n * PowerSeries.invOfUnit (qPochhammer q q n) 1).coeff d =
      ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1), (F k (n - k)).coeff d := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← map_sum]; congr 1
    rw [show qPochhammer a q n * q ^ triNat n * PowerSeries.invOfUnit (qPochhammer q q n) 1 =
      q ^ triNat n * (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1) by ring,
      ← qBinom_finite_alt a hq n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [F]
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), pow_add]; ring
  rw [hLHS_exp]
  have htri_eq : ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1), (F k (n - k)).coeff d =
      ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1 - k), (F k m).coeff d := by
    have h1 : ∀ n ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (n + 1), (F k (n - k)).coeff d =
        ∑ k ∈ Finset.range (d + 1), if k ≤ n then (F k (n - k)).coeff d else 0 := fun n hn ↦ by
      have hnle : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      symm; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter, show (Finset.range (d + 1)).filter (fun n ↦ k ≤ n) = Finset.Ico k (d + 1) by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_sub_cancel_left]
  rw [htri_eq]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ by
    rw [Finset.mem_range, not_lt] at hnot; exact hF_ord k m d (by omega)

/-- RHS Eulerian series of `LN_p034_qs_02`:
`1 + 2 ∑_{n ≥ 0} (-q; q)_n q^{(n+1)(n+2)/2} / (q; q)_{n+1}`. -/
noncomputable def thetaEulerianRHS2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (2 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) X n * (X : R⟦X⟧) ^ triNat (n + 1) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1)) 1

/-- Catalog ID: LN_p034_qs_02
Book p. 34, Eulerian expansion of `φ(-q²)/φ(-q)` (cleared-denominator form over any
commutative ring `R`):
`φ(-q) * (1 + 2 ∑_{n ≥ 0} (-q; q)_n q^{(n+1)(n+2)/2} / (q; q)_{n+1}) = φ(-q²)`. -/
theorem LN_p034_qs_02_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS2 R =
      (negSubst R (ramanujanPhi R)).expand 2 (by decide) := by
  have hrhs2 : thetaEulerianRHS2 R = psSum fun n ↦
      qPochhammer (-1 : R⟦X⟧) X n * (X : R⟦X⟧) ^ triNat n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 := by
    rw [psSum_succ (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat n; nlinarith)),
      show qPochhammer (-1 : R⟦X⟧) X 0 * (X : R⟦X⟧) ^ triNat 0 *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X 0) 1 = 1 by simp [triNat, invOfUnit_one_eq_one],
      thetaEulerianRHS2]
    congr 1
    rw [← psSum_mul_left (2 : R⟦X⟧) (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat (n + 1); nlinarith))]
    exact psSum_congr fun n ↦ by rw [qPochhammer_neg_one_succ]; ring
  have hphi2 : (negSubst R (ramanujanPhi R)).expand 2 (by decide) =
      eulerProdPow R 2 * qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    rw [negSubst_ramanujanPhi_eq_prod, map_mul, ← eulerProdPow_eq_expand R (by decide),
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [hrhs2, lebesgue_identity (-1 : R⟦X⟧) PowerSeries.constantCoeff_X, neg_one_mul,
    hphi2, negSubst_ramanujanPhi_eq_prod]
  have h2 : qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    have h := ramanujanChi_mul_negSubst R; rw [negSubst_ramanujanChi, ramanujanChi, mul_comm] at h; exact h
  rw [← eulerProd_mul_neg, ← h2]; ring

/-- Catalog ID: LN_p034_qs_02
Book p. 34, Eulerian expansion of `φ(-q²)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_02 {K : Type*} [Field K] :
    (negSubst K (ramanujanPhi K)).expand 2 (by decide) *
      (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS2 K :=
  (eq_mul_inv_of_mul_eq (isUnit_negSubst_ramanujanPhi K) (by
    rw [mul_comm]; exact LN_p034_qs_02_cleared K)).symm

end LebesgueAndQS02

/-! ### Section 3: Doubling Bailey Pair (`thetaBaileyPair`) via 1-Term Gosper Certificate -/

section DoublingBaileyPair

variable {R : Type*} [CommRing R]

private lemma doubling_kernel {q : R⟦X⟧} (hq : q.constantCoeff = 0) (k N : ℕ) :
    ∑ j ∈ Finset.range (N / 2 + 1),
        q ^ ((N - 2 * j) * (N - 2 * j - 1) / 2) *
          PowerSeries.invOfUnit
            (qPochhammer q q (N - 2 * j) * qPochhammer (q ^ 2) (q ^ 2) j *
              qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k)) 1 =
      qPochhammer q (q ^ 2) (N + 2 * k) *
        PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer q q (N + 4 * k)) 1 := by
  have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
  let T : ℕ → ℕ → R⟦X⟧ := fun M j ↦
    if 2 * j ≤ M then
      q ^ ((M - 2 * j) * (M - 2 * j - 1) / 2) *
        PowerSeries.invOfUnit
          (qPochhammer q q (M - 2 * j) * qPochhammer (q ^ 2) (q ^ 2) j *
            qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k)) 1
    else 0
  have hsum_T : ∀ M,
      ∑ j ∈ Finset.range (M / 2 + 1),
          q ^ ((M - 2 * j) * (M - 2 * j - 1) / 2) *
            PowerSeries.invOfUnit
              (qPochhammer q q (M - 2 * j) * qPochhammer (q ^ 2) (q ^ 2) j *
                qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k)) 1 =
        ∑ j ∈ Finset.range (M / 2 + 1), T M j := fun M ↦
    Finset.sum_congr rfl fun j hj ↦ by
      have hjle : 2 * j ≤ M := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
      simp [T, hjle]
  rw [hsum_T]
  induction N with
  | zero =>
    simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, T,
      Nat.mul_zero, le_refl, ↓reduceIte, Nat.sub_zero, pow_zero, qPochhammer_zero, one_mul, zero_mul]
    have hsplit : qPochhammer q q (4 * k) =
        qPochhammer q (q ^ 2) (2 * k) * qPochhammer (q ^ 2) (q ^ 2) (2 * k) := by
      have h := qPochhammer_mul_two q q (2 * k)
      rwa [show 2 * (2 * k) = 4 * k by omega, show q * q = q ^ 2 by ring] at h
    have hcc1 : (qPochhammer q (q ^ 2) (2 * k)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq _
    rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 (constantCoeff_qPochhammer_eq_one hq2 _),
      ← mul_assoc, mul_invOfUnit_of_eq_one hcc1, one_mul]
  | succ N ih =>
    have hU : ((1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1))).constantCoeff = 1 := by
      simp [map_pow, hq, zero_pow (Nat.succ_ne_zero N), zero_pow (by omega : N + 4 * k + 1 ≠ 0)]
    apply (isUnit_of_constantCoeff_eq_one hU).mul_left_cancel
    have hpad : ∑ j ∈ Finset.range ((N + 1) / 2 + 1), T N j = ∑ j ∈ Finset.range (N / 2 + 1), T N j :=
      (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ by
        rw [Finset.mem_range, not_lt] at hnot; exact ite_eq_right (by omega)).symm
    have hRHS_rec : (1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) *
        (qPochhammer q (q ^ 2) (N + 1 + 2 * k) *
          PowerSeries.invOfUnit (qPochhammer q q (N + 1) * qPochhammer q q (N + 1 + 4 * k)) 1) =
        (1 - q ^ (2 * N + 4 * k + 1)) *
          (qPochhammer q (q ^ 2) (N + 2 * k) *
            PowerSeries.invOfUnit (qPochhammer q q N * qPochhammer q q (N + 4 * k)) 1) := by
      have hD : (qPochhammer q q (N + 1) * qPochhammer q q (N + 1 + 4 * k)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq]
      apply (isUnit_of_constantCoeff_eq_one hD).mul_right_cancel
      have hinv1 := invOfUnit_mul_of_eq_one hD
      have hinv0 := invOfUnit_mul_of_eq_one (u := qPochhammer q q N * qPochhammer q q (N + 4 * k))
        (by simp [constantCoeff_qPochhammer_eq_one hq])
      have h1 : qPochhammer q (q ^ 2) (N + 1 + 2 * k) =
          qPochhammer q (q ^ 2) (N + 2 * k) * (1 - q ^ (2 * N + 4 * k + 1)) := by
        rw [show N + 1 + 2 * k = (N + 2 * k) + 1 by omega, qPochhammer_odd_succ,
          show 2 * (N + 2 * k) + 1 = 2 * N + 4 * k + 1 by omega]
      have h3 : qPochhammer q q (N + 1 + 4 * k) = qPochhammer q q (N + 4 * k) * (1 - q ^ (N + 4 * k + 1)) := by
        rw [show N + 1 + 4 * k = (N + 4 * k) + 1 by omega, qPochhammer_self_succ]
      have hL : (1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * (qPochhammer q (q ^ 2) (N + 1 + 2 * k) *
          PowerSeries.invOfUnit (qPochhammer q q (N + 1) * qPochhammer q q (N + 1 + 4 * k)) 1) *
          (qPochhammer q q (N + 1) * qPochhammer q q (N + 1 + 4 * k)) =
          (1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * qPochhammer q (q ^ 2) (N + 1 + 2 * k) := by
        linear_combination ((1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * qPochhammer q (q ^ 2) (N + 1 + 2 * k)) * hinv1
      rw [hL, qPochhammer_self_succ q N, h3, h1]
      linear_combination -((1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) *
        (1 - q ^ (2 * N + 4 * k + 1)) * qPochhammer q (q ^ 2) (N + 2 * k)) * hinv0
    rw [hRHS_rec, ← ih, ← hpad]
    let H : ℕ → R⟦X⟧ := fun j ↦
      if 1 ≤ j ∧ 2 * j ≤ N + 1 then
        q ^ ((N + 1 - 2 * j) * (N + 1 - 2 * j + 1) / 2) *
          PowerSeries.invOfUnit
            (qPochhammer q q (N + 1 - 2 * j) * qPochhammer (q ^ 2) (q ^ 2) (j - 1) *
              qPochhammer (q ^ 2) (q ^ 2) (j - 1 + 2 * k)) 1
      else 0
    have hdiff : ∑ j ∈ Finset.range ((N + 1) / 2 + 1),
        ((1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * T (N + 1) j -
          (1 - q ^ (2 * N + 4 * k + 1)) * T N j) = 0 := by
      have htele : ∀ j ∈ Finset.range ((N + 1) / 2 + 1),
          (1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * T (N + 1) j -
            (1 - q ^ (2 * N + 4 * k + 1)) * T N j = H j - H (j + 1) := by
        intro j hj
        have h2j : 2 * j ≤ N + 1 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
        set r := N + 1 - 2 * j with hr_def
        set D := qPochhammer q q r * qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k)
        have hD : D.constantCoeff = 1 := by
          simp [D, constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hq2]
        apply (isUnit_of_constantCoeff_eq_one hD).mul_right_cancel
        have hinvD := invOfUnit_mul_of_eq_one hD
        conv_lhs => rw [sub_mul]
        conv_rhs => rw [sub_mul]
        have hT1 : (1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * T (N + 1) j * D =
            (1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * q ^ (r * (r - 1) / 2) := by
          dsimp only [T]; rw [ite_eq_left h2j, ← hr_def]
          linear_combination ((1 - q ^ (N + 1)) * (1 - q ^ (N + 4 * k + 1)) * q ^ (r * (r - 1) / 2)) * hinvD
        have hT2 : (1 - q ^ (2 * N + 4 * k + 1)) * T N j * D =
            if 1 ≤ r then (1 - q ^ (2 * N + 4 * k + 1)) * (1 - q ^ r) * q ^ ((r - 1) * (r - 2) / 2) else 0 := by
          dsimp only [T]
          by_cases hr1 : 1 ≤ r
          · rw [ite_eq_left (by omega), ite_eq_left hr1, show N - 2 * j = r - 1 by omega]
            have hinv' := invOfUnit_mul_of_eq_one
              (u := qPochhammer q q (r - 1) * qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k))
              (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hq2])
            have hfac : qPochhammer q q r = qPochhammer q q (r - 1) * (1 - q ^ r) := by
              have hr' : r = (r - 1) + 1 := by omega
              conv_lhs => rw [hr', qPochhammer_self_succ, ← hr']
            dsimp [D]; rw [hfac, show r - 1 - 1 = r - 2 by omega]
            linear_combination ((1 - q ^ (2 * N + 4 * k + 1)) * (1 - q ^ r) * q ^ ((r - 1) * (r - 2) / 2)) * hinv'
          · rw [ite_eq_right (by omega), ite_eq_right hr1]; simp
        have hH1 : H j * D = (1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 4 * k)) * q ^ (r * (r + 1) / 2) := by
          dsimp only [H]
          by_cases hj1 : 1 ≤ j
          · rw [ite_eq_left ⟨hj1, h2j⟩, ← hr_def]
            have hinv1 := invOfUnit_mul_of_eq_one
              (u := qPochhammer q q r * qPochhammer (q ^ 2) (q ^ 2) (j - 1) * qPochhammer (q ^ 2) (q ^ 2) (j - 1 + 2 * k))
              (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hq2])
            have hfac1 : qPochhammer (q ^ 2) (q ^ 2) j = qPochhammer (q ^ 2) (q ^ 2) (j - 1) * (1 - q ^ (2 * j)) := by
              have hj' : j = (j - 1) + 1 := by omega
              conv_lhs => rw [hj', qPochhammer_sq_succ]
              rw [show 2 * (j - 1) + 2 = 2 * j by omega]
            have hfac2 : qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k) =
                qPochhammer (q ^ 2) (q ^ 2) (j - 1 + 2 * k) * (1 - q ^ (2 * j + 4 * k)) := by
              have hjk' : j + 2 * k = (j - 1 + 2 * k) + 1 := by omega
              conv_lhs => rw [hjk', qPochhammer_sq_succ]
              rw [show 2 * (j - 1 + 2 * k) + 2 = 2 * j + 4 * k by omega]
            dsimp [D]; rw [hfac1, hfac2]
            linear_combination ((1 - q ^ (2 * j)) * (1 - q ^ (2 * j + 4 * k)) * q ^ (r * (r + 1) / 2)) * hinv1
          · rw [ite_eq_right (by omega), show j = 0 by omega]; simp
        have hH2 : H (j + 1) * D =
            if 2 ≤ r then (1 - q ^ r) * (1 - q ^ (r - 1)) * q ^ ((r - 2) * (r - 1) / 2) else 0 := by
          dsimp only [H]
          by_cases hr2 : 2 ≤ r
          · rw [ite_eq_left (by omega), ite_eq_left hr2]
            simp only [Nat.add_sub_cancel, show N + 1 - 2 * (j + 1) = r - 2 by omega]
            have hinv2 := invOfUnit_mul_of_eq_one
              (u := qPochhammer q q (r - 2) * qPochhammer (q ^ 2) (q ^ 2) j * qPochhammer (q ^ 2) (q ^ 2) (j + 2 * k))
              (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hq2])
            have hfac : qPochhammer q q r = qPochhammer q q (r - 2) * (1 - q ^ (r - 1)) * (1 - q ^ r) := by
              have hs1 : r = (r - 1) + 1 := by omega
              have hs2 : r - 1 = (r - 2) + 1 := by omega
              conv_lhs => rw [hs1, qPochhammer_self_succ, ← hs1]
              conv_lhs => rw [hs2, qPochhammer_self_succ, ← hs2]
            dsimp [D]; rw [hfac, show r - 2 + 1 = r - 1 by omega]
            linear_combination ((1 - q ^ r) * (1 - q ^ (r - 1)) * q ^ ((r - 2) * (r - 1) / 2)) * hinv2
          · rw [ite_eq_right (by omega), ite_eq_right hr2]; simp
        rw [hT1, hT2, hH1, hH2]
        rcases r with _ | r'
        · simp [show N + 1 = 2 * j by omega, show N + 4 * k + 1 = 2 * j + 4 * k by omega]
        · rcases r' with _ | r''
          · simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, zero_mul, Nat.zero_div, pow_zero,
              mul_one, sub_zero, show N + 1 = 2 * j + 1 by omega,
              show N + 4 * k + 1 = 2 * j + 4 * k + 1 by omega,
              show 2 * N + 4 * k + 1 = 4 * j + 4 * k + 1 by omega]
            rw [show 1 * (1 + 1) / 2 = 1 by decide, pow_one, pow_succ' q (2 * j), pow_succ' q (2 * j + 4 * k),
              show q ^ (4 * j + 4 * k + 1) = q * (q ^ (2 * j) * q ^ (2 * j + 4 * k)) by
                rw [← pow_add, ← pow_succ']; congr 1; omega]
            ring
          · set r := r'' + 2
            have hr1 : 1 ≤ r := by omega
            have hr2 : 2 ≤ r := by omega
            rw [ite_eq_left hr1, ite_eq_left hr2]
            have h2d : 2 ∣ (r - 2) * (r - 1) := by
              rw [show r - 1 = (r - 2) + 1 by omega]; exact (Nat.even_mul_succ_self (r - 2)).two_dvd
            have he1 : r * (r - 1) / 2 = (r - 2) * (r - 1) / 2 + (r - 1) := by
              have h1 := two_dvd_mul_pred r
              have hmul : r * (r - 1) = (r - 2) * (r - 1) + 2 * (r - 1) := by zify [hr2, hr1]; ring
              omega
            have he2 : r * (r + 1) / 2 = (r - 2) * (r - 1) / 2 + (2 * r - 1) := by
              have h1 := (Nat.even_mul_succ_self r).two_dvd
              have hmul : r * (r + 1) = (r - 2) * (r - 1) + 2 * (2 * r - 1) := by
                zify [hr2, hr1, show 1 ≤ 2 * r by omega]; ring
              omega
            rw [he1, he2, show (r - 1) * (r - 2) / 2 = (r - 2) * (r - 1) / 2 by rw [mul_comm],
              pow_add q ((r - 2) * (r - 1) / 2), pow_add q ((r - 2) * (r - 1) / 2),
              show N + 1 = r + 2 * j by omega,
              show N + 4 * k + 1 = r + 2 * j + 4 * k by omega,
              show 2 * N + 4 * k + 1 = 2 * r + 4 * j + 4 * k - 1 by omega]
            have hp1 : q ^ (r - 1) * q ^ (r + 2 * j) = q ^ (2 * r - 1) * q ^ (2 * j) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp2 : q ^ (r - 1) * q ^ (r + 2 * j + 4 * k) = q ^ (2 * r - 1) * q ^ (2 * j + 4 * k) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp3 : q ^ (r - 1) * (q ^ (r + 2 * j) * q ^ (r + 2 * j + 4 * k)) =
                q ^ (2 * r + 4 * j + 4 * k - 1) * q ^ r := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            have hp4 : q ^ (2 * r + 4 * j + 4 * k - 1) = q ^ (2 * r - 1) * (q ^ (2 * j) * q ^ (2 * j + 4 * k)) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hp5 : q ^ (r - 1) * q ^ r = q ^ (2 * r - 1) := by rw [← pow_add]; congr 1; omega
            linear_combination (-hp1 - hp2 + hp3 + hp4 + hp5) * q ^ ((r - 2) * (r - 1) / 2)
      rw [Finset.sum_congr rfl htele, Finset.sum_range_sub']
      simp [H]; intro h; omega
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_eq_zero] at hdiff
    exact hdiff

private noncomputable def thetaBaileyAlpha (q : R⟦X⟧) (r : ℕ) : R⟦X⟧ :=
  if r % 2 = 0 then unitBaileyAlphaQ (q ^ 2) (r / 2) else 0

private noncomputable def thetaBaileyBeta (q : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  q ^ (n * (n - 1) / 2) *
    PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer q (q ^ 2) n) 1

private theorem thetaBaileyPair (R : Type*) [CommRing R] :
    IsBaileyPair (1 : R⟦X⟧) (X : R⟦X⟧) (thetaBaileyAlpha X) (thetaBaileyBeta X) := by
  intro n
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hunit2 := isBaileyPair_unit_expand (R := R) (k := 2) (by decide)
  have heven : ∑ r ∈ Finset.range (n + 1), thetaBaileyAlpha (X : R⟦X⟧) r *
        PowerSeries.invOfUnit (qPochhammer X X (n - r) * qPochhammer (1 * X) X (n + r)) 1 =
      ∑ k ∈ Finset.range (n / 2 + 1), unitBaileyAlphaQ ((X : R⟦X⟧) ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer X X (n - 2 * k) * qPochhammer X X (n + 2 * k)) 1 := by
    rw [← Finset.sum_filter_of_ne (p := fun r ↦ r % 2 = 0)
      (fun r _ hne ↦ by by_contra h; exact hne (by simp [thetaBaileyAlpha, h]))]
    refine Finset.sum_bij (fun r _ ↦ r / 2)
      (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
      (fun r1 hr1 r2 hr2 h ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2; omega)
      (fun k hk ↦ ⟨2 * k, by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega, by omega⟩)
      fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hr; simp [thetaBaileyAlpha, hr.2, show 2 * (r / 2) = r by omega]
  rw [heven]
  have hsub : ∀ k ∈ Finset.range (n / 2 + 1),
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - 2 * k) * qPochhammer X X (n + 2 * k)) 1 =
      PowerSeries.invOfUnit (qPochhammer X (X ^ 2) n) 1 *
        ∑ m ∈ Finset.range (n / 2 + 1), if k ≤ m then (X : R⟦X⟧) ^ ((n - 2 * m) * (n - 2 * m - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer X X (n - 2 * m) * qPochhammer (X ^ 2) (X ^ 2) (m - k) *
            qPochhammer (X ^ 2) (X ^ 2) (m + k)) 1 else 0 := by
    intro k hk
    have h2kn : 2 * k ≤ n := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
    have hdk := doubling_kernel hq k (n - 2 * k)
    rw [show n - 2 * k + 2 * k = n by omega, show n - 2 * k + 4 * k = n + 2 * k by omega] at hdk
    have hinv_odd := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hq n)
    rw [show PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - 2 * k) * qPochhammer X X (n + 2 * k)) 1 =
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1 *
          (qPochhammer X (X ^ 2) n *
            PowerSeries.invOfUnit (qPochhammer X X (n - 2 * k) * qPochhammer X X (n + 2 * k)) 1) by
      rw [← mul_assoc, hinv_odd, one_mul], ← hdk]
    congr 1; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ k + j)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm; exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩)
      fun j hj ↦ by
        have : 2 * j ≤ n - 2 * k := by have := Finset.mem_range.mp hj; omega
        rw [show n - 2 * k - 2 * j = n - 2 * (k + j) by omega, show k + j - k = j by omega, show j + 2 * k = k + j + k by omega]
  have hstep : ∑ k ∈ Finset.range (n / 2 + 1),
      unitBaileyAlphaQ ((X : R⟦X⟧) ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer X X (n - 2 * k) * qPochhammer X X (n + 2 * k)) 1 =
      PowerSeries.invOfUnit (qPochhammer X (X ^ 2) n) 1 *
        ∑ k ∈ Finset.range (n / 2 + 1), ∑ m ∈ Finset.range (n / 2 + 1),
          if k ≤ m then (X : R⟦X⟧) ^ ((n - 2 * m) * (n - 2 * m - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer X X (n - 2 * m)) 1 *
              (unitBaileyAlphaQ ((X : R⟦X⟧) ^ 2) k *
                PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m - k) * qPochhammer (X ^ 2) (X ^ 2) (m + k)) 1)
          else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hsub k hk, mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · have hcc1 := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hq (n - 2 * m)
      have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m - k) * qPochhammer (X ^ 2) (X ^ 2) (m + k)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hq2]
      rw [mul_assoc (qPochhammer (X : R⟦X⟧) X (n - 2 * m)), ← invOfUnit_mul_invOfUnit hcc1 hcc2]; ring
    · simp
  rw [hstep, Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range (n / 2 + 1),
      ∑ k ∈ Finset.range (n / 2 + 1),
        (if k ≤ m then (X : R⟦X⟧) ^ ((n - 2 * m) * (n - 2 * m - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer X X (n - 2 * m)) 1 *
            (unitBaileyAlphaQ ((X : R⟦X⟧) ^ 2) k *
              PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m - k) * qPochhammer (X ^ 2) (X ^ 2) (m + k)) 1)
          else 0) =
      (X : R⟦X⟧) ^ ((n - 2 * m) * (n - 2 * m - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer X X (n - 2 * m)) 1 * unitBaileyBetaQ m := by
    intro m hm
    have hmle : m ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Finset.sum_filter, show (Finset.range (n / 2 + 1)).filter (fun k ↦ k ≤ m) = Finset.range (m + 1) by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega, ← Finset.mul_sum]
    congr 1; simpa [one_mul] using (hunit2 m).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
  · simp only [Nat.mul_zero, Nat.sub_zero, unitBaileyBetaQ, mul_one, thetaBaileyBeta]
    rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq n) (constantCoeff_qPochhammer_eq_one hq n)]; ring
  · intro m _ hm0; cases m with | zero => exact absurd rfl hm0 | succ _ => simp [unitBaileyBetaQ]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

end DoublingBaileyPair

/-! ### Section 4: Unit 2-Parameter Bailey Lemma and Limit (`a = 1, w = q, ρ₁ * ρ₂ = 1`) -/

section UnitTwoParamBailey

variable {R : Type*} [CommRing R]

private lemma qPfaff_unit_r0 {ρ₁ ρ₂ q : R⟦X⟧} (hq : q.constantCoeff = 0) (hρ : ρ₁ * ρ₂ = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        qPochhammer ρ₁ q m * qPochhammer ρ₂ q m * q ^ m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q m) 1 =
      qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n *
        PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer q q n) 1 := by
  induction n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hD : (qPochhammer q q (n + 1) * qPochhammer q q (n + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq]
    apply (isUnit_of_constantCoeff_eq_one hD).mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one hD
    have hinv0 := invOfUnit_mul_of_eq_one (u := qPochhammer q q n * qPochhammer q q n)
      (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hp1 : qPochhammer (ρ₁ * q) q (n + 1) = qPochhammer (ρ₁ * q) q n * (1 - ρ₁ * q ^ (n + 1)) := by
      rw [qPochhammer_succ, mul_assoc, ← pow_succ']
    have hp2 : qPochhammer (ρ₂ * q) q (n + 1) = qPochhammer (ρ₂ * q) q n * (1 - ρ₂ * q ^ (n + 1)) := by
      rw [qPochhammer_succ, mul_assoc, ← pow_succ']
    rw [add_mul, hp1, hp2, qPochhammer_succ' ρ₁ q n, qPochhammer_succ' ρ₂ q n]
    have hq1 := qPochhammer_self_succ q n
    linear_combination qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n *
        (1 - q ^ (n + 1)) ^ 2 * hinv0 +
      qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n *
        ((1 - ρ₁) * (1 - ρ₂) * q ^ (n + 1) - (1 - ρ₁ * q ^ (n + 1)) * (1 - ρ₂ * q ^ (n + 1))) * hinv1 +
      qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n *
        PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer q q n) 1 *
        (qPochhammer q q (n + 1) + qPochhammer q q n * (1 - q ^ (n + 1))) * hq1 +
      qPochhammer (ρ₁ * q) q n * qPochhammer (ρ₂ * q) q n *
        (q ^ (n + 1) - q ^ (n + 1) * q ^ (n + 1)) * hρ

private theorem bailey_lemma_two_param_unit {ρ₁ ρ₂ q : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hρ : ρ₁ * ρ₂ = 1)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair (1 : R⟦X⟧) q α β) :
    IsBaileyPair (1 : R⟦X⟧) q
      (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r)
      (fun n ↦ PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q n * qPochhammer (ρ₁ * q) q n) 1 *
        ∑ k ∈ Finset.range (n + 1),
          qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k) := by
  intro n
  dsimp only
  have hρ₁q : (ρ₁ * q).constantCoeff = 0 := by simp [hq]
  have hρ₂q : (ρ₂ * q).constantCoeff = 0 := by simp [hq]
  have hsub : ∑ k ∈ Finset.range (n + 1), qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpair k, Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), one_mul]; ring
    · intro r _ hnot; rw [Finset.mem_range, not_lt] at hnot; exact ite_eq_right (by omega)
  rw [hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilter : ∑ k ∈ Finset.range (n + 1),
      (if r ≤ k then α r * (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k *
        PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1) else 0) =
      ∑ m ∈ Finset.range (n - r + 1),
        α r * (qPochhammer ρ₁ q (r + m) * qPochhammer ρ₂ q (r + m) * q ^ (r + m) *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q (2 * r + m)) 1) := by
    rw [← Finset.sum_filter,
      show (Finset.range (n + 1)).filter (fun k ↦ r ≤ k) = Finset.Ico r (n + 1) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show r + m - r = m by omega, show r + m + r = 2 * r + m by omega]
  rw [hfilter, one_mul]
  cases r with
  | zero =>
    simp only [Nat.sub_zero, zero_add, add_zero, Nat.mul_zero, qPochhammer_zero, pow_zero,
      one_mul, mul_one, invOfUnit_one_eq_one]
    rw [← Finset.mul_sum, qPfaff_unit_r0 hq hρ n]
    have hinv := invOfUnit_mul_of_eq_one (u := qPochhammer (ρ₂ * q) q n * qPochhammer (ρ₁ * q) q n)
      (by simp [constantCoeff_qPochhammer_eq_one hρ₂q, constantCoeff_qPochhammer_eq_one hρ₁q])
    linear_combination (α 0 * PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer q q n) 1) * hinv
  | succ r' =>
    set r := r' + 1
    set v := ρ₁ * q ^ r
    set d := ρ₂ * q ^ r
    have hv_cc : (q * v).constantCoeff = 0 := by simp [hq]
    have hd_cc : d.constantCoeff = 0 := by simp [d, hq]
    have hprod_eq : q * v * d = q * q ^ (2 * r) := by
      dsimp only [v, d]
      calc q * (ρ₁ * q ^ r) * (ρ₂ * q ^ r) = (ρ₁ * ρ₂) * (q * (q ^ r * q ^ r)) := by ring
        _ = q * q ^ (2 * r) := by rw [hρ, one_mul, ← pow_add, two_mul]
    have hreindex : ∑ m ∈ Finset.range (n - r + 1),
        α r * (qPochhammer ρ₁ q (r + m) * qPochhammer ρ₂ q (r + m) * q ^ (r + m) *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q (2 * r + m)) 1) =
        (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r * α r *
          PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1) *
          ∑ m ∈ Finset.range (n - r + 1),
            qPochhammer v q m * qPochhammer d q m * qPochhammer q q (n - r - m) * q ^ m *
              PowerSeries.invOfUnit
                (qPochhammer q q m * qPochhammer q q (n - r - m) * qPochhammer (q * v * d) q m) 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpoch_q : qPochhammer q q (2 * r + m) = qPochhammer q q (2 * r) * qPochhammer (q * v * d) q m := by
        rw [qPochhammer_add, hprod_eq]
      have hinv_eq : PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
          (qPochhammer q q (n - r - m) *
            PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q (n - r - m) * qPochhammer (q * v * d) q m) 1) =
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q (2 * r + m)) 1 := by
        have hccA : (qPochhammer q q m * qPochhammer q q (2 * r + m)).constantCoeff = 1 := by
          simp [constantCoeff_qPochhammer_eq_one hq]
        apply (isUnit_of_constantCoeff_eq_one hccA).mul_right_cancel
        rw [invOfUnit_mul_of_eq_one hccA, hpoch_q]
        have hinv_big := invOfUnit_mul_of_eq_one
          (u := qPochhammer q q m * qPochhammer q q (n - r - m) * qPochhammer (q * v * d) q m)
          (by simp [constantCoeff_qPochhammer_eq_one hq,
            constantCoeff_qPochhammer_eq_one (by simp [hq] : (q * v * d).constantCoeff = 0)])
        have hinv_2r := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (2 * r))
        linear_combination (PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer q q (n - r - m) *
          qPochhammer (q * v * d) q m) 1 * (qPochhammer q q m * qPochhammer q q (n - r - m) *
          qPochhammer (q * v * d) q m)) * hinv_2r + hinv_big
      rw [qPochhammer_add ρ₁ q r m, qPochhammer_add ρ₂ q r m, pow_add q r m, ← hinv_eq]
      dsimp only [v, d]; ring
    have hps := qPfaffSaalschutz (u := q) (v := v) (d := d) hv_cc hd_cc hq (n - r)
    rw [hreindex, hps]
    have hpoch_1 : qPochhammer (ρ₂ * q) q n = qPochhammer (ρ₂ * q) q r * qPochhammer (d * q) q (n - r) := by
      have hadd : n = r + (n - r) := by omega
      conv_lhs => rw [hadd, qPochhammer_add]
      congr 2; dsimp [d]; ring
    have hpoch_2 : qPochhammer (ρ₁ * q) q n = qPochhammer (ρ₁ * q) q r * qPochhammer (q * v) q (n - r) := by
      have hadd : n = r + (n - r) := by omega
      conv_lhs => rw [hadd, qPochhammer_add]
      congr 2; dsimp [v]; ring
    have hpoch_q : qPochhammer q q (n + r) = qPochhammer q q (2 * r) * qPochhammer (q * v * d) q (n - r) := by
      rw [show n + r = 2 * r + (n - r) by omega, qPochhammer_add, hprod_eq]
    have hinv_q : PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (q * v * d) q (n - r)) 1 =
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1 := by
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq,
          constantCoeff_qPochhammer_eq_one (by simp [hq] : (q * v * d).constantCoeff = 0)])]
      congr 1; rw [hpoch_q]; ring
    have hinv_den : PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q n * qPochhammer (ρ₁ * q) q n) 1 *
        (qPochhammer (d * q) q (n - r) * qPochhammer (q * v) q (n - r)) =
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 := by
      have hsplit : qPochhammer (ρ₂ * q) q n * qPochhammer (ρ₁ * q) q n =
          (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) *
          (qPochhammer (d * q) q (n - r) * qPochhammer (q * v) q (n - r)) := by rw [hpoch_1, hpoch_2]; ring
      have hcc1 : (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one hρ₂q, constantCoeff_qPochhammer_eq_one hρ₁q]
      have hcc2 : (qPochhammer (d * q) q (n - r) * qPochhammer (q * v) q (n - r)).constantCoeff = 1 := by
        simp [constantCoeff_qPochhammer_eq_one (by simp [hq] : (d * q).constantCoeff = 0),
          constantCoeff_qPochhammer_eq_one hv_cc]
      rw [hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2, mul_assoc, invOfUnit_mul_of_eq_one hcc2, mul_one]
    rw [show PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q n * qPochhammer (ρ₁ * q) q n) 1 *
      ((qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r * α r *
        PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1) *
      (qPochhammer (d * q) q (n - r) * qPochhammer (q * v) q (n - r) *
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (q * v * d) q (n - r)) 1)) =
      qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
      (PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q n * qPochhammer (ρ₁ * q) q n) 1 *
        (qPochhammer (d * q) q (n - r) * qPochhammer (q * v) q (n - r))) * α r *
      (PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
        PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer (q * v * d) q (n - r)) 1) by ring,
      hinv_den, hinv_q]

private theorem bailey_pair_limit_two_param_unit {ρ₁ ρ₂ q : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hρ : ρ₁ * ρ₂ = 1)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair (1 : R⟦X⟧) q α β) :
    qPochhammerInf q q ^ 2 *
        psSum (fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k) =
      qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q *
        psSum (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r) := by
  have h2 := bailey_lemma_two_param_unit hq hρ hpair
  have hρ₁q : (ρ₁ * q).constantCoeff = 0 := by simp [hq]
  have hρ₂q : (ρ₂ * q).constantCoeff = 0 := by simp [hq]
  have hord_k : ∀ k d, d < k → (qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k).coeff d = 0 := fun k d hd ↦ by
    rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd
  have hord_r : ∀ r d, d < r → (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
      PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r).coeff d = 0 := fun r d hd ↦ by
    rw [mul_assoc (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r), mul_right_comm]
    exact coeff_mul_pow_eq_zero_of_lt hq hd
  ext d
  set N := 2 * d + 1
  have hN := congrArg (fun f ↦
    (qPochhammerInf q q ^ 2 * (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) * f).coeff d) (h2 N)
  have hLHS_N : (qPochhammerInf q q ^ 2 * (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
      (PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q N * qPochhammer (ρ₁ * q) q N) 1 *
        ∑ k ∈ Finset.range (N + 1), qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k)).coeff d =
      (qPochhammerInf q q ^ 2 * psSum (fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k)).coeff d := by
    rw [show qPochhammerInf q q ^ 2 * (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
        (PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q N * qPochhammer (ρ₁ * q) q N) 1 *
          ∑ k ∈ Finset.range (N + 1), qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k) =
      ((qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q N * qPochhammer (ρ₁ * q) q N) 1) *
        (qPochhammerInf q q ^ 2 * ∑ k ∈ Finset.range (N + 1), qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k) by ring]
    have hL1 : ∀ j ≤ d, ((qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q N * qPochhammer (ρ₁ * q) q N) 1).coeff j = (1 : R⟦X⟧).coeff j := by
      intro j hj
      have hPQ : ∀ s ≤ j, (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q).coeff s =
          (qPochhammer (ρ₂ * q) q N * qPochhammer (ρ₁ * q) q N).coeff s := fun s hs ↦
        coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
          (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
      rw [coeff_mul_eq_of_forall_coeff_eq hPQ (fun _ _ ↦ rfl),
        mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hρ₂q, constantCoeff_qPochhammer_eq_one hρ₁q])]
    have hL2 : ∀ j ≤ d, (qPochhammerInf q q ^ 2 *
        ∑ k ∈ Finset.range (N + 1), qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k).coeff j =
        (qPochhammerInf q q ^ 2 * psSum fun k ↦ qPochhammer ρ₁ q k * qPochhammer ρ₂ q k * q ^ k * β k).coeff j :=
      fun j hj ↦ coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun s hs ↦ (coeff_psSum_eq_sum hord_k (by omega)).symm
    simpa [one_mul] using coeff_mul_eq_of_forall_coeff_eq hL1 hL2
  have hRHS_N : (qPochhammerInf q q ^ 2 * (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
      ∑ r ∈ Finset.range (N + 1), qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r *
        PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1).coeff d =
      (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q *
        psSum (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r)).coeff d := by
    rw [Finset.mul_sum, map_sum,
      show (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q *
        psSum (fun r ↦ qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r)).coeff d =
        ∑ r ∈ Finset.range (d + 1), (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q *
          (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r)).coeff d by
        rw [← map_sum, ← Finset.mul_sum]
        exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ coeff_psSum_eq_sum hord_r (by omega)]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) fun r _ hnot ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · rw [Finset.mem_range, not_lt] at hnot
      rw [show qPochhammerInf q q ^ 2 * (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
          (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1) =
        (qPochhammerInf q q ^ 2 * (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
          qPochhammer ρ₁ q r * qPochhammer ρ₂ q r *
          PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1) * q ^ r by ring]
      exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [one_mul, show qPochhammerInf q q ^ 2 * (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q) *
          (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer q q (N + r)) 1) =
        (qPochhammerInf q q ^ 2 * PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer q q (N + r)) 1) *
        (qPochhammerInf (ρ₂ * q) q * qPochhammerInf (ρ₁ * q) q *
          (qPochhammer ρ₁ q r * qPochhammer ρ₂ q r * q ^ r *
            PowerSeries.invOfUnit (qPochhammer (ρ₂ * q) q r * qPochhammer (ρ₁ * q) q r) 1 * α r)) by ring]
      have hR1 : ∀ j ≤ d, (qPochhammerInf q q ^ 2 *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer q q (N + r)) 1).coeff j = (1 : R⟦X⟧).coeff j := by
        intro j hj
        have hQQ : ∀ s ≤ j, (qPochhammerInf q q ^ 2).coeff s =
            (qPochhammer q q (N - r) * qPochhammer q q (N + r)).coeff s := fun s hs ↦ by
          rw [sq]; exact coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
        rw [coeff_mul_eq_of_forall_coeff_eq hQQ (fun _ _ ↦ rfl),
          mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq])]
      simpa [one_mul] using coeff_mul_eq_of_forall_coeff_eq hR1 (fun _ _ ↦ rfl)
  rw [← hLHS_N, hN, hRHS_N]

end UnitTwoParamBailey

/-! ### Section 5: Proofs of `LN_p034_qs_01`, `LN_p034_qs_03`, and `LN_p034_qs_04` -/

section RemainingP34

private lemma psSum_even_of_odd_zero {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) (hodd : ∀ k, f (2 * k + 1) = 0) :
    psSum f = psSum (fun k ↦ f (2 * k)) := by
  have hfe : ∀ k d, d < k → (f (2 * k)).coeff d = 0 := fun k d hd ↦ hf (2 * k) d (by omega)
  ext d
  rw [coeff_psSum_eq_sum hf (N := 2 * (d + 1)) (by omega),
    coeff_psSum_eq_sum hfe (N := d + 1) (by omega), map_sum, map_sum]
  induction (d + 1) with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      hodd m, map_zero, add_zero, ih, Finset.sum_range_succ]

/-- RHS Eulerian series of `LN_p034_qs_01`:
`1 + 2 ∑_{n ≥ 0} (-q; q)_n q^{(n+1)²} / ((q; q)_{n+1} (q; q²)_{n+1})`. -/
noncomputable def thetaEulerianRHS1 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (2 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) X n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- RHS Eulerian series of `LN_p034_qs_03`:
`1 + 2 ∑_{n ≥ 0} (-q²; q²)_n q^{(n+1)(n+2)/2} / ((q; q)_{n+1} (q; q²)_{n+1})`. -/
noncomputable def thetaEulerianRHS3 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (2 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n * (X : R⟦X⟧) ^ triNat (n + 1) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- RHS Eulerian series of `LN_p034_qs_04`:
`1 + 4 ∑_{n ≥ 0} (-q; q)_n² q^{(n+1)(n+2)/2} / ((q; q)_{n+1} (q; q²)_{n+1})`. -/
noncomputable def thetaEulerianRHS4 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + (4 : R⟦X⟧) * psSum fun n ↦
    qPochhammer (-X : R⟦X⟧) X n ^ 2 * (X : R⟦X⟧) ^ triNat (n + 1) *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n + 1) *
        qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

private lemma map_thetaEulerianRHS3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (thetaEulerianRHS3 R) = thetaEulerianRHS3 S := by
  unfold thetaEulerianRHS3
  rw [map_add, map_one, map_mul, show PowerSeries.map φ (2 : R⟦X⟧) = (2 : S⟦X⟧) by
    rw [show (2 : R⟦X⟧) = 1 + 1 by ring, map_add, map_one]; ring, map_psSum]
  congr 2
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) X (n + 1) * qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

/-- Catalog ID: LN_p034_qs_01
Book p. 34, Eulerian expansion of `φ(-q³)/φ(-q)` (cleared-denominator form over any
commutative ring `R`). -/
theorem LN_p034_qs_01_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS1 R =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnq : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hlim := bailey_pair_limit_one_param (a := (1 : R⟦X⟧)) (ρ := (-1 : R⟦X⟧))
    (c := (-X : R⟦X⟧)) (q := X) hnq hq (by ring) (thetaBaileyPair R)
  have hLHS_sum : psSum (fun k ↦ qPochhammer (-1 : R⟦X⟧) X k * (-(-X : R⟦X⟧)) ^ k *
        X ^ (k * (k - 1) / 2) * thetaBaileyBeta X k) = thetaEulerianRHS1 R := by
    rw [psSum_succ (fun k d hd ↦ by rw [neg_neg, mul_assoc]; exact coeff_mul_X_pow_mul_zero hd),
      show qPochhammer (-1 : R⟦X⟧) X 0 * (-(-X : R⟦X⟧)) ^ 0 * X ^ (0 * (0 - 1) / 2) *
        thetaBaileyBeta X 0 = 1 by simp [thetaBaileyBeta, invOfUnit_one_eq_one], thetaEulerianRHS1]
    congr 1
    rw [← psSum_mul_left (2 : R⟦X⟧) (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by nlinarith))]
    refine psSum_congr fun n ↦ ?_
    dsimp only [thetaBaileyBeta]
    have hexp : (n + 1) + (n + 1) * n / 2 + (n + 1) * n / 2 = (n + 1) * (n + 1) := by
      have h2 : 2 * ((n + 1) * n / 2) = (n + 1) * n :=
        Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd)
      nlinarith
    rw [neg_neg, qPochhammer_neg_one_succ, Nat.add_sub_cancel, ← hexp, pow_add, pow_add]; ring
  have hRHS_sum : psSum (fun r ↦ qPochhammer (-1 : R⟦X⟧) X r * (-(-X : R⟦X⟧)) ^ r *
        X ^ (r * (r - 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-X) X r) 1 *
        thetaBaileyAlpha X r) = (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
    rw [psSum_even_of_odd_zero (fun r d hd ↦ by
      rw [neg_neg, mul_assoc, mul_assoc]; exact coeff_mul_X_pow_mul_zero hd) (fun k ↦ by simp [thetaBaileyAlpha])]
    have hterm : ∀ k, qPochhammer (-1 : R⟦X⟧) X (2 * k) * (-(-X : R⟦X⟧)) ^ (2 * k) *
        X ^ (2 * k * (2 * k - 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-X) X (2 * k)) 1 *
        thetaBaileyAlpha X (2 * k) =
        if k = 0 then 1 else PowerSeries.C ((2 : R) * (-1 : R) ^ k) * X ^ (3 * (k * k)) := by
      intro k
      cases k with
      | zero => simp [thetaBaileyAlpha, unitBaileyAlphaQ, invOfUnit_one_eq_one]
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m)]
        set k := m + 1
        simp only [thetaBaileyAlpha, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_cancel_left k (by decide : 0 < 2), unitBaileyAlphaQ, neg_neg]
        have hrat : qPochhammer (-1 : R⟦X⟧) X (2 * k) * (1 + (X ^ 2) ^ k) *
            PowerSeries.invOfUnit (qPochhammer (-X) X (2 * k)) 1 = 2 := by
          have hr := qPochhammer_neg_one_div_neg hq (2 * k - 1)
          rw [show (2 * k - 1) + 1 = 2 * k by omega] at hr
          have hcc : (1 + (X : R⟦X⟧) ^ (2 * k)).constantCoeff = 1 := by
            simp [map_pow, zero_pow (by omega : 2 * k ≠ 0)]
          rw [← pow_mul, show qPochhammer (-1 : R⟦X⟧) X (2 * k) * (1 + X ^ (2 * k)) *
            PowerSeries.invOfUnit (qPochhammer (-X) X (2 * k)) 1 =
            (qPochhammer (-1 : R⟦X⟧) X (2 * k) * PowerSeries.invOfUnit (qPochhammer (-X) X (2 * k)) 1) *
              (1 + X ^ (2 * k)) by ring, hr, mul_assoc, invOfUnit_mul_of_eq_one hcc, mul_one]
        have hexp : 2 * k + 2 * k * (2 * k - 1) / 2 + 2 * (k * m / 2) = 3 * (k * k) := by
          have h1 : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
            rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
          have h2 : 2 * (k * m / 2) = k * m :=
            Nat.mul_div_cancel' (by simpa [k, mul_comm] using (Nat.even_mul_succ_self m).two_dvd)
          rw [h1, h2, show 2 * k - 1 = 2 * m + 1 by omega]; dsimp [k]; ring
        have hC : (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k = PowerSeries.C ((2 : R) * (-1 : R) ^ k) := by
          rw [map_mul, map_pow, map_neg, map_one]; rfl
        rw [← hexp, pow_add (X : R⟦X⟧), pow_add (X : R⟦X⟧), ← hC, ← hrat, ← pow_mul]; ring
    rw [psSum_congr hterm]
    ext d
    rw [coeff_psSum, map_sum]
    have hcoeff_k : ∀ k, k ≠ 0 →
        (PowerSeries.C ((2 : R) * (-1 : R) ^ k) * (X : R⟦X⟧) ^ (3 * (k * k))).coeff d =
          if d = 3 * (k * k) then 2 * (-1 : R) ^ k else 0 := fun k _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    by_cases h3 : 3 ∣ d
    · obtain ⟨t, rfl⟩ := h3
      rw [PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
      by_cases ht0 : t = 0
      · subst ht0; rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0; rw [ite_eq_right hk0, hcoeff_k k hk0, ite_eq_right (by nlinarith [Nat.pos_of_ne_zero hk0])]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right ht0]
        by_cases hsq : IsSquare t
        · rw [ite_eq_left hsq]; obtain ⟨m, rfl⟩ := hsq
          have hm0 : m ≠ 0 := fun h ↦ ht0 (by simp [h])
          rw [Finset.sum_eq_single m]
          · rw [ite_eq_right hm0, hcoeff_k m hm0, ite_eq_left rfl]
            have hparity : (-1 : R) ^ (m * m) = (-1 : R) ^ m := by
              rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
              · rw [show (r + r) * (r + r) = 2 * (2 * r * r) by ring, show r + r = 2 * r by ring,
                  pow_mul, neg_one_sq, one_pow, pow_mul, neg_one_sq, one_pow]
              · rw [show (2 * r + 1) * (2 * r + 1) = 2 * (2 * r * r + 2 * r) + 1 by ring,
                  pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow]
            rw [hparity]; ring
          · intro k _ hkm
            by_cases hk0 : k = 0
            · subst hk0; simp [ht0]
            · rw [ite_eq_right hk0, hcoeff_k k hk0, ite_eq_right fun heq ↦ hkm (by nlinarith)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by nlinarith)) hnot
        · rw [ite_eq_right hsq, mul_zero]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk0 : k = 0
          · subst hk0; simp [ht0]
          · rw [ite_eq_right hk0, hcoeff_k k hk0, ite_eq_right fun heq ↦ hsq ⟨k, by omega⟩]
    · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp [show d ≠ 0 from fun h ↦ h3 (h ▸ dvd_zero 3)]
      · rw [ite_eq_right hk0, hcoeff_k k hk0, ite_eq_right fun heq ↦ h3 ⟨k * k, heq⟩]
  rw [one_mul, hLHS_sum, hRHS_sum] at hlim
  have hmul := congrArg (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ·) hlim
  conv_lhs => rw [negSubst_ramanujanPhi_eq_prod, eulerProd]
  linear_combination hmul + (negSubst R (ramanujanPhi R)).expand 3 (by decide) * euler_odd_distinct R

/-- Catalog ID: LN_p034_qs_01
Book p. 34, Eulerian expansion of `φ(-q³)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_01 {K : Type*} [Field K] :
    (negSubst K (ramanujanPhi K)).expand 3 (by decide) * (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS1 K :=
  (eq_mul_inv_of_mul_eq (isUnit_negSubst_ramanujanPhi K) (by rw [mul_comm]; exact LN_p034_qs_01_cleared K)).symm

private lemma two_param_doubling_elim {R : Type*} [CommRing R] {ρ₁ ρ₂ : R⟦X⟧} (hρ : ρ₁ * ρ₂ = 1)
    (hmatch : ∀ k : ℕ, qPochhammer ρ₁ X (2 * k) * qPochhammer ρ₂ X (2 * k) *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * X) X (2 * k) * qPochhammer (ρ₁ * X) X (2 * k)) 1 =
      qPochhammer ρ₁ (X ^ 2) k * qPochhammer ρ₂ (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * X ^ 2) (X ^ 2) k * qPochhammer (ρ₁ * X ^ 2) (X ^ 2) k) 1) :
    eulerProd R ^ 2 * qPochhammerInf (ρ₂ * X ^ 2) (X ^ 2) * qPochhammerInf (ρ₁ * X ^ 2) (X ^ 2) *
        psSum (fun n ↦ qPochhammer ρ₁ X n * qPochhammer ρ₂ X n * X ^ n * thetaBaileyBeta X n) =
      qPochhammerInf (ρ₂ * X) X * qPochhammerInf (ρ₁ * X) X * eulerProdPow R 2 ^ 2 := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hlim1 := bailey_pair_limit_two_param_unit hq hρ (thetaBaileyPair R)
  have hlim2 := bailey_pair_limit_two_param_unit hq2 hρ (isBaileyPair_unit_expand (R := R) (k := 2) (by decide))
  have hS_eq : psSum (fun r ↦ qPochhammer ρ₁ X r * qPochhammer ρ₂ X r * X ^ r *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * X) X r * qPochhammer (ρ₁ * X) X r) 1 * thetaBaileyAlpha X r) =
      psSum (fun k ↦ qPochhammer ρ₁ (X ^ 2) k * qPochhammer ρ₂ (X ^ 2) k * (X ^ 2) ^ k *
        PowerSeries.invOfUnit (qPochhammer (ρ₂ * X ^ 2) (X ^ 2) k * qPochhammer (ρ₁ * X ^ 2) (X ^ 2) k) 1 *
        unitBaileyAlphaQ (X ^ 2) k) := by
    rw [psSum_even_of_odd_zero (fun r d hd ↦ by
        rw [mul_assoc (qPochhammer ρ₁ X r * qPochhammer ρ₂ X r * X ^ r)]; exact coeff_mul_X_pow_mul_zero hd)
        (fun k ↦ by simp [thetaBaileyAlpha])]
    refine psSum_congr fun k ↦ ?_
    simp only [thetaBaileyAlpha, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    rw [show qPochhammer ρ₁ X (2 * k) * qPochhammer ρ₂ X (2 * k) * X ^ (2 * k) *
      PowerSeries.invOfUnit (qPochhammer (ρ₂ * X) X (2 * k) * qPochhammer (ρ₁ * X) X (2 * k)) 1 *
      unitBaileyAlphaQ (X ^ 2) k = (qPochhammer ρ₁ X (2 * k) * qPochhammer ρ₂ X (2 * k) *
      PowerSeries.invOfUnit (qPochhammer (ρ₂ * X) X (2 * k) * qPochhammer (ρ₁ * X) X (2 * k)) 1) *
      (X ^ 2) ^ k * unitBaileyAlphaQ (X ^ 2) k by rw [pow_mul]; ring, hmatch k]; ring
  have hunit_sum : psSum (fun k ↦ qPochhammer ρ₁ (X ^ 2) k * qPochhammer ρ₂ (X ^ 2) k * (X ^ 2) ^ k * unitBaileyBetaQ k) = 1 := by
    rw [psSum_succ (fun k d hd ↦ by cases k with | zero => omega | succ _ => simp [unitBaileyBetaQ])]
    have hrest : psSum (fun n ↦ qPochhammer ρ₁ (X ^ 2) (n + 1) * qPochhammer ρ₂ (X ^ 2) (n + 1) *
        (X ^ 2) ^ (n + 1) * unitBaileyBetaQ (n + 1)) = 0 := by ext d; simp [coeff_psSum, unitBaileyBetaQ]
    rw [hrest, add_zero]; simp [unitBaileyBetaQ]
  rw [hunit_sum, mul_one] at hlim2; rw [hS_eq] at hlim1; rw [eulerProd, eulerProdPow]
  linear_combination (qPochhammerInf (ρ₂ * X ^ 2) (X ^ 2) * qPochhammerInf (ρ₁ * X ^ 2) (X ^ 2)) * hlim1 -
    (qPochhammerInf (ρ₂ * X) X * qPochhammerInf (ρ₁ * X) X) * hlim2

/-- Catalog ID: LN_p034_qs_04
Book p. 34, Eulerian expansion of `φ(q)/φ(-q)` (cleared-denominator form over any commutative ring `R`). -/
theorem LN_p034_qs_04_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS4 R = ramanujanPhi R := by
  have hq : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hmatch : ∀ k : ℕ, qPochhammer (-1 : R⟦X⟧) X (2 * k) * qPochhammer (-1) X (2 * k) *
        PowerSeries.invOfUnit (qPochhammer (-1 * X) X (2 * k) * qPochhammer (-1 * X) X (2 * k)) 1 =
      qPochhammer (-1 : R⟦X⟧) (X ^ 2) k * qPochhammer (-1) (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (-1 * X ^ 2) (X ^ 2) k * qPochhammer (-1 * X ^ 2) (X ^ 2) k) 1 := by
    intro k; cases k with
    | zero => simp [invOfUnit_one_eq_one]
    | succ m =>
      set k := m + 1
      have hcc1 : (qPochhammer (-X : R⟦X⟧) X (2 * k)).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one (by simp) _
      have hcc2 : (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one (by simp) _
      have hr1 := qPochhammer_neg_one_div_neg hq (2 * k - 1); have hr2 := qPochhammer_neg_one_div_neg hq2 m
      rw [← show 2 * k = (2 * k - 1) + 1 by omega] at hr1
      rw [show ((X : R⟦X⟧) ^ 2) ^ k = X ^ (2 * k) by rw [← pow_mul]] at hr2
      rw [neg_one_mul, neg_one_mul, ← invOfUnit_mul_invOfUnit hcc1 hcc1, ← invOfUnit_mul_invOfUnit hcc2 hcc2,
        show qPochhammer (-1 : R⟦X⟧) X (2 * k) * qPochhammer (-1) X (2 * k) *
          (PowerSeries.invOfUnit (qPochhammer (-X) X (2 * k)) 1 * PowerSeries.invOfUnit (qPochhammer (-X) X (2 * k)) 1) =
          (qPochhammer (-1 : R⟦X⟧) X (2 * k) * PowerSeries.invOfUnit (qPochhammer (-X) X (2 * k)) 1) ^ 2 by ring,
        show qPochhammer (-1 : R⟦X⟧) (X ^ 2) k * qPochhammer (-1) (X ^ 2) k *
          (PowerSeries.invOfUnit (qPochhammer (-(X ^ 2)) (X ^ 2) k) 1 * PowerSeries.invOfUnit (qPochhammer (-(X ^ 2)) (X ^ 2) k) 1) =
          (qPochhammer (-1 : R⟦X⟧) (X ^ 2) k * PowerSeries.invOfUnit (qPochhammer (-(X ^ 2)) (X ^ 2) k) 1) ^ 2 by ring,
        hr1, hr2]
  have helim := two_param_doubling_elim (R := R) (ρ₁ := (-1 : R⟦X⟧)) (ρ₂ := (-1 : R⟦X⟧)) (by ring) hmatch
  have hsum4 : psSum (fun n ↦ qPochhammer (-1 : R⟦X⟧) X n * qPochhammer (-1) X n * X ^ n * thetaBaileyBeta X n) = thetaEulerianRHS4 R := by
    rw [psSum_succ (fun n d hd ↦ coeff_mul_X_pow_mul_zero hd),
      show qPochhammer (-1 : R⟦X⟧) X 0 * qPochhammer (-1) X 0 * X ^ 0 * thetaBaileyBeta X 0 = 1 by
        simp [thetaBaileyBeta, invOfUnit_one_eq_one], thetaEulerianRHS4]
    congr 1
    rw [← psSum_mul_left (4 : R⟦X⟧) (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat (n + 1); nlinarith))]
    refine psSum_congr fun n ↦ ?_; dsimp only [thetaBaileyBeta]
    have hexp : (n + 1) + (n + 1) * n / 2 = triNat (n + 1) := by
      have h1 := two_mul_triNat (n + 1)
      have h2 : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd)
      nlinarith
    rw [qPochhammer_neg_one_succ, Nat.add_sub_cancel, ← hexp, pow_add]; ring
  rw [hsum4, neg_one_mul, neg_one_mul] at helim
  apply ((isUnit_eulerProd R).mul ((isUnit_qPochhammerInf (a := -((X : R⟦X⟧) ^ 2)) (q := X ^ 2) (by simp)).pow 2)).mul_left_cancel
  have hsplit_neg : qPochhammerInf (-X : R⟦X⟧) X = ramanujanChi R * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) := by
    simpa [sq, neg_mul, ramanujanChi] using qPochhammerInf_split_even_odd (a := (-X : R⟦X⟧)) (q := X) hq
  rw [negSubst_ramanujanPhi_eq_prod, ramanujanPhi_eq_prod]
  linear_combination qPochhammerInf (X : R⟦X⟧) (X ^ 2) * helim +
    (qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 2 ^ 2) * euler_odd_distinct R -
    (qPochhammerInf (-X : R⟦X⟧) X * eulerProdPow R 2) * eulerProd_mul_neg R +
    (eulerProd R * eulerProdPow R 2 * (qPochhammerInf (-X : R⟦X⟧) X + ramanujanChi R *
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2))) * hsplit_neg

/-- Catalog ID: LN_p034_qs_04
Book p. 34, Eulerian expansion of `φ(q)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_04 {K : Type*} [Field K] :
    ramanujanPhi K * (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS4 K :=
  (eq_mul_inv_of_mul_eq (isUnit_negSubst_ramanujanPhi K) (by rw [mul_comm]; exact LN_p034_qs_04_cleared K)).symm

private lemma qPochhammer_I_mul (a q : GaussianInt⟦X⟧) (n : ℕ) :
    qPochhammer (PowerSeries.C GaussianInt.I * a) q n *
      qPochhammer (PowerSeries.C (-GaussianInt.I) * a) q n = qPochhammer (-(a ^ 2)) (q ^ 2) n := by
  have h1 := qPochhammer_neg_mul (PowerSeries.C GaussianInt.I * a) q n
  rwa [show -(PowerSeries.C GaussianInt.I * a) = PowerSeries.C (-GaussianInt.I) * a by rw [map_neg]; ring,
    show (PowerSeries.C GaussianInt.I * a) ^ 2 = -(a ^ 2) by
      rw [mul_pow, ← map_pow, GaussianInt.I_sq, map_neg, map_one]; ring] at h1

private lemma qPochhammerInf_I_mul {a q : GaussianInt⟦X⟧} (hq : q.constantCoeff = 0) :
    qPochhammerInf (PowerSeries.C GaussianInt.I * a) q *
      qPochhammerInf (PowerSeries.C (-GaussianInt.I) * a) q = qPochhammerInf (-(a ^ 2)) (q ^ 2) := by
  have h1 := qPochhammerInf_neg_mul (a := PowerSeries.C GaussianInt.I * a) hq
  rwa [show -(PowerSeries.C GaussianInt.I * a) = PowerSeries.C (-GaussianInt.I) * a by rw [map_neg]; ring,
    show (PowerSeries.C GaussianInt.I * a) ^ 2 = -(a ^ 2) by
      rw [mul_pow, ← map_pow, GaussianInt.I_sq, map_neg, map_one]; ring] at h1

private lemma LN_p034_qs_03_cleared_int :
    negSubst ℤ (ramanujanPhi ℤ) * thetaEulerianRHS3 ℤ =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 4 (by decide) := by
  suffices hG : negSubst GaussianInt (ramanujanPhi GaussianInt) * thetaEulerianRHS3 GaussianInt =
      (negSubst GaussianInt (ramanujanPhi GaussianInt)).expand 4 (by decide) by
    ext d; apply GaussianInt.intCast_inj
    have hd := congrArg (PowerSeries.coeff d) hG
    rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, map_mul, map_negSubst, map_ramanujanPhi,
      map_thetaEulerianRHS3, map_expand, map_negSubst, map_ramanujanPhi]
    exact hd
  set I_ps : GaussianInt⟦X⟧ := PowerSeries.C GaussianInt.I
  set nI_ps : GaussianInt⟦X⟧ := PowerSeries.C (-GaussianInt.I)
  have hρ : I_ps * nI_ps = 1 := by dsimp only [I_ps, nI_ps]; rw [← map_mul, GaussianInt.I_mul_neg_I, map_one]
  have hq : (X : GaussianInt⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hq2 : ((X : GaussianInt⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq4 : ((X : GaussianInt⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  have hmatch : ∀ k : ℕ,
      qPochhammer I_ps X (2 * k) * qPochhammer nI_ps X (2 * k) *
        PowerSeries.invOfUnit (qPochhammer (nI_ps * X) X (2 * k) * qPochhammer (I_ps * X) X (2 * k)) 1 =
      qPochhammer I_ps (X ^ 2) k * qPochhammer nI_ps (X ^ 2) k *
        PowerSeries.invOfUnit (qPochhammer (nI_ps * X ^ 2) (X ^ 2) k * qPochhammer (I_ps * X ^ 2) (X ^ 2) k) 1 := by
    intro k
    have h1 := qPochhammer_I_mul 1 (X : GaussianInt⟦X⟧) (2 * k)
    have h2 := qPochhammer_I_mul (X : GaussianInt⟦X⟧) X (2 * k)
    have h3 := qPochhammer_I_mul 1 ((X : GaussianInt⟦X⟧) ^ 2) k
    have h4 := qPochhammer_I_mul ((X : GaussianInt⟦X⟧) ^ 2) (X ^ 2) k
    simp only [mul_one, one_pow, show ((X : GaussianInt⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h1 h3 h4
    change qPochhammer I_ps X (2 * k) * qPochhammer nI_ps X (2 * k) = _ at h1
    change qPochhammer (I_ps * X) X (2 * k) * qPochhammer (nI_ps * X) X (2 * k) = _ at h2
    change qPochhammer I_ps (X ^ 2) k * qPochhammer nI_ps (X ^ 2) k = _ at h3
    change qPochhammer (I_ps * X ^ 2) (X ^ 2) k * qPochhammer (nI_ps * X ^ 2) (X ^ 2) k = _ at h4
    rw [h1, mul_comm (qPochhammer (nI_ps * X) X _), h2, h3, mul_comm (qPochhammer (nI_ps * X ^ 2) (X ^ 2) _), h4]
    cases k with
    | zero => simp [invOfUnit_one_eq_one]
    | succ m =>
      set k := m + 1
      have hr1 := qPochhammer_neg_one_div_neg hq2 (2 * k - 1)
      have hr2 := qPochhammer_neg_one_div_neg hq4 m
      rw [show (2 * k - 1) + 1 = 2 * k by omega,
        show ((X : GaussianInt⟦X⟧) ^ 2) ^ (2 * k) = X ^ (4 * k) by rw [← pow_mul]; congr 1; omega] at hr1
      rw [show ((X : GaussianInt⟦X⟧) ^ 4) ^ k = X ^ (4 * k) by rw [← pow_mul]] at hr2
      rw [hr1, hr2]
  have helim := two_param_doubling_elim (R := GaussianInt) hρ hmatch
  have hsum3 : psSum (fun n ↦ qPochhammer I_ps X n * qPochhammer nI_ps X n * X ^ n *
      thetaBaileyBeta X n) = thetaEulerianRHS3 GaussianInt := by
    rw [psSum_succ (fun n d hd ↦ coeff_mul_X_pow_mul_zero hd),
      show qPochhammer I_ps X 0 * qPochhammer nI_ps X 0 * X ^ 0 * thetaBaileyBeta X 0 = 1 by
        simp [thetaBaileyBeta, invOfUnit_one_eq_one], thetaEulerianRHS3]
    congr 1
    rw [← psSum_mul_left (2 : GaussianInt⟦X⟧) (fun n d hd ↦ coeff_mul_X_pow_mul_zero (by have := two_mul_triNat (n + 1); nlinarith))]
    refine psSum_congr fun n ↦ ?_
    dsimp only [thetaBaileyBeta]
    have hnum : qPochhammer I_ps X (n + 1) * qPochhammer nI_ps X (n + 1) =
        2 * qPochhammer (-((X : GaussianInt⟦X⟧) ^ 2)) (X ^ 2) n := by
      have h := qPochhammer_I_mul 1 (X : GaussianInt⟦X⟧) (n + 1)
      simp only [mul_one, one_pow] at h
      change qPochhammer I_ps X (n + 1) * qPochhammer nI_ps X (n + 1) = _ at h
      rw [h, qPochhammer_neg_one_succ]
    have hexp : (n + 1) + (n + 1) * n / 2 = triNat (n + 1) := by
      have h1 := two_mul_triNat (n + 1)
      have h2 : 2 * ((n + 1) * n / 2) = (n + 1) * n :=
        Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd)
      nlinarith
    rw [hnum, Nat.add_sub_cancel, ← hexp, pow_add]; ring
  have hinf1 : qPochhammerInf (nI_ps * X) X * qPochhammerInf (I_ps * X) X =
      qPochhammerInf (-((X : GaussianInt⟦X⟧) ^ 2)) (X ^ 2) := by rw [mul_comm]; exact qPochhammerInf_I_mul hq
  have hinf2 : qPochhammerInf (nI_ps * X ^ 2) (X ^ 2) * qPochhammerInf (I_ps * X ^ 2) (X ^ 2) =
      qPochhammerInf (-((X : GaussianInt⟦X⟧) ^ 4)) (X ^ 4) := by
    rw [mul_comm]; have h := qPochhammerInf_I_mul (a := (X : GaussianInt⟦X⟧) ^ 2) hq2
    rwa [show ((X : GaussianInt⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at h
  rw [hsum3, mul_assoc (eulerProd GaussianInt ^ 2), hinf2, hinf1] at helim
  have hphi4 : (negSubst GaussianInt (ramanujanPhi GaussianInt)).expand 4 (by decide) =
      eulerProdPow GaussianInt 4 * qPochhammerInf ((X : GaussianInt⟦X⟧) ^ 4) (X ^ 8) := by
    rw [negSubst_ramanujanPhi_eq_prod, map_mul, ← eulerProdPow_eq_expand GaussianInt (by decide),
      expand_qPochhammerInf (by decide) (by simp), PowerSeries.expand_X, map_pow, PowerSeries.expand_X, ← pow_mul]
  have he4 : eulerProdPow GaussianInt 2 * qPochhammerInf (-((X : GaussianInt⟦X⟧) ^ 2)) (X ^ 2) =
      eulerProdPow GaussianInt 4 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (eulerProd_mul_neg GaussianInt)
    rw [map_mul, ← eulerProdPow_eq_expand GaussianInt (by decide), expand_qPochhammerInf (by decide) hq,
      map_neg, PowerSeries.expand_X, show (eulerProdPow GaussianInt 2).expand 2 (by decide) =
        eulerProdPow GaussianInt 4 by
        rw [eulerProdPow, expand_qPochhammerInf (by decide) hq2, map_pow, PowerSeries.expand_X, ← pow_mul]; rfl] at h
    exact h
  have hodd4 : qPochhammerInf ((X : GaussianInt⟦X⟧) ^ 4) (X ^ 8) *
      qPochhammerInf (-((X : GaussianInt⟦X⟧) ^ 4)) (X ^ 4) = 1 := by
    have h := congrArg (PowerSeries.expand 4 (by decide)) (euler_odd_distinct GaussianInt)
    rwa [map_mul, map_one, expand_qPochhammerInf (by decide) hq2, expand_qPochhammerInf (by decide) hq,
      map_pow, map_neg, PowerSeries.expand_X, ← pow_mul] at h
  apply ((isUnit_eulerProd GaussianInt).mul
    (isUnit_qPochhammerInf (a := -((X : GaussianInt⟦X⟧) ^ 4)) (q := X ^ 4) (by simp))).mul_left_cancel
  rw [hphi4, negSubst_ramanujanPhi_eq_prod]
  linear_combination qPochhammerInf (X : GaussianInt⟦X⟧) (X ^ 2) * helim -
    (eulerProdPow GaussianInt 2 * qPochhammerInf (-((X : GaussianInt⟦X⟧) ^ 2)) (X ^ 2)) *
      eulerProd_split_even_odd GaussianInt +
    eulerProd GaussianInt * he4 - eulerProd GaussianInt * eulerProdPow GaussianInt 4 * hodd4

/-- Catalog ID: LN_p034_qs_03
Book p. 34, Eulerian expansion of `φ(-q⁴)/φ(-q)` (cleared-denominator form over any
commutative ring `R`). -/
theorem LN_p034_qs_03_cleared (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) * thetaEulerianRHS3 R =
      (negSubst R (ramanujanPhi R)).expand 4 (by decide) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) LN_p034_qs_03_cleared_int
  simpa [map_mul, map_expand, map_negSubst, map_ramanujanPhi, map_thetaEulerianRHS3] using h

/-- Catalog ID: LN_p034_qs_03
Book p. 34, Eulerian expansion of `φ(-q⁴)/φ(-q)` over any field `K`. -/
theorem LN_p034_qs_03 {K : Type*} [Field K] :
    (negSubst K (ramanujanPhi K)).expand 4 (by decide) *
      (negSubst K (ramanujanPhi K))⁻¹ = thetaEulerianRHS3 K :=
  (eq_mul_inv_of_mul_eq (isUnit_negSubst_ramanujanPhi K) (by
    rw [mul_comm]; exact LN_p034_qs_03_cleared K)).symm

end RemainingP34

end LostNotebook.Wave3.ThetaEulerian
