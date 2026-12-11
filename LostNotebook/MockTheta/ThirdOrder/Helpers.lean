/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch

/-!
# Third-Order Mock Theta Helpers, Eisenstein Integers, Heine–Euler & Universal Bailey Engine

Shared power-series helpers, concrete Eisenstein integers `ℤ[ω]`, the Heine–Euler limit
transformation (`heine_limit_euler`), and Watson's universal 1-parameter Bailey pair engine
backing `LostNotebook.MockTheta.ThirdOrder`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook.MockTheta.ThirdOrderInternal

open LostNotebook

/-! ### Part 1: Ring, `expand`, `negSubst`, and `psSum` Helpers -/

section Helpers

variable {R S : Type*} [CommRing R] [CommRing S]

lemma invOfUnit_eq_inv {K : Type*} [Field K] {u : K⟦X⟧} (hu : u.constantCoeff = 1) :
    PowerSeries.invOfUnit u 1 = u⁻¹ := by
  have h1 : u * PowerSeries.invOfUnit u 1 = 1 := mul_invOfUnit_of_eq_one hu
  have h2 : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by simp [hu])
  exact (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel (h1.trans h2.symm)

private lemma constantCoeff_negSubst' (f : R⟦X⟧) :
    (negSubst R f).constantCoeff = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

lemma negSubst_invOfUnit_of_eq_one {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    negSubst R (PowerSeries.invOfUnit u 1) = PowerSeries.invOfUnit (negSubst R u) 1 := by
  have hnu : (negSubst R u).constantCoeff = 1 := by rw [constantCoeff_negSubst', hu]
  apply (isUnit_of_constantCoeff_eq_one hnu).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hnu]

lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧}
    (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk = PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have hku : (u.expand k hk).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, hu]
  apply (isUnit_of_constantCoeff_eq_one hku).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hku]

lemma negSubst_psSum {f : ℕ → R⟦X⟧} :
    negSubst R (psSum f) = psSum (fun n ↦ negSubst R (f n)) := by
  ext d
  rw [coeff_negSubst, coeff_psSum, coeff_psSum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_negSubst]

lemma expand_psSum {k : ℕ} (hk : k ≠ 0) {f : ℕ → R⟦X⟧}
    (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    (psSum f).expand k hk = psSum (fun n ↦ (f n).expand k hk) := by
  have h1k : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hfe : ∀ n d, d < n → ((f n).expand k hk).coeff d = 0 := by
    intro n d hd
    by_cases hdiv : k ∣ d
    · obtain ⟨m, rfl⟩ := hdiv
      rw [PowerSeries.coeff_expand_mul]
      exact hf n m (by nlinarith)
    · exact PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv
  ext d
  by_cases hdiv : k ∣ d
  · obtain ⟨m, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul, coeff_psSum_eq_sum hf (N := k * m + 1) (by nlinarith),
      coeff_psSum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, coeff_psSum, map_sum]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    exact PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv

private lemma map_negSubst' (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) := by
  ext n
  simp [PowerSeries.coeff_map, coeff_negSubst]

private lemma map_expand' (φ : R →+* S) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

lemma expand_qPochhammer {k : ℕ} (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer, map_prod]

lemma negSubst_qPochhammer (a q : R⟦X⟧) (n : ℕ) :
    negSubst R (qPochhammer a q n) = qPochhammer (negSubst R a) (negSubst R q) n := by
  simp [qPochhammer, map_prod]

private lemma expand_expand' {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (f : R⟦X⟧) :
    (f.expand m hm).expand n hn = f.expand (m * n) (mul_ne_zero hm hn) := by
  ext d
  by_cases hmn : m * n ∣ d
  · obtain ⟨k, rfl⟩ := hmn
    have h1 : m * n * k = n * (m * k) := by ring
    rw [h1, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← h1,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd (m * n) (mul_ne_zero hm hn) f hmn]
    by_cases hn' : n ∣ d
    · obtain ⟨t, rfl⟩ := hn'
      rw [PowerSeries.coeff_expand_mul]
      apply PowerSeries.coeff_expand_of_not_dvd
      rintro ⟨k, rfl⟩
      exact hmn ⟨k, by ring⟩
    · exact PowerSeries.coeff_expand_of_not_dvd n hn _ hn'

lemma expand_eulerProdPow' {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (eulerProdPow R m).expand n hn = eulerProdPow R (m * n) := by
  rw [eulerProdPow_eq_expand R hm, eulerProdPow_eq_expand R (mul_ne_zero hm hn), expand_expand']

lemma psSum_even_odd {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = psSum (fun k ↦ f (2 * k)) + psSum (fun k ↦ f (2 * k + 1)) := by
  have hfe : ∀ k d, d < k → (f (2 * k)).coeff d = 0 := fun k d hd ↦ hf (2 * k) d (by omega)
  have hfo : ∀ k d, d < k → (f (2 * k + 1)).coeff d = 0 := fun k d hd ↦ hf (2 * k + 1) d (by omega)
  ext d
  rw [map_add, coeff_psSum_eq_sum hf (N := 2 * (d + 1)) (by omega),
    coeff_psSum_eq_sum hfe (N := d + 1) (by omega),
    coeff_psSum_eq_sum hfo (N := d + 1) (by omega),
    map_sum, map_sum, map_sum]
  induction (d + 1) with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma psSum_mod_three {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0) :
    psSum f = psSum (fun k ↦ f (3 * k)) + psSum (fun k ↦ f (3 * k + 1)) +
      psSum (fun k ↦ f (3 * k + 2)) := by
  have hf0 : ∀ k d, d < k → (f (3 * k)).coeff d = 0 := fun k d hd ↦ hf (3 * k) d (by omega)
  have hf1 : ∀ k d, d < k → (f (3 * k + 1)).coeff d = 0 := fun k d hd ↦ hf (3 * k + 1) d (by omega)
  have hf2 : ∀ k d, d < k → (f (3 * k + 2)).coeff d = 0 := fun k d hd ↦ hf (3 * k + 2) d (by omega)
  ext d
  rw [map_add, map_add, coeff_psSum_eq_sum hf (N := 3 * (d + 1)) (by omega),
    coeff_psSum_eq_sum hf0 (N := d + 1) (by omega),
    coeff_psSum_eq_sum hf1 (N := d + 1) (by omega),
    coeff_psSum_eq_sum hf2 (N := d + 1) (by omega),
    map_sum, map_sum, map_sum, map_sum]
  induction (d + 1) with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

private lemma isUnit_ramanujanPhi' : IsUnit (ramanujanPhi R) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_ramanujanPhi R)

private lemma isUnit_ramanujanPsi' : IsUnit (ramanujanPsi R) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_ramanujanPsi R)

end Helpers

/-! ### Part 2: Concrete Ring of Eisenstein Integers `ℤ[ω]` (`ω² + ω + 1 = 0`) -/

section EisensteinIntegers

/-- Minimal concrete implementation of the Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`),
used to specialize Watson's universal Bailey identity at cube roots of unity `ω, ω²` without
leaving pure commutative ring algebra. -/
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

@[ext]
lemma ext {x y : EisensteinInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg EisensteinInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance : Sub EisensteinInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : IntCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

lemma zero_re : (0 : EisensteinInt).re = 0 := rfl
lemma zero_im : (0 : EisensteinInt).im = 0 := rfl
lemma one_re : (1 : EisensteinInt).re = 1 := rfl
lemma one_im : (1 : EisensteinInt).im = 0 := rfl
lemma add_re (a b : EisensteinInt) : (a + b).re = a.re + b.re := rfl
lemma add_im (a b : EisensteinInt) : (a + b).im = a.im + b.im := rfl
lemma neg_re (a : EisensteinInt) : (-a).re = -a.re := rfl
lemma neg_im (a : EisensteinInt) : (-a).im = -a.im := rfl
lemma sub_re (a b : EisensteinInt) : (a - b).re = a.re - b.re := rfl
lemma sub_im (a b : EisensteinInt) : (a - b).im = a.im - b.im := rfl
lemma mul_re (a b : EisensteinInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
lemma mul_im (a b : EisensteinInt) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl
lemma natCast_re (n : ℕ) : (n : EisensteinInt).re = (n : ℤ) := rfl
lemma natCast_im (n : ℕ) : (n : EisensteinInt).im = 0 := rfl
lemma intCast_re (n : ℤ) : (n : EisensteinInt).re = n := rfl
lemma intCast_im (n : ℤ) : (n : EisensteinInt).im = 0 := rfl

instance : CommRing EisensteinInt where
  add_assoc a b c := by ext <;> simp only [add_re, add_im] <;> ring
  zero_add a := by ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_zero a := by ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_comm a b := by ext <;> simp only [add_re, add_im] <;> ring
  neg_add_cancel a := by ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> ring
  sub_eq_add_neg a b := by ext <;> simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp only [mul_re, mul_im] <;> ring
  one_mul a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  left_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  zero_mul a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_comm a b := by ext <;> simp only [mul_re, mul_im] <;> ring
  natCast_zero := rfl
  natCast_succ n := by
    ext <;> simp only [natCast_re, natCast_im, add_re, add_im, one_re, one_im] <;> omega
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext <;> simp only [intCast_re, intCast_im, neg_re, neg_im, natCast_re, natCast_im] <;> omega

/-- Primitive cube root of unity `ω = (0, 1) ∈ ℤ[ω]`. -/
def omega : EisensteinInt := ⟨0, 1⟩

lemma omega_sq : omega ^ 2 = -1 - omega := by
  rw [sq]; ext <;> decide

lemma omega_cube : omega ^ 3 = 1 := by
  rw [pow_succ, omega_sq]; ext <;> decide

lemma one_add_omega_add_sq : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq]; ring

/-- Canonical injective ring homomorphism `ℤ →+* ℤ[ω]`. -/
def ofInt : ℤ →+* EisensteinInt := Int.castRingHom EisensteinInt

lemma ofInt_injective : Function.Injective ofInt := by
  intro a b h
  exact congrArg EisensteinInt.re h

lemma map_ofInt_injective : Function.Injective (PowerSeries.map ofInt) := by
  intro f g h
  ext d
  apply ofInt_injective
  have hd := congrArg (PowerSeries.coeff d) h
  simpa [PowerSeries.coeff_map] using hd

end EisensteinInt

end EisensteinIntegers


end LostNotebook.MockTheta.ThirdOrderInternal

namespace LostNotebook

open LostNotebook.MockTheta.ThirdOrderInternal

/-! ### Part 3: Heine–Euler Limit Transformation (`heine_limit_euler`) -/

section HeineLimitEuler

variable {R : Type*} [CommRing R]

/-- **Heine–Euler Limit Transformation** (formal `a → ∞` limit of Heine's 1st transformation,
valid over any `CommRing R` for arbitrary `d` and zero-constant-term `q, z`):
$$(d q; q)_\infty \sum_{n=0}^{\infty} \frac{(-1)^n q^{n(n-1)/2} z^n}{(d q; q)_n}
  = (q; q)_\infty (z; q)_\infty \sum_{n=0}^{\infty} \frac{(d; q)_n}{(q; q)_n (z; q)_n} q^n.$$ -/
theorem heine_limit_euler (d : R⟦X⟧) {q z : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hz : z.constantCoeff = 0) :
    qPochhammerInf (d * q) q *
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
          PowerSeries.invOfUnit (qPochhammer (d * q) q n) 1) =
      qPochhammerInf q q * qPochhammerInf z q *
        psSum (fun m ↦ qPochhammer d q m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer z q m) 1 * q ^ m) := by
  let F : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
      PowerSeries.invOfUnit (qPochhammer q q n) 1 *
      (qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ m) * q ^ (n * m)
  have hF_ord : ∀ n m k, k < n + m → (F n m).coeff k = 0 := by
    intro n m k hk
    dsimp only [F]
    have hre : (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
          PowerSeries.invOfUnit (qPochhammer q q n) 1 *
          (qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ m) * q ^ (n * m) =
        ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer q q n) 1 *
          qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ (n * m)) *
          (z ^ n * q ^ m) := by ring
    rw [hre]
    exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
      coeff_pow_mul_pow_eq_zero_of_lt hz hq (by omega)
  have hord_LHS : ∀ n k, k < n →
      ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
        PowerSeries.invOfUnit (qPochhammer (d * q) q n) 1).coeff k = 0 := by
    intro n k hk
    have hre : (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
          PowerSeries.invOfUnit (qPochhammer (d * q) q n) 1 =
        ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (d * q) q n) 1) * z ^ n := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hz hk
  have hord_RHS : ∀ m k, k < m →
      (qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer z q m) 1 *
        q ^ m).coeff k = 0 :=
    fun m k hk ↦ coeff_mul_pow_eq_zero_of_lt hq hk
  have hLHS : qPochhammerInf (d * q) q *
        psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
          PowerSeries.invOfUnit (qPochhammer (d * q) q n) 1) =
      qPochhammerInf q q * psSum (fun n ↦ psSum (fun m ↦ F n m)) := by
    rw [← psSum_mul_left (qPochhammerInf (d * q) q) hord_LHS,
      ← psSum_mul_left (qPochhammerInf q q)]
    · refine psSum_congr fun n ↦ ?_
      have hqn1 : (q * q ^ n).constantCoeff = 0 := by simp [hq]
      have hqbin := qBinom_eq d hq hqn1
      have hinner : psSum (fun m ↦ F n m) =
          (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
            PowerSeries.invOfUnit (qPochhammer q q n) 1 * qBinomSeries d q (q * q ^ n) := by
        rw [qBinomSeries, ← psSum_mul_left _ (coeff_qBinomTerm_eq_zero_of_lt d q hqn1)]
        refine psSum_congr fun m ↦ ?_
        dsimp only [F, qBinomTerm]
        rw [mul_pow, ← pow_mul]
        ring
      rw [hinner, hqbin]
      have hshift_q := qPochhammerInf_eq_qPochhammer_mul_shift (a := q) hq n
      have hshift_dq := qPochhammerInf_eq_qPochhammer_mul_shift (a := d * q) hq n
      have hinv_q := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq n)
      have hinv_dq := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_mul_eq_one (a := d) hq n)
      have hinv_qqn := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one (q := q) hqn1)
      have hdqq : d * (q * q ^ n) = d * q * q ^ n := by ring
      rw [hdqq]
      calc qPochhammerInf (d * q) q *
            ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
              PowerSeries.invOfUnit (qPochhammer (d * q) q n) 1)
          = (qPochhammer (d * q) q n * PowerSeries.invOfUnit (qPochhammer (d * q) q n) 1) *
              qPochhammerInf (d * q * q ^ n) q *
              ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n) := by
              rw [hshift_dq]; ring
        _ = (qPochhammer q q n * PowerSeries.invOfUnit (qPochhammer q q n) 1) *
              (qPochhammerInf (q * q ^ n) q * PowerSeries.invOfUnit (qPochhammerInf (q * q ^ n) q) 1) *
              qPochhammerInf (d * q * q ^ n) q *
              ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n) := by
              rw [hinv_dq, hinv_q, hinv_qqn]; ring
        _ = (qPochhammer q q n * qPochhammerInf (q * q ^ n) q) *
              ((-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) * z ^ n *
                PowerSeries.invOfUnit (qPochhammer q q n) 1 *
                (qPochhammerInf (d * q * q ^ n) q *
                  PowerSeries.invOfUnit (qPochhammerInf (q * q ^ n) q) 1)) := by ring
        _ = _ := by rw [← hshift_q]
    · intro n k hk
      rw [coeff_psSum, map_sum]
      exact Finset.sum_eq_zero fun m _ ↦ hF_ord n m k (by omega)
  have hRHS : psSum (fun m ↦ psSum (fun n ↦ F n m)) =
      qPochhammerInf z q *
        psSum (fun m ↦ qPochhammer d q m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer z q m) 1 * q ^ m) := by
    rw [← psSum_mul_left (qPochhammerInf z q) hord_RHS]
    refine psSum_congr fun m ↦ ?_
    have hzm : (z * q ^ m).constantCoeff = 0 := by simp [hz]
    have he2 := euler_qBinom_alt hq hzm
    have hinner : psSum (fun n ↦ F n m) =
        qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ m *
          psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * q ^ (n * (n - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q n) 1 * (z * q ^ m) ^ n) := by
      rw [← psSum_mul_left _ (fun n k hk ↦ coeff_mul_pow_eq_zero_of_lt hzm hk)]
      refine psSum_congr fun n ↦ ?_
      dsimp only [F]
      rw [mul_pow, ← pow_mul, mul_comm m n]
      ring
    rw [hinner, he2]
    have hshift_z := qPochhammerInf_eq_qPochhammer_mul_shift (a := z) hq m
    rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq m)
      (constantCoeff_qPochhammer_eq_one hz m)]
    have hinv_z := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hz m)
    calc qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ m *
          qPochhammerInf (z * q ^ m) q
        = (qPochhammer z q m * PowerSeries.invOfUnit (qPochhammer z q m) 1) *
            qPochhammerInf (z * q ^ m) q *
            (qPochhammer d q m * PowerSeries.invOfUnit (qPochhammer q q m) 1 * q ^ m) := by
            rw [hinv_z, one_mul]; ring
      _ = (qPochhammer z q m * qPochhammerInf (z * q ^ m) q) *
            (qPochhammer d q m *
              (PowerSeries.invOfUnit (qPochhammer q q m) 1 *
                PowerSeries.invOfUnit (qPochhammer z q m) 1) * q ^ m) := by ring
      _ = _ := by rw [← hshift_z]
  rw [hLHS, psSum_swap, hRHS, mul_assoc]

end HeineLimitEuler


end LostNotebook

namespace LostNotebook.MockTheta.ThirdOrderInternal

open LostNotebook

/-! ### Part 4: Watson's Universal 1-Parameter Bailey Pair and Master Identities -/

section UniversalBailey

variable {R : Type*} [CommRing R]

/-- The `r = 0` telescoping kernel for Watson's universal Bailey pair (division-free in `z, w`):
for any `z * w = q`,
`1 + ∑_{m=1}^n (z; q)_m (q - w) (w; q)_{m-1} q^{m-1} / (q; q)_m² = (z q; q)_n (w; q)_n / (q; q)_n²`. -/
private lemma universal_bailey_r0_kernel {z w q : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hzw : z * w = q) (n : ℕ) :
    1 + ∑ m ∈ Finset.range n,
        qPochhammer z q (m + 1) * (q - w) * qPochhammer w q m * q ^ m *
          PowerSeries.invOfUnit (qPochhammer q q (m + 1) ^ 2) 1 =
      qPochhammer (z * q) q n * qPochhammer w q n *
        PowerSeries.invOfUnit (qPochhammer q q n ^ 2) 1 := by
  induction n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hu : IsUnit (qPochhammer q q (n + 1) ^ 2) :=
      isUnit_of_constantCoeff_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq])
    apply hu.mul_right_cancel
    have hinv1 := invOfUnit_mul_of_eq_one
      (u := qPochhammer q q (n + 1) ^ 2) (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hinv0 := invOfUnit_mul_of_eq_one
      (u := qPochhammer q q n ^ 2) (by simp [constantCoeff_qPochhammer_eq_one hq])
    have hpq : qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
      rw [qPochhammer_succ, ← pow_succ']
    have hpz1 : qPochhammer z q (n + 1) = (1 - z) * qPochhammer (z * q) q n :=
      qPochhammer_succ' z q n
    have hpz2 : qPochhammer (z * q) q (n + 1) = qPochhammer (z * q) q n * (1 - z * q ^ (n + 1)) := by
      rw [qPochhammer_succ, mul_assoc, ← pow_succ']
    have hpw : qPochhammer w q (n + 1) = qPochhammer w q n * (1 - w * q ^ n) :=
      qPochhammer_succ w q n
    have hbr : (1 - q ^ (n + 1)) ^ 2 + (1 - z) * (q - w) * q ^ n =
        (1 - z * q ^ (n + 1)) * (1 - w * q ^ n) := by
      have hq1 : q ^ (n + 1) = q * q ^ n := pow_succ' q n
      rw [hq1]
      linear_combination (q ^ n - q * (q ^ n) ^ 2) * hzw
    rw [add_mul]
    calc qPochhammer (z * q) q n * qPochhammer w q n *
            PowerSeries.invOfUnit (qPochhammer q q n ^ 2) 1 * qPochhammer q q (n + 1) ^ 2 +
          qPochhammer z q (n + 1) * (q - w) * qPochhammer w q n * q ^ n *
            PowerSeries.invOfUnit (qPochhammer q q (n + 1) ^ 2) 1 * qPochhammer q q (n + 1) ^ 2
        = qPochhammer (z * q) q n * qPochhammer w q n * (1 - q ^ (n + 1)) ^ 2 *
            (PowerSeries.invOfUnit (qPochhammer q q n ^ 2) 1 * qPochhammer q q n ^ 2) +
          qPochhammer z q (n + 1) * (q - w) * qPochhammer w q n * q ^ n *
            (PowerSeries.invOfUnit (qPochhammer q q (n + 1) ^ 2) 1 * qPochhammer q q (n + 1) ^ 2) := by
            rw [hpq]; ring
      _ = qPochhammer (z * q) q n * qPochhammer w q n *
            ((1 - q ^ (n + 1)) ^ 2 + (1 - z) * (q - w) * q ^ n) := by
            rw [hinv0, hinv1, hpz1]; ring
      _ = qPochhammer (z * q) q (n + 1) * qPochhammer w q (n + 1) *
            (PowerSeries.invOfUnit (qPochhammer q q (n + 1) ^ 2) 1 * qPochhammer q q (n + 1) ^ 2) := by
            rw [hinv1, mul_one, hbr, hpz2, hpw]; ring
      _ = _ := by ring

/-- The unit Bailey pair relative to `(1, q)` for any `q = X^k` (or any `q` mapped from `X` via
a ring hom, here parameterized directly by `unitBaileyPair_expand`). -/
noncomputable def unitBaileyAlphaQ (q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n / 2) * (1 + q ^ (n + 1))

noncomputable def unitBaileyBetaQ : ℕ → R⟦X⟧
  | 0 => 1
  | _ + 1 => 0

lemma isBaileyPair_unit_expand {k : ℕ} (hk : k ≠ 0) :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ k) (unitBaileyAlphaQ ((X : R⟦X⟧) ^ k)) unitBaileyBetaQ := by
  intro n
  have h := congrArg (PowerSeries.expand k hk) (unitBaileyPair R n)
  have hbeta : (unitBaileyBeta R n).expand k hk = unitBaileyBetaQ n := by
    cases n <;> simp [unitBaileyBeta, unitBaileyBetaQ]
  rw [hbeta, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have halpha : (unitBaileyAlpha R r).expand k hk = unitBaileyAlphaQ ((X : R⟦X⟧) ^ k) r := by
    cases r <;> simp [unitBaileyAlpha, unitBaileyAlphaQ]
  have hcc : (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (1 * (X : R⟦X⟧)) X (n + r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X]
  rw [map_mul, halpha, expand_invOfUnit_of_eq_one hk hcc, map_mul, expand_qPochhammer,
    expand_qPochhammer, map_mul, map_one, PowerSeries.expand_X]

/-- Watson's universal 1-parameter Bailey pair `α_r(z, w, q)` relative to `(1, q)` (for `z * w = q`):
* `α_0 = 1`,
* `α_r = (1 - z) (q - w) (-1)^r q^{r(r+1)/2 - 1} (1 + q^r) / ((1 - z q^r)(1 - w q^{r-1}))` (`r ≥ 1`). -/
private noncomputable def univAlpha (z w q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 =>
      (1 - z) * (q - w) * (-1 : R⟦X⟧) ^ (r + 1) * q ^ ((r + 1) * (r + 2) / 2 - 1) *
        (1 + q ^ (r + 1)) *
        PowerSeries.invOfUnit ((1 - z * q ^ (r + 1)) * (1 - w * q ^ r)) 1

/-- Watson's universal 1-parameter Bailey pair `β_n(z, w, q) = 1 / ((z q; q)_n (w; q)_n)`. -/
private noncomputable def univBeta (z w q : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.invOfUnit (qPochhammer (z * q) q n * qPochhammer w q n) 1

private lemma universalBaileyPair_swap {z w q : R⟦X⟧} (hq : q.constantCoeff = 0)
    (hunit : IsBaileyPair (1 : R⟦X⟧) q (unitBaileyAlphaQ q) unitBaileyBetaQ) (n : ℕ) :
    (1 : R⟦X⟧) =
      ∑ r ∈ Finset.range (n + 1),
        unitBaileyAlphaQ q r *
          ∑ k ∈ Finset.Ico r (n + 1),
            (if k = 0 then (1 : R⟦X⟧)
             else qPochhammer z q k * (q - w) * qPochhammer w q (k - 1) * q ^ (k - 1)) *
            qPochhammer q q (n - k) *
            PowerSeries.invOfUnit
              (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1 := by
  have h0_sum : ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (1 : R⟦X⟧)
       else qPochhammer z q k * (q - w) * qPochhammer w q (k - 1) * q ^ (k - 1)) *
      qPochhammer q q (n - k) * PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
      unitBaileyBetaQ k = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [unitBaileyBetaQ, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq n)]
    · intro k _ hk0
      cases k with
      | zero => exact absurd rfl hk0
      | succ m => simp [unitBaileyBetaQ]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  conv_lhs => rw [← h0_sum]
  have hstep1 : ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (1 : R⟦X⟧)
       else qPochhammer z q k * (q - w) * qPochhammer w q (k - 1) * q ^ (k - 1)) *
      qPochhammer q q (n - k) * PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
      unitBaileyBetaQ k =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if r ≤ k then
          unitBaileyAlphaQ q r *
            ((if k = 0 then (1 : R⟦X⟧)
              else qPochhammer z q k * (q - w) * qPochhammer w q (k - 1) * q ^ (k - 1)) *
              qPochhammer q q (n - k) *
              PowerSeries.invOfUnit
                (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hunit k, one_mul, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
      have hinv : PowerSeries.invOfUnit (qPochhammer q q (n - k)) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1 =
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
          (by simp [constantCoeff_qPochhammer_eq_one hq])]
        congr 1; ring
      rw [← hinv]; ring
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [ite_eq_right (by omega)]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

private lemma universalBaileyPair_eval_succ {z w q : R⟦X⟧}
    (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) (hzw : z * w = q)
    {n s : ℕ} (hrle : s + 1 ≤ n) :
    unitBaileyAlphaQ q (s + 1) *
      ∑ k ∈ Finset.Ico (s + 1) (n + 1),
        (if k = 0 then (1 : R⟦X⟧)
         else qPochhammer z q k * (q - w) * qPochhammer w q (k - 1) * q ^ (k - 1)) *
        qPochhammer q q (n - k) *
        PowerSeries.invOfUnit
          (qPochhammer q q (n - k) * qPochhammer q q (k - (s + 1)) *
            qPochhammer q q (k + (s + 1))) 1 =
    (qPochhammer (z * q) q n * qPochhammer w q n) *
      (univAlpha z w q (s + 1) *
        PowerSeries.invOfUnit (qPochhammer q q (n - (s + 1)) * qPochhammer q q (n + (s + 1))) 1) := by
  set r := s + 1
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - r = n - r + 1 by omega]
  have hprod : q * (z * q ^ r) * (w * q ^ s) = q * q ^ (2 * r) := by
    have hex : q ^ r * q ^ s * q = q ^ (2 * r) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc q * (z * q ^ r) * (w * q ^ s) = q * (z * w) * (q ^ r * q ^ s) := by ring
      _ = q * (q ^ r * q ^ s * q) := by rw [hzw]; ring
      _ = q * q ^ (2 * r) := by rw [hex]
  have hreind : ∑ m ∈ Finset.range (n - r + 1),
      (if r + m = 0 then (1 : R⟦X⟧)
       else qPochhammer z q (r + m) * (q - w) * qPochhammer w q (r + m - 1) * q ^ (r + m - 1)) *
      qPochhammer q q (n - (r + m)) *
      PowerSeries.invOfUnit
        (qPochhammer q q (n - (r + m)) * qPochhammer q q (r + m - r) *
          qPochhammer q q (r + m + r)) 1 =
      (qPochhammer z q r * (q - w) * qPochhammer w q s * q ^ s *
        PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1) *
      ∑ m ∈ Finset.range (n - r + 1),
        qPochhammer (z * q ^ r) q m * qPochhammer (w * q ^ s) q m * qPochhammer q q (n - r - m) *
          q ^ m *
          PowerSeries.invOfUnit
            (qPochhammer q q m * qPochhammer q q (n - r - m) *
              qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q m) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne0 : r + m ≠ 0 := by omega
    rw [ite_eq_right hne0]
    have h1 : r + m - 1 = s + m := by omega
    have h2 : n - (r + m) = n - r - m := by omega
    have h3 : r + m - r = m := by omega
    have h4 : r + m + r = 2 * r + m := by omega
    have hpoch_q : qPochhammer q q (2 * r + m) =
        qPochhammer q q (2 * r) * qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q m := by
      rw [qPochhammer_add, hprod]
    have hinv : PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
        PowerSeries.invOfUnit
          (qPochhammer q q m * qPochhammer q q (n - r - m) *
            qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q m) 1 =
        PowerSeries.invOfUnit
          (qPochhammer q q (n - r - m) * qPochhammer q q m * qPochhammer q q (2 * r + m)) 1 := by
      have hcc_prod : (qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q m).constantCoeff = 1 := by
        rw [hprod]
        exact constantCoeff_qPochhammer_eq_one (by simp [hq]) m
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
        (by simp [constantCoeff_qPochhammer_eq_one hq, hcc_prod])]
      congr 1; rw [hpoch_q]; ring
    rw [h1, h2, h3, h4, qPochhammer_add z q r m, qPochhammer_add w q s m, pow_add q s m, ← hinv]
    generalize qPochhammer (z * q ^ r) q m = a2
    generalize qPochhammer (w * q ^ s) q m = b2
    generalize PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 = j1
    generalize PowerSeries.invOfUnit
      (qPochhammer q q m * qPochhammer q q (n - r - m) *
        qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q m) 1 = j2
    ring
  rw [hreind]
  have hpf := qPfaffSaalschutz (u := q) (v := z * q ^ r) (d := w * q ^ s) (q := q)
    (by simp [hq]) (by simp [hw]) hq (n - r)
  rw [hpf]
  have hpoch_q : qPochhammer q q (n + r) =
      qPochhammer q q (2 * r) * qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q (n - r) := by
    have hadd : n + r = 2 * r + (n - r) := by omega
    rw [hadd, qPochhammer_add, hprod]
  have hinv_q : PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1 *
      PowerSeries.invOfUnit
        (qPochhammer q q (n - r) * qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q (n - r)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1 := by
    have hcc_prod : (qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q (n - r)).constantCoeff = 1 := by
      rw [hprod]
      exact constantCoeff_qPochhammer_eq_one (by simp [hq]) (n - r)
    rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
      (by simp [constantCoeff_qPochhammer_eq_one hq, hcc_prod])]
    congr 1; rw [hpoch_q]; ring
  have hpoch_z_n : qPochhammer (z * q) q n =
      qPochhammer (z * q) q r * qPochhammer (q * (z * q ^ r)) q (n - r) := by
    have hadd : n = r + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
    congr 2; ring
  have hpoch_w_n : qPochhammer w q n =
      qPochhammer w q r * qPochhammer (w * q ^ s * q) q (n - r) := by
    have hadd : n = r + (n - r) := by omega
    conv_lhs => rw [hadd, qPochhammer_add]
    congr 2; rw [pow_succ]; ring
  have hpoch_z_r : qPochhammer (z * q) q r * (1 - z) =
      qPochhammer z q r * (1 - z * q ^ r) := by
    conv_rhs => rw [← qPochhammer_succ, qPochhammer_succ']
    ring
  have hpoch_w_r : qPochhammer w q r = qPochhammer w q s * (1 - w * q ^ s) :=
    qPochhammer_succ w q s
  have hcc_fac : ((1 - z * q ^ r) * (1 - w * q ^ s)).constantCoeff = 1 := by
    simp [hq, hw, map_pow]
  have hinv_fac := mul_invOfUnit_of_eq_one hcc_fac
  have hexp : (s + 1) * s / 2 + s = (s + 1) * (s + 2) / 2 - 1 := by
    have h2a : 2 ∣ (s + 1) * s := by simpa [mul_comm] using (Nat.even_mul_succ_self s).two_dvd
    have h2b : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
    have hmul : (s + 1) * (s + 2) = (s + 1) * s + 2 * (s + 1) := by ring
    omega
  dsimp only [unitBaileyAlphaQ, univAlpha]
  have hqpow : q ^ (r * s / 2) * q ^ s = q ^ (r * (s + 2) / 2 - 1) := by
    rw [← pow_add, hexp]
  set I1 := PowerSeries.invOfUnit (qPochhammer q q (2 * r)) 1
  set I2 := PowerSeries.invOfUnit
    (qPochhammer q q (n - r) * qPochhammer (q * (z * q ^ r) * (w * q ^ s)) q (n - r)) 1
  set I3 := PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1
  set Ifac := PowerSeries.invOfUnit ((1 - z * q ^ r) * (1 - w * q ^ s)) 1
  have hI12 : I1 * I2 = I3 := hinv_q
  have hfac1 : (1 - z * q ^ r) * (1 - w * q ^ s) * Ifac = 1 := hinv_fac
  set Pz1 := qPochhammer z q r
  set Pz2 := qPochhammer (z * q) q r
  set Pz3 := qPochhammer (q * (z * q ^ r)) q (n - r)
  set Pw1 := qPochhammer w q s
  set Pw2 := qPochhammer w q r
  set Pw3 := qPochhammer (w * q ^ s * q) q (n - r)
  rw [hpoch_z_n, hpoch_w_n]
  have hstep : Pz1 * (1 - z * q ^ r) * (Pw1 * (1 - w * q ^ s)) = Pz2 * (1 - z) * Pw2 := by
    rw [← hpoch_z_r, ← hpoch_w_r]
  calc (-1 : R⟦X⟧) ^ r * q ^ (r * s / 2) * (1 + q ^ r) *
        (Pz1 * (q - w) * Pw1 * q ^ s * I1 * (Pw3 * Pz3 * I2))
      = ((1 - z * q ^ r) * (1 - w * q ^ s) * Ifac) *
          ((-1 : R⟦X⟧) ^ r * (q ^ (r * s / 2) * q ^ s) * (1 + q ^ r) * (q - w) *
            Pz1 * Pw1 * Pw3 * Pz3 * (I1 * I2)) := by
          rw [hfac1, one_mul]; ring
    _ = (Pz1 * (1 - z * q ^ r) * (Pw1 * (1 - w * q ^ s))) *
          ((-1 : R⟦X⟧) ^ r * q ^ (r * (s + 2) / 2 - 1) * (1 + q ^ r) * (q - w) *
            Ifac * Pw3 * Pz3 * I3) := by
          rw [hqpow, hI12]; ring
    _ = (Pz2 * (1 - z) * Pw2) *
          ((-1 : R⟦X⟧) ^ r * q ^ (r * (s + 2) / 2 - 1) * (1 + q ^ r) * (q - w) *
            Ifac * Pw3 * Pz3 * I3) := by rw [hstep]
    _ = (Pz2 * Pz3 * (Pw2 * Pw3)) *
          ((1 - z) * (q - w) * (-1 : R⟦X⟧) ^ r * q ^ (r * (s + 2) / 2 - 1) * (1 + q ^ r) *
            Ifac * I3) := by ring

/-- **Watson's Universal 1-Parameter Bailey Pair** relative to `(1, q)` for any `z, w, q : R⟦X⟧`
satisfying `z * w = q`, `w.constantCoeff = 0`, `q.constantCoeff = 0`, and `IsBaileyPair 1 q (unitBaileyAlphaQ q) unitBaileyBetaQ`. -/
private theorem universalBaileyPair {z w q : R⟦X⟧}
    (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) (hzw : z * w = q)
    (hunit : IsBaileyPair (1 : R⟦X⟧) q (unitBaileyAlphaQ q) unitBaileyBetaQ) :
    IsBaileyPair (1 : R⟦X⟧) q (univAlpha z w q) (univBeta z w q) := by
  intro n
  have hzq : (z * q).constantCoeff = 0 := by simp [hq]
  have hcc_den : (qPochhammer (z * q) q n * qPochhammer w q n).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hzq, constantCoeff_qPochhammer_eq_one hw]
  have hsub := universalBaileyPair_swap (z := z) (w := w) hq hunit n
  have heval : ∀ r ∈ Finset.range (n + 1),
      unitBaileyAlphaQ q r *
        ∑ k ∈ Finset.Ico r (n + 1),
          (if k = 0 then (1 : R⟦X⟧)
           else qPochhammer z q k * (q - w) * qPochhammer w q (k - 1) * q ^ (k - 1)) *
          qPochhammer q q (n - k) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - k) * qPochhammer q q (k - r) * qPochhammer q q (k + r)) 1 =
      (qPochhammer (z * q) q n * qPochhammer w q n) *
        (univAlpha z w q r * PowerSeries.invOfUnit (qPochhammer q q (n - r) * qPochhammer q q (n + r)) 1) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    cases r with
    | zero =>
      simp only [unitBaileyAlphaQ, univAlpha, one_mul, Nat.sub_zero, add_zero, Nat.Ico_zero_eq_range]
      rw [Finset.sum_range_succ']
      have h0term : (if (0 : ℕ) = 0 then (1 : R⟦X⟧)
          else qPochhammer z q 0 * (q - w) * qPochhammer w q (0 - 1) * q ^ (0 - 1)) *
          qPochhammer q q (n - 0) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - 0) * qPochhammer q q (0 - 0) * qPochhammer q q (0 + 0)) 1 = 1 := by
        simp [mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq n)]
      rw [h0term, add_comm]
      have hsucc : ∑ m ∈ Finset.range n,
          (if m + 1 = 0 then (1 : R⟦X⟧)
           else qPochhammer z q (m + 1) * (q - w) * qPochhammer w q (m + 1 - 1) * q ^ (m + 1 - 1)) *
          qPochhammer q q (n - (m + 1)) *
          PowerSeries.invOfUnit
            (qPochhammer q q (n - (m + 1)) * qPochhammer q q (m + 1) * qPochhammer q q (m + 1)) 1 =
          ∑ m ∈ Finset.range n,
            qPochhammer z q (m + 1) * (q - w) * qPochhammer w q m * q ^ m *
              PowerSeries.invOfUnit (qPochhammer q q (m + 1) ^ 2) 1 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hinv : PowerSeries.invOfUnit
              (qPochhammer q q (n - (m + 1)) * qPochhammer q q (m + 1) * qPochhammer q q (m + 1)) 1 =
            PowerSeries.invOfUnit (qPochhammer q q (n - (m + 1))) 1 *
              PowerSeries.invOfUnit (qPochhammer q q (m + 1) ^ 2) 1 := by
          rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _)
            (by simp [constantCoeff_qPochhammer_eq_one hq])]
          congr 1; ring
        rw [hinv]
        have hc := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hq (n - (m + 1)))
        calc qPochhammer z q (m + 1) * (q - w) * qPochhammer w q m * q ^ m *
              qPochhammer q q (n - (m + 1)) *
              (PowerSeries.invOfUnit (qPochhammer q q (n - (m + 1))) 1 *
                PowerSeries.invOfUnit (qPochhammer q q (m + 1) ^ 2) 1)
            = qPochhammer z q (m + 1) * (q - w) * qPochhammer w q m * q ^ m *
                (qPochhammer q q (n - (m + 1)) * PowerSeries.invOfUnit (qPochhammer q q (n - (m + 1))) 1) *
                PowerSeries.invOfUnit (qPochhammer q q (m + 1) ^ 2) 1 := by ring
          _ = _ := by rw [hc, mul_one]
      rw [hsucc, universal_bailey_r0_kernel hq hzw n, sq]
    | succ s =>
      exact universalBaileyPair_eval_succ hw hq hzw hrle
  rw [Finset.sum_congr rfl heval, ← Finset.mul_sum] at hsub
  have h1 : univBeta z w q n * (qPochhammer (z * q) q n * qPochhammer w q n) = 1 :=
    invOfUnit_mul_of_eq_one hcc_den
  apply (isUnit_of_constantCoeff_eq_one hcc_den).mul_left_cancel
  rw [mul_comm (qPochhammer (z * q) q n * qPochhammer w q n), h1, one_mul]
  simpa [one_mul] using hsub

/-- **Watson's Universal Master Appell–Lerch Identity** (from `bailey_pair_limit` on `universalBaileyPair`):
for any `z, w, q : R⟦X⟧` with `z * w = q`, `w.constantCoeff = 0`, `q.constantCoeff = 0`,
and `hunit : IsBaileyPair 1 q (unitBaileyAlphaQ q) unitBaileyBetaQ`:
$$(q; q)_\infty \sum_{n=0}^{\infty} \frac{q^{n^2}}{(z q; q)_n (w; q)_n}
  = 1 + (1 - z)(q - w) \sum_{r=1}^{\infty} \frac{(-1)^r q^{r(3r+1)/2 - 1} (1 + q^r)}{(1 - z q^r)(1 - w q^{r-1})}.$$ -/
theorem universalMaster {z w q : R⟦X⟧}
    (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) (hzw : z * w = q)
    (hunit : IsBaileyPair (1 : R⟦X⟧) q (unitBaileyAlphaQ q) unitBaileyBetaQ) :
    qPochhammerInf q q *
        psSum (fun n ↦ q ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (z * q) q n * qPochhammer w q n) 1) =
      1 + (1 - z) * (q - w) *
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1) := by
  have hlim := bailey_pair_limit hq (universalBaileyPair hw hq hzw hunit)
  simp only [one_mul, one_pow] at hlim
  have hord_r : ∀ r d, d < r → (q ^ (r * r) * univAlpha z w q r).coeff d = 0 := by
    intro r d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
  have hord_s : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
        (1 + q ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1) *
          q ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
    rw [hre]
    have hlt : d < (s + 1) * (3 * (s + 1) + 1) / 2 - 1 := by
      have h2 : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
        rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
        · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      have hge : 2 * (s + 1) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
      omega
    exact coeff_mul_pow_eq_zero_of_lt hq hlt
  rw [psSum_succ hord_r] at hlim
  simp only [Nat.mul_zero, pow_zero, univAlpha, one_mul, univBeta] at hlim
  rw [hlim, ← psSum_mul_left ((1 - z) * (q - w)) hord_s]
  congr 1
  refine psSum_congr fun s ↦ ?_
  have hexp : (s + 1) * (s + 1) + ((s + 1) * (s + 2) / 2 - 1) =
      (s + 1) * (3 * (s + 1) + 1) / 2 - 1 := by
    have h2a : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
    have h2b : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
      rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have hmul : (s + 1) * (3 * (s + 1) + 1) = 2 * ((s + 1) * (s + 1)) + (s + 1) * (s + 2) := by ring
    have hpos : 2 ≤ (s + 1) * (s + 2) := by nlinarith
    omega
  calc q ^ ((s + 1) * (s + 1)) *
        ((1 - z) * (q - w) * (-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2 - 1) *
          (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1)
      = (1 - z) * (q - w) * (-1 : R⟦X⟧) ^ (s + 1) *
          (q ^ ((s + 1) * (s + 1)) * q ^ ((s + 1) * (s + 2) / 2 - 1)) *
          (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1 := by ring
    _ = _ := by rw [← pow_add, hexp]; ring

/-- **Universal `n → ∞` Limit of `universalBaileyPair`** (giving both Jacobi's Lambert series
for `φ(-q)²` and `ψ(q)²` in one shot):
$$(q; q)_\infty^2 = (z q; q)_\infty (w; q)_\infty \left(1 + (1 - z)(q - w) \sum_{r=1}^{\infty}
  \frac{(-1)^r q^{r(r+1)/2 - 1} (1 + q^r)}{(1 - z q^r)(1 - w q^{r-1})}\right).$$ -/
theorem universalLimit {z w q : R⟦X⟧}
    (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) (hzw : z * w = q)
    (hunit : IsBaileyPair (1 : R⟦X⟧) q (unitBaileyAlphaQ q) unitBaileyBetaQ) :
    qPochhammerInf q q ^ 2 =
      qPochhammerInf (z * q) q * qPochhammerInf w q *
        (1 + (1 - z) * (q - w) *
          psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2 - 1) *
            (1 + q ^ (s + 1)) *
            PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1)) := by
  have hpair := universalBaileyPair hw hq hzw hunit
  have hzq : (z * q).constantCoeff = 0 := by simp [hq]
  have hord_r : ∀ r d, d < r → (univAlpha z w q r).coeff d = 0 := by
    intro r d hd
    cases r with
    | zero => omega
    | succ s =>
      dsimp only [univAlpha]
      have hre : (1 - z) * (q - w) * (-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2 - 1) *
            (1 + q ^ (s + 1)) *
            PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1 =
          ((1 - z) * (q - w) * (-1 : R⟦X⟧) ^ (s + 1) * (1 + q ^ (s + 1)) *
            PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1) *
            q ^ ((s + 1) * (s + 2) / 2 - 1) := by ring
      rw [hre]
      cases s with
      | zero =>
        -- `s = 0`: `r = 1`, `d = 0`. Note `(q - w).constantCoeff = 0`!
        have hd0 : d = 0 := by omega
        subst hd0
        have hqw : (q - w).constantCoeff = 0 := by simp [hq, hw]
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        simp [hqw]
      | succ s' =>
        have hlt : d < (s' + 1 + 1) * (s' + 1 + 2) / 2 - 1 := by
          have heq : (s' + 1 + 1) * (s' + 1 + 2) = (s' + 2) * (s' + 3) := by ring
          rw [heq]
          have hge : 2 * (d + 2) ≤ (s' + 2) * (s' + 3) := by nlinarith
          omega
        exact coeff_mul_pow_eq_zero_of_lt hq hlt
  have hord_s : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2 - 1) * (1 + q ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2 - 1) * (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1) *
          q ^ ((s + 1) * (s + 2) / 2 - 1) := by ring
    rw [hre]
    have hlt : d < (s + 1) * (s + 2) / 2 - 1 := by
      have h2 : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
      cases s with
      | zero => omega
      | succ s' =>
        have heq : (s' + 1 + 1) * (s' + 1 + 2) = (s' + 2) * (s' + 3) := by ring
        rw [heq]
        have hge : 2 * (d + 2) ≤ (s' + 2) * (s' + 3) := by nlinarith
        omega
    exact coeff_mul_pow_eq_zero_of_lt hq hlt
  have hsum_eq : psSum (univAlpha z w q) =
      1 + (1 - z) * (q - w) *
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2 - 1) *
          (1 + q ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - z * q ^ (s + 1)) * (1 - w * q ^ s)) 1) := by
    rw [psSum_succ hord_r, univAlpha, ← psSum_mul_left ((1 - z) * (q - w)) hord_s]
    congr 1
    refine psSum_congr fun s ↦ ?_
    dsimp only [univAlpha]; ring
  rw [← hsum_eq]
  ext d
  set N := 2 * d + 1
  have hN := congrArg (fun f ↦
    (qPochhammerInf q q ^ 2 * (qPochhammerInf (z * q) q * qPochhammerInf w q) * f).coeff d) (hpair N)
  have hLHS : (qPochhammerInf q q ^ 2 * (qPochhammerInf (z * q) q * qPochhammerInf w q) *
      univBeta z w q N).coeff d = (qPochhammerInf q q ^ 2).coeff d := by
    rw [mul_assoc]
    have h1 : ∀ j ≤ d, ((qPochhammerInf (z * q) q * qPochhammerInf w q) * univBeta z w q N).coeff j =
        (1 : R⟦X⟧).coeff j := by
      intro j hj
      have hpeq : ∀ s ≤ j, (qPochhammerInf (z * q) q * qPochhammerInf w q).coeff s =
          (qPochhammer (z * q) q N * qPochhammer w q N).coeff s := fun s hs ↦
        coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
          (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
      rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl), univBeta,
        mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hzq,
          constantCoeff_qPochhammer_eq_one hw])]
    simpa using coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h1
  have hRHS : (qPochhammerInf q q ^ 2 * (qPochhammerInf (z * q) q * qPochhammerInf w q) *
      ∑ r ∈ Finset.range (N + 1),
        univAlpha z w q r *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1).coeff d =
      (qPochhammerInf (z * q) q * qPochhammerInf w q * psSum (univAlpha z w q)).coeff d := by
    rw [Finset.mul_sum, map_sum]
    have htrunc : (qPochhammerInf (z * q) q * qPochhammerInf w q * psSum (univAlpha z w q)).coeff d =
        ∑ r ∈ Finset.range (d + 1),
          (qPochhammerInf (z * q) q * qPochhammerInf w q * univAlpha z w q r).coeff d := by
      rw [← map_sum, ← Finset.mul_sum]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_r (by omega)
    rw [htrunc]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hre : qPochhammerInf q q ^ 2 * (qPochhammerInf (z * q) q * qPochhammerInf w q) *
            (univAlpha z w q r *
              PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1) =
          (qPochhammerInf q q ^ 2 * (qPochhammerInf (z * q) q * qPochhammerInf w q) *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1) *
            univAlpha z w q r := by ring
      rw [hre]
      exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ hord_r r j (by omega)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hre : qPochhammerInf q q ^ 2 * (qPochhammerInf (z * q) q * qPochhammerInf w q) *
            (univAlpha z w q r *
              PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1) =
          (qPochhammerInf q q ^ 2 *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1) *
            (qPochhammerInf (z * q) q * qPochhammerInf w q * univAlpha z w q r) := by ring
      rw [hre]
      have h1 : ∀ j ≤ d, (qPochhammerInf q q ^ 2 *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)) 1).coeff j =
          (1 : R⟦X⟧).coeff j := by
        intro j hj
        have hpeq : ∀ s ≤ j, (qPochhammerInf q q ^ 2).coeff s =
            (qPochhammer q q (N - r) * qPochhammer (1 * q) q (N + r)).coeff s := fun s hs ↦ by
          rw [sq, one_mul]
          exact coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
        rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
          mul_invOfUnit_of_eq_one (by simp [constantCoeff_qPochhammer_eq_one hq])]
      simpa using coeff_mul_eq_of_forall_coeff_eq h1 (fun _ _ ↦ rfl)
  rw [← hLHS, hN, hRHS]

/-- **Euler's Durfee Square Identity** (`z = 1, w = q` specialization of `universalMaster`):
`(q; q)_∞ * ∑_{n ≥ 0} q^{n²} / (q; q)_n² = 1` for `q = X^k` (`k ≠ 0`). -/
theorem euler_durfee_square {k : ℕ} (hk : k ≠ 0) :
    eulerProdPow R k *
        psSum (fun n ↦ ((X : R⟦X⟧) ^ k) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n ^ 2) 1) = 1 := by
  have hqk : ((X : R⟦X⟧) ^ k).constantCoeff = 0 := by simp [map_pow, zero_pow hk]
  have hm := universalMaster (z := (1 : R⟦X⟧)) (w := (X : R⟦X⟧) ^ k) (q := (X : R⟦X⟧) ^ k)
    hqk hqk (one_mul _) (isBaileyPair_unit_expand hk)
  simpa [eulerProdPow, sq] using hm

/-- **Euler's Pentagonal Sum** (from `bailey_pair_limit` on `isBaileyPair_unit_expand`):
`(q; q)_∞ = 1 + ∑_{r ≥ 1} (-1)^r q^{r(3r-1)/2} (1 + q^r)` for `q = X^k` (`k ≠ 0`). -/
theorem eulerProdPow_eq_pentagonal_psSum {k : ℕ} (hk : k ≠ 0) :
    eulerProdPow R k =
      1 + psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) - 1) / 2) *
        (1 + ((X : R⟦X⟧) ^ k) ^ (s + 1))) := by
  have hqk : ((X : R⟦X⟧) ^ k).constantCoeff = 0 := by simp [map_pow, zero_pow hk]
  have hlim := bailey_pair_limit hqk (isBaileyPair_unit_expand (R := R) hk)
  have hLHS : psSum (fun n ↦ ((X : R⟦X⟧) ^ k) ^ (n * n) * unitBaileyBetaQ n) = 1 := by
    ext d
    rw [coeff_psSum, map_sum, Finset.sum_eq_single 0]
    · simp [unitBaileyBetaQ]
    · intro n _ hn0
      cases n with
      | zero => exact absurd rfl hn0
      | succ m => simp [unitBaileyBetaQ]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hnot
  have hord : ∀ r d, d < r → (((X : R⟦X⟧) ^ k) ^ (r * r) * unitBaileyAlphaQ ((X : R⟦X⟧) ^ k) r).coeff d = 0 := by
    intro r d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hqk (by nlinarith)
  simp only [one_mul, one_pow] at hlim
  rw [hLHS, mul_one, psSum_succ hord] at hlim
  simp only [Nat.mul_zero, pow_zero, unitBaileyAlphaQ, one_mul] at hlim
  rw [eulerProdPow, hlim]
  congr 1
  refine psSum_congr fun s ↦ ?_
  have hexp : (s + 1) * (s + 1) + (s + 1) * s / 2 = (s + 1) * (3 * (s + 1) - 1) / 2 := by
    have h2a : 2 ∣ (s + 1) * s := by simpa [mul_comm] using (Nat.even_mul_succ_self s).two_dvd
    have h2b : 2 ∣ (s + 1) * (3 * (s + 1) - 1) := by
      rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * (t + t) - 1), by ring⟩
      · rw [ht, show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]
        exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
    have hmul : (s + 1) * (3 * (s + 1) - 1) = 2 * ((s + 1) * (s + 1)) + (s + 1) * s := by
      have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
      rw [h3]; ring
    omega
  calc ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (s + 1)) *
        ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * s / 2) *
          (1 + ((X : R⟦X⟧) ^ k) ^ (s + 1)))
      = (-1 : R⟦X⟧) ^ (s + 1) *
          (((X : R⟦X⟧) ^ k) ^ ((s + 1) * (s + 1)) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * s / 2)) *
          (1 + ((X : R⟦X⟧) ^ k) ^ (s + 1)) := by ring
    _ = _ := by rw [← pow_add, hexp]

/-- Paired pentagonal sum: `(q; q)_∞ = ∑_{m ≥ 0} (-1)^m q^{m(3m+1)/2} (1 - q^{2m+1})`. -/
theorem eulerProdPow_eq_pentagonal_paired {k : ℕ} (hk : k ≠ 0) :
    eulerProdPow R k =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ k) ^ (m * (3 * m + 1) / 2) *
        (1 - ((X : R⟦X⟧) ^ k) ^ (2 * m + 1))) := by
  have hqk : ((X : R⟦X⟧) ^ k).constantCoeff = 0 := by simp [map_pow, zero_pow hk]
  rw [eulerProdPow_eq_pentagonal_psSum hk]
  have hord1 : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) - 1) / 2)).coeff d = 0 := by
    intro s d hd
    have hlt : d < (s + 1) * (3 * (s + 1) - 1) / 2 := by
      have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
      have hge : 2 * (d + 1) ≤ (s + 1) * (3 * s + 2) := by nlinarith
      rw [h3]; omega
    exact coeff_mul_pow_eq_zero_of_lt hqk hlt
  have hord2 : ∀ m d, d < m →
      ((-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ k) ^ (m * (3 * m + 1) / 2)).coeff d = 0 := by
    intro m d hd
    have hlt : d < m * (3 * m + 1) / 2 := by
      have hge : 2 * (d + 1) ≤ m * (3 * m + 1) := by nlinarith
      omega
    exact coeff_mul_pow_eq_zero_of_lt hqk hlt
  have hsplit : psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) *
        ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) - 1) / 2) *
        (1 + ((X : R⟦X⟧) ^ k) ^ (s + 1))) =
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) - 1) / 2)) +
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) + 1) / 2)) := by
    rw [← psSum_add]
    refine psSum_congr fun s ↦ ?_
    have hexp : (s + 1) * (3 * (s + 1) - 1) / 2 + (s + 1) = (s + 1) * (3 * (s + 1) + 1) / 2 := by
      have h3 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
      have h2a : 2 ∣ (s + 1) * (3 * s + 2) := by
        rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact ⟨t * (3 * s + 2), by ring⟩
        · have : 3 * s + 2 = 2 * (3 * t + 1) := by omega
          rw [this]; exact ⟨(s + 1) * (3 * t + 1), by ring⟩
      have hmul : (s + 1) * (3 * (s + 1) + 1) = (s + 1) * (3 * s + 2) + 2 * (s + 1) := by ring
      rw [h3]; omega
    rw [mul_add, mul_one, mul_assoc, ← pow_add, hexp]
  rw [hsplit]
  have h1add : (1 : R⟦X⟧) +
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) + 1) / 2)) =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ k) ^ (m * (3 * m + 1) / 2)) := by
    rw [psSum_succ hord2]
    simp
  rw [show (1 : R⟦X⟧) +
      (psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) - 1) / 2)) +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) + 1) / 2))) =
      ((1 : R⟦X⟧) +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) + 1) / 2))) +
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ k) ^ ((s + 1) * (3 * (s + 1) - 1) / 2)) by ring,
    h1add, ← psSum_add]
  refine psSum_congr fun m ↦ ?_
  have hexp : (m + 1) * (3 * (m + 1) - 1) / 2 = m * (3 * m + 1) / 2 + (2 * m + 1) := by
    have h3 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    have h2a : 2 ∣ m * (3 * m + 1) := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have hmul : (m + 1) * (3 * m + 2) = m * (3 * m + 1) + 2 * (2 * m + 1) := by ring
    rw [h3]; omega
  rw [hexp, pow_add, pow_succ]
  ring

end UniversalBailey


end LostNotebook.MockTheta.ThirdOrderInternal
