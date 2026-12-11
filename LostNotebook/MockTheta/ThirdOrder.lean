/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch

/-!
# Ramanujan's Third-Order Mock Theta Functions (Last Letter pp. 129–130 & Lost Notebook pp. 15, 17, 31)

This module formally proves all 8 algebraic third-order mock theta identities (`CAS_PASS`) from
Ramanujan's Last Letter to Hardy (pp. 129–130) and the Lost Notebook (pp. 15, 17, 31):

* `LN_p130_mt3_01`: `2 φ(-q) - f(q) = φ_θ(-q) / (-q; q)_∞`
* `LN_p130_mt3_02`: `f(q) + 4 ψ(-q) = φ_θ(-q) / (-q; q)_∞`
* `LN_p031_mt3_01`: `φ(-q) = (1/2) f(q) + (1/2) (q; q²)_∞³ (q²; q²)_∞`
* `LN_p031_mt3_03`: `ν(-q) = q ω(q²) + ψ_θ(q²) / (q²; q⁴)_∞`
* `LN_p130_mt3_03`: `4 χ(q) - f(q) = 3 φ_θ(-q³)² / (q; q)_∞`
* `LN_p015_mt3_01`: `(2/3) ρ(-q) + (1/3) ω(-q) = f_θ(-q³, -q⁹)² / (q²; q²)_∞`
* `LN_p017_mt3_02`: `∑_{n ≥ 0} q^{3n²} / ((-q; q³)_{n+1} (-q²; q³)_n) = 1 - (1/4) f(q³) + (1/4) φ_θ(-q)² / (q³; q³)_∞`
* `LN_p017_mt3_03`: `∑_{n ≥ 0} q^{6n²} / ((q; q⁶)_{n+1} (q⁵; q⁶)_n) = 1/2 + (1/2) q² ω(q³) + (1/2) ψ_θ(q)² / (q⁶; q⁶)_∞`

Every identity is proved both in denominator-free form over any commutative ring `R` and in
explicit division/rational form over any field `K` (with `[CharZero K]` when dividing by `2, 3, 4`).
The proofs rest on two unified algebraic engines built over `LostNotebook.Core.HeineBailey` and
`LostNotebook.Core.AppellLerch`:
1. **Heine-Euler limit + q-binomial swap** (`heine_limit_euler`) yielding `LN_p130_mt3_01`,
   `LN_p130_mt3_02`, `LN_p031_mt3_01`, and `LN_p031_mt3_03`.
2. **Watson's universal 1-parameter Bailey pair** (`universalBaileyPair`, `universalMaster`,
   `universalLimit`) yielding Watson's Appell–Lerch representations for `f, χ, ω, ρ`, the cubic
   and sextic p. 17 series, Euler's Durfee-square identity, and Jacobi's Lambert series for
   `φ_θ(-q)²` and `ψ_θ(q)²`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Part 1: Ring, `expand`, `negSubst`, and `psSum` Helpers -/

section Helpers

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma invOfUnit_eq_inv {K : Type*} [Field K] {u : K⟦X⟧} (hu : u.constantCoeff = 1) :
    PowerSeries.invOfUnit u 1 = u⁻¹ := by
  have h1 : u * PowerSeries.invOfUnit u 1 = 1 := mul_invOfUnit_of_eq_one hu
  have h2 : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by simp [hu])
  exact (isUnit_of_constantCoeff_eq_one hu).mul_left_cancel (h1.trans h2.symm)

private lemma constantCoeff_negSubst' (f : R⟦X⟧) :
    (negSubst R f).constantCoeff = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

private lemma negSubst_invOfUnit_of_eq_one {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    negSubst R (PowerSeries.invOfUnit u 1) = PowerSeries.invOfUnit (negSubst R u) 1 := by
  have hnu : (negSubst R u).constantCoeff = 1 := by rw [constantCoeff_negSubst', hu]
  apply (isUnit_of_constantCoeff_eq_one hnu).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hnu]

private lemma expand_invOfUnit_of_eq_one {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧}
    (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk = PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have hku : (u.expand k hk).constantCoeff = 1 := by rw [PowerSeries.constantCoeff_expand, hu]
  apply (isUnit_of_constantCoeff_eq_one hku).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hku]

private lemma negSubst_psSum {f : ℕ → R⟦X⟧} :
    negSubst R (psSum f) = psSum (fun n ↦ negSubst R (f n)) := by
  ext d
  rw [coeff_negSubst, coeff_psSum, coeff_psSum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_negSubst]

private lemma expand_psSum {k : ℕ} (hk : k ≠ 0) {f : ℕ → R⟦X⟧}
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

private lemma expand_qPochhammer {k : ℕ} (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer, map_prod]

private lemma negSubst_qPochhammer (a q : R⟦X⟧) (n : ℕ) :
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

private lemma expand_eulerProdPow' {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (eulerProdPow R m).expand n hn = eulerProdPow R (m * n) := by
  rw [eulerProdPow_eq_expand R hm, eulerProdPow_eq_expand R (mul_ne_zero hm hn), expand_expand']

private lemma psSum_even_odd {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0) :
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

private lemma psSum_mod_three {f : ℕ → R⟦X⟧} (hf : ∀ n d, d < n → (f n).coeff d = 0) :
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
private structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

@[ext]
private lemma ext {x y : EisensteinInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
private instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
private instance : Add EisensteinInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg EisensteinInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
private instance : Sub EisensteinInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul EisensteinInt :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
private instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance : IntCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

private lemma zero_re : (0 : EisensteinInt).re = 0 := rfl
private lemma zero_im : (0 : EisensteinInt).im = 0 := rfl
private lemma one_re : (1 : EisensteinInt).re = 1 := rfl
private lemma one_im : (1 : EisensteinInt).im = 0 := rfl
private lemma add_re (a b : EisensteinInt) : (a + b).re = a.re + b.re := rfl
private lemma add_im (a b : EisensteinInt) : (a + b).im = a.im + b.im := rfl
private lemma neg_re (a : EisensteinInt) : (-a).re = -a.re := rfl
private lemma neg_im (a : EisensteinInt) : (-a).im = -a.im := rfl
private lemma sub_re (a b : EisensteinInt) : (a - b).re = a.re - b.re := rfl
private lemma sub_im (a b : EisensteinInt) : (a - b).im = a.im - b.im := rfl
private lemma mul_re (a b : EisensteinInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
private lemma mul_im (a b : EisensteinInt) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl
private lemma natCast_re (n : ℕ) : (n : EisensteinInt).re = (n : ℤ) := rfl
private lemma natCast_im (n : ℕ) : (n : EisensteinInt).im = 0 := rfl
private lemma intCast_re (n : ℤ) : (n : EisensteinInt).re = n := rfl
private lemma intCast_im (n : ℤ) : (n : EisensteinInt).im = 0 := rfl

private instance : CommRing EisensteinInt where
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
private def omega : EisensteinInt := ⟨0, 1⟩

private lemma omega_sq : omega ^ 2 = -1 - omega := by
  rw [sq]; ext <;> decide

private lemma omega_cube : omega ^ 3 = 1 := by
  rw [pow_succ, omega_sq]; ext <;> decide

private lemma one_add_omega_add_sq : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq]; ring

/-- Canonical injective ring homomorphism `ℤ →+* ℤ[ω]`. -/
private def ofInt : ℤ →+* EisensteinInt := Int.castRingHom EisensteinInt

private lemma ofInt_injective : Function.Injective ofInt := by
  intro a b h
  exact congrArg EisensteinInt.re h

private lemma map_ofInt_injective : Function.Injective (PowerSeries.map ofInt) := by
  intro f g h
  ext d
  apply ofInt_injective
  have hd := congrArg (PowerSeries.coeff d) h
  simpa [PowerSeries.coeff_map] using hd

end EisensteinInt

end EisensteinIntegers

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
private noncomputable def unitBaileyAlphaQ (q : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => (-1 : R⟦X⟧) ^ (n + 1) * q ^ ((n + 1) * n / 2) * (1 + q ^ (n + 1))

private noncomputable def unitBaileyBetaQ : ℕ → R⟦X⟧
  | 0 => 1
  | _ + 1 => 0

private lemma isBaileyPair_unit_expand {k : ℕ} (hk : k ≠ 0) :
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
private theorem universalMaster {z w q : R⟦X⟧}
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
private theorem universalLimit {z w q : R⟦X⟧}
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
private theorem euler_durfee_square {k : ℕ} (hk : k ≠ 0) :
    eulerProdPow R k *
        psSum (fun n ↦ ((X : R⟦X⟧) ^ k) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n ^ 2) 1) = 1 := by
  have hqk : ((X : R⟦X⟧) ^ k).constantCoeff = 0 := by simp [map_pow, zero_pow hk]
  have hm := universalMaster (z := (1 : R⟦X⟧)) (w := (X : R⟦X⟧) ^ k) (q := (X : R⟦X⟧) ^ k)
    hqk hqk (one_mul _) (isBaileyPair_unit_expand hk)
  simpa [eulerProdPow, sq] using hm

/-- **Euler's Pentagonal Sum** (from `bailey_pair_limit` on `isBaileyPair_unit_expand`):
`(q; q)_∞ = 1 + ∑_{r ≥ 1} (-1)^r q^{r(3r-1)/2} (1 + q^r)` for `q = X^k` (`k ≠ 0`). -/
private theorem eulerProdPow_eq_pentagonal_psSum {k : ℕ} (hk : k ≠ 0) :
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
private theorem eulerProdPow_eq_pentagonal_paired {k : ℕ} (hk : k ≠ 0) :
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
              _ = _ := by ring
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
    _ = _ := by ring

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

/-! ### Part 7: Generalized Fine Transformation, Jacobi Lambert Series, and Watson's Appell–Lerch Formulas -/

section WatsonAppellLerch

variable {R : Type*} [CommRing R]

/-- **Generalized Fine Transformation (`a = 0`, division-free in `q`)**:
for any `B, C, q, t : R⟦X⟧` with `B.constantCoeff = 0`, `q.constantCoeff = 0`,
`t.constantCoeff = 0`, and `B * t = C * q`:
$$\sum_{n=0}^{\infty} \frac{t^n}{(B; q)_n}
  = \sum_{n=0}^{\infty} \frac{C^n q^{n^2}}{(B; q)_n (t; q)_{n+1}}.$$ -/
private theorem fine_transform_zero_mul {B C q t : R⟦X⟧}
    (hB : B.constantCoeff = 0) (hq : q.constantCoeff = 0)
    (ht : t.constantCoeff = 0) (hBC : B * t = C * q) :
    psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer B q n) 1 * t ^ n) =
      psSum (fun n ↦ C ^ n * q ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer B q n * qPochhammer t q (n + 1)) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ → R⟦X⟧ := fun b u ↦
    psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer b q n) 1 * u ^ n)
  have hfe : ∀ b c u : R⟦X⟧, b.constantCoeff = 0 → u.constantCoeff = 0 → b * u = c * q →
      (1 - u) * L b u = 1 + c * q * PowerSeries.invOfUnit (1 - b) 1 * L (b * q) (u * q) := by
    intro b c u hb hu hbc
    have hbq : (b * q).constantCoeff = 0 := by simp [hb]
    have huq : (u * q).constantCoeff = 0 := by simp [hu]
    have h1b : (1 - b).constantCoeff = 1 := by simp [hb]
    have hord_u : ∀ n d, d < n → (PowerSeries.invOfUnit (qPochhammer b q n) 1 * u ^ n).coeff d = 0 :=
      fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hu hd
    have hord_uq : ∀ n d, d < n →
        (PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 * (u * q) ^ n).coeff d = 0 :=
      fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt huq hd
    have hLHS : (1 - u) * L b u =
        1 + psSum (fun m ↦ PowerSeries.invOfUnit (qPochhammer b q (m + 1)) 1 * u ^ (m + 1) -
          u * (PowerSeries.invOfUnit (qPochhammer b q m) 1 * u ^ m)) := by
      rw [sub_mul, one_mul]
      dsimp only [L]
      conv_lhs =>
        arg 1
        rw [psSum_succ hord_u]
      rw [qPochhammer_zero, invOfUnit_one_eq_one, pow_zero, one_mul,
        ← psSum_mul_left u hord_u, add_sub_assoc, ← psSum_sub]
    rw [hLHS]
    congr 1
    dsimp only [L]
    rw [← psSum_mul_left _ hord_uq]
    refine psSum_congr fun m ↦ ?_
    have hu_p : IsUnit (qPochhammer b q (m + 1)) :=
      isUnit_of_constantCoeff_eq_one (constantCoeff_qPochhammer_eq_one hb (m + 1))
    apply hu_p.mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hb (m + 1))
    have hi0 := invOfUnit_mul_of_eq_one (constantCoeff_qPochhammer_eq_one (q := q) hb m)
    have hinv_split : PowerSeries.invOfUnit (1 - b) 1 *
        PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 =
        PowerSeries.invOfUnit (qPochhammer b q (m + 1)) 1 := by
      rw [invOfUnit_mul_invOfUnit h1b (constantCoeff_qPochhammer_eq_one hbq m), ← qPochhammer_succ']
    calc (PowerSeries.invOfUnit (qPochhammer b q (m + 1)) 1 * u ^ (m + 1) -
          u * (PowerSeries.invOfUnit (qPochhammer b q m) 1 * u ^ m)) * qPochhammer b q (m + 1)
        = (PowerSeries.invOfUnit (qPochhammer b q (m + 1)) 1 * qPochhammer b q (m + 1)) * u ^ (m + 1) -
          (PowerSeries.invOfUnit (qPochhammer b q m) 1 * qPochhammer b q m) *
            (1 - b * q ^ m) * u ^ (m + 1) := by
          rw [sub_mul, qPochhammer_succ b q m, pow_succ']; ring
      _ = (b * u) * (u * q) ^ m := by
          rw [hi1, hi0, one_mul, one_mul, pow_succ', mul_pow]; ring
      _ = (c * q) * (u * q) ^ m *
            (PowerSeries.invOfUnit (qPochhammer b q (m + 1)) 1 * qPochhammer b q (m + 1)) := by
          rw [hbc, hi1, mul_one]
      _ = _ := by rw [← hinv_split]; ring
  have hiter : ∀ N : ℕ, ∀ b c u : R⟦X⟧, b.constantCoeff = 0 → u.constantCoeff = 0 → b * u = c * q →
      L b u =
        (∑ n ∈ Finset.range N,
          c ^ n * q ^ (n * n) * PowerSeries.invOfUnit (qPochhammer b q n * qPochhammer u q (n + 1)) 1) +
        c ^ N * q ^ (N * N) * PowerSeries.invOfUnit (qPochhammer b q N * qPochhammer u q N) 1 *
          L (b * q ^ N) (u * q ^ N) := by
    intro N
    induction N with
    | zero =>
      intro b c u _ _ _
      simp [invOfUnit_one_eq_one]
    | succ N ih =>
      intro b c u hb hu hbc
      have h1u : (1 - u).constantCoeff = 1 := by simp [hu]
      have h1b : (1 - b).constantCoeff = 1 := by simp [hb]
      have hbq : (b * q).constantCoeff = 0 := by simp [hb]
      have huq : (u * q).constantCoeff = 0 := by simp [hu]
      have hbc' : (b * q) * (u * q) = (c * q ^ 2) * q := by
        calc (b * q) * (u * q) = (b * u) * q ^ 2 := by ring
          _ = (c * q) * q ^ 2 := by rw [hbc]
          _ = (c * q ^ 2) * q := by ring
      have hstep : L b u =
          PowerSeries.invOfUnit (1 - u) 1 +
            c * q * PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 * L (b * q) (u * q) := by
        apply (isUnit_of_constantCoeff_eq_one h1u).mul_left_cancel
        rw [hfe b c u hb hu hbc, mul_add, mul_invOfUnit_of_eq_one h1u,
          ← invOfUnit_mul_invOfUnit h1b h1u]
        have hi := mul_invOfUnit_of_eq_one h1u
        calc 1 + c * q * PowerSeries.invOfUnit (1 - b) 1 * L (b * q) (u * q)
            = 1 + ((1 - u) * PowerSeries.invOfUnit (1 - u) 1) *
                (c * q * PowerSeries.invOfUnit (1 - b) 1 * L (b * q) (u * q)) := by
                rw [hi, one_mul]
          _ = _ := by ring
      rw [hstep, ih (b * q) (c * q ^ 2) (u * q) hbq huq hbc', mul_add, Finset.sum_range_succ']
      have h0 : c ^ 0 * q ^ (0 * 0) *
          PowerSeries.invOfUnit (qPochhammer b q 0 * qPochhammer u q (0 + 1)) 1 =
          PowerSeries.invOfUnit (1 - u) 1 := by simp
      have hsum : c * q * PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
          ∑ n ∈ Finset.range N,
            (c * q ^ 2) ^ n * q ^ (n * n) *
              PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer (u * q) q (n + 1)) 1 =
          ∑ n ∈ Finset.range N,
            c ^ (n + 1) * q ^ ((n + 1) * (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer b q (n + 1) * qPochhammer u q (n + 2)) 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hinv : PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
            PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer (u * q) q (n + 1)) 1 =
            PowerSeries.invOfUnit (qPochhammer b q (n + 1) * qPochhammer u q (n + 2)) 1 := by
          rw [invOfUnit_mul_invOfUnit (by simp [hb, hu])
            (by simp [constantCoeff_qPochhammer_eq_one hbq, constantCoeff_qPochhammer_eq_one huq])]
          congr 1; rw [qPochhammer_succ' b q n, qPochhammer_succ' u q (n + 1)]; ring
        have hqpow : q * ((q ^ 2) ^ n * q ^ (n * n)) = q ^ ((n + 1) * (n + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
        rw [mul_pow]
        calc c * q * PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
              (c ^ n * (q ^ 2) ^ n * q ^ (n * n) *
                PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer (u * q) q (n + 1)) 1)
            = (c * c ^ n) * (q * ((q ^ 2) ^ n * q ^ (n * n))) *
                (PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
                  PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer (u * q) q (n + 1)) 1) := by
                ring
          _ = _ := by rw [← pow_succ', hqpow, hinv]
      have hrem : c * q * PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
          ((c * q ^ 2) ^ N * q ^ (N * N) *
            PowerSeries.invOfUnit (qPochhammer (b * q) q N * qPochhammer (u * q) q N) 1 *
            L (b * q * q ^ N) (u * q * q ^ N)) =
          c ^ (N + 1) * q ^ ((N + 1) * (N + 1)) *
            PowerSeries.invOfUnit (qPochhammer b q (N + 1) * qPochhammer u q (N + 1)) 1 *
            L (b * q ^ (N + 1)) (u * q ^ (N + 1)) := by
        have hinv : PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
            PowerSeries.invOfUnit (qPochhammer (b * q) q N * qPochhammer (u * q) q N) 1 =
            PowerSeries.invOfUnit (qPochhammer b q (N + 1) * qPochhammer u q (N + 1)) 1 := by
          rw [invOfUnit_mul_invOfUnit (by simp [hb, hu])
            (by simp [constantCoeff_qPochhammer_eq_one hbq, constantCoeff_qPochhammer_eq_one huq])]
          congr 1; rw [qPochhammer_succ' b q N, qPochhammer_succ' u q N]; ring
        have hqpow : q * ((q ^ 2) ^ N * q ^ (N * N)) = q ^ ((N + 1) * (N + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; ring
        have hbN : b * q * q ^ N = b * q ^ (N + 1) := by rw [pow_succ']; ring
        have huN : u * q * q ^ N = u * q ^ (N + 1) := by rw [pow_succ']; ring
        rw [hbN, huN, mul_pow]
        calc c * q * PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
              (c ^ N * (q ^ 2) ^ N * q ^ (N * N) *
                PowerSeries.invOfUnit (qPochhammer (b * q) q N * qPochhammer (u * q) q N) 1 *
                L (b * q ^ (N + 1)) (u * q ^ (N + 1)))
            = (c * c ^ N) * (q * ((q ^ 2) ^ N * q ^ (N * N))) *
                (PowerSeries.invOfUnit ((1 - b) * (1 - u)) 1 *
                  PowerSeries.invOfUnit (qPochhammer (b * q) q N * qPochhammer (u * q) q N) 1) *
                L (b * q ^ (N + 1)) (u * q ^ (N + 1)) := by ring
          _ = _ := by rw [← pow_succ', hqpow, hinv]
      rw [h0, hsum, hrem]; ring
  change L B t = _
  ext d
  rw [hiter (d + 1) B C t hB ht hBC, map_add, coeff_psSum]
  have hrem0 : (C ^ (d + 1) * q ^ ((d + 1) * (d + 1)) *
      PowerSeries.invOfUnit (qPochhammer B q (d + 1) * qPochhammer t q (d + 1)) 1 *
      L (B * q ^ (d + 1)) (t * q ^ (d + 1))).coeff d = 0 := by
    have hre : C ^ (d + 1) * q ^ ((d + 1) * (d + 1)) *
          PowerSeries.invOfUnit (qPochhammer B q (d + 1) * qPochhammer t q (d + 1)) 1 *
          L (B * q ^ (d + 1)) (t * q ^ (d + 1)) =
        (C ^ (d + 1) * PowerSeries.invOfUnit (qPochhammer B q (d + 1) * qPochhammer t q (d + 1)) 1 *
          L (B * q ^ (d + 1)) (t * q ^ (d + 1))) * q ^ ((d + 1) * (d + 1)) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
  rw [hrem0, add_zero]

/-- **Jacobi's Lambert Series for `φ(-q)²`** (via `universalLimit` at `z = -1, w = -X, q = X`):
`φ_θ(-q)² = 1 + 4 ∑_{n ≥ 1} (-1)^n q^{n(n+1)/2} / (1 + q^n)`. -/
theorem lambert_phi_neg_sq (R : Type*) [CommRing R] :
    negSubst R (ramanujanPhi R) ^ 2 =
      1 + 4 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) := by
  have hlim := universalLimit (R := R) (z := (-1 : R⟦X⟧)) (w := (-X : R⟦X⟧)) (q := (X : R⟦X⟧))
    (by simp) PowerSeries.constantCoeff_X (by ring)
    (by simpa [pow_one] using isBaileyPair_unit_expand (R := R) (k := 1) one_ne_zero)
  have hord : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2 - 1) *
        (1 + (X : R⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) *
          (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2 - 1) *
          (1 + (X : R⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) *
            (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + (X : R⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) *
            (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s)) 1) *
          (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2 - 1) := by ring
    rw [hre]
    have hlt : d < (s + 1) * (s + 2) / 2 - 1 := by
      cases s with
      | zero => omega
      | succ s' =>
        have heq : (s' + 1 + 1) * (s' + 1 + 2) = (s' + 2) * (s' + 3) := by ring
        rw [heq]
        have hge : 2 * (d + 2) ≤ (s' + 2) * (s' + 3) := by nlinarith
        omega
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
  have hord2 : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) *
          (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) := by ring
    rw [hre]
    have hlt : d < (s + 1) * (s + 2) / 2 := by
      have hge : 2 * (d + 1) ≤ (s + 1) * (s + 2) := by nlinarith
      omega
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hlt
  have hsum : (1 - (-1 : R⟦X⟧)) * ((X : R⟦X⟧) - (-X : R⟦X⟧)) *
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2 - 1) *
        (1 + (X : R⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) *
          (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s)) 1) =
      4 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) := by
    rw [← psSum_mul_left _ hord, ← psSum_mul_left (4 : R⟦X⟧) hord2]
    refine psSum_congr fun s ↦ ?_
    have h1 : (1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) = 1 + X ^ (s + 1) := by ring
    have h2 : (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s) = 1 + X ^ (s + 1) := by
      rw [neg_mul, sub_neg_eq_add, ← pow_succ']
    have hcc : (1 + (X : R⟦X⟧) ^ (s + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero s)]
    have hinv := mul_invOfUnit_of_eq_one hcc
    have hexp : (s + 1) * (s + 2) / 2 - 1 + 1 = (s + 1) * (s + 2) / 2 := by
      have hge : 2 ≤ (s + 1) * (s + 2) := by nlinarith
      omega
    rw [h1, h2, ← invOfUnit_mul_invOfUnit hcc hcc]
    calc (1 - (-1 : R⟦X⟧)) * ((X : R⟦X⟧) - (-X : R⟦X⟧)) *
          ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2 - 1) *
            (1 + (X : R⟦X⟧) ^ (s + 1)) *
            (PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1 *
              PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1))
        = 4 * ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ ((s + 1) * (s + 2) / 2 - 1) * X) *
            ((1 + (X : R⟦X⟧) ^ (s + 1)) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) *
            PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) := by ring
      _ = _ := by rw [← pow_succ, hexp, hinv, mul_one]
  rw [neg_one_mul, hsum] at hlim
  have hmul := congrArg (qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * ·) hlim
  have hLHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * qPochhammerInf (X : R⟦X⟧) X ^ 2 =
      negSubst R (ramanujanPhi R) ^ 2 := by
    rw [negSubst_ramanujanPhi_eq_prod]; change _ = (qPochhammerInf (X : R⟦X⟧) X * _) ^ 2; ring
  have hRHS : qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 *
      (qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X) = 1 := by
    calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 *
          (qPochhammerInf (-X : R⟦X⟧) X * qPochhammerInf (-X : R⟦X⟧) X)
        = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) X) ^ 2 := by ring
      _ = 1 := by rw [euler_odd_distinct, one_pow]
  rw [hLHS, ← mul_assoc, hRHS, one_mul] at hmul
  exact hmul

/-- **Jacobi's Lambert Series for `ψ(q)²`** (via `universalLimit` at `z = X, w = X, q = X²`):
`ψ_θ(q)² = ∑_{m ≥ 0} (-1)^m q^{m(m+1)} (1 + q^{2m+1}) / (1 - q^{2m+1})`. -/
theorem lambert_psi_sq (R : Type*) [CommRing R] :
    ramanujanPsi R ^ 2 =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) * (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hlim := universalLimit (R := R) (z := (X : R⟦X⟧)) (w := (X : R⟦X⟧)) (q := ((X : R⟦X⟧) ^ 2))
    PowerSeries.constantCoeff_X hq2 (sq _).symm (isBaileyPair_unit_expand (R := R) (k := 2) (by decide))
  have hsh : qPochhammerInf (X : R⟦X⟧) (X ^ 2) =
      (1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) :=
    qPochhammerInf_shift hq2
  -- Cancel `(X; X^2)_∞^2` using `ramanujanPsi_mul_qPochhammerInf`
  have hcancel : (1 - (X : R⟦X⟧)) * ramanujanPsi R ^ 2 =
      1 + (1 - (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2 - X) *
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (s + 2) / 2 - 1) *
          (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1) := by
    apply (isUnit_qPochhammerInf PowerSeries.constantCoeff_X (q := (X : R⟦X⟧) ^ 2)).pow 2 |>.mul_left_cancel
    have hL : qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * ((1 - (X : R⟦X⟧)) * ramanujanPsi R ^ 2) =
        (1 - (X : R⟦X⟧)) * eulerProdPow R 2 ^ 2 := by
      calc qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * ((1 - (X : R⟦X⟧)) * ramanujanPsi R ^ 2)
          = (1 - (X : R⟦X⟧)) * (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R) ^ 2 := by ring
        _ = (1 - (X : R⟦X⟧)) * eulerProdPow R 2 ^ 2 := by rw [ramanujanPsi_mul_qPochhammerInf]
    rw [hL, eulerProdPow, hlim]
    set S : R⟦X⟧ := 1 + (1 - (X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 2 - X) *
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (s + 2) / 2 - 1) *
        (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1)
    calc (1 - (X : R⟦X⟧)) * (qPochhammerInf ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) *
          qPochhammerInf (X : R⟦X⟧) (X ^ 2) * S)
        = ((1 - (X : R⟦X⟧)) * qPochhammerInf ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2)) *
            qPochhammerInf (X : R⟦X⟧) (X ^ 2) * S := by ring
      _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) ^ 2 * S := by rw [← hsh]; ring
  -- Divide by `(1 - X)` and apply the partial fraction identity
  have hpf : ∀ s : ℕ, ((X : R⟦X⟧) ^ 2 - X) * (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
      PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
        (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1 =
      (X : R⟦X⟧) ^ 2 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1 -
        X * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1 := by
    intro s
    have h1 : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1) = X ^ (2 * s + 3) := by
      rw [← pow_mul, ← pow_succ']; rfl
    have h2 : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s = X ^ (2 * s + 1) := by
      rw [← pow_mul, ← pow_succ']
    have h3 : ((X : R⟦X⟧) ^ 2) ^ (s + 1) = X ^ (2 * s + 2) := by rw [← pow_mul]; rfl
    have hcc1 : (1 - (X : R⟦X⟧) ^ (2 * s + 3)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * s + 3 ≠ 0)]
    have hcc2 : (1 - (X : R⟦X⟧) ^ (2 * s + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * s + 1 ≠ 0)]
    rw [h1, h2, h3, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    apply ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2)).mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one hcc1
    have hi2 := invOfUnit_mul_of_eq_one hcc2
    have hx1 : (X : R⟦X⟧) ^ 2 * X ^ (2 * s + 1) = X ^ (2 * s + 3) := by rw [← pow_add]; congr 1; ring
    have hx2 : (X : R⟦X⟧) * X ^ (2 * s + 3) = X ^ 2 * X ^ (2 * s + 2) := by
      rw [← pow_succ', ← pow_add]; congr 1; ring
    have hx3 : (X : R⟦X⟧) * X ^ (2 * s + 2) = X ^ (2 * s + 3) := by rw [← pow_succ']
    calc ((X : R⟦X⟧) ^ 2 - X) * (1 + X ^ (2 * s + 2)) *
          (PowerSeries.invOfUnit (1 - X ^ (2 * s + 3)) 1 * PowerSeries.invOfUnit (1 - X ^ (2 * s + 1)) 1) *
          ((1 - X ^ (2 * s + 3)) * (1 - X ^ (2 * s + 1)))
        = ((X : R⟦X⟧) ^ 2 - X) * (1 + X ^ (2 * s + 2)) *
            ((PowerSeries.invOfUnit (1 - X ^ (2 * s + 3)) 1 * (1 - X ^ (2 * s + 3))) *
              (PowerSeries.invOfUnit (1 - X ^ (2 * s + 1)) 1 * (1 - X ^ (2 * s + 1)))) := by ring
      _ = (X : R⟦X⟧) ^ 2 * (1 - X ^ (2 * s + 1)) - X * (1 - X ^ (2 * s + 3)) := by
            rw [hi1, hi2, mul_one, mul_one]; linear_combination -hx1 + hx2 - hx3
      _ = (X : R⟦X⟧) ^ 2 * (PowerSeries.invOfUnit (1 - X ^ (2 * s + 3)) 1 * (1 - X ^ (2 * s + 3))) *
            (1 - X ^ (2 * s + 1)) -
          X * (PowerSeries.invOfUnit (1 - X ^ (2 * s + 1)) 1 * (1 - X ^ (2 * s + 1))) *
            (1 - X ^ (2 * s + 3)) := by rw [hi1, hi2]; ring
      _ = _ := by ring
  have hord_s : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (s + 2) / 2 - 1) *
        (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (s + 2) / 2 - 1) *
          (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1) *
          ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (s + 2) / 2 - 1) := by ring
    rw [hre]
    have hlt : d < (s + 1) * (s + 2) / 2 - 1 := by
      cases s with
      | zero => omega
      | succ s' =>
        have heq : (s' + 1 + 1) * (s' + 1 + 2) = (s' + 2) * (s' + 3) := by ring
        rw [heq]
        have hge : 2 * (d + 2) ≤ (s' + 2) * (s' + 3) := by nlinarith
        omega
    exact coeff_mul_pow_eq_zero_of_lt hq2 hlt
  have hdiv : ramanujanPsi R ^ 2 =
      PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1 -
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) - 1) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1) := by
    apply (isUnit_of_constantCoeff_eq_one h1X).mul_left_cancel
    rw [hcancel, mul_add, mul_invOfUnit_of_eq_one h1X]
    congr 1
    rw [mul_assoc, ← psSum_mul_left ((X : R⟦X⟧) ^ 2 - X) hord_s]
    congr 1
    refine psSum_congr fun s ↦ ?_
    have h2 : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
    have hge : 2 ≤ (s + 1) * (s + 2) := by nlinarith
    have hex1 : 2 * ((s + 1) * (s + 2) / 2 - 1) + 2 = (s + 1) * (s + 2) := by omega
    have hex2 : 2 * ((s + 1) * (s + 2) / 2 - 1) + 1 = (s + 1) * (s + 2) - 1 := by omega
    calc ((X : R⟦X⟧) ^ 2 - X) *
          ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (s + 2) / 2 - 1) *
            (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
            PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
              (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1)
        = (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (2 * ((s + 1) * (s + 2) / 2 - 1)) *
            (((X : R⟦X⟧) ^ 2 - X) * (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
              PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
                (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1) := by rw [← pow_mul]; ring
      _ = (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (2 * ((s + 1) * (s + 2) / 2 - 1)) * X ^ 2) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1 -
          (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (2 * ((s + 1) * (s + 2) / 2 - 1)) * X) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1 := by rw [hpf s]; ring
      _ = _ := by rw [← pow_add, hex1, ← pow_succ, hex2]
  have hordA : ∀ m d, d < m →
      ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1 =
        ((-1 : R⟦X⟧) ^ m * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) *
          (X : R⟦X⟧) ^ (m * (m + 1)) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [hdiv, psSum_sub, show PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
      (psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1) -
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) - 1) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1)) =
      (PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1)) -
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2) - 1) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1) by ring]
  have hshiftA : PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
      psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (s + 2)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1) =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) := by
    rw [psSum_succ hordA]
    simp only [pow_zero, Nat.zero_mul, one_mul, Nat.mul_zero, zero_add, pow_one]
    rfl
  rw [hshiftA, ← psSum_sub]
  refine psSum_congr fun m ↦ ?_
  have hex : (m + 1) * (m + 2) - 1 = m * (m + 1) + (2 * m + 1) := by
    have : (m + 1) * (m + 2) = m * (m + 1) + (2 * m + 1) + 1 := by ring
    omega
  rw [hex, pow_add, pow_succ]
  ring

/-- **Watson's Appell–Lerch Representation of `f(q)`** (over any `CommRing R`):
`(q; q)_∞ * f(q) = 1 + 4 ∑_{n ≥ 1} (-1)^n q^{n(3n+1)/2} / (1 + q^n)`. -/
theorem watson_f3 (R : Type*) [CommRing R] :
    eulerProd R * f3 R =
      1 + 4 * psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) := by
  have hm := universalMaster (R := R) (z := (-1 : R⟦X⟧)) (w := (-X : R⟦X⟧)) (q := (X : R⟦X⟧))
    (by simp) PowerSeries.constantCoeff_X (by ring)
    (by simpa [pow_one] using isBaileyPair_unit_expand (R := R) (k := 1) one_ne_zero)
  have hLHS : psSum (fun n ↦ (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit (qPochhammer ((-1 : R⟦X⟧) * X) X n * qPochhammer (-X : R⟦X⟧) X n) 1) =
      f3 R := by
    rw [f3]; refine psSum_congr fun n ↦ ?_; rw [neg_one_mul, sq]
  rw [hLHS] at hm
  rw [eulerProd, hm]
  congr 1
  have hord1 : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
        (1 + (X : R⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) *
          (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + (X : R⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) *
            (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + (X : R⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) *
            (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s)) 1) *
          (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
    rw [hre]
    have hge : 2 * (d + 2) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  have hord2 : ∀ s d, d < s →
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
  rw [← psSum_mul_left _ hord1, ← psSum_mul_left (4 : R⟦X⟧) hord2]
  refine psSum_congr fun s ↦ ?_
  have h1 : (1 - (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (s + 1)) = 1 + X ^ (s + 1) := by ring
  have h2 : (1 - (-X : R⟦X⟧) * (X : R⟦X⟧) ^ s) = 1 + X ^ (s + 1) := by
    rw [neg_mul, sub_neg_eq_add, ← pow_succ']
  have hcc : (1 + (X : R⟦X⟧) ^ (s + 1)).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.succ_ne_zero s)]
  have hinv := mul_invOfUnit_of_eq_one hcc
  have hexp : (s + 1) * (3 * (s + 1) + 1) / 2 - 1 + 1 = (s + 1) * (3 * (s + 1) + 1) / 2 := by
    have hge : 2 ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    omega
  rw [h1, h2, ← invOfUnit_mul_invOfUnit hcc hcc]
  calc (1 - (-1 : R⟦X⟧)) * ((X : R⟦X⟧) - (-X : R⟦X⟧)) *
        ((-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + (X : R⟦X⟧) ^ (s + 1)) *
          (PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1 *
            PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1))
      = 4 * ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) * X) *
          ((1 + (X : R⟦X⟧) ^ (s + 1)) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) *
          PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (s + 1)) 1) := by ring
    _ = _ := by rw [← pow_succ, hexp, hinv, mul_one]

/-- **Watson's Appell–Lerch Representation of `χ(q)`** (proved via `universalMaster` over `ℤ[ω]`):
`(q; q)_∞ * χ(q) = 1 + ∑_{n ≥ 1} (-1)^n q^{n(3n+1)/2} (1 + q^n) / (1 - q^n + q^{2n})`. -/
theorem watson_chi3 (R : Type*) [CommRing R] :
    eulerProd R * chi3 R =
      1 + psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
        (1 + (X : R⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (s + 1) + (X : R⟦X⟧) ^ (2 * (s + 1))) 1) := by
  suffices hZ : eulerProd ℤ * chi3 ℤ =
      1 + psSum (fun s ↦ (-1 : ℤ⟦X⟧) ^ (s + 1) * (X : ℤ⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2) *
        (1 + (X : ℤ⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit (1 - (X : ℤ⟦X⟧) ^ (s + 1) + (X : ℤ⟦X⟧) ^ (2 * (s + 1))) 1) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    rw [map_mul, map_eulerProd, map_chi3, map_add, map_one, map_psSum] at h
    rw [h]
    congr 1
    refine psSum_congr fun s ↦ ?_
    have hcc : (1 - (X : ℤ⟦X⟧) ^ (s + 1) + (X : ℤ⟦X⟧) ^ (2 * (s + 1))).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero s), zero_pow (by omega : 2 * (s + 1) ≠ 0)]
    simp [map_invOfUnit_of_eq_one _ hcc]
  apply EisensteinInt.map_ofInt_injective
  let ω : EisensteinInt⟦X⟧ := PowerSeries.C EisensteinInt.omega
  have hω2 : ω ^ 2 = -1 - ω := by
    rw [← map_pow, EisensteinInt.omega_sq, map_sub, map_neg, map_one]
  have hω3 : ω ^ 3 = 1 := by
    rw [← map_pow, EisensteinInt.omega_cube, map_one]
  have hzw : (-ω) * (-(ω ^ 2) * (X : EisensteinInt⟦X⟧)) = X := by
    calc (-ω) * (-(ω ^ 2) * (X : EisensteinInt⟦X⟧)) = ω ^ 3 * X := by ring
      _ = X := by rw [hω3, one_mul]
  have hm := universalMaster (z := -ω) (w := -(ω ^ 2) * (X : EisensteinInt⟦X⟧))
    (q := (X : EisensteinInt⟦X⟧)) (by simp) PowerSeries.constantCoeff_X hzw
    (by simpa [pow_one] using isBaileyPair_unit_expand (R := EisensteinInt) (k := 1) one_ne_zero)
  have hcycl : ∀ (y : EisensteinInt⟦X⟧), (1 + ω * y) * (1 + ω ^ 2 * y) = 1 - y + y ^ 2 := by
    intro y
    have hsum : ω + ω ^ 2 = -1 := by rw [hω2]; ring
    calc (1 + ω * y) * (1 + ω ^ 2 * y) = 1 + (ω + ω ^ 2) * y + ω ^ 3 * y ^ 2 := by ring
      _ = 1 - y + y ^ 2 := by rw [hsum, hω3]; ring
  have hLHS : psSum (fun n ↦ (X : EisensteinInt⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit
        (qPochhammer (-ω * (X : EisensteinInt⟦X⟧)) X n *
          qPochhammer (-(ω ^ 2) * (X : EisensteinInt⟦X⟧)) X n) 1) = chi3 EisensteinInt := by
    rw [chi3_eq_cyclotomic_sum]
    refine psSum_congr fun n ↦ ?_
    congr 2
    unfold qPochhammer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hx1 : (X : EisensteinInt⟦X⟧) * X ^ k = X ^ (k + 1) := (pow_succ' _ _).symm
    have hx2 : ((X : EisensteinInt⟦X⟧) ^ (k + 1)) ^ 2 = X ^ (2 * (k + 1)) := by
      rw [← pow_mul, mul_comm]
    calc (1 - -ω * X * X ^ k) * (1 - -(ω ^ 2) * X * X ^ k)
        = (1 + ω * X ^ (k + 1)) * (1 + ω ^ 2 * X ^ (k + 1)) := by rw [← hx1]; ring
      _ = 1 - X ^ (k + 1) + (X ^ (k + 1)) ^ 2 := hcycl _
      _ = 1 - X ^ (k + 1) + X ^ (2 * (k + 1)) := by rw [hx2]
  have hpref : (1 - -ω) * ((X : EisensteinInt⟦X⟧) - -(ω ^ 2) * X) = X := by
    have h1 := hcycl (1 : EisensteinInt⟦X⟧)
    calc (1 - -ω) * ((X : EisensteinInt⟦X⟧) - -(ω ^ 2) * X)
        = ((1 + ω * 1) * (1 + ω ^ 2 * 1)) * X := by ring
      _ = X := by rw [h1]; ring
  have hord_s : ∀ s d, d < s →
      ((-1 : EisensteinInt⟦X⟧) ^ (s + 1) * (X : EisensteinInt⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
        (1 + (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - -ω * (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
          (1 - -(ω ^ 2) * (X : EisensteinInt⟦X⟧) * (X : EisensteinInt⟦X⟧) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : EisensteinInt⟦X⟧) ^ (s + 1) *
          (X : EisensteinInt⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - -ω * (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
            (1 - -(ω ^ 2) * (X : EisensteinInt⟦X⟧) * (X : EisensteinInt⟦X⟧) ^ s)) 1 =
        ((-1 : EisensteinInt⟦X⟧) ^ (s + 1) * (1 + (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - -ω * (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
            (1 - -(ω ^ 2) * (X : EisensteinInt⟦X⟧) * (X : EisensteinInt⟦X⟧) ^ s)) 1) *
          (X : EisensteinInt⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
    rw [hre]
    have hge : 2 * (d + 2) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  rw [hLHS, hpref, ← psSum_mul_left (X : EisensteinInt⟦X⟧) hord_s] at hm
  rw [map_mul, map_eulerProd, map_chi3, map_add, map_one, map_psSum]
  rw [show eulerProd EisensteinInt = qPochhammerInf (X : EisensteinInt⟦X⟧) X from rfl, hm]
  congr 1
  refine psSum_congr fun s ↦ ?_
  have hcc : (1 - (X : ℤ⟦X⟧) ^ (s + 1) + (X : ℤ⟦X⟧) ^ (2 * (s + 1))).constantCoeff = 1 := by
    simp [map_pow, zero_pow (Nat.succ_ne_zero s), zero_pow (by omega : 2 * (s + 1) ≠ 0)]
  rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, PowerSeries.map_X,
    map_add, map_one, map_pow, PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc,
    map_add, map_sub, map_one, map_pow, map_pow, PowerSeries.map_X]
  have hden : (1 - -ω * (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
      (1 - -(ω ^ 2) * (X : EisensteinInt⟦X⟧) * (X : EisensteinInt⟦X⟧) ^ s) =
      1 - (X : EisensteinInt⟦X⟧) ^ (s + 1) + (X : EisensteinInt⟦X⟧) ^ (2 * (s + 1)) := by
    have hx1 : (X : EisensteinInt⟦X⟧) * X ^ s = X ^ (s + 1) := (pow_succ' _ _).symm
    have hx2 : ((X : EisensteinInt⟦X⟧) ^ (s + 1)) ^ 2 = X ^ (2 * (s + 1)) := by
      rw [← pow_mul, mul_comm]
    calc (1 - -ω * (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
          (1 - -(ω ^ 2) * (X : EisensteinInt⟦X⟧) * (X : EisensteinInt⟦X⟧) ^ s)
        = (1 + ω * X ^ (s + 1)) * (1 + ω ^ 2 * X ^ (s + 1)) := by rw [mul_assoc (-(ω ^ 2)), hx1]; ring
      _ = 1 - X ^ (s + 1) + (X ^ (s + 1)) ^ 2 := hcycl _
      _ = _ := by rw [hx2]
  have hexp : (s + 1) * (3 * (s + 1) + 1) / 2 - 1 + 1 = (s + 1) * (3 * (s + 1) + 1) / 2 := by
    have hge : 2 ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    omega
  rw [hden]
  calc (X : EisensteinInt⟦X⟧) *
        ((-1 : EisensteinInt⟦X⟧) ^ (s + 1) * (X : EisensteinInt⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit (1 - (X : EisensteinInt⟦X⟧) ^ (s + 1) + (X : EisensteinInt⟦X⟧) ^ (2 * (s + 1))) 1)
      = (-1 : EisensteinInt⟦X⟧) ^ (s + 1) *
          ((X : EisensteinInt⟦X⟧) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) * X) *
          (1 + (X : EisensteinInt⟦X⟧) ^ (s + 1)) *
          PowerSeries.invOfUnit (1 - (X : EisensteinInt⟦X⟧) ^ (s + 1) + (X : EisensteinInt⟦X⟧) ^ (2 * (s + 1))) 1 := by
          ring
    _ = _ := by rw [← pow_succ, hexp]

private lemma omega3_fine_transform (R : Type*) [CommRing R] :
    (1 - (X : R⟦X⟧)) * (1 + X * omega3 R) =
      psSum (fun n ↦ ((X : R⟦X⟧) ^ 2) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n *
          qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hq3 : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hX3 : (X : R⟦X⟧) * X ^ 2 = X ^ 3 := by ring
  have hf1 := fine_transform_zero_mul (B := ((X : R⟦X⟧) ^ 3)) (C := ((X : R⟦X⟧) ^ 2))
    (q := ((X : R⟦X⟧) ^ 2)) (t := (X : R⟦X⟧)) hq3 hq2 PowerSeries.constantCoeff_X (by ring)
  have hf2 := fine_transform_zero_mul (B := (X : R⟦X⟧)) (C := (1 : R⟦X⟧))
    (q := ((X : R⟦X⟧) ^ 2)) (t := (X : R⟦X⟧)) PowerSeries.constantCoeff_X hq2
    PowerSeries.constantCoeff_X (by ring)
  have hord_f1 : ∀ n d, d < n →
      (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n) 1 * (X : R⟦X⟧) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd
  have hord_f1R : ∀ n d, d < n →
      (((X : R⟦X⟧) ^ 2) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n *
          qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1).coeff d = 0 := by
    intro n d hd
    have hre : ((X : R⟦X⟧) ^ 2) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n *
          qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 * ((X : R⟦X⟧) ^ 2) ^ (n * n)) *
          ((X : R⟦X⟧) ^ 2) ^ n := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq2 hd
  have hom_fine : omega3 R = psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 *
      (X : R⟦X⟧) ^ n) := by
    have hmul := congrArg (PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 * ·) hf1
    rw [← psSum_mul_left _ hord_f1, ← psSum_mul_left _ hord_f1R] at hmul
    rw [omega3]
    refine (psSum_congr fun n ↦ ?_).trans hmul.symm |>.trans (psSum_congr fun n ↦ ?_)
    · have hcc3 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 2)) hq3 n
      have hcc1 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 2)) PowerSeries.constantCoeff_X (n + 1)
      have hsplit : qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) =
          (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n := by
        rw [qPochhammer_succ', hX3]
      rw [sq (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)), hsplit,
        show (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n *
          ((1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n) =
          (1 - (X : R⟦X⟧)) * (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n *
            ((1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n)) by ring,
        ← hsplit, ← invOfUnit_mul_invOfUnit h1X (by simp [hcc3, hcc1]),
        ← pow_mul, ← pow_mul, ← pow_add, show 2 * n + 2 * (n * n) = 2 * n * (n + 1) by ring]
      ring
    · have hcc3 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 2)) hq3 n
      have hsplit : qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) =
          (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 2) n := by
        rw [qPochhammer_succ', hX3]
      rw [hsplit, ← invOfUnit_mul_invOfUnit h1X hcc3]; ring
  have hord_s : ∀ n d, d < n →
      (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1 * (X : R⟦X⟧) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd
  have hord_s1 : ∀ n d, d < n →
      (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 * (X : R⟦X⟧) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd
  have hL : 1 + X * omega3 R =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1 * (X : R⟦X⟧) ^ n) := by
    rw [psSum_succ hord_s, hom_fine, ← psSum_mul_left (X : R⟦X⟧) hord_s1]
    simp only [qPochhammer_zero, invOfUnit_one_eq_one, pow_zero, one_mul]
    congr 1; refine psSum_congr fun n ↦ ?_; rw [pow_succ']; ring
  have hord_f2 : ∀ n d, d < n →
      ((1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n *
          qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1).coeff d = 0 := by
    intro n d hd
    have hre : (1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ 2) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n *
            qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
        (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n *
          qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) * ((X : R⟦X⟧) ^ 2) ^ (n * n) := by simp; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq2 (by nlinarith)
  rw [hL, hf2, ← psSum_mul_left (1 - (X : R⟦X⟧)) hord_f2]
  refine psSum_congr fun n ↦ ?_
  have hcc1 := constantCoeff_qPochhammer_eq_one (q := ((X : R⟦X⟧) ^ 2)) PowerSeries.constantCoeff_X n
  have hcc3 := constantCoeff_qPochhammer_mul_eq_one (a := (X : R⟦X⟧)) hq2 n
  have hsplit : qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) =
      (1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n :=
    qPochhammer_succ' (X : R⟦X⟧) (X ^ 2) n
  rw [one_pow, one_mul, hsplit,
    show qPochhammer (X : R⟦X⟧) (X ^ 2) n * ((1 - (X : R⟦X⟧)) * qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n) =
      (1 - (X : R⟦X⟧)) * (qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n * qPochhammer (X : R⟦X⟧) (X ^ 2) n) by ring,
    ← invOfUnit_mul_invOfUnit h1X (by simp [hcc3, hcc1])]
  have hi := mul_invOfUnit_of_eq_one h1X
  calc (1 - (X : R⟦X⟧)) * (((X : R⟦X⟧) ^ 2) ^ (n * n) *
        (PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n *
            qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1))
      = ((1 - (X : R⟦X⟧)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1) *
          (((X : R⟦X⟧) ^ 2) ^ (n * n) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) * (X ^ 2)) (X ^ 2) n *
              qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1) := by ring
    _ = _ := by rw [hi, one_mul]

/-- **Watson's Appell–Lerch Representation of `ω(q)`** (over any `CommRing R`):
`(q²; q²)_∞ * ω(q) = ∑_{m ≥ 0} (-1)^m q^{3m² + 3m} (1 + q^{2m+1}) / (1 - q^{2m+1})`. -/
theorem watson_omega3 (R : Type*) [CommRing R] :
    eulerProdPow R 2 * omega3 R =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) := by
  have hq2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1X : (1 - (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have h1Xom := omega3_fine_transform R
  -- Step 2: Apply `universalMaster` at `z = X, w = X, q = X²` and cancel `1 - X`
  have hm := universalMaster (R := R) (z := (X : R⟦X⟧)) (w := (X : R⟦X⟧)) (q := ((X : R⟦X⟧) ^ 2))
    PowerSeries.constantCoeff_X hq2 (sq _).symm (isBaileyPair_unit_expand (R := R) (k := 2) (by decide))
  rw [← h1Xom] at hm
  have hord_s : ∀ s d, d < s →
      ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
        (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1 =
        ((-1 : R⟦X⟧) ^ (s + 1) * (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1) *
          ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
    rw [hre]
    have hge : 2 * (d + 2) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt hq2 (by omega)
  have hpf : ∀ s : ℕ, ((X : R⟦X⟧) ^ 2 - X) * (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
      PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
        (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1 =
      (X : R⟦X⟧) ^ 2 * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1 -
        X * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1 := by
    intro s
    have h1 : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1) = X ^ (2 * s + 3) := by
      rw [← pow_mul, ← pow_succ']; rfl
    have h2 : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s = X ^ (2 * s + 1) := by
      rw [← pow_mul, ← pow_succ']
    have h3 : ((X : R⟦X⟧) ^ 2) ^ (s + 1) = X ^ (2 * s + 2) := by rw [← pow_mul]; rfl
    have hcc1 : (1 - (X : R⟦X⟧) ^ (2 * s + 3)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * s + 3 ≠ 0)]
    have hcc2 : (1 - (X : R⟦X⟧) ^ (2 * s + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * s + 1 ≠ 0)]
    rw [h1, h2, h3, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    apply ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2)).mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one hcc1
    have hi2 := invOfUnit_mul_of_eq_one hcc2
    have hx1 : (X : R⟦X⟧) ^ 2 * X ^ (2 * s + 1) = X ^ (2 * s + 3) := by rw [← pow_add]; congr 1; ring
    have hx2 : (X : R⟦X⟧) * X ^ (2 * s + 3) = X ^ 2 * X ^ (2 * s + 2) := by
      rw [← pow_succ', ← pow_add]; congr 1; ring
    have hx3 : (X : R⟦X⟧) * X ^ (2 * s + 2) = X ^ (2 * s + 3) := by rw [← pow_succ']
    calc ((X : R⟦X⟧) ^ 2 - X) * (1 + X ^ (2 * s + 2)) *
          (PowerSeries.invOfUnit (1 - X ^ (2 * s + 3)) 1 * PowerSeries.invOfUnit (1 - X ^ (2 * s + 1)) 1) *
          ((1 - X ^ (2 * s + 3)) * (1 - X ^ (2 * s + 1)))
        = ((X : R⟦X⟧) ^ 2 - X) * (1 + X ^ (2 * s + 2)) *
            ((PowerSeries.invOfUnit (1 - X ^ (2 * s + 3)) 1 * (1 - X ^ (2 * s + 3))) *
              (PowerSeries.invOfUnit (1 - X ^ (2 * s + 1)) 1 * (1 - X ^ (2 * s + 1)))) := by ring
      _ = (X : R⟦X⟧) ^ 2 * (1 - X ^ (2 * s + 1)) - X * (1 - X ^ (2 * s + 3)) := by
            rw [hi1, hi2, mul_one, mul_one]; linear_combination -hx1 + hx2 - hx3
      _ = (X : R⟦X⟧) ^ 2 * (PowerSeries.invOfUnit (1 - X ^ (2 * s + 3)) 1 * (1 - X ^ (2 * s + 3))) *
            (1 - X ^ (2 * s + 1)) -
          X * (PowerSeries.invOfUnit (1 - X ^ (2 * s + 1)) 1 * (1 - X ^ (2 * s + 1))) *
            (1 - X ^ (2 * s + 3)) := by rw [hi1, hi2]; ring
      _ = _ := by ring
  have hdiv : eulerProdPow R 2 * (1 + X * omega3 R) =
      PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
        psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * (s + 1) * (s + 1) + (s + 1)) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1 -
          (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * (s + 1) * (s + 1) + s) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1) := by
    apply (isUnit_of_constantCoeff_eq_one h1X).mul_left_cancel
    rw [show (1 - (X : R⟦X⟧)) * (eulerProdPow R 2 * (1 + X * omega3 R)) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * ((1 - X) * (1 + X * omega3 R)) by rw [eulerProdPow]; ring,
      hm, mul_add, mul_invOfUnit_of_eq_one h1X]
    congr 1
    rw [mul_assoc, ← psSum_mul_left ((X : R⟦X⟧) ^ 2 - X) hord_s]
    congr 1
    refine psSum_congr fun s ↦ ?_
    have h2 : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
      rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    have hge : 2 ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    have hex1 : 2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 2 = 3 * (s + 1) * (s + 1) + (s + 1) := by
      have : (s + 1) * (3 * (s + 1) + 1) = 3 * (s + 1) * (s + 1) + (s + 1) := by ring
      omega
    have hex2 : 2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 1 = 3 * (s + 1) * (s + 1) + s := by
      have : (s + 1) * (3 * (s + 1) + 1) = 3 * (s + 1) * (s + 1) + s + 1 := by ring
      omega
    calc ((X : R⟦X⟧) ^ 2 - X) *
          ((-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
            (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
            PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
              (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1)
        = (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) *
            (((X : R⟦X⟧) ^ 2 - X) * (1 + ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
              PowerSeries.invOfUnit ((1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (s + 1)) *
                (1 - (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ s)) 1) := by rw [← pow_mul]; ring
      _ = (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X ^ 2) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1 -
          (-1 : R⟦X⟧) ^ (s + 1) * ((X : R⟦X⟧) ^ (2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1 := by rw [hpf s]; ring
      _ = _ := by rw [← pow_add, hex1, ← pow_succ, hex2]
  -- Step 3: Pair `r = m` and `r = m + 1`, split off `eulerProdPow R 2`, and cancel `X`
  have hordA : ∀ m d, d < m →
      ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + m) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + m) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1 =
        ((-1 : R⟦X⟧) ^ m * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) *
          (X : R⟦X⟧) ^ (3 * m * m + m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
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
  have hXeq : X * (eulerProdPow R 2 * omega3 R) =
      X * psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
        PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) := by
    have hstep : eulerProdPow R 2 + X * (eulerProdPow R 2 * omega3 R) =
        eulerProdPow R 2 +
          X * psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) *
            (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
            PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) := by
      calc eulerProdPow R 2 + X * (eulerProdPow R 2 * omega3 R)
          = eulerProdPow R 2 * (1 + X * omega3 R) := by ring
        _ = (PowerSeries.invOfUnit (1 - (X : R⟦X⟧)) 1 +
              psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * (s + 1) * (s + 1) + (s + 1)) *
                PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 3)) 1)) -
            psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * (s + 1) * (s + 1) + s) *
              PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1) := by
              rw [hdiv, psSum_sub]; ring
        _ = psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + m) *
              PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) -
            psSum (fun s ↦ (-1 : R⟦X⟧) ^ (s + 1) * (X : R⟦X⟧) ^ (3 * (s + 1) * (s + 1) + s) *
              PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * s + 1)) 1) := by
              congr 1
              rw [psSum_succ hordA]
              simp only [pow_zero, Nat.mul_zero, zero_add, one_mul, pow_one]
              rfl
        _ = eulerProdPow R 2 +
              X * psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) *
                (1 + (X : R⟦X⟧) ^ (2 * m + 1)) *
                PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) := by
              rw [eulerProdPow_eq_pentagonal_paired (R := R) (k := 2) (by decide),
                ← psSum_mul_left (X : R⟦X⟧) hordW, ← psSum_sub, ← psSum_add]
              refine psSum_congr fun m ↦ ?_
              have hcc : (1 - (X : R⟦X⟧) ^ (2 * m + 1)).constantCoeff = 1 := by
                simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0)]
              apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
              have hi := invOfUnit_mul_of_eq_one hcc
              have h2m : 2 ∣ m * (3 * m + 1) := by
                rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
                · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
                · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
              have hex1 : 2 * (m * (3 * m + 1) / 2) = 3 * m * m + m := by
                have : m * (3 * m + 1) = 3 * m * m + m := by ring
                omega
              have hex2 : 3 * (m + 1) * (m + 1) + m = (3 * m * m + m) + 3 * (2 * m + 1) := by ring
              have hex3 : 3 * m * m + 3 * m + 1 = (3 * m * m + m) + (2 * m + 1) := by ring
              have hx2 : ((X : R⟦X⟧) ^ 2) ^ (2 * m + 1) = ((X : R⟦X⟧) ^ (2 * m + 1)) ^ 2 := by
                rw [← pow_mul, ← pow_mul, mul_comm]
              have hx3 : (X : R⟦X⟧) ^ (3 * (2 * m + 1)) = ((X : R⟦X⟧) ^ (2 * m + 1)) ^ 3 := by
                rw [← pow_mul, mul_comm]
              rw [← pow_mul (X : R⟦X⟧) 2, hex1, hx2, hex2,
                pow_add (X : R⟦X⟧) (3 * m * m + m) (3 * (2 * m + 1)), hx3, pow_succ (-1 : R⟦X⟧),
                show (X : R⟦X⟧) * ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) *
                  (1 + (X : R⟦X⟧) ^ (2 * m + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1) =
                  (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ (3 * m * m + 3 * m) * X) *
                  (1 + (X : R⟦X⟧) ^ (2 * m + 1)) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (2 * m + 1)) 1 by ring,
                ← pow_succ (X : R⟦X⟧) (3 * m * m + 3 * m), hex3,
                pow_add (X : R⟦X⟧) (3 * m * m + m) (2 * m + 1)]
              have halg : ∀ (s q x J : R⟦X⟧), J * (1 - x) = 1 →
                  (s * q * J - s * (-1) * (q * x ^ 3) * J) * (1 - x) =
                    (s * q * (1 - x ^ 2) + s * (q * x) * (1 + x) * J) * (1 - x) := by
                intro s q x J hJ
                linear_combination s * q * (1 + x ^ 3) * hJ - s * q * x * (1 + x) * hJ
              exact halg _ _ _ _ hi
    exact add_left_cancel hstep
  apply PowerSeries.ext
  intro d
  have hd := congrArg (PowerSeries.coeff (d + 1)) hXeq
  simpa [PowerSeries.coeff_succ_X_mul] using hd

private lemma rho3_fine_transform_eisenstein :
    let ω : EisensteinInt⟦X⟧ := PowerSeries.C EisensteinInt.omega
    (1 - ω * (X : EisensteinInt⟦X⟧)) * (1 + ω * X * rho3 EisensteinInt) =
      psSum (fun n ↦ ((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (ω * (X : EisensteinInt⟦X⟧) * (X ^ 2)) (X ^ 2) n *
          qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n) 1) := by
  intro ω
  have hω2 : ω ^ 2 = -1 - ω := by
    rw [← map_pow, EisensteinInt.omega_sq, map_sub, map_neg, map_one]
  have hω3 : ω ^ 3 = 1 := by
    rw [← map_pow, EisensteinInt.omega_cube, map_one]
  have hcycl : ∀ y : EisensteinInt⟦X⟧, (1 - ω * y) * (1 - ω ^ 2 * y) = 1 + y + y ^ 2 := by
    intro y
    have hsum : ω + ω ^ 2 = -1 := by rw [hω2]; ring
    calc (1 - ω * y) * (1 - ω ^ 2 * y) = 1 - (ω + ω ^ 2) * y + ω ^ 3 * y ^ 2 := by ring
      _ = 1 + y + y ^ 2 := by rw [hsum, hω3]; ring
  have hq2 : ((X : EisensteinInt⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hωX : (ω * (X : EisensteinInt⟦X⟧)).constantCoeff = 0 := by simp
  have hω2X : (ω ^ 2 * (X : EisensteinInt⟦X⟧)).constantCoeff = 0 := by simp
  have hω2X3 : (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have h1ωX : (1 - ω * (X : EisensteinInt⟦X⟧)).constantCoeff = 1 := by simp [hωX]
  have h1ω2X : (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧)).constantCoeff = 1 := by simp [hω2X]
  have hX3 : (X : EisensteinInt⟦X⟧) * X ^ 2 = X ^ 3 := by ring
  have hf1 := fine_transform_zero_mul (B := ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3)
    (C := (X : EisensteinInt⟦X⟧) ^ 2) (q := (X : EisensteinInt⟦X⟧) ^ 2)
    (t := ω * (X : EisensteinInt⟦X⟧)) hω2X3 hq2 hωX (by
      calc ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3 * (ω * X) = ω ^ 3 * X ^ 4 := by ring
        _ = X ^ 2 * X ^ 2 := by rw [hω3]; ring)
  have hf2 := fine_transform_zero_mul (B := ω ^ 2 * (X : EisensteinInt⟦X⟧))
    (C := (1 : EisensteinInt⟦X⟧)) (q := (X : EisensteinInt⟦X⟧) ^ 2)
    (t := ω * (X : EisensteinInt⟦X⟧)) hω2X hq2 hωX (by
      calc ω ^ 2 * (X : EisensteinInt⟦X⟧) * (ω * X) = ω ^ 3 * X ^ 2 := by ring
        _ = 1 * X ^ 2 := by rw [hω3])
  have hord_f1 : ∀ n d, d < n →
      (PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n) 1 *
        (ω * (X : EisensteinInt⟦X⟧)) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hωX hd
  have hord_f1R : ∀ n d, d < n →
      (((X : EisensteinInt⟦X⟧) ^ 2) ^ n * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n *
          qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1).coeff d = 0 := by
    intro n d hd
    have hre : ((X : EisensteinInt⟦X⟧) ^ 2) ^ n * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n *
            qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1 =
        (((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n *
            qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1) *
          ((X : EisensteinInt⟦X⟧) ^ 2) ^ n := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq2 hd
  have hrho_fine : rho3 EisensteinInt =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1 *
        (ω * (X : EisensteinInt⟦X⟧)) ^ n) := by
    have hmul := congrArg (PowerSeries.invOfUnit (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧)) 1 * ·) hf1
    rw [← psSum_mul_left _ hord_f1, ← psSum_mul_left _ hord_f1R] at hmul
    rw [rho3_eq_cyclotomic_sum]
    refine (psSum_congr fun n ↦ ?_).trans hmul.symm |>.trans (psSum_congr fun n ↦ ?_)
    · have hprod : ∏ k ∈ Finset.range (n + 1),
          (1 + (X : EisensteinInt⟦X⟧) ^ (2 * k + 1) + (X : EisensteinInt⟦X⟧) ^ (4 * k + 2)) =
          qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1) *
            qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1) := by
        unfold qPochhammer
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hx1 : (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ k = X ^ (2 * k + 1) := by
          rw [← pow_mul, ← pow_succ']
        have hx2 : ((X : EisensteinInt⟦X⟧) ^ (2 * k + 1)) ^ 2 = X ^ (4 * k + 2) := by
          rw [← pow_mul]; congr 1; ring
        calc 1 + (X : EisensteinInt⟦X⟧) ^ (2 * k + 1) + X ^ (4 * k + 2)
            = 1 + X ^ (2 * k + 1) + (X ^ (2 * k + 1)) ^ 2 := by rw [hx2]
          _ = (1 - ω * X ^ (2 * k + 1)) * (1 - ω ^ 2 * X ^ (2 * k + 1)) := (hcycl _).symm
          _ = _ := by rw [← hx1]; ring
      have hsplit : qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1) =
          (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧)) * qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n := by
        rw [qPochhammer_succ', mul_assoc, hX3]
      have hcc3 := constantCoeff_qPochhammer_eq_one (q := ((X : EisensteinInt⟦X⟧) ^ 2)) hω2X3 n
      have hcc1 := constantCoeff_qPochhammer_eq_one (q := ((X : EisensteinInt⟦X⟧) ^ 2)) hωX (n + 1)
      rw [hprod, hsplit,
        show (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧)) *
            qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n *
            qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1) =
          (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧)) *
            (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n *
              qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) by ring,
        ← invOfUnit_mul_invOfUnit h1ω2X (by simp [hcc3, hcc1]),
        ← pow_mul, ← pow_mul, ← pow_add, show 2 * n + 2 * (n * n) = 2 * (n * (n + 1)) by ring]
      ring
    · have hsplit : qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1) =
          (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧)) * qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ 3) (X ^ 2) n := by
        rw [qPochhammer_succ', mul_assoc, hX3]
      have hcc3 := constantCoeff_qPochhammer_eq_one (q := ((X : EisensteinInt⟦X⟧) ^ 2)) hω2X3 n
      rw [hsplit, ← invOfUnit_mul_invOfUnit h1ω2X hcc3]; ring
  have hord_s : ∀ n d, d < n →
      (PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n) 1 *
        (ω * (X : EisensteinInt⟦X⟧)) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hωX hd
  have hord_s1 : ∀ n d, d < n →
      (PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1 *
        (ω * (X : EisensteinInt⟦X⟧)) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hωX hd
  have hL : 1 + ω * X * rho3 EisensteinInt =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n) 1 *
        (ω * (X : EisensteinInt⟦X⟧)) ^ n) := by
    rw [psSum_succ hord_s, hrho_fine, ← psSum_mul_left (ω * (X : EisensteinInt⟦X⟧)) hord_s1]
    simp only [qPochhammer_zero, invOfUnit_one_eq_one, pow_zero, one_mul]
    congr 1; refine psSum_congr fun n ↦ ?_; rw [pow_succ']; ring
  have hord_f2 : ∀ n d, d < n →
      ((1 : EisensteinInt⟦X⟧) ^ n * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n *
          qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1).coeff d = 0 := by
    intro n d hd
    have hre : (1 : EisensteinInt⟦X⟧) ^ n * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n *
            qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1 =
        (PowerSeries.invOfUnit (qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n *
          qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1)) 1) *
          ((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) := by simp; ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq2 (by nlinarith)
  rw [hL, hf2, ← psSum_mul_left (1 - ω * (X : EisensteinInt⟦X⟧)) hord_f2]
  refine psSum_congr fun n ↦ ?_
  have hcc1 := constantCoeff_qPochhammer_eq_one (q := ((X : EisensteinInt⟦X⟧) ^ 2)) hω2X n
  have hcc3 := constantCoeff_qPochhammer_mul_eq_one (a := ω * (X : EisensteinInt⟦X⟧)) hq2 n
  have hsplit : qPochhammer (ω * (X : EisensteinInt⟦X⟧)) (X ^ 2) (n + 1) =
      (1 - ω * (X : EisensteinInt⟦X⟧)) * qPochhammer (ω * (X : EisensteinInt⟦X⟧) * (X ^ 2)) (X ^ 2) n :=
    qPochhammer_succ' _ _ n
  rw [one_pow, one_mul, hsplit,
    show qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n *
        ((1 - ω * (X : EisensteinInt⟦X⟧)) * qPochhammer (ω * (X : EisensteinInt⟦X⟧) * (X ^ 2)) (X ^ 2) n) =
      (1 - ω * (X : EisensteinInt⟦X⟧)) *
        (qPochhammer (ω * (X : EisensteinInt⟦X⟧) * (X ^ 2)) (X ^ 2) n *
          qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n) by ring,
    ← invOfUnit_mul_invOfUnit h1ωX (by simp [hcc3, hcc1])]
  have hi := mul_invOfUnit_of_eq_one h1ωX
  calc (1 - ω * (X : EisensteinInt⟦X⟧)) * (((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
        (PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧)) 1 *
          PowerSeries.invOfUnit (qPochhammer (ω * (X : EisensteinInt⟦X⟧) * (X ^ 2)) (X ^ 2) n *
            qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n) 1))
      = ((1 - ω * (X : EisensteinInt⟦X⟧)) * PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧)) 1) *
          (((X : EisensteinInt⟦X⟧) ^ 2) ^ (n * n) *
            PowerSeries.invOfUnit (qPochhammer (ω * (X : EisensteinInt⟦X⟧) * (X ^ 2)) (X ^ 2) n *
              qPochhammer (ω ^ 2 * (X : EisensteinInt⟦X⟧)) (X ^ 2) n) 1) := by ring
    _ = _ := by rw [hi, one_mul]

private lemma watson_rho3_eisenstein_div :
    let ω : EisensteinInt⟦X⟧ := PowerSeries.C EisensteinInt.omega
    eulerProdPow EisensteinInt 2 * (1 + ω * X * rho3 EisensteinInt) =
      PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧)) 1 +
        psSum (fun s ↦ (-1 : EisensteinInt⟦X⟧) ^ (s + 1) *
          (X : EisensteinInt⟦X⟧) ^ (3 * (s + 1) * (s + 1) + (s + 1)) *
          PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * s + 3)) 1 -
          (-1 : EisensteinInt⟦X⟧) ^ (s + 1) * ω ^ 2 *
          (X : EisensteinInt⟦X⟧) ^ (3 * (s + 1) * (s + 1) + s) *
          PowerSeries.invOfUnit (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * s + 1)) 1) := by
  intro ω
  have hω3 : ω ^ 3 = 1 := by
    rw [← map_pow, EisensteinInt.omega_cube, map_one]
  have hq2 : ((X : EisensteinInt⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hωX : (ω * (X : EisensteinInt⟦X⟧)).constantCoeff = 0 := by simp
  have hω2X : (ω ^ 2 * (X : EisensteinInt⟦X⟧)).constantCoeff = 0 := by simp
  have h1ωX : (1 - ω * (X : EisensteinInt⟦X⟧)).constantCoeff = 1 := by simp [hωX]
  have h1ωXrho := rho3_fine_transform_eisenstein
  dsimp only at h1ωXrho
  have hm := universalMaster (z := ω * (X : EisensteinInt⟦X⟧))
    (w := ω ^ 2 * (X : EisensteinInt⟦X⟧)) (q := (X : EisensteinInt⟦X⟧) ^ 2) hω2X hq2
    (by calc ω * (X : EisensteinInt⟦X⟧) * (ω ^ 2 * X) = ω ^ 3 * X ^ 2 := by ring
          _ = X ^ 2 := by rw [hω3, one_mul])
    (isBaileyPair_unit_expand (R := EisensteinInt) (k := 2) (by decide))
  rw [← h1ωXrho] at hm
  have hord_s : ∀ s d, d < s →
      ((-1 : EisensteinInt⟦X⟧) ^ (s + 1) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
        (1 + ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
        PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
          (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ s)) 1).coeff d = 0 := by
    intro s d hd
    have hre : (-1 : EisensteinInt⟦X⟧) ^ (s + 1) *
          ((X : EisensteinInt⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ s)) 1 =
        ((-1 : EisensteinInt⟦X⟧) ^ (s + 1) * (1 + ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ s)) 1) *
          ((X : EisensteinInt⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) := by ring
    rw [hre]
    have hge : 2 * (d + 2) ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
    exact coeff_mul_pow_eq_zero_of_lt hq2 (by omega)
  have hpf : ∀ s : ℕ, ((X : EisensteinInt⟦X⟧) ^ 2 - ω ^ 2 * X) * (1 + ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
      PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
        (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ s)) 1 =
      (X : EisensteinInt⟦X⟧) ^ 2 * PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * s + 3)) 1 -
        ω ^ 2 * X * PowerSeries.invOfUnit (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * s + 1)) 1 := by
    intro s
    have h1 : ω * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1) = ω * X ^ (2 * s + 3) := by
      rw [mul_assoc, ← pow_mul, ← pow_succ']; rfl
    have h2 : ω ^ 2 * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ s = ω ^ 2 * X ^ (2 * s + 1) := by
      rw [mul_assoc, ← pow_mul, ← pow_succ']
    have h3 : ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1) = X ^ (2 * s + 2) := by rw [← pow_mul]; rfl
    have hcc1 : (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * s + 3)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * s + 3 ≠ 0)]
    have hcc2 : (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * s + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * s + 1 ≠ 0)]
    rw [h1, h2, h3, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
    apply ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2)).mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one hcc1
    have hi2 := invOfUnit_mul_of_eq_one hcc2
    have hx1 : (X : EisensteinInt⟦X⟧) ^ 2 * X ^ (2 * s + 1) = X ^ (2 * s + 3) := by
      rw [← pow_add]; congr 1; ring
    have hx2 : (X : EisensteinInt⟦X⟧) * X ^ (2 * s + 3) = X ^ 2 * X ^ (2 * s + 2) := by
      rw [← pow_succ', ← pow_add]; congr 1; ring
    have hx3 : (X : EisensteinInt⟦X⟧) * X ^ (2 * s + 2) = X ^ (2 * s + 3) := by rw [← pow_succ']
    calc ((X : EisensteinInt⟦X⟧) ^ 2 - ω ^ 2 * X) * (1 + X ^ (2 * s + 2)) *
          (PowerSeries.invOfUnit (1 - ω * X ^ (2 * s + 3)) 1 *
            PowerSeries.invOfUnit (1 - ω ^ 2 * X ^ (2 * s + 1)) 1) *
          ((1 - ω * X ^ (2 * s + 3)) * (1 - ω ^ 2 * X ^ (2 * s + 1)))
        = ((X : EisensteinInt⟦X⟧) ^ 2 - ω ^ 2 * X) * (1 + X ^ (2 * s + 2)) *
            ((PowerSeries.invOfUnit (1 - ω * X ^ (2 * s + 3)) 1 * (1 - ω * X ^ (2 * s + 3))) *
              (PowerSeries.invOfUnit (1 - ω ^ 2 * X ^ (2 * s + 1)) 1 * (1 - ω ^ 2 * X ^ (2 * s + 1)))) := by ring
      _ = (X : EisensteinInt⟦X⟧) ^ 2 * (1 - ω ^ 2 * X ^ (2 * s + 1)) -
          ω ^ 2 * X * (1 - ω * X ^ (2 * s + 3)) := by
            rw [hi1, hi2, mul_one, mul_one]
            linear_combination ω ^ 2 * hx1 - ω ^ 3 * hx2 - ω ^ 2 * hx3 - (X ^ 2 * X ^ (2 * s + 2)) * hω3
      _ = (X : EisensteinInt⟦X⟧) ^ 2 *
            (PowerSeries.invOfUnit (1 - ω * X ^ (2 * s + 3)) 1 * (1 - ω * X ^ (2 * s + 3))) *
            (1 - ω ^ 2 * X ^ (2 * s + 1)) -
          ω ^ 2 * X *
            (PowerSeries.invOfUnit (1 - ω ^ 2 * X ^ (2 * s + 1)) 1 * (1 - ω ^ 2 * X ^ (2 * s + 1))) *
            (1 - ω * X ^ (2 * s + 3)) := by rw [hi1, hi2]; ring
      _ = _ := by ring
  apply (isUnit_of_constantCoeff_eq_one h1ωX).mul_left_cancel
  rw [show (1 - ω * (X : EisensteinInt⟦X⟧)) * (eulerProdPow EisensteinInt 2 * (1 + ω * X * rho3 EisensteinInt)) =
    qPochhammerInf ((X : EisensteinInt⟦X⟧) ^ 2) (X ^ 2) *
      ((1 - ω * X) * (1 + ω * X * rho3 EisensteinInt)) by rw [eulerProdPow]; ring,
    hm, mul_add, mul_invOfUnit_of_eq_one h1ωX]
  congr 1
  rw [mul_assoc, ← psSum_mul_left ((X : EisensteinInt⟦X⟧) ^ 2 - ω ^ 2 * X) hord_s]
  congr 1
  refine psSum_congr fun s ↦ ?_
  have h2 : 2 ∣ (s + 1) * (3 * (s + 1) + 1) := by
    rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
    · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
  have hge : 2 ≤ (s + 1) * (3 * (s + 1) + 1) := by nlinarith
  have hex1 : 2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 2 = 3 * (s + 1) * (s + 1) + (s + 1) := by
    have : (s + 1) * (3 * (s + 1) + 1) = 3 * (s + 1) * (s + 1) + (s + 1) := by ring
    omega
  have hex2 : 2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) + 1 = 3 * (s + 1) * (s + 1) + s := by
    have : (s + 1) * (3 * (s + 1) + 1) = 3 * (s + 1) * (s + 1) + s + 1 := by ring
    omega
  calc ((X : EisensteinInt⟦X⟧) ^ 2 - ω ^ 2 * X) *
        ((-1 : EisensteinInt⟦X⟧) ^ (s + 1) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ ((s + 1) * (3 * (s + 1) + 1) / 2 - 1) *
          (1 + ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
          PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
            (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ s)) 1)
      = (-1 : EisensteinInt⟦X⟧) ^ (s + 1) * (X : EisensteinInt⟦X⟧) ^ (2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) *
          (((X : EisensteinInt⟦X⟧) ^ 2 - ω ^ 2 * X) * (1 + ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
            PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ (s + 1)) *
              (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) * ((X : EisensteinInt⟦X⟧) ^ 2) ^ s)) 1) := by
          rw [← pow_mul]; ring
    _ = (-1 : EisensteinInt⟦X⟧) ^ (s + 1) *
          ((X : EisensteinInt⟦X⟧) ^ (2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X ^ 2) *
          PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * s + 3)) 1 -
        (-1 : EisensteinInt⟦X⟧) ^ (s + 1) * ω ^ 2 *
          ((X : EisensteinInt⟦X⟧) ^ (2 * ((s + 1) * (3 * (s + 1) + 1) / 2 - 1)) * X) *
          PowerSeries.invOfUnit (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * s + 1)) 1 := by
          rw [hpf s]; ring
    _ = _ := by rw [← pow_add, hex1, ← pow_succ, hex2]

/-- **Watson's Appell–Lerch Representation of `ρ(q)`** (proved via `universalMaster` over `ℤ[ω]`):
`(q²; q²)_∞ * ρ(q) = ∑_{m ≥ 0} (-1)^m q^{3m² + 3m} (1 - q^{4m+2}) / (1 + q^{2m+1} + q^{4m+2})`. -/
theorem watson_rho3 (R : Type*) [CommRing R] :
    eulerProdPow R 2 * rho3 R =
      psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 - (X : R⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (2 * m + 1) + (X : R⟦X⟧) ^ (4 * m + 2)) 1) := by
  suffices hZ : eulerProdPow ℤ 2 * rho3 ℤ =
      psSum (fun m ↦ (-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 - (X : ℤ⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1) + (X : ℤ⟦X⟧) ^ (4 * m + 2)) 1) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    rw [map_mul, map_eulerProdPow, map_rho3, map_psSum] at h
    rw [h]
    refine psSum_congr fun m ↦ ?_
    have hcc : (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1) + (X : ℤ⟦X⟧) ^ (4 * m + 2)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0), zero_pow (by omega : 4 * m + 2 ≠ 0)]
    simp [map_invOfUnit_of_eq_one _ hcc]
  apply EisensteinInt.map_ofInt_injective
  rw [map_mul, map_eulerProdPow, map_rho3, map_psSum]
  have hmap_rhs : psSum (fun m ↦ PowerSeries.map EisensteinInt.ofInt
      ((-1 : ℤ⟦X⟧) ^ m * (X : ℤ⟦X⟧) ^ (3 * m * m + 3 * m) * (1 - (X : ℤ⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1) + (X : ℤ⟦X⟧) ^ (4 * m + 2)) 1)) =
      psSum (fun m ↦ (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
          (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1) := by
    refine psSum_congr fun m ↦ ?_
    have hcc : (1 + (X : ℤ⟦X⟧) ^ (2 * m + 1) + (X : ℤ⟦X⟧) ^ (4 * m + 2)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0), zero_pow (by omega : 4 * m + 2 ≠ 0)]
    simp [map_invOfUnit_of_eq_one _ hcc]
  rw [hmap_rhs]
  let ω : EisensteinInt⟦X⟧ := PowerSeries.C EisensteinInt.omega
  have hω2 : ω ^ 2 = -1 - ω := by
    rw [← map_pow, EisensteinInt.omega_sq, map_sub, map_neg, map_one]
  have hω3 : ω ^ 3 = 1 := by
    rw [← map_pow, EisensteinInt.omega_cube, map_one]
  have hcycl : ∀ y : EisensteinInt⟦X⟧, (1 - ω * y) * (1 - ω ^ 2 * y) = 1 + y + y ^ 2 := by
    intro y
    have hsum : ω + ω ^ 2 = -1 := by rw [hω2]; ring
    calc (1 - ω * y) * (1 - ω ^ 2 * y) = 1 - (ω + ω ^ 2) * y + ω ^ 3 * y ^ 2 := by ring
      _ = 1 + y + y ^ 2 := by rw [hsum, hω3]; ring
  have hdiv := watson_rho3_eisenstein_div
  dsimp only at hdiv
  -- Step 3: Pair `r = m` and `r = m + 1`, split off `eulerProdPow EisensteinInt 2`, and cancel `ω * X`
  have hordA : ∀ m d, d < m →
      ((-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + m) *
        PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + m) *
          PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) 1 =
        ((-1 : EisensteinInt⟦X⟧) ^ m *
          PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) 1) *
          (X : EisensteinInt⟦X⟧) ^ (3 * m * m + m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hordR : ∀ m d, d < m →
      ((-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
          (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1).coeff d = 0 := by
    intro m d hd
    have hre : (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
          (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
          PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
            (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1 =
        ((-1 : EisensteinInt⟦X⟧) ^ m * (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
          PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
            (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1) *
          (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  have hωXeq : ω * X * (eulerProdPow EisensteinInt 2 * rho3 EisensteinInt) =
      ω * X * psSum (fun m ↦ (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
          (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1) := by
    have hstep : eulerProdPow EisensteinInt 2 + ω * X * (eulerProdPow EisensteinInt 2 * rho3 EisensteinInt) =
        eulerProdPow EisensteinInt 2 +
          ω * X * psSum (fun m ↦ (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
            (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
            PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
              (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1) := by
      calc eulerProdPow EisensteinInt 2 + ω * X * (eulerProdPow EisensteinInt 2 * rho3 EisensteinInt)
          = eulerProdPow EisensteinInt 2 * (1 + ω * X * rho3 EisensteinInt) := by ring
        _ = (PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧)) 1 +
              psSum (fun s ↦ (-1 : EisensteinInt⟦X⟧) ^ (s + 1) *
                (X : EisensteinInt⟦X⟧) ^ (3 * (s + 1) * (s + 1) + (s + 1)) *
                PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * s + 3)) 1)) -
            psSum (fun s ↦ (-1 : EisensteinInt⟦X⟧) ^ (s + 1) * ω ^ 2 *
              (X : EisensteinInt⟦X⟧) ^ (3 * (s + 1) * (s + 1) + s) *
              PowerSeries.invOfUnit (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * s + 1)) 1) := by
              rw [hdiv, psSum_sub]; ring
        _ = psSum (fun m ↦ (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + m) *
              PowerSeries.invOfUnit (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) 1) -
            psSum (fun s ↦ (-1 : EisensteinInt⟦X⟧) ^ (s + 1) * ω ^ 2 *
              (X : EisensteinInt⟦X⟧) ^ (3 * (s + 1) * (s + 1) + s) *
              PowerSeries.invOfUnit (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * s + 1)) 1) := by
              congr 1
              rw [psSum_succ hordA]
              simp only [pow_zero, Nat.mul_zero, zero_add, one_mul, pow_one]
              rfl
        _ = eulerProdPow EisensteinInt 2 +
              ω * X * psSum (fun m ↦ (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
                (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
                PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
                  (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1) := by
              rw [eulerProdPow_eq_pentagonal_paired (R := EisensteinInt) (k := 2) (by decide),
                ← psSum_mul_left (ω * (X : EisensteinInt⟦X⟧)) hordR, ← psSum_sub, ← psSum_add]
              refine psSum_congr fun m ↦ ?_
              have hcc1 : (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)).constantCoeff = 1 := by
                simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0)]
              have hcc2 : (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)).constantCoeff = 1 := by
                simp [map_pow, zero_pow (by omega : 2 * m + 1 ≠ 0)]
              have h2m : 2 ∣ m * (3 * m + 1) := by
                rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
                · rw [ht]; exact ⟨t * (3 * (t + t) + 1), by ring⟩
                · rw [ht]; exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
              have hex1 : 2 * (m * (3 * m + 1) / 2) = 3 * m * m + m := by
                have : m * (3 * m + 1) = 3 * m * m + m := by ring
                omega
              have hex2 : 3 * (m + 1) * (m + 1) + m = (3 * m * m + m) + 3 * (2 * m + 1) := by ring
              have hex3 : 3 * m * m + 3 * m + 1 = (3 * m * m + m) + (2 * m + 1) := by ring
              have hx2 : ((X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) ^ 2 = X ^ (4 * m + 2) := by
                rw [← pow_mul]; congr 1; ring
              have hx2' : ((X : EisensteinInt⟦X⟧) ^ 2) ^ (2 * m + 1) = ((X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) ^ 2 := by
                rw [← pow_mul, ← pow_mul, mul_comm]
              have hcycm : 1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) + (X : EisensteinInt⟦X⟧) ^ (4 * m + 2) =
                  (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) *
                    (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) := by
                rw [← hx2]; exact (hcycl _).symm
              have hx3 : (X : EisensteinInt⟦X⟧) ^ (3 * (2 * m + 1)) = ((X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) ^ 3 := by
                rw [← pow_mul, mul_comm]
              rw [← pow_mul (X : EisensteinInt⟦X⟧) 2 (m * (3 * m + 1) / 2), hex1, hx2',
                hcycm, ← hx2, hex2,
                pow_add (X : EisensteinInt⟦X⟧) (3 * m * m + m) (3 * (2 * m + 1)), hx3,
                pow_succ (-1 : EisensteinInt⟦X⟧),
                show ω * (X : EisensteinInt⟦X⟧) *
                  ((-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
                    (1 - ((X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) ^ 2) *
                    PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) *
                      (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1))) 1) =
                  ω * (-1 : EisensteinInt⟦X⟧) ^ m * ((X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) * X) *
                    (1 - ((X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) ^ 2) *
                    PowerSeries.invOfUnit ((1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) *
                      (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1))) 1 by ring,
                ← pow_succ (X : EisensteinInt⟦X⟧) (3 * m * m + 3 * m), hex3,
                pow_add (X : EisensteinInt⟦X⟧) (3 * m * m + m) (2 * m + 1)]
              apply ((isUnit_of_constantCoeff_eq_one hcc1).mul (isUnit_of_constantCoeff_eq_one hcc2)).mul_right_cancel
              have hi1 := invOfUnit_mul_of_eq_one hcc1
              have hi2 := invOfUnit_mul_of_eq_one hcc2
              have hi12 := invOfUnit_mul_of_eq_one (u := (1 - ω * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1)) *
                (1 - ω ^ 2 * (X : EisensteinInt⟦X⟧) ^ (2 * m + 1))) (by simp [hcc1, hcc2])
              have halg : ∀ (w s q x J1 J2 J12 : EisensteinInt⟦X⟧),
                  w ^ 3 = 1 →
                  J1 * (1 - w * x) = 1 → J2 * (1 - w ^ 2 * x) = 1 →
                  J12 * ((1 - w * x) * (1 - w ^ 2 * x)) = 1 →
                  (s * q * J1 - s * (-1) * w ^ 2 * (q * x ^ 3) * J2) *
                      ((1 - w * x) * (1 - w ^ 2 * x)) =
                    (s * q * (1 - x ^ 2) + w * s * (q * x) * (1 - x ^ 2) * J12) *
                      ((1 - w * x) * (1 - w ^ 2 * x)) := by
                intro w s q x J1 J2 J12 h3 hJ1 hJ2 hJ12
                linear_combination s * q * (1 - w ^ 2 * x) * hJ1 +
                  s * q * w ^ 2 * x ^ 3 * (1 - w * x) * hJ2 -
                  w * s * q * x * (1 - x ^ 2) * hJ12 - s * q * x ^ 2 * h3
              exact halg _ _ _ _ _ _ _ hω3 hi1 hi2 hi12
    exact add_left_cancel hstep
  -- Cancel `ω` (using `ω^3 = 1`) and then cancel `X`
  have hXeq : X * (eulerProdPow EisensteinInt 2 * rho3 EisensteinInt) =
      X * psSum (fun m ↦ (-1 : EisensteinInt⟦X⟧) ^ m * (X : EisensteinInt⟦X⟧) ^ (3 * m * m + 3 * m) *
        (1 - (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) *
        PowerSeries.invOfUnit (1 + (X : EisensteinInt⟦X⟧) ^ (2 * m + 1) +
          (X : EisensteinInt⟦X⟧) ^ (4 * m + 2)) 1) := by
    have h := congrArg (ω ^ 2 * ·) hωXeq
    have h1 : ∀ f : EisensteinInt⟦X⟧, ω ^ 2 * (ω * X * f) = X * f := fun f ↦ by
      calc ω ^ 2 * (ω * X * f) = ω ^ 3 * (X * f) := by ring
        _ = X * f := by rw [hω3, one_mul]
    simpa [h1] using h
  apply PowerSeries.ext
  intro d
  have hd := congrArg (PowerSeries.coeff (d + 1)) hXeq
  simpa [PowerSeries.coeff_succ_X_mul] using hd

end WatsonAppellLerch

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
