/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.AppellLerch

/-!
# Book p. 14 Uchimura Divisor-Lambert Chain (`LN_p014_qs_01`, `LN_p014_qs_02`, `LN_p014_qs_03`)

Formalizes all three equalities of Ramanujan's `S = (-q; q)_∞` Uchimura divisor-generating
chain on Book p. 14 over any commutative ring `R`, using formal dual numbers `R[ε]/(ε²)`,
contraction recurrences, Jackson's `₂φ₁` transformation, and Uchimura's divisor identity.
-/

@[expose] public section

open Finset Function PowerSeries
open LostNotebook LostNotebook.Core.BilateralTheta

namespace LostNotebook.Wave3.UchimuraLambert

/-! ### Section 1: Formal Dual Numbers `R[ε]/(ε²)` and Logarithmic Differentiation -/

section DualNumbers

/-- Concrete dual numbers `R[ε]/(ε²)` for formal first-order differentiation in `R⟦X⟧`. -/
@[ext]
structure DualNum (R : Type*) where
  re : R
  eps : R

namespace DualNum

variable {R : Type*} [CommRing R]

instance : Zero (DualNum R) := ⟨⟨0, 0⟩⟩
instance : One (DualNum R) := ⟨⟨1, 0⟩⟩
instance : Add (DualNum R) := ⟨fun a b ↦ ⟨a.re + b.re, a.eps + b.eps⟩⟩
instance : Neg (DualNum R) := ⟨fun a ↦ ⟨-a.re, -a.eps⟩⟩
instance : Sub (DualNum R) := ⟨fun a b ↦ ⟨a.re - b.re, a.eps - b.eps⟩⟩
instance : Mul (DualNum R) := ⟨fun a b ↦ ⟨a.re * b.re, a.re * b.eps + a.eps * b.re⟩⟩
instance : NatCast (DualNum R) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : IntCast (DualNum R) := ⟨fun n ↦ ⟨n, 0⟩⟩
@[simp] lemma zero_re : (0 : DualNum R).re = 0 := rfl
@[simp] lemma zero_eps : (0 : DualNum R).eps = 0 := rfl
@[simp] lemma one_re : (1 : DualNum R).re = 1 := rfl
@[simp] lemma one_eps : (1 : DualNum R).eps = 0 := rfl
@[simp] lemma add_re (a b : DualNum R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_eps (a b : DualNum R) : (a + b).eps = a.eps + b.eps := rfl
@[simp] lemma neg_re (a : DualNum R) : (-a).re = -a.re := rfl
@[simp] lemma neg_eps (a : DualNum R) : (-a).eps = -a.eps := rfl
@[simp] lemma sub_re (a b : DualNum R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_eps (a b : DualNum R) : (a - b).eps = a.eps - b.eps := rfl
@[simp] lemma mul_re (a b : DualNum R) : (a * b).re = a.re * b.re := rfl
@[simp] lemma mul_eps (a b : DualNum R) : (a * b).eps = a.re * b.eps + a.eps * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : DualNum R).re = n := rfl
@[simp] lemma natCast_eps (n : ℕ) : (n : DualNum R).eps = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : DualNum R).re = n := rfl
@[simp] lemma intCast_eps (n : ℤ) : (n : DualNum R).eps = 0 := rfl

instance : CommRing (DualNum R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp

def reHom : DualNum R →+* R where
  toFun := DualNum.re
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def liftHom : R →+* DualNum R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def epsGen : DualNum R := ⟨0, 1⟩
@[simp] lemma epsGen_re : (epsGen : DualNum R).re = 0 := rfl
@[simp] lemma epsGen_eps : (epsGen : DualNum R).eps = 1 := rfl

@[simp] lemma sum_eps {ι : Type*} (s : Finset ι) (f : ι → DualNum R) :
    (∑ i ∈ s, f i).eps = ∑ i ∈ s, (f i).eps := by
  classical induction s using Finset.induction with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

noncomputable def psRe : (DualNum R)⟦X⟧ →+* R⟦X⟧ := PowerSeries.map reHom
noncomputable def psLift : R⟦X⟧ →+* (DualNum R)⟦X⟧ := PowerSeries.map liftHom
noncomputable def psEps (f : (DualNum R)⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n ↦ (f.coeff n).eps

@[simp] lemma coeff_psRe (f : (DualNum R)⟦X⟧) (n : ℕ) : (psRe f).coeff n = (f.coeff n).re :=
  PowerSeries.coeff_map reHom n f
@[simp] lemma coeff_psLift (f : R⟦X⟧) (n : ℕ) : (psLift f).coeff n = ⟨f.coeff n, 0⟩ :=
  PowerSeries.coeff_map liftHom n f
@[simp] lemma coeff_psEps (f : (DualNum R)⟦X⟧) (n : ℕ) : (psEps f).coeff n = (f.coeff n).eps :=
  PowerSeries.coeff_mk n _
@[simp] lemma psRe_psLift (f : R⟦X⟧) : psRe (psLift f) = f := by ext n; simp
@[simp] lemma psEps_psLift (f : R⟦X⟧) : psEps (psLift f) = 0 := by ext n; simp
@[simp] lemma psEps_zero : psEps (0 : (DualNum R)⟦X⟧) = 0 := by ext n; simp
@[simp] lemma psEps_one : psEps (1 : (DualNum R)⟦X⟧) = 0 := by ext n; cases n <;> simp
@[simp] lemma psEps_add (f g : (DualNum R)⟦X⟧) : psEps (f + g) = psEps f + psEps g := by ext n; simp
@[simp] lemma psEps_sub (f g : (DualNum R)⟦X⟧) : psEps (f - g) = psEps f - psEps g := by ext n; simp
@[simp] lemma psEps_neg (f : (DualNum R)⟦X⟧) : psEps (-f) = -psEps f := by ext n; simp

lemma psEps_mul (f g : (DualNum R)⟦X⟧) :
    psEps (f * g) = psRe f * psEps g + psEps f * psRe g := by
  ext n; simp only [coeff_psEps, map_add, PowerSeries.coeff_mul, sum_eps, mul_eps,
    Finset.sum_add_distrib, coeff_psRe]

lemma psEps_psLift_mul (f : R⟦X⟧) (g : (DualNum R)⟦X⟧) :
    psEps (psLift f * g) = f * psEps g := by
  rw [psEps_mul, psRe_psLift, psEps_psLift, zero_mul, add_zero]

lemma psEps_C_epsGen_mul (f : (DualNum R)⟦X⟧) :
    psEps (PowerSeries.C (epsGen : DualNum R) * f) = psRe f := by ext n; simp

lemma C_epsGen_mul_eq (f : (DualNum R)⟦X⟧) :
    PowerSeries.C (epsGen : DualNum R) * f = PowerSeries.C epsGen * psLift (psRe f) := by
  ext n <;> simp [PowerSeries.coeff_C_mul]

lemma psEps_psSum (f : ℕ → (DualNum R)⟦X⟧) : psEps (psSum f) = psSum (fun n ↦ psEps (f n)) := by
  ext d; simp [coeff_psSum, map_sum]

lemma psRe_invOfUnit {f : (DualNum R)⟦X⟧} (hf : f.constantCoeff = 1) :
    psRe (PowerSeries.invOfUnit f 1) = PowerSeries.invOfUnit (psRe f) 1 := map_invOfUnit_of_eq_one reHom hf
lemma psRe_qPochhammer (a q : (DualNum R)⟦X⟧) (n : ℕ) :
    psRe (qPochhammer a q n) = qPochhammer (psRe a) (psRe q) n := map_qPochhammer psRe a q n
lemma psRe_qPochhammerInf (a q : (DualNum R)⟦X⟧) :
    psRe (qPochhammerInf a q) = qPochhammerInf (psRe a) (psRe q) := map_qPochhammerInf reHom a q
lemma psLift_qPochhammer (a q : R⟦X⟧) (n : ℕ) :
    psLift (qPochhammer a q n) = qPochhammer (psLift a) (psLift q) n := map_qPochhammer psLift a q n
lemma psLift_qPochhammerInf (a q : R⟦X⟧) :
    psLift (qPochhammerInf a q) = qPochhammerInf (psLift a) (psLift q) := map_qPochhammerInf liftHom a q
lemma constantCoeff_psLift {f : R⟦X⟧} (hf : f.constantCoeff = 0) : (psLift f).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_psLift, PowerSeries.coeff_zero_eq_constantCoeff, hf]; rfl
lemma psRe_C (x : DualNum R) : psRe (PowerSeries.C x) = PowerSeries.C x.re := PowerSeries.map_C reHom x
lemma psEps_C_eps (c : R) : psEps (PowerSeries.C (⟨0, c⟩ : DualNum R)) = PowerSeries.C c := by
  ext k; rw [coeff_psEps, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs <;> rfl

lemma psEps_qPochhammer_mul_eps (c : R) {a q : R⟦X⟧} (ha : a.constantCoeff = 0) (N : ℕ) :
    psEps (qPochhammer ((1 + PowerSeries.C (⟨0, c⟩ : DualNum R)) * psLift a) (psLift q) N) =
      -(PowerSeries.C c * qPochhammer a q N *
        ∑ k ∈ Finset.range N, a * q ^ k * PowerSeries.invOfUnit (1 - a * q ^ k) 1) := by
  set t : (DualNum R)⟦X⟧ := 1 + PowerSeries.C ⟨0, c⟩
  have htre : psRe t = 1 := by simp [t, psRe_C]
  have hteps : psEps t = PowerSeries.C c := by ext n; cases n <;> simp [t]
  induction N with
  | zero => simp [qPochhammer_zero]
  | succ N ih =>
    rw [qPochhammer_succ, psEps_mul, ih, psRe_qPochhammer, map_mul, htre, one_mul, psRe_psLift,
      psRe_psLift, map_sub, map_one, map_mul, map_mul, htre, one_mul, map_pow, psRe_psLift, psRe_psLift,
      psEps_sub, psEps_one, zero_sub, show t * psLift a * (psLift q) ^ N = psLift (a * q ^ N) * t by
        rw [map_mul, map_pow]; ring, psEps_psLift_mul, hteps, Finset.sum_range_succ, qPochhammer_succ]
    have hinv := mul_invOfUnit_of_eq_one (u := 1 - a * q ^ N) (by simp [ha])
    linear_combination (PowerSeries.C c * qPochhammer a q N * (a * q ^ N)) * hinv

lemma psEps_qPochhammerInf_mul_eps (c : R) {a q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    psEps (qPochhammerInf ((1 + PowerSeries.C (⟨0, c⟩ : DualNum R)) * psLift a) (psLift q)) =
      -(PowerSeries.C c * qPochhammerInf a q *
        psSum fun k ↦ a * q ^ k * PowerSeries.invOfUnit (1 - a * q ^ k) 1) := by
  have hql := constantCoeff_psLift hq
  have hord : ∀ k d, d < k → (a * q ^ k * PowerSeries.invOfUnit (1 - a * q ^ k) 1).coeff d = 0 :=
    fun k d hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd
  ext d
  rw [coeff_psEps, ← coeff_qPochhammer_eq_coeff_qPochhammerInf hql (by omega : d < d + 1),
    ← coeff_psEps, psEps_qPochhammer_mul_eps c ha (d + 1), map_neg, map_neg]
  congr 1
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun j hj ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)])
    (fun j hj ↦ (coeff_psSum_eq_sum hord (by omega)).symm)

lemma qPochhammer_one_sub_eps (q : R⟦X⟧) (n : ℕ) :
    qPochhammer (1 - PowerSeries.C (epsGen : DualNum R)) (psLift q) (n + 1) =
      PowerSeries.C epsGen * psLift (qPochhammer q q n) := by
  rw [qPochhammer_succ', sub_sub_cancel, C_epsGen_mul_eq, psRe_qPochhammer, map_mul, map_sub,
    map_one, psRe_C, epsGen_re, map_zero, sub_zero, one_mul, psRe_psLift]

lemma one_add_mul_eps_pow (c : R) (n : ℕ) :
    (1 + PowerSeries.C (⟨0, c⟩ : DualNum R) : (DualNum R)⟦X⟧) ^ n =
      1 + PowerSeries.C (⟨0, (n : R) * c⟩ : DualNum R) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, show (⟨0, (0 : R)⟩ : DualNum R) = 0 from rfl, map_zero, add_zero]
  | succ n ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, ← map_mul,
      show (⟨0, (n : R) * c⟩ : DualNum R) * ⟨0, c⟩ = 0 by apply DualNum.ext <;> simp, map_zero, add_zero,
      add_assoc, ← map_add]
    congr 2; apply DualNum.ext <;> simp; ring

end DualNum
end DualNumbers

/-! ### Section 2: Book p. 14 Uchimura Divisor-Lambert Chain (`LN_p014_qs_01`..`03`) -/

section UchimuraBook14

variable {R : Type*} [CommRing R]

/-- Left-hand series of the Book p. 14 Uchimura chain: `∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n`. -/
noncomputable def uchimuraLHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- Alternating polynomial series `∑_{n ≥ 0} (-1)^n q^n (q; q)_n`. -/
noncomputable def uchimuraAltPoly (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) X n

/-- Divisor-generating Lambert series `∑_{n ≥ 1} q^n / (1 - q^n)`. -/
noncomputable def lambertDivisorSum (q : R⟦X⟧) : R⟦X⟧ :=
  psSum fun n ↦ q ^ (n + 1) * PowerSeries.invOfUnit (1 - q ^ (n + 1)) 1

private lemma tri_le_self (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  have h := two_mul_triNat n; unfold triNat at h
  cases n with | zero => simp | succ k => nlinarith

private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h1 := two_mul_triNat n; have h2 := two_mul_triNat (n + 1); unfold triNat at h1 h2
  rw [show n + 1 + 1 = n + 2 by omega] at h2; nlinarith

private lemma qPochhammerInf_mul_invOfUnit {a q : R⟦X⟧} (ha : a.constantCoeff = 0) (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammerInf a q * PowerSeries.invOfUnit (qPochhammer a q n) 1 = qPochhammerInf (a * q ^ n) q := by
  rw [qPochhammerInf_eq_qPochhammer_mul_shift hq n]
  linear_combination qPochhammerInf (a * q ^ n) q * mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one ha n)

private lemma psSum_geom_eq {r : R⟦X⟧} (hr : r.constantCoeff = 0) :
    psSum (fun j ↦ r ^ j) = PowerSeries.invOfUnit (1 - r) 1 := by
  have hcc : (1 - r).constantCoeff = 1 := by simp [hr]
  have hord : ∀ j d, d < j → (r ^ j).coeff d = 0 := fun j d hd ↦ by
    rw [← one_mul (r ^ j)]; exact coeff_mul_pow_eq_zero_of_lt hr hd
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [mul_invOfUnit_of_eq_one hcc, sub_mul, one_mul, ← psSum_mul_left r hord,
    psSum_succ hord, pow_zero, psSum_congr fun n ↦ pow_succ' r n, add_sub_cancel_right]

private lemma qPochhammer_mul_neg_eq_sq (q : R⟦X⟧) (n : ℕ) :
    qPochhammer q q n * qPochhammer (-q) q n = qPochhammer (q ^ 2) (q ^ 2) n := by
  unfold qPochhammer; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_mul, show 2 * k = k + k by omega, pow_add]; ring

private lemma invOfUnit_congr_coeff {u v : R⟦X⟧} (hu : u.constantCoeff = 1) (hv : v.constantCoeff = 1)
    {d : ℕ} (huv : ∀ j ≤ d, u.coeff j = v.coeff j) :
    ∀ j ≤ d, (PowerSeries.invOfUnit u 1).coeff j = (PowerSeries.invOfUnit v 1).coeff j := by
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hdiff : (u * (PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1)).coeff j = 0 := by
      rw [mul_sub, map_sub, mul_invOfUnit_of_eq_one hu,
        coeff_mul_eq_of_forall_coeff_eq (fun s hs ↦ huv s (by omega)) (fun _ _ ↦ rfl),
        mul_invOfUnit_of_eq_one hv, sub_self]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, j)] at hdiff
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff, hu, sub_eq_zero] using hdiff
    · intro p hp hne; have hsum : p.1 + p.2 = j := by simpa using hp
      have hlt : p.2 < j := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [map_sub, ih p.2 hlt (by omega), sub_self, mul_zero]
    · intro hnot; exact absurd (by simp : (0, j) ∈ HasAntidiagonal.antidiagonal j) hnot

private lemma uchimura_p014_qs_01_aux {z q : R⟦X⟧} (hz : z.constantCoeff = 0) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * z ^ n * qPochhammer q q n) =
      psSum (fun n ↦ z ^ n * q ^ (n * (n + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-z) q (n + 1)) 1) := by
  let F : R⟦X⟧ → R⟦X⟧ := fun w ↦ psSum fun n ↦ (-1 : R⟦X⟧) ^ n * w ^ n * qPochhammer q q n
  have hordF : ∀ {w : R⟦X⟧}, w.constantCoeff = 0 → ∀ n d, d < n →
      ((-1 : R⟦X⟧) ^ n * w ^ n * qPochhammer q q n).coeff d = 0 := fun {w} hw n d hd ↦ by
    rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hw hd
  have hstep : ∀ {w : R⟦X⟧}, w.constantCoeff = 0 →
      F w = PowerSeries.invOfUnit (1 + w) 1 + w * q * PowerSeries.invOfUnit (1 + w) 1 * F (w * q) := by
    intro w hw
    have hrec : (1 + w) * F w = 1 + w * q * F (w * q) := by
      have h1 : F w = 1 + psSum fun n ↦ (-1 : R⟦X⟧) ^ (n + 1) * w ^ (n + 1) * qPochhammer q q (n + 1) := by
        dsimp only [F]; rw [psSum_succ (hordF hw), pow_zero, pow_zero, qPochhammer_zero, mul_one, mul_one]
      have h2 : w * F w = psSum fun n ↦ (-1 : R⟦X⟧) ^ n * w ^ (n + 1) * qPochhammer q q n := by
        dsimp only [F]; rw [← psSum_mul_left w (hordF hw)]; exact psSum_congr fun n ↦ by rw [pow_succ]; ring
      rw [add_mul, one_mul, h2, h1, add_assoc, ← psSum_add]
      congr 1; dsimp only [F]; rw [← psSum_mul_left (w * q) (hordF (by simp [hw]))]
      exact psSum_congr fun n ↦ by rw [qPochhammer_succ, pow_succ, pow_succ, mul_pow]; ring
    have hcc : (1 + w).constantCoeff = 1 := by simp [hw]
    have h := congrArg (PowerSeries.invOfUnit (1 + w) 1 * ·) hrec
    rw [← mul_assoc, invOfUnit_mul_of_eq_one hcc, one_mul, mul_add, mul_one] at h; rw [h]; ring
  have hiter : ∀ N : ℕ, F z =
      (∑ k ∈ Finset.range N, z ^ k * q ^ (k * (k + 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-z) q (k + 1)) 1) +
      z ^ N * q ^ (N * (N + 1) / 2) * PowerSeries.invOfUnit (qPochhammer (-z) q N) 1 * F (z * q ^ N) := by
    intro N; induction N with
    | zero => simp [qPochhammer_zero, invOfUnit_one_eq_one]
    | succ N ih =>
      rw [ih, hstep (by simp [hz]), Finset.sum_range_succ, mul_add]
      have hinv : PowerSeries.invOfUnit (qPochhammer (-z) q N) 1 * PowerSeries.invOfUnit (1 + z * q ^ N) 1 =
          PowerSeries.invOfUnit (qPochhammer (-z) q (N + 1)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp [hz]) N) (by simp [hz]),
          qPochhammer_succ, neg_mul, sub_neg_eq_add]
      rw [tri_succ N, pow_add q _ (N + 1), pow_succ z N, pow_succ q N, mul_assoc z (q ^ N) q,
        ← pow_succ q N, ← hinv, add_assoc]; ring
  have hordR : ∀ n d, d < n → (z ^ n * q ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-z) q (n + 1)) 1).coeff d = 0 := fun n d hd ↦ by
    rw [mul_assoc, mul_comm (z ^ n)]; exact coeff_mul_pow_eq_zero_of_lt hz hd
  ext d; change (F z).coeff d = _
  rw [hiter (d + 1), map_add, coeff_psSum_eq_sum hordR (N := d + 1) (by omega),
    show z ^ (d + 1) * q ^ ((d + 1) * (d + 2) / 2) * PowerSeries.invOfUnit (qPochhammer (-z) q (d + 1)) 1 *
      F (z * q ^ (d + 1)) = (q ^ ((d + 1) * (d + 2) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-z) q (d + 1)) 1 * F (z * q ^ (d + 1))) * z ^ (d + 1) by ring,
    coeff_mul_pow_eq_zero_of_lt hz (by omega), add_zero]

/-- Catalog ID: LN_p014_qs_01
Book p. 14, first equality of Ramanujan's `S = (-q; q)_∞` Uchimura chain:
`∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n = 1 + q * ∑_{n ≥ 0} (-1)^n q^n (q; q)_n`. -/
theorem uchimura_p014_qs_01 (R : Type*) [CommRing R] :
    uchimuraLHS R = 1 + (X : R⟦X⟧) * uchimuraAltPoly R := by
  have hord : ∀ n d, d < n → ((X : R⟦X⟧) ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1).coeff d = 0 := fun n d hd ↦ by
    rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (lt_of_lt_of_le hd (tri_le_self n))
  have hord2 : ∀ n d, d < n → ((X : R⟦X⟧) ^ n * X ^ (n * (n + 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1).coeff d = 0 := fun n d hd ↦ by
    rw [mul_assoc, mul_comm ((X : R⟦X⟧) ^ n)]; exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X hd
  unfold uchimuraLHS uchimuraAltPoly
  rw [psSum_succ hord, pow_zero, qPochhammer_zero, invOfUnit_one_eq_one, mul_one,
    uchimura_p014_qs_01_aux (q := (X : R⟦X⟧)) PowerSeries.constantCoeff_X,
    ← psSum_mul_left (X : R⟦X⟧) hord2]
  congr 1; exact psSum_congr fun n ↦ by rw [tri_succ n, pow_add, pow_succ]; ring

/-- Dual Jackson transformation (arbitrary `a`, `c, w, q` with `constantCoeff = 0`). -/
private lemma dual_jackson_transform (a : R⟦X⟧) {c w q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qPochhammerInf c q * qPochhammerInf w q *
      psSum (fun n ↦ qPochhammer a q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1) =
      qPochhammerInf (a * w) q *
        psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m * qPochhammer w q m *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer (a * w) q m) 1) := by
  let F : ℕ → ℕ → R⟦X⟧ := fun n m ↦
    qPochhammer a q n * w ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1 *
      ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * PowerSeries.invOfUnit (qPochhammer q q m) 1 * (c * q ^ n) ^ m)
  have hordA : ∀ n d, d < n → (qPochhammer a q n * w ^ n *
      PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1).coeff d = 0 := fun n d hd ↦ by
    rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hw hd
  have hordSw : ∀ m d, d < m → (psSum fun n ↦ F n m).coeff d = 0 := fun m d hd ↦ by
    rw [coeff_psSum, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [show F n m = (qPochhammer a q n * w ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1 *
      ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * PowerSeries.invOfUnit (qPochhammer q q m) 1 * (q ^ n) ^ m)) *
      c ^ m by dsimp only [F]; rw [mul_pow]; ring]
    exact coeff_mul_pow_eq_zero_of_lt hc hd
  have hL : qPochhammerInf c q * psSum (fun n ↦ qPochhammer a q n * w ^ n *
      PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1) = psSum fun n ↦ psSum (F n) := by
    rw [← psSum_mul_left (qPochhammerInf c q) hordA]; refine psSum_congr fun n ↦ ?_
    rw [← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq n) (constantCoeff_qPochhammer_eq_one hc n),
      show qPochhammerInf c q * (qPochhammer a q n * w ^ n * (PowerSeries.invOfUnit (qPochhammer q q n) 1 *
        PowerSeries.invOfUnit (qPochhammer c q n) 1)) = (qPochhammer a q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer q q n) 1) * (qPochhammerInf c q * PowerSeries.invOfUnit (qPochhammer c q n) 1) by ring,
      qPochhammerInf_mul_invOfUnit hc hq n, ← euler_qBinom_alt hq (by simp [hc]), ← psSum_mul_left _ (fun m d hd ↦
        coeff_mul_pow_eq_zero_of_lt (by simp [hc] : (c * q ^ n).constantCoeff = 0) hd)]
  have hordR : ∀ m d, d < m → ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m * qPochhammer w q m *
      PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer (a * w) q m) 1).coeff d = 0 := fun m d hd ↦ by
    rw [mul_assoc ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m), mul_right_comm]
    exact coeff_mul_pow_eq_zero_of_lt hc hd
  rw [mul_assoc, mul_comm (qPochhammerInf w q), ← mul_assoc, hL, psSum_swap,
    mul_comm _ (qPochhammerInf w q), ← psSum_mul_left (qPochhammerInf w q) hordSw,
    ← psSum_mul_left (qPochhammerInf (a * w) q) hordR]
  refine psSum_congr fun m ↦ ?_
  have hinner : psSum (fun n ↦ F n m) = ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m *
      PowerSeries.invOfUnit (qPochhammer q q m) 1) * qBinomSeries a q (w * q ^ m) := by
    rw [qBinomSeries, ← psSum_mul_left _ (coeff_qBinomTerm_eq_zero_of_lt a q (by simp [hw]))]
    exact psSum_congr fun n ↦ by dsimp only [F, qBinomTerm]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n m]; ring
  have haw : (a * w).constantCoeff = 0 := by simp [hw]
  rw [hinner, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq m) (constantCoeff_qPochhammer_eq_one haw m),
    qPochhammerInf_eq_qPochhammer_mul_shift hq m (a := w),
    show qPochhammer w q m * qPochhammerInf (w * q ^ m) q * ((-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m *
      PowerSeries.invOfUnit (qPochhammer q q m) 1 * qBinomSeries a q (w * q ^ m)) =
      (-1 : R⟦X⟧) ^ m * q ^ (m * (m - 1) / 2) * c ^ m * qPochhammer w q m *
        PowerSeries.invOfUnit (qPochhammer q q m) 1 * (qPochhammerInf (w * q ^ m) q * qBinomSeries a q (w * q ^ m)) by ring,
    qBinom_mul_qPochhammerInf a hq (by simp [hw]), ← mul_assoc a w (q ^ m),
    ← qPochhammerInf_mul_invOfUnit haw hq m]; ring

/-- **Jackson's `₂φ₁` Transformation** (proved via 1-step contraction in `c`, valid for arbitrary `a`). -/
private lemma jackson_transform (a : R⟦X⟧) {c w q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hw : w.constantCoeff = 0) (hq : q.constantCoeff = 0) :
    qPochhammerInf w q *
      psSum (fun n ↦ qPochhammer a q n * w ^ n *
        PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1) =
      qPochhammerInf (a * w) q *
        psSum (fun m ↦ qPochhammer a q m * (c * w) ^ m * q ^ (m * (m - 1)) *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1) := by
  let L : R⟦X⟧ → R⟦X⟧ → R⟦X⟧ := fun a c ↦ qPochhammerInf w q *
    psSum fun n ↦ qPochhammer a q n * w ^ n * PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1
  let Rh : R⟦X⟧ → R⟦X⟧ → R⟦X⟧ := fun a c ↦ qPochhammerInf (a * w) q *
    psSum fun m ↦ qPochhammer a q m * (c * w) ^ m * q ^ (m * (m - 1)) *
      PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1
  let D : R⟦X⟧ → R⟦X⟧ → R⟦X⟧ := fun a c ↦ L a c - Rh a c
  have hordL : ∀ a c n d, d < n → (qPochhammer a q n * w ^ n *
      PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer c q n) 1).coeff d = 0 := fun _ _ _ _ hd ↦ by
    rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hw hd
  have hordR : ∀ a c m d, d < m → (qPochhammer a q m * (c * w) ^ m * q ^ (m * (m - 1)) *
      PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1).coeff d = 0 :=
    fun a c m d hd ↦ by
      rw [mul_pow, show qPochhammer a q m * (c ^ m * w ^ m) * q ^ (m * (m - 1)) *
        PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1 =
        (qPochhammer a q m * c ^ m * q ^ (m * (m - 1)) *
          PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer c q m * qPochhammer (a * w) q m) 1) * w ^ m by ring]
      exact coeff_mul_pow_eq_zero_of_lt hw hd
  have hLrec : ∀ a c, c.constantCoeff = 0 →
      L a c - L a (c * q) = c * w * (1 - a) * PowerSeries.invOfUnit ((1 - c) * (1 - c * q)) 1 * L (a * q) (c * q ^ 2) := by
    intro a c hc'
    have hc1 : (c * q).constantCoeff = 0 := by simp [hc']
    have hc2 : (c * q ^ 2).constantCoeff = 0 := by simp [hc']
    have hcc12 : ((1 - c) * (1 - c * q)).constantCoeff = 1 := by simp [hc']
    dsimp only [L]
    rw [← mul_sub, ← psSum_sub, psSum_succ (fun n d hd ↦ by rw [map_sub, hordL a c n d hd, hordL a (c * q) n d hd, sub_self])]
    simp only [qPochhammer_zero, pow_zero, mul_one, invOfUnit_one_eq_one, sub_self, zero_add]
    rw [mul_left_comm (c * w * (1 - a) * _), ← psSum_mul_left (c * w * (1 - a) * _) (hordL (a * q) (c * q ^ 2))]
    congr 1; refine psSum_congr fun k ↦ ?_
    have hccA : (qPochhammer q q (k + 1) * qPochhammer c q (k + 2)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc']
    apply (isUnit_of_constantCoeff_eq_one hccA).mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one (u := qPochhammer q q (k + 1) * qPochhammer c q (k + 1))
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc'])
    have hi2 := invOfUnit_mul_of_eq_one (u := qPochhammer q q (k + 1) * qPochhammer (c * q) q (k + 1))
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc1])
    have hi3 := invOfUnit_mul_of_eq_one (u := qPochhammer q q k * qPochhammer (c * q ^ 2) q k)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc2])
    have hi4 := invOfUnit_mul_of_eq_one hcc12
    have hq1 : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by rw [qPochhammer_succ, ← pow_succ']
    have hcA := qPochhammer_succ c q (k + 1)
    have hcB := qPochhammer_succ' c q (k + 1)
    have hcC : qPochhammer c q (k + 2) = (1 - c) * (1 - c * q) * qPochhammer (c * q ^ 2) q k := by
      rw [hcB, qPochhammer_succ', mul_assoc c q q, ← sq]; ring
    rw [sub_mul, show qPochhammer a q (k + 1) * w ^ (k + 1) * PowerSeries.invOfUnit (qPochhammer q q (k + 1) *
        qPochhammer c q (k + 1)) 1 * (qPochhammer q q (k + 1) * qPochhammer c q (k + 2)) =
        qPochhammer a q (k + 1) * w ^ (k + 1) * (1 - c * q ^ (k + 1)) by
        rw [hcA]; linear_combination (qPochhammer a q (k + 1) * w ^ (k + 1) * (1 - c * q ^ (k + 1))) * hi1,
      show qPochhammer a q (k + 1) * w ^ (k + 1) * PowerSeries.invOfUnit (qPochhammer q q (k + 1) *
        qPochhammer (c * q) q (k + 1)) 1 * (qPochhammer q q (k + 1) * qPochhammer c q (k + 2)) =
        qPochhammer a q (k + 1) * w ^ (k + 1) * (1 - c) by
        rw [hcB]; linear_combination (qPochhammer a q (k + 1) * w ^ (k + 1) * (1 - c)) * hi2,
      show c * w * (1 - a) * PowerSeries.invOfUnit ((1 - c) * (1 - c * q)) 1 * (qPochhammer (a * q) q k * w ^ k *
        PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer (c * q ^ 2) q k) 1) *
        (qPochhammer q q (k + 1) * qPochhammer c q (k + 2)) =
        c * w * (1 - a) * qPochhammer (a * q) q k * w ^ k * (1 - q ^ (k + 1)) by
        rw [hq1, hcC]
        linear_combination (c * w * (1 - a) * qPochhammer (a * q) q k * w ^ k * (1 - q ^ (k + 1))) * hi3 +
          (c * w * (1 - a) * qPochhammer (a * q) q k * w ^ k * (1 - q ^ (k + 1)) *
            PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer (c * q ^ 2) q k) 1 *
            (qPochhammer q q k * qPochhammer (c * q ^ 2) q k)) * hi4,
      qPochhammer_succ' a q k, pow_succ']; ring
  have hRrec : ∀ a c, c.constantCoeff = 0 →
      Rh a c - Rh a (c * q) = c * w * (1 - a) * PowerSeries.invOfUnit ((1 - c) * (1 - c * q)) 1 * Rh (a * q) (c * q ^ 2) := by
    intro a c hc'
    have hc1 : (c * q).constantCoeff = 0 := by simp [hc']
    have hc2 : (c * q ^ 2).constantCoeff = 0 := by simp [hc']
    have haw0 : (a * w).constantCoeff = 0 := by simp [hw]
    have haqw0 : (a * q * w).constantCoeff = 0 := by simp [hw]
    have hcc12 : ((1 - c) * (1 - c * q)).constantCoeff = 1 := by simp [hc']
    dsimp only [Rh]
    rw [← mul_sub, ← psSum_sub, psSum_succ (fun m d hd ↦ by rw [map_sub, hordR a c m d hd, hordR a (c * q) m d hd, sub_self])]
    simp only [qPochhammer_zero, pow_zero, mul_one, invOfUnit_one_eq_one, sub_self, zero_add]
    rw [show qPochhammerInf (a * w) q = (1 - a * w) * qPochhammerInf (a * q * w) q by
        rw [qPochhammerInf_shift hq, show a * w * q = a * q * w by ring],
      mul_assoc (1 - a * w), mul_left_comm (1 - a * w), mul_left_comm (c * w * (1 - a) * _),
      ← psSum_mul_left (1 - a * w) (fun k d hd ↦ by
        rw [map_sub, hordR a c (k + 1) d (by omega), hordR a (c * q) (k + 1) d (by omega), sub_self]),
      ← psSum_mul_left (c * w * (1 - a) * _) (hordR (a * q) (c * q ^ 2))]
    congr 1; refine psSum_congr fun k ↦ ?_
    have hccA : (qPochhammer q q (k + 1) * qPochhammer c q (k + 2) * qPochhammer (a * w) q (k + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc', constantCoeff_qPochhammer_eq_one haw0]
    apply (isUnit_of_constantCoeff_eq_one hccA).mul_right_cancel
    have hi1 := invOfUnit_mul_of_eq_one (u := qPochhammer q q (k + 1) * qPochhammer c q (k + 1) * qPochhammer (a * w) q (k + 1))
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc', constantCoeff_qPochhammer_eq_one haw0])
    have hi2 := invOfUnit_mul_of_eq_one (u := qPochhammer q q (k + 1) * qPochhammer (c * q) q (k + 1) * qPochhammer (a * w) q (k + 1))
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc1, constantCoeff_qPochhammer_eq_one haw0])
    have hi3 := invOfUnit_mul_of_eq_one (u := qPochhammer q q k * qPochhammer (c * q ^ 2) q k * qPochhammer (a * q * w) q k)
      (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hc2, constantCoeff_qPochhammer_eq_one haqw0])
    have hi4 := invOfUnit_mul_of_eq_one hcc12
    have hq1 : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by rw [qPochhammer_succ, ← pow_succ']
    have hcA := qPochhammer_succ c q (k + 1)
    have hcB := qPochhammer_succ' c q (k + 1)
    have hcC : qPochhammer c q (k + 2) = (1 - c) * (1 - c * q) * qPochhammer (c * q ^ 2) q k := by
      rw [hcB, qPochhammer_succ', mul_assoc c q q, ← sq]; ring
    have haw1 : qPochhammer (a * w) q (k + 1) = (1 - a * w) * qPochhammer (a * q * w) q k := by
      rw [qPochhammer_succ', show a * w * q = a * q * w by ring]
    have hexp : 2 * k + k * (k - 1) = (k + 1) * k := by cases k with | zero => rfl | succ t => simp; ring
    have hpow2 : (c * q ^ 2 * w) ^ k * q ^ (k * (k - 1)) = (c * w) ^ k * q ^ ((k + 1) * k) := by
      rw [show c * q ^ 2 * w = c * w * q ^ 2 by ring, mul_pow, ← pow_mul, mul_assoc, ← pow_add, hexp]
    rw [mul_sub, sub_mul, Nat.add_sub_cancel,
      show (1 - a * w) * (qPochhammer a q (k + 1) * (c * w) ^ (k + 1) * q ^ ((k + 1) * k) *
        PowerSeries.invOfUnit (qPochhammer q q (k + 1) * qPochhammer c q (k + 1) * qPochhammer (a * w) q (k + 1)) 1) *
        (qPochhammer q q (k + 1) * qPochhammer c q (k + 2) * qPochhammer (a * w) q (k + 1)) =
        (1 - a * w) * qPochhammer a q (k + 1) * (c * w) ^ (k + 1) * q ^ ((k + 1) * k) * (1 - c * q ^ (k + 1)) by
        rw [hcA]; linear_combination ((1 - a * w) * qPochhammer a q (k + 1) * (c * w) ^ (k + 1) * q ^ ((k + 1) * k) * (1 - c * q ^ (k + 1))) * hi1,
      show (1 - a * w) * (qPochhammer a q (k + 1) * (c * q * w) ^ (k + 1) * q ^ ((k + 1) * k) *
        PowerSeries.invOfUnit (qPochhammer q q (k + 1) * qPochhammer (c * q) q (k + 1) * qPochhammer (a * w) q (k + 1)) 1) *
        (qPochhammer q q (k + 1) * qPochhammer c q (k + 2) * qPochhammer (a * w) q (k + 1)) =
        (1 - a * w) * qPochhammer a q (k + 1) * (c * q * w) ^ (k + 1) * q ^ ((k + 1) * k) * (1 - c) by
        rw [hcB]; linear_combination ((1 - a * w) * qPochhammer a q (k + 1) * (c * q * w) ^ (k + 1) * q ^ ((k + 1) * k) * (1 - c)) * hi2,
      show c * w * (1 - a) * PowerSeries.invOfUnit ((1 - c) * (1 - c * q)) 1 * (qPochhammer (a * q) q k *
        (c * q ^ 2 * w) ^ k * q ^ (k * (k - 1)) * PowerSeries.invOfUnit (qPochhammer q q k *
        qPochhammer (c * q ^ 2) q k * qPochhammer (a * q * w) q k) 1) *
        (qPochhammer q q (k + 1) * qPochhammer c q (k + 2) * qPochhammer (a * w) q (k + 1)) =
        (1 - a * w) * c * w * (1 - a) * qPochhammer (a * q) q k * ((c * q ^ 2 * w) ^ k * q ^ (k * (k - 1))) * (1 - q ^ (k + 1)) by
        rw [hq1, hcC, haw1]
        linear_combination ((1 - a * w) * c * w * (1 - a) * qPochhammer (a * q) q k * (c * q ^ 2 * w) ^ k *
          q ^ (k * (k - 1)) * (1 - q ^ (k + 1))) * hi3 + ((1 - a * w) * c * w * (1 - a) * qPochhammer (a * q) q k *
          (c * q ^ 2 * w) ^ k * q ^ (k * (k - 1)) * (1 - q ^ (k + 1)) * PowerSeries.invOfUnit (qPochhammer q q k *
          qPochhammer (c * q ^ 2) q k * qPochhammer (a * q * w) q k) 1 *
          (qPochhammer q q k * qPochhammer (c * q ^ 2) q k * qPochhammer (a * q * w) q k)) * hi4,
      qPochhammer_succ' a q k, hpow2,
      show (c * q * w) ^ (k + 1) = (c * w) ^ (k + 1) * q ^ (k + 1) by rw [show c * q * w = c * w * q by ring, mul_pow],
      pow_succ' (c * w) k]; ring
  have hD0 : ∀ a c d, c.constantCoeff = 0 → (D a c).coeff d = 0 := by
    intro a c d; induction d using Nat.strong_induction_on generalizing a c with
    | ind d ih =>
      intro hc'
      have hiter : ∀ N : ℕ, D a c = D a (c * q ^ N) + ∑ j ∈ Finset.range N,
          (c * q ^ j * w * (1 - a) * PowerSeries.invOfUnit ((1 - c * q ^ j) * (1 - c * q ^ (j + 1))) 1) *
            D (a * q) (c * q ^ (j + 2)) := by
        intro N; induction N with
        | zero => simp
        | succ N ihN =>
          rw [ihN, Finset.sum_range_succ, ← add_assoc, add_right_comm]
          have h1 := hLrec a (c * q ^ N) (by simp [hc'])
          have h2 := hRrec a (c * q ^ N) (by simp [hc'])
          rw [mul_assoc c (q ^ N) q, ← pow_succ, mul_assoc c (q ^ N) (q ^ 2), ← pow_add] at h1 h2
          dsimp only [D]; linear_combination h1 - h2
      rw [hiter (d + 1), map_add, map_sum]
      have hsum0 : ∑ j ∈ Finset.range (d + 1),
          (c * q ^ j * w * (1 - a) * PowerSeries.invOfUnit ((1 - c * q ^ j) * (1 - c * q ^ (j + 1))) 1 *
            D (a * q) (c * q ^ (j + 2))).coeff d = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_; have hsum : p.1 + p.2 = d := by simpa using hp
        rcases eq_or_ne p.1 0 with hp1 | hp1
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff]; simp [hc']
        · rw [ih p.2 (by omega) (a * q) (c * q ^ (j + 2)) (by simp [hc']), mul_zero]
      have htail0 : (D a (c * q ^ (d + 1))).coeff d = 0 := by
        dsimp only [D]; rw [map_sub, sub_eq_zero]
        have hcd : (c * q ^ (d + 1)).constantCoeff = 0 := by simp [hc']
        have hP1 : ∀ n j, j ≤ d → (qPochhammer (c * q ^ (d + 1)) q n).coeff j = (1 : R⟦X⟧).coeff j := by
          intro n j hj; induction n with
          | zero => simp [qPochhammer_zero]
          | succ n ihn =>
            rw [qPochhammer_succ, mul_sub, mul_one, map_sub, ihn,
              show qPochhammer (c * q ^ (d + 1)) q n * (c * q ^ (d + 1) * q ^ n) =
                (qPochhammer (c * q ^ (d + 1)) q n * c * q ^ n) * q ^ (d + 1) by ring,
              coeff_mul_pow_eq_zero_of_lt hq (by omega), sub_zero]
        have hinv1 : ∀ n j, j ≤ d →
            (PowerSeries.invOfUnit (qPochhammer q q n * qPochhammer (c * q ^ (d + 1)) q n) 1).coeff j =
            (PowerSeries.invOfUnit (qPochhammer q q n) 1).coeff j := fun n ↦
          invOfUnit_congr_coeff
            (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_eq_one hcd])
            (constantCoeff_qPochhammer_eq_one hq n)
            (fun j hj ↦ by
              rw [coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) (fun t ht ↦ hP1 n t (by omega)), mul_one])
        have hL0 : (L a (c * q ^ (d + 1))).coeff d = (qPochhammerInf (a * w) q).coeff d := by
          rw [← qBinom_mul_qPochhammerInf a hq hw]; dsimp only [L]
          refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦ ?_
          rw [qBinomSeries, coeff_psSum, coeff_psSum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [qBinomTerm]
          rw [mul_right_comm (qPochhammer a q n) (PowerSeries.invOfUnit (qPochhammer q q n) 1)]
          exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun s hs ↦ hinv1 n s (by omega)
        have hR0 : (Rh a (c * q ^ (d + 1))).coeff d = (qPochhammerInf (a * w) q).coeff d := by
          dsimp only [Rh]
          have h1 : ∀ j ≤ d, (psSum fun m ↦ qPochhammer a q m * (c * q ^ (d + 1) * w) ^ m *
              q ^ (m * (m - 1)) * PowerSeries.invOfUnit (qPochhammer q q m *
                qPochhammer (c * q ^ (d + 1)) q m * qPochhammer (a * w) q m) 1).coeff j = (1 : R⟦X⟧).coeff j := by
            intro j hj; rw [coeff_psSum, map_sum, Finset.sum_eq_single 0]
            · simp [qPochhammer_zero, invOfUnit_one_eq_one]
            · intro m _ hm0
              rw [show qPochhammer a q m * (c * q ^ (d + 1) * w) ^ m * q ^ (m * (m - 1)) *
                PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer (c * q ^ (d + 1)) q m *
                  qPochhammer (a * w) q m) 1 = (qPochhammer a q m * (c * w) ^ m * q ^ (m * (m - 1)) *
                PowerSeries.invOfUnit (qPochhammer q q m * qPochhammer (c * q ^ (d + 1)) q m *
                  qPochhammer (a * w) q m) 1) * q ^ ((d + 1) * m) by
                rw [show c * q ^ (d + 1) * w = c * w * q ^ (d + 1) by ring, mul_pow, ← pow_mul]; ring]
              exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith [Nat.pos_of_ne_zero hm0])
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rw [coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) h1, mul_one]
        rw [hL0, hR0]
      rw [hsum0, htail0, add_zero]
  exact sub_eq_zero.mp (by ext d; exact hD0 a c d hc)

/-- **Uchimura's Divisor Identity** for any `q` with `q.constantCoeff = 0`. -/
theorem uchimura_divisor_identity {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    lambertDivisorSum q =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ m * q ^ ((m + 1) * (m + 2) / 2) *
        PowerSeries.invOfUnit (qPochhammer q q (m + 1) * (1 - q ^ (m + 1))) 1 := by
  set t : (DualNum R)⟦X⟧ := 1 + PowerSeries.C (⟨0, (1 : R)⟩ : DualNum R)
  have hql := DualNum.constantCoeff_psLift hq
  have heul := euler_qBinom_zero hql (by rw [map_mul, hql, mul_zero] : (t * DualNum.psLift q).constantCoeff = 0)
  have hreP : DualNum.psRe (qPochhammerInf (t * DualNum.psLift q) (DualNum.psLift q)) = qPochhammerInf q q := by
    rw [DualNum.psRe_qPochhammerInf, map_mul, show DualNum.psRe t = 1 by simp [t, DualNum.psRe_C],
      one_mul, DualNum.psRe_psLift]
  have hreS : DualNum.psRe (psSum fun n ↦
      PowerSeries.invOfUnit (qPochhammer (DualNum.psLift q) (DualNum.psLift q) n) 1 * (t * DualNum.psLift q) ^ n) =
      PowerSeries.invOfUnit (qPochhammerInf q q) 1 := by
    have hreE := congrArg DualNum.psRe heul
    rw [map_mul, map_one, hreP] at hreE
    exact (isUnit_qPochhammerInf hq).mul_left_cancel (hreE.trans (mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hq)).symm)
  have hepsP : DualNum.psEps (qPochhammerInf (t * DualNum.psLift q) (DualNum.psLift q)) =
      -(qPochhammerInf q q * lambertDivisorSum q) := by
    have h := DualNum.psEps_qPochhammerInf_mul_eps (1 : R) hq hq
    rw [map_one, one_mul] at h; rw [h]; congr 2; exact psSum_congr fun k ↦ by rw [← pow_succ']
  have hepsS : DualNum.psEps (psSum fun n ↦
      PowerSeries.invOfUnit (qPochhammer (DualNum.psLift q) (DualNum.psLift q) n) 1 * (t * DualNum.psLift q) ^ n) =
      psSum fun n ↦ (n : R⟦X⟧) * q ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1 := by
    rw [DualNum.psEps_psSum]; refine psSum_congr fun n ↦ ?_
    have hinvL : PowerSeries.invOfUnit (qPochhammer (DualNum.psLift q) (DualNum.psLift q) n) 1 =
        DualNum.psLift (PowerSeries.invOfUnit (qPochhammer q q n) 1) := by
      rw [← DualNum.psLift_qPochhammer]; exact (map_invOfUnit_of_eq_one DualNum.liftHom (constantCoeff_qPochhammer_eq_one hq n)).symm
    rw [hinvL, mul_pow, DualNum.one_add_mul_eps_pow (1 : R) n, mul_one,
      show DualNum.psLift (PowerSeries.invOfUnit (qPochhammer q q n) 1) *
        ((1 + PowerSeries.C (⟨0, (n : R)⟩ : DualNum R)) * (DualNum.psLift q) ^ n) =
        DualNum.psLift (PowerSeries.invOfUnit (qPochhammer q q n) 1 * q ^ n) *
          (1 + PowerSeries.C (⟨0, (n : R)⟩ : DualNum R)) by rw [map_mul, map_pow]; ring,
      DualNum.psEps_psLift_mul, DualNum.psEps_add, DualNum.psEps_one, zero_add,
      DualNum.psEps_C_eps (n : R), map_natCast]; ring
  have hA := congrArg DualNum.psEps heul
  rw [DualNum.psEps_mul, DualNum.psEps_one, hreP, hreS, hepsP, hepsS] at hA
  have hstep1 : lambertDivisorSum q = psSum fun n ↦ (n : R⟦X⟧) * q ^ n * qPochhammerInf (q * q ^ n) q := by
    have hmul : lambertDivisorSum q = qPochhammerInf q q *
        psSum fun n ↦ (n : R⟦X⟧) * q ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1 := by
      linear_combination -hA - lambertDivisorSum q * mul_invOfUnit_of_eq_one (constantCoeff_qPochhammerInf_eq_one hq)
    rw [hmul, ← psSum_mul_left (qPochhammerInf q q) (fun n d hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd)]
    refine psSum_congr fun n ↦ ?_
    rw [show qPochhammerInf q q * ((n : R⟦X⟧) * q ^ n * PowerSeries.invOfUnit (qPochhammer q q n) 1) =
      (n : R⟦X⟧) * q ^ n * (qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q n) 1) by ring,
      qPochhammerInf_mul_invOfUnit hq hq n]
  have hstep2 : psSum (fun n ↦ (n : R⟦X⟧) * q ^ n * qPochhammerInf (q * q ^ n) q) =
      psSum fun j ↦ 1 - qPochhammerInf (q * q ^ j) q := by
    have hord2 : ∀ j d, d < j → (1 - qPochhammerInf (q * q ^ j) q).coeff d = 0 := fun j d hd ↦ by
      rw [map_sub, ← coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega : d < d + 1)]
      have h1 : ∀ N, (qPochhammer (q * q ^ j) q N).coeff d = (1 : R⟦X⟧).coeff d := fun N ↦ by
        induction N with
        | zero => simp [qPochhammer_zero]
        | succ N ih =>
          rw [qPochhammer_succ, mul_sub, mul_one, map_sub, ih,
            show qPochhammer (q * q ^ j) q N * (q * q ^ j * q ^ N) =
              (qPochhammer (q * q ^ j) q N * q * q ^ N) * q ^ j by ring,
            coeff_mul_pow_eq_zero_of_lt hq hd, sub_zero]
      rw [h1 (d + 1), sub_self]
    ext d
    rw [coeff_psSum_eq_sum (fun n d hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hq hd) (N := d + 2) (by omega),
      coeff_psSum_eq_sum hord2 (N := d + 1) (by omega)]
    have hsum : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 - qPochhammerInf (q * q ^ j) q) =
        (∑ n ∈ Finset.range (M + 1), (n : R⟦X⟧) * q ^ n * qPochhammerInf (q * q ^ n) q) +
        (M : R⟦X⟧) * (1 - qPochhammerInf (q * q ^ M) q) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (n := M + 1), ih]
        have hs := qPochhammerInf_shift (a := q * q ^ M) hq
        rw [show q * q ^ M * q = q * q ^ (M + 1) by rw [pow_succ]; ring,
          show 1 - q * q ^ M = 1 - q ^ (M + 1) by rw [pow_succ']] at hs
        push_cast; linear_combination -((M : R⟦X⟧) + 1) * hs
    rw [hsum (d + 1), map_add, show ((d + 1 : ℕ) : R⟦X⟧) = PowerSeries.C ((d + 1 : ℕ) : R) by simp,
      PowerSeries.coeff_C_mul, hord2 (d + 1) d (by omega), mul_zero, add_zero]
  rw [hstep1, hstep2]
  let H : ℕ → ℕ → R⟦X⟧ := fun j m ↦ (-1 : R⟦X⟧) ^ m * q ^ ((m + 1) * (m + 2) / 2) *
    PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1 * (q ^ (m + 1)) ^ j
  have h1 : (psSum fun j ↦ 1 - qPochhammerInf (q * q ^ j) q) = psSum fun j ↦ psSum (H j) := by
    refine psSum_congr fun j ↦ ?_
    rw [← euler_qBinom_alt hq (by simp [hq]),
      psSum_succ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt (by simp [hq] : (q * q ^ j).constantCoeff = 0) hd)]
    simp only [qPochhammer_zero, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one, invOfUnit_one_eq_one, sub_add_cancel_left]
    rw [← psSum_neg]; refine psSum_congr fun m ↦ ?_; dsimp only [H]
    rw [pow_succ (-1 : R⟦X⟧) m, mul_pow, ← pow_mul, ← pow_mul, mul_comm j (m + 1), Nat.add_sub_cancel,
      ← show q ^ ((m + 1) * m / 2) * q ^ (m + 1) = q ^ ((m + 1) * (m + 2) / 2) by
        rw [← pow_add, mul_comm (m + 1) m, ← tri_succ m]]; ring
  rw [h1, psSum_swap]; refine psSum_congr fun m ↦ ?_
  have hordJ : ∀ j d, d < j → ((q ^ (m + 1)) ^ j).coeff d = 0 := fun j d hd ↦ by
    rw [← pow_mul, ← one_mul (q ^ ((m + 1) * j))]; exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
  rw [show (fun j ↦ H j m) = fun j ↦ ((-1 : R⟦X⟧) ^ m * q ^ ((m + 1) * (m + 2) / 2) *
      PowerSeries.invOfUnit (qPochhammer q q (m + 1)) 1) * (q ^ (m + 1)) ^ j from rfl,
    psSum_mul_left _ hordJ, psSum_geom_eq (by simp [hq]), mul_assoc,
    invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq _) (by simp [hq])]

private lemma uchimuraLHS_eq_S_mul_series (R : Type*) [CommRing R] :
    uchimuraLHS R = qPochhammerInf (-X : R⟦X⟧) X *
      (1 + (2 : R⟦X⟧) * psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 + (X : R⟦X⟧) ^ (m + 1))) 1) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hDJ := dual_jackson_transform (-1 : R⟦X⟧) (c := -X) (w := X) (q := X) hnX hX hX
  rw [neg_one_mul] at hDJ
  have hLHS_2phi1 : uchimuraLHS R = qPochhammerInf (X : R⟦X⟧) X *
      psSum (fun n ↦ qPochhammer (-1 : R⟦X⟧) X n * (X : R⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n * qPochhammer (-X : R⟦X⟧) X n) 1) := by
    apply (isUnit_qPochhammerInf hnX).mul_left_cancel
    rw [← mul_assoc, hDJ]; congr 1; unfold uchimuraLHS; refine psSum_congr fun m ↦ ?_
    have hccQ := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hX m
    have hsign : (-1 : R⟦X⟧) ^ m * (-X : R⟦X⟧) ^ m = (X : R⟦X⟧) ^ m := by
      rw [show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    have hexp : m * (m - 1) / 2 + m = m * (m + 1) / 2 := by
      cases m with | zero => rfl | succ k => rw [Nat.add_sub_cancel, mul_comm (k + 1) k, ← tri_succ k]
    rw [← invOfUnit_mul_invOfUnit hccQ (constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧)) hnX m), ← hexp, pow_add, ← hsign]
    linear_combination -((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ (m * (m - 1) / 2) * (-X : R⟦X⟧) ^ m *
      PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X m) 1) * mul_invOfUnit_of_eq_one hccQ
  have hJ := jackson_transform (-1 : R⟦X⟧) (c := -X) (w := X) (q := X) hnX hX hX
  rw [neg_one_mul] at hJ; rw [hLHS_2phi1, hJ]; congr 1
  rw [psSum_succ (fun m d hd ↦ by
      rw [show (-X : R⟦X⟧) * X = (-1 : R⟦X⟧) * X * X by ring, mul_pow, mul_pow,
        show qPochhammer (-1 : R⟦X⟧) X m * ((-1 : R⟦X⟧) ^ m * X ^ m * X ^ m) * X ^ (m * (m - 1)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m) 1 =
          (qPochhammer (-1 : R⟦X⟧) X m * (-1 : R⟦X⟧) ^ m * X ^ m * X ^ (m * (m - 1)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m * qPochhammer (-X : R⟦X⟧) X m) 1) * X ^ m by ring]
      exact coeff_mul_pow_eq_zero_of_lt hX hd)]
  simp only [qPochhammer_zero, Nat.zero_mul, pow_zero, mul_one, invOfUnit_one_eq_one]
  rw [← psSum_mul_left (2 : R⟦X⟧) (fun m d hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hX (by nlinarith))]
  congr 1; refine psSum_congr fun m ↦ ?_
  have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hX2]
  have hcc3 : (qPochhammer (X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hX, constantCoeff_qPochhammer_eq_one hnX]
  have hrel : qPochhammer (-X : R⟦X⟧) X m * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) *
        qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1 := by
    apply (isUnit_of_constantCoeff_eq_one hcc2).mul_left_cancel
    have hP : qPochhammer (X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1) =
        (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) * qPochhammer (-X : R⟦X⟧) X m := by
      rw [qPochhammer_mul_neg_eq_sq, qPochhammer_succ (-X : R⟦X⟧) X m, neg_mul, sub_neg_eq_add, ← pow_succ']; ring
    rw [← mul_assoc, mul_invOfUnit_of_eq_one hcc2, ← hP, mul_invOfUnit_of_eq_one hcc3]
  rw [show qPochhammer (-1 : R⟦X⟧) X (m + 1) = (2 : R⟦X⟧) * qPochhammer (-X : R⟦X⟧) X m by rw [qPochhammer_succ', neg_one_mul]; ring,
    show (-X : R⟦X⟧) * X = (-1 : R⟦X⟧) * X ^ 2 by ring, mul_pow, ← pow_mul, Nat.add_sub_cancel,
    show (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m by ring, pow_add, ← hrel]; ring

/-- Catalog ID: LN_p014_qs_03
Book p. 14, third equality of Ramanujan's `S = (-q; q)_∞` Uchimura chain:
`∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n =
  S + 2 ∑_{n ≥ 1} (S - 1/(q; q²)_n) - 2 S ∑_{n ≥ 1} q^{2n}/(1 - q^{2n})`, `S = (-q; q)_∞`. -/
theorem uchimura_p014_qs_03 (R : Type*) [CommRing R] :
    uchimuraLHS R =
      qPochhammerInf (-X : R⟦X⟧) X +
        (2 : R⟦X⟧) * psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) X -
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) -
        (2 : R⟦X⟧) * qPochhammerInf (-X : R⟦X⟧) X * lambertDivisorSum ((X : R⟦X⟧) ^ 2) := by
  set S : R⟦X⟧ := qPochhammerInf (-X : R⟦X⟧) X
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have htail_eq : ∀ n : ℕ, S - PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 =
      S * (1 - qPochhammerInf ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2)) := by
    intro n; have hcc := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX (n + 1)
    have hprod : S * qPochhammerInf ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2) =
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
      rw [mul_invOfUnit_of_eq_one hcc, mul_left_comm, ← qPochhammerInf_eq_qPochhammer_mul_shift hX2 (n + 1),
        mul_comm, euler_odd_distinct R]
    rw [mul_sub, mul_one, hprod]
  have hordT : ∀ n d, d < n → (1 - qPochhammerInf ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2)).coeff d = 0 := by
    intro n d hd; rw [map_sub, ← coeff_qPochhammer_eq_coeff_qPochhammerInf hX2 (by omega : d < d + 1)]
    have h1 : ∀ N, (qPochhammer ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2) N).coeff d = (1 : R⟦X⟧).coeff d := by
      intro N; induction N with
      | zero => simp [qPochhammer_zero]
      | succ N ih =>
        rw [qPochhammer_succ, mul_sub, mul_one, map_sub, ih,
          show qPochhammer ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2) N * (X * (X ^ 2) ^ (n + 1) * (X ^ 2) ^ N) =
            (qPochhammer ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2) N * X * (X ^ 2) ^ N) * (X ^ 2) ^ (n + 1) by ring,
          coeff_mul_pow_eq_zero_of_lt hX2 (by omega), sub_zero]
    rw [h1 (d + 1), sub_self]
  let K : ℕ → ℕ → R⟦X⟧ := fun n m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 3)) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) 1 * (((X : R⟦X⟧) ^ 2) ^ (m + 1)) ^ n
  have hsumT : psSum (fun n ↦ 1 - qPochhammerInf ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2)) =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 3)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1 := by
    have hK1 : (psSum fun n ↦ 1 - qPochhammerInf ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)) (X ^ 2)) =
        psSum fun n ↦ psSum (K n) := by
      refine psSum_congr fun n ↦ ?_
      rw [← euler_qBinom_alt hX2 (by simp),
        psSum_succ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt (by simp : ((X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ (n + 1)).constantCoeff = 0) hd)]
      simp only [qPochhammer_zero, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one, invOfUnit_one_eq_one, sub_add_cancel_left]
      rw [← psSum_neg]; refine psSum_congr fun m ↦ ?_; dsimp only [K]
      rw [pow_succ (-1 : R⟦X⟧) m, mul_pow, pow_succ ((X : R⟦X⟧) ^ 2) n, mul_pow, ← pow_mul ((X : R⟦X⟧) ^ 2) n,
        ← pow_mul ((X : R⟦X⟧) ^ 2) (m + 1) n, mul_comm n (m + 1), Nat.add_sub_cancel,
        ← pow_mul (X : R⟦X⟧) 2 ((m + 1) * m / 2), ← pow_mul (X : R⟦X⟧) 2 (m + 1)]
      have hexp : 2 * ((m + 1) * m / 2) + (m + 1) + 2 * (m + 1) = (m + 1) * (m + 3) := by
        have h1 := two_mul_triNat m; unfold triNat at h1; rw [mul_comm (m + 1) m]; nlinarith
      rw [← hexp, pow_add, pow_add]; ring
    rw [hK1, psSum_swap]; refine psSum_congr fun m ↦ ?_
    have hordN : ∀ n d, d < n → ((((X : R⟦X⟧) ^ 2) ^ (m + 1)) ^ n).coeff d = 0 := fun n d hd ↦ by
      rw [← pow_mul, ← one_mul (((X : R⟦X⟧) ^ 2) ^ ((m + 1) * n))]; exact coeff_mul_pow_eq_zero_of_lt hX2 (by nlinarith)
    rw [show (fun n ↦ K n m) = fun n ↦ ((-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 3)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1)) 1) * (((X : R⟦X⟧) ^ 2) ^ (m + 1)) ^ n from rfl,
      psSum_mul_left _ hordN, psSum_geom_eq (by simp), mul_assoc,
      invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hX2 _) (by simp)]
  rw [uchimuraLHS_eq_S_mul_series R, psSum_congr htail_eq, psSum_mul_left S hordT, hsumT, uchimura_divisor_identity hX2]
  have hsub : (psSum fun m ↦ (-1 : R⟦X⟧) ^ m * (X : R⟦X⟧) ^ ((m + 1) * (m + 3)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1) -
      (psSum fun m ↦ (-1 : R⟦X⟧) ^ m * ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * (m + 2) / 2) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1) =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1 := by
    rw [← psSum_sub]; refine psSum_congr fun m ↦ ?_
    have h2tri : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := two_mul_triNat (m + 1)
    have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hX2]
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hX2]
    have hrel : (1 - (X : R⟦X⟧) ^ (m + 1)) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1 =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc1).mul_left_cancel
      have hP : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1)) =
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) * (1 - (X : R⟦X⟧) ^ (m + 1)) := by
        rw [← pow_mul, show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]; ring
      rw [← mul_assoc, ← hP, mul_invOfUnit_of_eq_one hcc2, mul_invOfUnit_of_eq_one hcc1]
    rw [← pow_mul (X : R⟦X⟧) 2 ((m + 1) * (m + 2) / 2), h2tri,
      show (m + 1) * (m + 3) = (m + 1) * (m + 2) + (m + 1) by ring, pow_add, pow_succ (-1 : R⟦X⟧) m, ← hrel]; ring
  linear_combination -(2 : R⟦X⟧) * S * hsub

private lemma uchimura_p014_qs_02_contract (t : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) :
    1 + psSum (fun n ↦ q ^ (n + 1) * qPochhammer (-q) q n * t ^ (n + 1)) =
      psSum fun m ↦ q ^ (m * (m + 1) / 2) * t ^ m * PowerSeries.invOfUnit (qPochhammer (t * q) q m) 1 := by
  let F : R⟦X⟧ → R⟦X⟧ := fun w ↦ 1 + psSum fun n ↦ q ^ (n + 1) * qPochhammer (-q) q n * w ^ (n + 1)
  have hordF : ∀ w n d, d < n → (q ^ (n + 1) * qPochhammer (-q) q n * w ^ (n + 1)).coeff d = 0 :=
    fun w n d hd ↦ by rw [mul_assoc, mul_comm (q ^ (n + 1))]; exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hstep : ∀ w : R⟦X⟧, F w = 1 + w * q * PowerSeries.invOfUnit (1 - w * q) 1 * F (w * q) := by
    intro w
    have hrec : (1 - w * q) * F w = 1 - w * q + w * q * F (w * q) := by
      have h1 : F w = 1 + q * w + psSum fun n ↦ q ^ (n + 2) * qPochhammer (-q) q (n + 1) * w ^ (n + 2) := by
        dsimp only [F]; rw [psSum_succ (hordF w), pow_one, qPochhammer_zero, pow_one, mul_one, add_assoc]
      have h2 : w * q * psSum (fun n ↦ q ^ (n + 1) * qPochhammer (-q) q n * w ^ (n + 1)) =
          psSum fun n ↦ q ^ (n + 2) * qPochhammer (-q) q n * w ^ (n + 2) := by
        rw [← psSum_mul_left (w * q) (hordF w)]
        exact psSum_congr fun n ↦ by rw [pow_succ q (n + 1), pow_succ w (n + 1)]; ring
      have h3 : w * q * psSum (fun n ↦ q ^ (n + 1) * qPochhammer (-q) q n * (w * q) ^ (n + 1)) =
          psSum fun n ↦ q ^ (2 * n + 3) * qPochhammer (-q) q n * w ^ (n + 2) := by
        rw [← psSum_mul_left (w * q) (hordF (w * q))]
        exact psSum_congr fun n ↦ by
          rw [mul_pow, pow_succ w (n + 1), show 2 * n + 3 = (n + 1) + (n + 1) + 1 by omega, pow_add, pow_add, pow_one]; ring
      have hsub : (psSum fun n ↦ q ^ (n + 2) * qPochhammer (-q) q (n + 1) * w ^ (n + 2)) -
          (psSum fun n ↦ q ^ (n + 2) * qPochhammer (-q) q n * w ^ (n + 2)) =
          psSum fun n ↦ q ^ (2 * n + 3) * qPochhammer (-q) q n * w ^ (n + 2) := by
        rw [← psSum_sub]; exact psSum_congr fun n ↦ by
          rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ', show 2 * n + 3 = (n + 2) + (n + 1) by omega, pow_add]; ring
      rw [sub_mul, one_mul]; conv_lhs => arg 1; rw [h1]
      dsimp only [F]; rw [mul_add, mul_one, mul_add, mul_one, h2, h3]; linear_combination hsub
    have hcc : (1 - w * q).constantCoeff = 1 := by simp [hq]
    have h := congrArg (PowerSeries.invOfUnit (1 - w * q) 1 * ·) hrec
    rw [← mul_assoc, invOfUnit_mul_of_eq_one hcc, one_mul, mul_add, invOfUnit_mul_of_eq_one hcc] at h; rw [h]; ring
  have hiter : ∀ N : ℕ, F t =
      (∑ m ∈ Finset.range N, q ^ (m * (m + 1) / 2) * t ^ m * PowerSeries.invOfUnit (qPochhammer (t * q) q m) 1) +
      q ^ (N * (N + 1) / 2) * t ^ N * PowerSeries.invOfUnit (qPochhammer (t * q) q N) 1 * F (t * q ^ N) := by
    intro N; induction N with
    | zero => simp [qPochhammer_zero, invOfUnit_one_eq_one]
    | succ N ih =>
      rw [ih, hstep (t * q ^ N), Finset.sum_range_succ, mul_add, mul_one, add_assoc]
      congr 2
      have hinv : PowerSeries.invOfUnit (qPochhammer (t * q) q N) 1 * PowerSeries.invOfUnit (1 - t * q ^ (N + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer (t * q) q (N + 1)) 1 := by
        rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp [hq]) N) (by simp [hq]),
          qPochhammer_succ, show t * q * q ^ N = t * q ^ (N + 1) by rw [pow_succ']; ring]
      rw [tri_succ N, pow_add q _ (N + 1), pow_succ t N, mul_assoc t (q ^ N) q, ← pow_succ q N,
        show q ^ (N * (N + 1) / 2) * t ^ N * PowerSeries.invOfUnit (qPochhammer (t * q) q N) 1 *
          (t * q ^ (N + 1) * PowerSeries.invOfUnit (1 - t * q ^ (N + 1)) 1 * F (t * q ^ (N + 1))) =
          q ^ (N * (N + 1) / 2) * q ^ (N + 1) * (t ^ N * t) *
            (PowerSeries.invOfUnit (qPochhammer (t * q) q N) 1 * PowerSeries.invOfUnit (1 - t * q ^ (N + 1)) 1) *
            F (t * q ^ (N + 1)) by ring, hinv]
  have hordR : ∀ m d, d < m → (q ^ (m * (m + 1) / 2) * t ^ m *
      PowerSeries.invOfUnit (qPochhammer (t * q) q m) 1).coeff d = 0 := fun m d hd ↦ by
    rw [mul_assoc, mul_comm (q ^ _)]; exact coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le hd (tri_le_self m))
  ext d; change (F t).coeff d = _
  rw [hiter (d + 1), map_add, coeff_psSum_eq_sum hordR (N := d + 1) (by omega),
    show q ^ ((d + 1) * (d + 2) / 2) * t ^ (d + 1) * PowerSeries.invOfUnit (qPochhammer (t * q) q (d + 1)) 1 *
      F (t * q ^ (d + 1)) = (t ^ (d + 1) * PowerSeries.invOfUnit (qPochhammer (t * q) q (d + 1)) 1 *
      F (t * q ^ (d + 1))) * q ^ ((d + 1) * (d + 2) / 2) by ring,
    coeff_mul_pow_eq_zero_of_lt hq (lt_of_lt_of_le (by omega) (tri_le_self (d + 1))), add_zero]

private lemma uchimura_p014_qs_02_dual_rel (R : Type*) [CommRing R] :
    (psSum fun n ↦ qPochhammerInf (-X : R⟦X⟧) X - qPochhammer (-X : R⟦X⟧) X n) -
      qPochhammerInf (-X : R⟦X⟧) X * lambertDivisorSum (X : R⟦X⟧) =
    qPochhammerInf (-X : R⟦X⟧) X *
      ((psSum fun k ↦ (X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) -
        lambertDivisorSum (X : R⟦X⟧) -
        psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1) := by
  set S : R⟦X⟧ := qPochhammerInf (-X : R⟦X⟧) X
  set P : R⟦X⟧ := qPochhammerInf (X : R⟦X⟧) X
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hnX : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  set t : (DualNum R)⟦X⟧ := 1 - PowerSeries.C (DualNum.epsGen : DualNum R)
  set qL : (DualNum R)⟦X⟧ := DualNum.psLift (X : R⟦X⟧)
  have hqL : qL.constantCoeff = 0 := DualNum.constantCoeff_psLift hX
  have htq0 : (t * qL).constantCoeff = 0 := by rw [map_mul, hqL, mul_zero]
  have hntq0 : (-t * qL).constantCoeff = 0 := by rw [map_mul, hqL, mul_zero]
  have htre : DualNum.psRe t = 1 := by simp [t, DualNum.psRe_C]
  have h1m : t = 1 + PowerSeries.C (⟨0, (-1 : R)⟩ : DualNum R) := by
    dsimp only [t]; rw [sub_eq_add_neg, ← map_neg]; congr 2; apply DualNum.ext <;> simp
  have hre_tq : DualNum.psRe (qPochhammerInf (t * qL) qL) = P := by
    rw [DualNum.psRe_qPochhammerInf, map_mul, htre, one_mul, DualNum.psRe_psLift]
  have heps_tq : DualNum.psEps (qPochhammerInf (t * qL) qL) = P * lambertDivisorSum (X : R⟦X⟧) := by
    rw [h1m, DualNum.psEps_qPochhammerInf_mul_eps (-1 : R) hX hX, map_neg, map_one, neg_mul, one_mul, neg_mul, neg_neg]
    congr 1; exact psSum_congr fun k ↦ by rw [← pow_succ']
  have hre_ntq : DualNum.psRe (qPochhammerInf (-t * qL) qL) = S := by
    rw [DualNum.psRe_qPochhammerInf, map_mul, map_neg, htre, DualNum.psRe_psLift, neg_one_mul]
  have heps_ntq : DualNum.psEps (qPochhammerInf (-t * qL) qL) =
      -(S * psSum fun k ↦ (X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) := by
    rw [show -t * qL = (1 + PowerSeries.C (⟨0, (-1 : R)⟩ : DualNum R)) * DualNum.psLift (-X : R⟦X⟧) by rw [← h1m, map_neg]; ring,
      DualNum.psEps_qPochhammerInf_mul_eps (-1 : R) hnX hX, map_neg, map_one, neg_mul, one_mul, neg_mul, neg_neg,
      ← mul_neg, ← psSum_neg]
    congr 1; exact psSum_congr fun k ↦ by rw [neg_mul, ← pow_succ', sub_neg_eq_add]; ring
  set G : (DualNum R)⟦X⟧ := psSum fun n ↦ qPochhammer t qL n * qL ^ n *
    PowerSeries.invOfUnit (qPochhammer qL qL n * qPochhammer (-t * qL) qL n) 1
  have hre_eps_zero : ∀ f : ℕ → (DualNum R)⟦X⟧,
      DualNum.psRe (psSum fun n ↦ qPochhammer t qL (n + 1) * f n) = 0 := fun f ↦ by
    rw [DualNum.psRe, map_psSum]
    have hz : ∀ n, PowerSeries.map DualNum.reHom (qPochhammer t qL (n + 1) * f n) = 0 := fun n ↦ by
      rw [DualNum.qPochhammer_one_sub_eps (X : R⟦X⟧) n, map_mul, map_mul, PowerSeries.map_C,
        show DualNum.reHom (DualNum.epsGen : DualNum R) = 0 from rfl, map_zero, zero_mul, zero_mul]
    rw [psSum_congr hz]; ext d; simp [coeff_psSum]
  have hreG : DualNum.psRe G = 1 := by
    dsimp only [G]
    rw [psSum_succ (fun n d hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hqL hd)]
    simp only [qPochhammer_zero, pow_zero, mul_one, invOfUnit_one_eq_one, map_add, map_one]
    rw [show (fun n ↦ qPochhammer t qL (n + 1) * qL ^ (n + 1) *
      PowerSeries.invOfUnit (qPochhammer qL qL (n + 1) * qPochhammer (-t * qL) qL (n + 1)) 1) =
      (fun n ↦ qPochhammer t qL (n + 1) * (qL ^ (n + 1) *
      PowerSeries.invOfUnit (qPochhammer qL qL (n + 1) * qPochhammer (-t * qL) qL (n + 1)) 1)) by funext n; ring,
      hre_eps_zero, add_zero]
  set F : (DualNum R)⟦X⟧ := 1 + psSum fun n ↦ qL ^ (n + 1) * qPochhammer (-qL) qL n * t ^ (n + 1)
  have hDJ : qPochhammerInf (-t * qL) qL * qPochhammerInf qL qL * G = qPochhammerInf (t * qL) qL * F := by
    rw [dual_jackson_transform t hntq0 hqL hqL]; congr 1; dsimp only [F]; rw [uchimura_p014_qs_02_contract t hqL]
    refine psSum_congr fun m ↦ ?_
    have hccQ := constantCoeff_qPochhammer_eq_one (q := qL) hqL m
    have hsign : (-1 : (DualNum R)⟦X⟧) ^ m * (-t * qL) ^ m = t ^ m * qL ^ m := by
      rw [show -t * qL = (-1 : (DualNum R)⟦X⟧) * (t * qL) by ring, mul_pow, ← mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul, mul_pow]
    have hexp : m * (m - 1) / 2 + m = m * (m + 1) / 2 := by
      cases m with | zero => rfl | succ k => rw [Nat.add_sub_cancel, mul_comm (k + 1) k, ← tri_succ k]
    rw [← invOfUnit_mul_invOfUnit hccQ (constantCoeff_qPochhammer_eq_one htq0 m), ← hexp, pow_add,
      show (-1 : (DualNum R)⟦X⟧) ^ m * qL ^ (m * (m - 1) / 2) * (-t * qL) ^ m * qPochhammer qL qL m *
        (PowerSeries.invOfUnit (qPochhammer qL qL m) 1 * PowerSeries.invOfUnit (qPochhammer (t * qL) qL m) 1) =
        qL ^ (m * (m - 1) / 2) * ((-1 : (DualNum R)⟦X⟧) ^ m * (-t * qL) ^ m) *
          (qPochhammer qL qL m * PowerSeries.invOfUnit (qPochhammer qL qL m) 1) *
          PowerSeries.invOfUnit (qPochhammer (t * qL) qL m) 1 by ring, hsign, mul_invOfUnit_of_eq_one hccQ, mul_one]; ring
  have hreF : DualNum.psRe F = S := by
    have h1 : DualNum.psRe F = 1 + psSum fun n ↦ (X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n := by
      dsimp only [F]; rw [map_add, map_one, DualNum.psRe, map_psSum]; congr 1; refine psSum_congr fun n ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_qPochhammer, map_neg]
      change (DualNum.psRe qL) ^ (n + 1) * qPochhammer (-DualNum.psRe qL) (DualNum.psRe qL) n * (DualNum.psRe t) ^ (n + 1) = _
      rw [DualNum.psRe_psLift, htre, one_pow, mul_one]
    rw [h1]; ext d
    rw [map_add, coeff_psSum_eq_sum (fun n d hd ↦ by rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hX (by omega))
      (N := d + 1) (by omega), ← coeff_qPochhammer_eq_coeff_qPochhammerInf hX (by omega : d < d + 1), ← map_add]
    have htel : ∀ M, (1 : R⟦X⟧) + ∑ n ∈ Finset.range M, (X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n =
        qPochhammer (-X : R⟦X⟧) X M := fun M ↦ by
      induction M with
      | zero => simp [qPochhammer_zero]
      | succ M ih => rw [Finset.sum_range_succ, ← add_assoc, ih, qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']; ring
    rw [htel (d + 1)]
  have hepsF : DualNum.psEps F = -psSum fun n ↦ S - qPochhammer (-X : R⟦X⟧) X n := by
    have h1 : DualNum.psEps F = -psSum fun n ↦ ((n + 1 : ℕ) : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n := by
      dsimp only [F]; rw [DualNum.psEps_add, DualNum.psEps_one, zero_add, DualNum.psEps_psSum, ← psSum_neg]
      refine psSum_congr fun n ↦ ?_
      rw [h1m, DualNum.one_add_mul_eps_pow (-1 : R) (n + 1),
        show qL ^ (n + 1) * qPochhammer (-qL) qL n = DualNum.psLift ((X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n) by
          rw [map_mul, map_pow, DualNum.psLift_qPochhammer, map_neg],
        DualNum.psEps_psLift_mul, DualNum.psEps_add, DualNum.psEps_one, zero_add,
        DualNum.psEps_C_eps (((n + 1 : ℕ) : R) * (-1 : R)), mul_neg_one, map_neg, map_natCast]; ring
    rw [h1]; congr 1
    have hord2 : ∀ n d, d < n → (S - qPochhammer (-X : R⟦X⟧) X n).coeff d = 0 := fun n d hd ↦ by
      rw [map_sub, coeff_qPochhammer_eq_coeff_qPochhammerInf hX hd, sub_self]
    ext d
    rw [coeff_psSum_eq_sum (fun n d hd ↦ by rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hX (by omega))
        (N := d + 1) (by omega), coeff_psSum_eq_sum hord2 (N := d + 1) (by omega)]
    have hsum : ∑ n ∈ Finset.range (d + 1), (S - qPochhammer (-X : R⟦X⟧) X n) =
        (∑ n ∈ Finset.range (d + 1), ((n + 1 : ℕ) : R⟦X⟧) * (X : R⟦X⟧) ^ (n + 1) * qPochhammer (-X : R⟦X⟧) X n) +
        ((d + 1 : ℕ) : R⟦X⟧) * (S - qPochhammer (-X : R⟦X⟧) X (d + 1)) := by
      induction (d + 1) with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hs : qPochhammer (-X : R⟦X⟧) X (M + 1) - qPochhammer (-X : R⟦X⟧) X M =
            (X : R⟦X⟧) ^ (M + 1) * qPochhammer (-X : R⟦X⟧) X M := by
          rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ']; ring
        push_cast; linear_combination ((M : R⟦X⟧) + 1) * hs
    rw [hsum, map_add, show ((d + 1 : ℕ) : R⟦X⟧) = PowerSeries.C ((d + 1 : ℕ) : R) by simp,
      PowerSeries.coeff_C_mul, hord2 (d + 1) d (by omega), mul_zero, add_zero]
  have hreP : DualNum.psRe (qPochhammerInf qL qL) = P := by rw [DualNum.psRe_qPochhammerInf, DualNum.psRe_psLift]
  have hepsP : DualNum.psEps (qPochhammerInf qL qL) = 0 := by rw [← DualNum.psLift_qPochhammerInf, DualNum.psEps_psLift]
  have hrel1 : (psSum fun n ↦ S - qPochhammer (-X : R⟦X⟧) X n) - S * lambertDivisorSum (X : R⟦X⟧) =
      S * (psSum fun k ↦ (X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) -
      S * DualNum.psEps G := by
    have he := congrArg DualNum.psEps hDJ
    rw [DualNum.psEps_mul, DualNum.psEps_mul, DualNum.psEps_mul, map_mul,
      hre_ntq, hreP, hreG, heps_ntq, hepsP, hre_tq, heps_tq, hreF, hepsF] at he
    exact (isUnit_qPochhammerInf hX).mul_left_cancel (by linear_combination he)
  set H : (DualNum R)⟦X⟧ := psSum fun m ↦ qPochhammer t qL m * (-t * qL * qL) ^ m * qL ^ (m * (m - 1)) *
    PowerSeries.invOfUnit (qPochhammer qL qL m * qPochhammer (-t * qL) qL m * qPochhammer (t * qL) qL m) 1
  have hH1 : H = 1 + psSum fun m ↦ qPochhammer t qL (m + 1) * ((-t * qL * qL) ^ (m + 1) * qL ^ ((m + 1) * m) *
      PowerSeries.invOfUnit (qPochhammer qL qL (m + 1) * qPochhammer (-t * qL) qL (m + 1) * qPochhammer (t * qL) qL (m + 1)) 1) := by
    dsimp only [H]
    rw [psSum_succ (fun m d hd ↦ by
      rw [mul_pow, show qPochhammer t qL m * ((-t * qL) ^ m * qL ^ m) * qL ^ (m * (m - 1)) *
        PowerSeries.invOfUnit (qPochhammer qL qL m * qPochhammer (-t * qL) qL m * qPochhammer (t * qL) qL m) 1 =
        (qPochhammer t qL m * (-t * qL) ^ m * qL ^ (m * (m - 1)) *
          PowerSeries.invOfUnit (qPochhammer qL qL m * qPochhammer (-t * qL) qL m * qPochhammer (t * qL) qL m) 1) * qL ^ m by ring]
      exact coeff_mul_pow_eq_zero_of_lt hqL hd)]
    simp only [qPochhammer_zero, Nat.zero_mul, pow_zero, mul_one, invOfUnit_one_eq_one, Nat.add_sub_cancel]
    congr 1; exact psSum_congr fun m ↦ by ring
  have hreH : DualNum.psRe H = 1 := by rw [hH1, map_add, map_one, hre_eps_zero, add_zero]
  have hepsH : DualNum.psEps H = psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
    rw [hH1, DualNum.psEps_add, DualNum.psEps_one, zero_add, DualNum.psEps_psSum]; refine psSum_congr fun m ↦ ?_
    have hcc : (qPochhammer qL qL (m + 1) * qPochhammer (-t * qL) qL (m + 1) * qPochhammer (t * qL) qL (m + 1)).constantCoeff = 1 := by
      rw [map_mul, map_mul, constantCoeff_qPochhammer_eq_one hqL, constantCoeff_qPochhammer_eq_one hntq0,
        constantCoeff_qPochhammer_eq_one htq0, mul_one, mul_one]
    rw [DualNum.qPochhammer_one_sub_eps (X : R⟦X⟧) m, mul_assoc, DualNum.psEps_C_epsGen_mul,
      map_mul, map_mul, map_mul, DualNum.psRe_psLift, map_pow, map_pow, map_mul, map_mul, map_neg, htre,
      DualNum.psRe_psLift, DualNum.psRe_invOfUnit hcc, map_mul, map_mul, DualNum.psRe_qPochhammer,
      DualNum.psRe_qPochhammer, DualNum.psRe_qPochhammer, map_mul, map_mul, map_neg, htre,
      DualNum.psRe_psLift, one_mul, neg_one_mul]
    have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hX2]
    have hcc3 : (qPochhammer (X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer (X : R⟦X⟧) X (m + 1)).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hX, constantCoeff_qPochhammer_eq_one hnX]
    have hrel : qPochhammer (X : R⟦X⟧) X m * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (m + 1) *
          qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer (X : R⟦X⟧) X (m + 1)) 1 =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hcc1).mul_left_cancel
      have hP : qPochhammer (X : R⟦X⟧) X (m + 1) * qPochhammer (-X : R⟦X⟧) X (m + 1) * qPochhammer (X : R⟦X⟧) X (m + 1) =
          (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) * qPochhammer (X : R⟦X⟧) X m := by
        rw [qPochhammer_mul_neg_eq_sq, qPochhammer_succ (X : R⟦X⟧) X m, ← pow_succ']; ring
      rw [← mul_assoc, mul_invOfUnit_of_eq_one hcc1, ← hP, mul_invOfUnit_of_eq_one hcc3]
    rw [show (-X : R⟦X⟧) * X = (-1 : R⟦X⟧) * X ^ 2 by ring, mul_pow, ← pow_mul,
      show (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m by ring, pow_add, ← hrel]; ring
  have hrel2 : DualNum.psEps G = lambertDivisorSum (X : R⟦X⟧) + DualNum.psEps H := by
    have he := congrArg DualNum.psEps (jackson_transform t hntq0 hqL hqL)
    change DualNum.psEps (qPochhammerInf qL qL * G) = DualNum.psEps (qPochhammerInf (t * qL) qL * H) at he
    rw [DualNum.psEps_mul, DualNum.psEps_mul, hreP, hepsP, zero_mul, add_zero, hre_tq, heps_tq, hreH, mul_one,
      ← mul_add, add_comm (DualNum.psEps H)] at he
    exact (isUnit_qPochhammerInf hX).mul_left_cancel he
  rw [hepsH] at hrel2; linear_combination hrel1 - S * hrel2

/-- Catalog ID: LN_p014_qs_02
Book p. 14, second equality of Ramanujan's `S = (-q; q)_∞` Uchimura chain:
`∑_{n ≥ 0} q^{n(n+1)/2} / (-q; q)_n =
  S + 2 ∑_{n ≥ 0} (S - (-q; q)_n) - 2 S ∑_{n ≥ 1} q^n/(1 - q^n)`, `S = (-q; q)_∞`. -/
theorem uchimura_p014_qs_02 (R : Type*) [CommRing R] :
    uchimuraLHS R =
      qPochhammerInf (-X : R⟦X⟧) X +
        (2 : R⟦X⟧) * psSum (fun n ↦ qPochhammerInf (-X : R⟦X⟧) X - qPochhammer (-X : R⟦X⟧) X n) -
        (2 : R⟦X⟧) * qPochhammerInf (-X : R⟦X⟧) X * lambertDivisorSum (X : R⟦X⟧) := by
  set S : R⟦X⟧ := qPochhammerInf (-X : R⟦X⟧) X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hdiff_lam : (psSum fun k ↦ (X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) -
      lambertDivisorSum (X : R⟦X⟧) = -(2 : R⟦X⟧) * lambertDivisorSum ((X : R⟦X⟧) ^ 2) := by
    unfold lambertDivisorSum
    rw [← psSum_sub, ← psSum_mul_left (-(2 : R⟦X⟧)) (fun k d hd ↦ by rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hX2 (by omega))]
    refine psSum_congr fun k ↦ ?_
    have hcc2 : (1 - ((X : R⟦X⟧) ^ 2) ^ (k + 1)).constantCoeff = 1 := by simp
    have hpow : ((X : R⟦X⟧) ^ 2) ^ (k + 1) = (X : R⟦X⟧) ^ (k + 1) * (X : R⟦X⟧) ^ (k + 1) := by
      rw [← pow_mul, show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]
    have hsq : 1 - ((X : R⟦X⟧) ^ 2) ^ (k + 1) = (1 + (X : R⟦X⟧) ^ (k + 1)) * (1 - (X : R⟦X⟧) ^ (k + 1)) := by
      rw [hpow]; ring
    apply (isUnit_of_constantCoeff_eq_one hcc2).mul_left_cancel
    have hiP := mul_invOfUnit_of_eq_one (u := 1 + (X : R⟦X⟧) ^ (k + 1)) (by simp)
    have hiM := mul_invOfUnit_of_eq_one (u := 1 - (X : R⟦X⟧) ^ (k + 1)) (by simp)
    have hi2 := mul_invOfUnit_of_eq_one hcc2
    have hA : (1 - ((X : R⟦X⟧) ^ 2) ^ (k + 1)) * ((X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 + (X : R⟦X⟧) ^ (k + 1)) 1) =
        (1 - (X : R⟦X⟧) ^ (k + 1)) * (X : R⟦X⟧) ^ (k + 1) := by
      rw [hsq]; linear_combination ((1 - (X : R⟦X⟧) ^ (k + 1)) * (X : R⟦X⟧) ^ (k + 1)) * hiP
    have hB : (1 - ((X : R⟦X⟧) ^ 2) ^ (k + 1)) * ((X : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (k + 1)) 1) =
        (1 + (X : R⟦X⟧) ^ (k + 1)) * (X : R⟦X⟧) ^ (k + 1) := by
      rw [hsq]; linear_combination ((1 + (X : R⟦X⟧) ^ (k + 1)) * (X : R⟦X⟧) ^ (k + 1)) * hiM
    rw [mul_sub, hA, hB]
    linear_combination (2 * ((X : R⟦X⟧) ^ 2) ^ (k + 1)) * hi2 + 2 * hpow
  have hcomb : (-(2 : R⟦X⟧) * lambertDivisorSum ((X : R⟦X⟧) ^ 2)) -
      (psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1) =
      psSum fun m ↦ (-1 : R⟦X⟧) ^ (m + 1) * (X : R⟦X⟧) ^ ((m + 1) * (m + 2)) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1 := by
    rw [uchimura_divisor_identity hX2, ← psSum_mul_left (-(2 : R⟦X⟧)) (fun m d hd ↦ by
      have ht := tri_le_self (m + 1); rw [show m + 1 + 1 = m + 2 by omega] at ht
      rw [mul_right_comm]; exact coeff_mul_pow_eq_zero_of_lt hX2 (by omega)),
      ← psSum_sub]
    refine psSum_congr fun m ↦ ?_
    have h2tri : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := two_mul_triNat (m + 1)
    have hccQ := constantCoeff_qPochhammer_eq_one (q := (X : R⟦X⟧) ^ 2) hX2 (m + 1)
    have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))).constantCoeff = 1 := by simp [hccQ]
    have hccM : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))).constantCoeff = 1 := by simp [hccQ]
    have hccP : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))).constantCoeff = 1 := by simp [hccQ]
    have hsq : 1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1) = (1 + (X : R⟦X⟧) ^ (m + 1)) * (1 - (X : R⟦X⟧) ^ (m + 1)) := by
      rw [← pow_mul, show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]; ring
    have hrelM : (1 + (X : R⟦X⟧) ^ (m + 1)) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
        (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1 =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hccM).mul_left_cancel
      rw [mul_invOfUnit_of_eq_one hccM, show qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 - (X : R⟦X⟧) ^ (m + 1)) *
        ((1 + (X : R⟦X⟧) ^ (m + 1)) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1) = (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1 by rw [hsq]; ring, mul_invOfUnit_of_eq_one hcc2]
    have hrelP : (1 - (X : R⟦X⟧) ^ (m + 1)) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
        (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1 =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1))) 1 := by
      apply (isUnit_of_constantCoeff_eq_one hccP).mul_left_cancel
      rw [mul_invOfUnit_of_eq_one hccP, show qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) * (1 + (X : R⟦X⟧) ^ (m + 1)) *
        ((1 - (X : R⟦X⟧) ^ (m + 1)) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1) = (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (m + 1) *
          (1 - ((X : R⟦X⟧) ^ 2) ^ (m + 1))) 1 by rw [hsq]; ring, mul_invOfUnit_of_eq_one hcc2]
    rw [← pow_mul (X : R⟦X⟧) 2 ((m + 1) * (m + 2) / 2), h2tri, ← hrelM, ← hrelP, pow_succ (-1 : R⟦X⟧) m]; ring
  have hdual := uchimura_p014_qs_02_dual_rel R
  rw [uchimuraLHS_eq_S_mul_series R]
  linear_combination -(2 : R⟦X⟧) * hdual - (2 : R⟦X⟧) * S * hdiff_lam - (2 : R⟦X⟧) * S * hcomb

end UchimuraBook14

end LostNotebook.Wave3.UchimuraLambert
