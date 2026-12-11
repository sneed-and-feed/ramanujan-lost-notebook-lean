/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Modular

/-!
# Rogers–Ramanujan Continued Fraction: Cubic Modular Equation (`LN_p365_eq11`)

Formal proof of Ramanujan's cubic modular equation `LN_p365_eq11` relating `R(q)` and `R(q³)`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped ArithmeticFunction.sigma Polynomial

namespace LostNotebook

section RRCubicModular

variable (R : Type*) [CommRing R]

/-! #### Cubic Modular Equation (`LN_p365_eq11`) -/

private lemma coeff_mul_congr {f₁ f₂ g₁ g₂ : ℤ⟦X⟧} {n : ℕ}
    (hf : ∀ j ≤ n, f₁.coeff j = f₂.coeff j) (hg : ∀ j ≤ n, g₁.coeff j = g₂.coeff j) :
    (f₁ * g₁).coeff n = (f₂ * g₂).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma coeff_pow_congr {f₁ f₂ : ℤ⟦X⟧} {n : ℕ} (k : ℕ)
    (hf : ∀ j ≤ n, f₁.coeff j = f₂.coeff j) :
    ∀ j ≤ n, (f₁ ^ k).coeff j = (f₂ ^ k).coeff j := by
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hj
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr (fun i hi ↦ ih i (by omega)) (fun i hi ↦ hf i (by omega))

private lemma coeff_X_mul_congr {f₁ f₂ : ℤ⟦X⟧} {n : ℕ}
    (hf : ∀ j < n, f₁.coeff j = f₂.coeff j) :
    (X * f₁).coeff n = (X * f₂).coeff n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact hf n (Nat.lt_succ_self n)

private lemma coeff_X_pow_mul_congr {f₁ f₂ : ℤ⟦X⟧} {k n : ℕ} (hk : 1 ≤ k)
    (hf : ∀ j < n, f₁.coeff j = f₂.coeff j) :
    (X ^ k * f₁).coeff n = (X ^ k * f₂).coeff n := by
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact hf (n - k) (by omega)
  · rfl

private lemma exists_fixed_point_of_causal (F : ℤ⟦X⟧ → ℤ⟦X⟧)
    (hF : ∀ f g n, (∀ j < n, f.coeff j = g.coeff j) → (F f).coeff n = (F g).coeff n) :
    ∃ f : ℤ⟦X⟧, F f = f := by
  let approx : ℕ → ℤ⟦X⟧ := Nat.rec 0 (fun _ a ↦ F a)
  have hstab : ∀ n, ∀ j < n, (approx n).coeff j = (approx (n + 1)).coeff j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      exact hF (approx n) (approx (n + 1)) j (fun i hi ↦ ih i (by omega))
  have hge : ∀ m n, m ≤ n → ∀ j < m, (approx m).coeff j = (approx n).coeff j := by
    intro m n hmn
    induction hmn with
    | refl => intro j _; rfl
    | @step k hmk ih =>
      intro j hj
      exact (ih j hj).trans (hstab k j (lt_of_lt_of_le hj hmk))
  let f : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (approx (n + 1)).coeff n
  have hf_eq : ∀ n, ∀ j < n, f.coeff j = (approx n).coeff j := by
    intro n j hj
    simp only [f, PowerSeries.coeff_mk]
    exact hge (j + 1) n (by omega) j (Nat.lt_succ_self j)
  refine ⟨f, ?_⟩
  ext n
  have h1 : (F f).coeff n = (F (approx n)).coeff n := hF f (approx n) n (hf_eq n)
  simpa [f, approx] using h1

private def eq11_p12 {A : Type*} [CommRing A] (u1 u2 : A) : A :=
  u2 - u1 ^ 2 - u1 * u2 ^ 2 * (u2 + u1 ^ 2)
private def eq11_eq11 {A : Type*} [CommRing A] (u1 u3 : A) : A :=
  (u3 - u1 ^ 3) * (1 + u1 * u3 ^ 3) - 3 * u1 ^ 2 * u3 ^ 2
private def eq11_D {A : Type*} [CommRing A] (u1 u2 u3 : A) : A := 1 - 2 * u2 * u3 - u1 * u2 ^ 2
private def eq11_N {A : Type*} [CommRing A] (u1 u2 u3 : A) : A := -u3 ^ 2 + 2 * u1 * u2 * u3 - u1 * u2 ^ 2 * u3 ^ 2
private def eq11_N1 {A : Type*} [CommRing A] (u1 u2 u3 : A) : A := -u3 + 2 * u1 * u2 - u1 * u2 ^ 2 * u3
private def eq11_F1 {A : Type*} [CommRing A] (u1 u2 : A) : A := u2 ^ 2 + 4 * u1 ^ 2 * u2 - u1 ^ 4
private def eq11_G1 {A : Type*} [CommRing A] (u1 u2 : A) : A := u1 ^ 4 + u1 ^ 2 * u2 - u2 ^ 2
private def eq11_F3c {A : Type*} [CommRing A] (u1 u2 u3 : A) : A :=
  (u1 ^ 2 * u2 ^ 2 + u1 * u2 * u3 - u3 ^ 2) * (u2 ^ 2 * u3 ^ 2 - 3 * u2 * u3 + 1)
private def eq11_G3c {A : Type*} [CommRing A] (u1 u2 u3 : A) : A :=
  u1 ^ 2 * u2 ^ 4 * u3 ^ 2 + 2 * u1 ^ 2 * u2 ^ 3 * u3 - 4 * u1 ^ 2 * u2 ^ 2 +
  6 * u1 * u2 ^ 3 * u3 ^ 3 - 8 * u1 * u2 ^ 2 * u3 ^ 2 + 6 * u1 * u2 * u3 +
  4 * u2 ^ 2 * u3 ^ 4 - 2 * u2 * u3 ^ 3 - u3 ^ 2


private abbrev Poly1 := List ℤ

private def Poly1.trim : Poly1 → Poly1
  | [] => []
  | c :: cs =>
    match Poly1.trim cs with
    | [] => if c = 0 then [] else [c]
    | t => c :: t

private def Poly1.eval {A : Type*} [CommRing A] (u1 : A) : Poly1 → A
  | [] => 0
  | c :: cs => (c : A) + u1 * Poly1.eval u1 cs

private def Poly1.add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: Poly1.add p q

private def Poly1.neg : Poly1 → Poly1
  | [] => []
  | a :: p => (-a) :: Poly1.neg p

private def Poly1.sub (p q : Poly1) : Poly1 := Poly1.add p (Poly1.neg q)

private def Poly1.scale (k : ℤ) (p : Poly1) : Poly1 :=
  if k = 0 then [] else p.map (fun a ↦ if a = 0 then 0 else k * a)

private def Poly1.mulX (p : Poly1) : Poly1 := 0 :: p

private def Poly1.mulXpow : ℕ → Poly1 → Poly1
  | 0, p => p
  | n + 1, p => 0 :: Poly1.mulXpow n p

private def Poly1.mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q =>
    match q with
    | [] => []
    | _ =>
      if a = 0 then Poly1.mulX (Poly1.mul p q)
      else Poly1.add (Poly1.scale a q) (Poly1.mulX (Poly1.mul p q))

private lemma Poly1.eval_trim {A : Type*} [CommRing A] (u1 : A) (p : Poly1) :
    (Poly1.trim p).eval u1 = p.eval u1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Poly1.trim]
    cases ht : Poly1.trim cs with
    | nil =>
      rw [ht] at ih
      simp only [Poly1.eval] at ih ⊢
      by_cases hc : c = 0 <;> simp [Poly1.eval, hc, ← ih]
    | cons d ds =>
      rw [ht] at ih
      simp only [Poly1.eval] at ih ⊢
      rw [← ih]

private lemma Poly1.eval_add {A : Type*} [CommRing A] (u1 : A) (p q : Poly1) :
    (Poly1.add p q).eval u1 = p.eval u1 + q.eval u1 := by
  induction p generalizing q with
  | nil => simp [Poly1.add, Poly1.eval]
  | cons a p ih =>
    cases q with
    | nil => simp [Poly1.add, Poly1.eval]
    | cons b q => simp [Poly1.add, Poly1.eval, ih]; ring

private lemma Poly1.eval_neg {A : Type*} [CommRing A] (u1 : A) (p : Poly1) :
    (Poly1.neg p).eval u1 = -(p.eval u1) := by
  induction p with
  | nil => simp [Poly1.neg, Poly1.eval]
  | cons a p ih => simp [Poly1.neg, Poly1.eval, ih]; ring

private lemma Poly1.eval_sub {A : Type*} [CommRing A] (u1 : A) (p q : Poly1) :
    (Poly1.sub p q).eval u1 = p.eval u1 - q.eval u1 := by
  rw [Poly1.sub, Poly1.eval_add, Poly1.eval_neg, sub_eq_add_neg]

private lemma Poly1.eval_scale {A : Type*} [CommRing A] (u1 : A) (k : ℤ) (p : Poly1) :
    (Poly1.scale k p).eval u1 = (k : A) * p.eval u1 := by
  unfold Poly1.scale
  split_ifs with hk
  · subst hk; simp [Poly1.eval]
  · induction p with
    | nil => simp [Poly1.eval]
    | cons a p ih =>
      simp only [List.map_cons, Poly1.eval, ih]
      split_ifs with ha
      · subst ha; simp; ring
      · push_cast; ring

private lemma Poly1.eval_mulX {A : Type*} [CommRing A] (u1 : A) (p : Poly1) :
    (Poly1.mulX p).eval u1 = u1 * p.eval u1 := by
  simp [Poly1.mulX, Poly1.eval]

private lemma Poly1.eval_mulXpow {A : Type*} [CommRing A] (u1 : A) (n : ℕ) (p : Poly1) :
    (Poly1.mulXpow n p).eval u1 = u1 ^ n * p.eval u1 := by
  induction n with
  | zero => simp [Poly1.mulXpow]
  | succ n ih => simp [Poly1.mulXpow, Poly1.eval, ih, pow_succ]; ring

private lemma Poly1.eval_mul {A : Type*} [CommRing A] (u1 : A) (p q : Poly1) :
    (Poly1.mul p q).eval u1 = p.eval u1 * q.eval u1 := by
  induction p with
  | nil => simp [Poly1.mul, Poly1.eval]
  | cons a p ih =>
    cases q with
    | nil => simp [Poly1.mul, Poly1.eval]
    | cons b q =>
      simp only [Poly1.mul]
      split_ifs with ha
      · subst ha; simp [Poly1.eval, Poly1.eval_mulX, ih]; ring
      · simp [Poly1.eval, Poly1.eval_add, Poly1.eval_scale, Poly1.eval_mulX, ih]; ring

private structure Alg12 where
  c00 : Poly1
  c01 : Poly1
  c02 : Poly1
  c03 : Poly1
  c10 : Poly1
  c11 : Poly1
  c12 : Poly1
  c13 : Poly1
  c20 : Poly1
  c21 : Poly1
  c22 : Poly1
  c23 : Poly1
  deriving DecidableEq

private def Alg12.eval {A : Type*} [CommRing A] (u1 u2 u3 : A) (x : Alg12) : A :=
  x.c00.eval u1 + x.c01.eval u1 * u3 + x.c02.eval u1 * u3 ^ 2 + x.c03.eval u1 * u3 ^ 3 +
  (x.c10.eval u1 + x.c11.eval u1 * u3 + x.c12.eval u1 * u3 ^ 2 + x.c13.eval u1 * u3 ^ 3) * u2 +
  (x.c20.eval u1 + x.c21.eval u1 * u3 + x.c22.eval u1 * u3 ^ 2 + x.c23.eval u1 * u3 ^ 3) * u2 ^ 2

private def Alg12.trim (x : Alg12) : Alg12 :=
  ⟨x.c00.trim, x.c01.trim, x.c02.trim, x.c03.trim,
   x.c10.trim, x.c11.trim, x.c12.trim, x.c13.trim,
   x.c20.trim, x.c21.trim, x.c22.trim, x.c23.trim⟩

private def Alg12.zero : Alg12 := ⟨[],[],[],[],[],[],[],[],[],[],[],[]⟩

private def Alg12.add (x y : Alg12) : Alg12 :=
  ⟨x.c00.add y.c00, x.c01.add y.c01, x.c02.add y.c02, x.c03.add y.c03,
   x.c10.add y.c10, x.c11.add y.c11, x.c12.add y.c12, x.c13.add y.c13,
   x.c20.add y.c20, x.c21.add y.c21, x.c22.add y.c22, x.c23.add y.c23⟩

private def Alg12.neg (x : Alg12) : Alg12 :=
  ⟨x.c00.neg, x.c01.neg, x.c02.neg, x.c03.neg,
   x.c10.neg, x.c11.neg, x.c12.neg, x.c13.neg,
   x.c20.neg, x.c21.neg, x.c22.neg, x.c23.neg⟩

private def Alg12.sub (x y : Alg12) : Alg12 := x.add y.neg

private def Alg12.scalePoly (p : Poly1) (x : Alg12) : Alg12 :=
  match p with
  | [] => Alg12.zero
  | _ =>
    ⟨p.mul x.c00, p.mul x.c01, p.mul x.c02, p.mul x.c03,
     p.mul x.c10, p.mul x.c11, p.mul x.c12, p.mul x.c13,
     p.mul x.c20, p.mul x.c21, p.mul x.c22, p.mul x.c23⟩

private def Alg12.mulU1pow (n : ℕ) (x : Alg12) : Alg12 :=
  ⟨x.c00.mulXpow n, x.c01.mulXpow n, x.c02.mulXpow n, x.c03.mulXpow n,
   x.c10.mulXpow n, x.c11.mulXpow n, x.c12.mulXpow n, x.c13.mulXpow n,
   x.c20.mulXpow n, x.c21.mulXpow n, x.c22.mulXpow n, x.c23.mulXpow n⟩

private def Alg12.mulU1U2 (x : Alg12) : Alg12 :=
  ⟨(x.c20.mulXpow 2).neg, (x.c21.mulXpow 2).neg, (x.c22.mulXpow 2).neg, (x.c23.mulXpow 2).neg,
   x.c00.mulX.add x.c20, x.c01.mulX.add x.c21, x.c02.mulX.add x.c22, x.c03.mulX.add x.c23,
   x.c10.mulX.sub (x.c20.mulXpow 3), x.c11.mulX.sub (x.c21.mulXpow 3),
   x.c12.mulX.sub (x.c22.mulXpow 3), x.c13.mulX.sub (x.c23.mulXpow 3)⟩

private def Alg12.mulU1U3 (x : Alg12) : Alg12 :=
  ⟨x.c03.mulXpow 3, x.c00.mulX.sub x.c03, x.c01.mulX.add ((x.c03.mulXpow 2).scale 3), x.c02.mulX.add (x.c03.mulXpow 4),
   x.c13.mulXpow 3, x.c10.mulX.sub x.c13, x.c11.mulX.add ((x.c13.mulXpow 2).scale 3), x.c12.mulX.add (x.c13.mulXpow 4),
   x.c23.mulXpow 3, x.c20.mulX.sub x.c23, x.c21.mulX.add ((x.c23.mulXpow 2).scale 3), x.c22.mulX.add (x.c23.mulXpow 4)⟩

private def Alg12.mul5 (x y : Alg12) : Alg12 :=
  let y1 := y.mulU1U2
  let y2 := y1.mulU1U2
  let row0 := (y.mulU1pow 2).scalePoly x.c00 |>.add (y1.mulU1pow 1 |>.scalePoly x.c10) |>.add (y2.scalePoly x.c20)
  let row1 := (y.mulU1pow 2).scalePoly x.c01 |>.add (y1.mulU1pow 1 |>.scalePoly x.c11) |>.add (y2.scalePoly x.c21)
  let row2 := (y.mulU1pow 2).scalePoly x.c02 |>.add (y1.mulU1pow 1 |>.scalePoly x.c12) |>.add (y2.scalePoly x.c22)
  let row3 := (y.mulU1pow 2).scalePoly x.c03 |>.add (y1.mulU1pow 1 |>.scalePoly x.c13) |>.add (y2.scalePoly x.c23)
  let t0 := row0.mulU1pow 3
  let t1 := (row1.mulU1U3).mulU1pow 2
  let t2 := (row2.mulU1U3.mulU1U3).mulU1pow 1
  let t3 := row3.mulU1U3.mulU1U3.mulU1U3
  (t0.add t1 |>.add t2 |>.add t3).trim

private lemma Alg12.eval_trim {A : Type*} [CommRing A] (u1 u2 u3 : A) (x : Alg12) :
    x.trim.eval u1 u2 u3 = x.eval u1 u2 u3 := by
  simp only [Alg12.trim, Alg12.eval, Poly1.eval_trim]

private lemma Alg12.eval_zero {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    Alg12.zero.eval u1 u2 u3 = 0 := by
  simp [Alg12.zero, Alg12.eval, Poly1.eval]

private lemma Alg12.eval_add {A : Type*} [CommRing A] (u1 u2 u3 : A) (x y : Alg12) :
    (x.add y).eval u1 u2 u3 = x.eval u1 u2 u3 + y.eval u1 u2 u3 := by
  simp only [Alg12.add, Alg12.eval, Poly1.eval_add]; ring

private lemma Alg12.eval_neg {A : Type*} [CommRing A] (u1 u2 u3 : A) (x : Alg12) :
    x.neg.eval u1 u2 u3 = -(x.eval u1 u2 u3) := by
  simp only [Alg12.neg, Alg12.eval, Poly1.eval_neg]; ring

private lemma Alg12.eval_sub {A : Type*} [CommRing A] (u1 u2 u3 : A) (x y : Alg12) :
    (x.sub y).eval u1 u2 u3 = x.eval u1 u2 u3 - y.eval u1 u2 u3 := by
  rw [Alg12.sub, Alg12.eval_add, Alg12.eval_neg, sub_eq_add_neg]

private lemma Alg12.eval_scalePoly {A : Type*} [CommRing A] (u1 u2 u3 : A) (p : Poly1) (x : Alg12) :
    (x.scalePoly p).eval u1 u2 u3 = p.eval u1 * x.eval u1 u2 u3 := by
  cases p with
  | nil => simp [Alg12.scalePoly, Alg12.eval_zero, Poly1.eval]
  | cons a p => simp only [Alg12.scalePoly, Alg12.eval, Poly1.eval_mul]; ring

private lemma Alg12.eval_mulU1pow {A : Type*} [CommRing A] (u1 u2 u3 : A) (n : ℕ) (x : Alg12) :
    (x.mulU1pow n).eval u1 u2 u3 = u1 ^ n * x.eval u1 u2 u3 := by
  simp only [Alg12.mulU1pow, Alg12.eval, Poly1.eval_mulXpow]; ring

private lemma Alg12.eval_mulU1U2 {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (x : Alg12) :
    x.mulU1U2.eval u1 u2 u3 = u1 * u2 * x.eval u1 u2 u3 := by
  have hu23 : u1 * u2 ^ 3 = u2 - u1 ^ 2 - u1 ^ 3 * u2 ^ 2 := by
    have : u2 - u1 ^ 2 - u1 * u2 ^ 2 * (u2 + u1 ^ 2) = 0 := hp
    linear_combination -this
  simp only [Alg12.mulU1U2, Alg12.eval, Poly1.eval_neg, Poly1.eval_add, Poly1.eval_sub,
    Poly1.eval_mulX, Poly1.eval_mulXpow]
  linear_combination -(x.c20.eval u1 + x.c21.eval u1 * u3 + x.c22.eval u1 * u3 ^ 2 +
    x.c23.eval u1 * u3 ^ 3) * hu23

private lemma Alg12.eval_mulU1U3 {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (he : eq11_eq11 u1 u3 = 0) (x : Alg12) :
    x.mulU1U3.eval u1 u2 u3 = u1 * u3 * x.eval u1 u2 u3 := by
  have hu34 : u1 * u3 ^ 4 = -u3 + u1 ^ 3 + 3 * u1 ^ 2 * u3 ^ 2 + u1 ^ 4 * u3 ^ 3 := by
    have : (u3 - u1 ^ 3) * (1 + u1 * u3 ^ 3) - 3 * u1 ^ 2 * u3 ^ 2 = 0 := he
    linear_combination this
  simp only [Alg12.mulU1U3, Alg12.eval, Poly1.eval_add, Poly1.eval_sub, Poly1.eval_scale,
    Poly1.eval_mulX, Poly1.eval_mulXpow, Int.cast_ofNat]
  linear_combination -(x.c03.eval u1 + x.c13.eval u1 * u2 + x.c23.eval u1 * u2 ^ 2) * hu34

private lemma Alg12.eval_mul5 {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (he : eq11_eq11 u1 u3 = 0) (x y : Alg12) :
    (x.mul5 y).eval u1 u2 u3 = u1 ^ 5 * x.eval u1 u2 u3 * y.eval u1 u2 u3 := by
  dsimp only [Alg12.mul5]
  simp only [Alg12.eval_trim, Alg12.eval_add, Alg12.eval_mulU1pow, Alg12.eval_scalePoly,
    Alg12.eval_mulU1U2 hp, Alg12.eval_mulU1U3 he]
  simp only [Alg12.eval]
  ring

private def a12_D : Alg12 := ⟨[1], [], [], [], [], [-2], [], [], [0, -1], [], [], []⟩
private def a12_N : Alg12 := ⟨[], [], [-1], [], [], [0, 2], [], [], [], [], [0, -1], []⟩
private def a12_N1 : Alg12 := ⟨[], [-1], [], [], [0, 2], [], [], [], [], [0, -1], [], []⟩
private def a12_F1 : Alg12 := ⟨[0, 0, 0, 0, -1], [], [], [], [0, 0, 4], [], [], [], [1], [], [], []⟩
private def a12_G1 : Alg12 := ⟨[0, 0, 0, 0, 1], [], [], [], [0, 0, 1], [], [], [], [-1], [], [], []⟩
private def a12_u3 : Alg12 := ⟨[], [1], [], [], [], [], [], [], [], [], [], []⟩
private def a12_u3sq : Alg12 := ⟨[], [], [1], [], [], [], [], [], [], [], [], []⟩
private def a12_1u2u3 : Alg12 := ⟨[1], [], [], [], [], [1], [], [], [], [], [], []⟩
private def a12_u1DmN : Alg12 := ⟨[0, 1], [], [1], [], [], [0, -4], [], [], [0, 0, -1], [], [0, 1], []⟩
private def a12_u2 : Alg12 := ⟨[], [], [], [], [1], [], [], [], [], [], [], []⟩
private def a12_u2pu1sq : Alg12 := ⟨[0, 0, 1], [], [], [], [1], [], [], [], [], [], [], []⟩
private def a12_L2b : Alg12 := ⟨[0, -1], [], [1], [], [], [0, 1], [], [], [], [], [], []⟩
private def a12_u1u2 : Alg12 := ⟨[], [], [], [], [0, 1], [], [], [], [], [], [], []⟩
private def a12_F3a : Alg12 := ⟨[], [], [-1], [], [], [0, 1], [], [], [0, 0, 1], [], [], []⟩
private def a12_F3b : Alg12 := ⟨[1], [], [], [], [], [-3], [], [], [], [], [1], []⟩
private def a12_D2 : Alg12 := ⟨[1, 0, 0, 0, 0, 1], [0, 0, -4], [], [], [0, 0, 0, -2], [], [], [], [0, -1, 0, 0, 0, 0, 1], [0, 0, 0, -4], [4], []⟩
private def a12_D3 : Alg12 := ⟨[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, -6, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, -12], [0, 0, 8], [0, 0, 0, 0, -2, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, -12], [0, 0, 0, 24], [-8], [0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1], [0, 0, 0, 0, 6, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 0, -12], [0, 0, 0, 8]⟩
private def a12_N2 : Alg12 := ⟨[0, 0, 0, 1, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, -1], [0, 0, 3, 0, 0, 0, 0, 3], [0, 0, 0, 0, 5, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -2], [0, 0, 0, 2], [0, 0, 0, 0, 0, -6], [0, 0, -8, 0, 0, 0, 0, -2], [0, 0, 0, 0, 3, 0, 0, 0, 0, 1], [0, -3, 0, 0, 0, 0, -1], [0, 0, 0, 13, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1]⟩
private def a12_ND2 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 6, 0, 0, 0, 0, -2], [0, -1, 0, 0, 0, 0, -6, 0, 0, 0, 0, -1], [0, 0, 0, -4], [0, 0, 0, 0, 0, 8], [0, 0, -8, 0, 0, 0, 0, 4], [0, 0, 0, 0, 10, 0, 0, 0, 0, 2], [0, 8], [0, 0, 0, -8, 0, 0, 0, 0, -4], [8, 0, 0, 0, 0, 2, 0, 0, 0, 0, -2], [0, 0, -23, 0, 0, 0, 0, -8, 0, 0, 0, 0, -1], [0, 0, 0, 0, -4]⟩
private def a12_u3sqD3 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 0, 12], [0, 0, -7, 0, 0, 0, 0, -12, 0, 0, 0, 0, -1], [0, 0, 0, 0, 18, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 16], [0, 0, 0, -24], [8, 0, 0, 0, 0, 46, 0, 0, 0, 0, 2], [0, 0, -24, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 0, 0, 12], [0, 0, 0, -9, 0, 0, 0, 0, -14, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 2]⟩
private def a12_u3sqD : Alg12 := ⟨[], [], [1], [], [], [], [], [-2], [], [], [0, -1], []⟩
private def a12_Nu3D : Alg12 := ⟨[], [], [], [], [], [0, 2], [], [-2], [], [], [0, -2], []⟩
private def a12_u3N2 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 1], [0, 0, 0, -4], [-1, 0, 0, 0, 0, 14, 0, 0, 0, 0, 3], [0, 0, 3, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1], [0, 0, 0, 0, -8, 0, 0, 0, 0, -2], [0, 8], [0, 0, 0, -22, 0, 0, 0, 0, -6], [0, 0, 0, 0, 0, -14, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1], [0, 0, 0, 0, -4], [0, -3, 0, 0, 0, 0, 20, 0, 0, 0, 0, 3], [0, 0, 0, 13, 0, 0, 0, 0, 10, 0, 0, 0, 0, 1]⟩
private def a12_t3 : Alg12 := ⟨[], [0, 0, 0, 0, 0, -6, 0, 0, 0, 0, -2], [0, 0, 6, 0, 0, 0, 0, 6], [0, 0, 0, 0, -22, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, -8], [0, 0, 0, 16, 0, 0, 0, 0, 4], [-8, 0, 0, 0, 0, -36], [0, 0, 32, 0, 0, 0, 0, -4], [0, 0, 0, 0, -8], [0, 8, 0, 0, 0, 0, -10, 0, 0, 0, 0, -2], [0, 0, 0, -14, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, -34, 0, 0, 0, 0, -2]⟩
private def a12_L1 : Alg12 := ⟨[0, 1], [0, 0, 0, 1], [1], [0, 0, -1], [], [0, -4], [], [2], [0, 0, -1], [0, 0, 0, 0, 1], [0, -3], [0, 0, 0, -1]⟩
private def a12_L2a : Alg12 := ⟨[], [], [], [], [0, 0, 1], [], [], [], [1], [], [], []⟩
private def a12_L2 : Alg12 := ⟨[], [0, 0, -1], [], [], [0, 0, 0, -1], [1], [0, 0, 1], [], [0, -1], [], [1], []⟩
private def a12_L1sq : Alg12 := ⟨[0, 0, 0, 2, 0, 0, 0, 0, 21, 0, 0, 0, 0, 12, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, -16, 0, 0, 0, 0, -3], [0, 0, -5, 0, 0, 0, 0, 69, 0, 0, 0, 0, 37, 0, 0, 0, 0, 3], [0, 0, 0, 0, 6, 0, 0, 0, 0, 48, 0, 0, 0, 0, 15, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, -28, 0, 0, 0, 0, -22, 0, 0, 0, 0, -2], [0, 0, 0, 18, 0, 0, 0, 0, 6], [8, 0, 0, 0, 0, -94, 0, 0, 0, 0, -68, 0, 0, 0, 0, -6], [0, 0, 0, 0, 0, 0, 0, -76, 0, 0, 0, 0, -28, 0, 0, 0, 0, -2], [0, 0, 0, 0, -2, 0, 0, 0, 0, 39, 0, 0, 0, 0, 14, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, -22, 0, 0, 0, 0, -3], [0, 0, 0, -11, 0, 0, 0, 0, 125, 0, 0, 0, 0, 43, 0, 0, 0, 0, 3], [-4, 0, 0, 0, 0, 42, 0, 0, 0, 0, 72, 0, 0, 0, 0, 17, 0, 0, 0, 0, 1]⟩
private def a12_L12 : Alg12 := ⟨[0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 18, 0, 0, 0, 0, 2], [0, 0, 4, 0, 0, 0, 0, -28, 0, 0, 0, 0, -2], [0, 0, 0, 0, -4, 0, 0, 0, 0, 34, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, -2], [0, 0, 0, 4, 0, 0, 0, 0, -12], [-4, 0, 0, 0, 0, 24, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 4], [0, 0, 0, 0, 4, 0, 0, 0, 0, 40, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 22, 0, 0, 0, 0, 2], [0, 0, 0, 8, 0, 0, 0, 0, -20, 0, 0, 0, 0, -2], [4, 0, 0, 0, 0, -52, 0, 0, 0, 0, 42, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, -26, 0, 0, 0, 0, -2]⟩
private def a12_LHSa : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, -736, 0, 0, 0, 0, 4844, 0, 0, 0, 0, 14832, 0, 0, 0, 0, 1616, 0, 0, 0, 0, -60, 0, 0, 0, 0, -8], [0, 0, 0, 0, -16, 0, 0, 0, 0, 624, 0, 0, 0, 0, -4092, 0, 0, 0, 0, -9136, 0, 0, 0, 0, -4448, 0, 0, 0, 0, -596, 0, 0, 0, 0, -24], [0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, -2736, 0, 0, 0, 0, 10252, 0, 0, 0, 0, 47676, 0, 0, 0, 0, 6008, 0, 0, 0, 0, -60, 0, 0, 0, 0, -20], [0, 0, 0, 32, 0, 0, 0, 0, -656, 0, 0, 0, 0, 1180, 0, 0, 0, 0, 23708, 0, 0, 0, 0, 2804, 0, 0, 0, 0, -1524, 0, 0, 0, 0, -276, 0, 0, 0, 0, -12], [0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 1184, 0, 0, 0, 0, -7552, 0, 0, 0, 0, -18136, 0, 0, 0, 0, -968, 0, 0, 0, 0, 232, 0, 0, 0, 0, 16], [0, 0, 32, 0, 0, 0, 0, -1056, 0, 0, 0, 0, 6880, 0, 0, 0, 0, 9240, 0, 0, 0, 0, 7560, 0, 0, 0, 0, 1144, 0, 0, 0, 0, 48], [0, 0, 0, 0, -192, 0, 0, 0, 0, 4128, 0, 0, 0, 0, -16736, 0, 0, 0, 0, -59768, 0, 0, 0, 0, -5024, 0, 0, 0, 0, 464, 0, 0, 0, 0, 40], [0, -32, 0, 0, 0, 0, 576, 0, 0, 0, 0, 1056, 0, 0, 0, 0, -39608, 0, 0, 0, 0, 7296, 0, 0, 0, 0, 5304, 0, 0, 0, 0, 656, 0, 0, 0, 0, 24], [0, 0, 0, 16, 0, 0, 0, 0, -448, 0, 0, 0, 0, 2096, 0, 0, 0, 0, 7876, 0, 0, 0, 0, 23448, 0, 0, 0, 0, 5016, 0, 0, 0, 0, 356, 0, 0, 0, 0, 8], [-16, 0, 0, 0, 0, 432, 0, 0, 0, 0, -2368, 0, 0, 0, 0, -3188, 0, 0, 0, 0, -20024, 0, 0, 0, 0, -6504, 0, 0, 0, 0, -692, 0, 0, 0, 0, -24], [0, 0, 64, 0, 0, 0, 0, -1264, 0, 0, 0, 0, 3808, 0, 0, 0, 0, 19092, 0, 0, 0, 0, 74396, 0, 0, 0, 0, 16376, 0, 0, 0, 0, 1196, 0, 0, 0, 0, 28], [0, 0, 0, 0, 144, 0, 0, 0, 0, -3648, 0, 0, 0, 0, 21188, 0, 0, 0, 0, 16028, 0, 0, 0, 0, 13644, 0, 0, 0, 0, 2620, 0, 0, 0, 0, 180, 0, 0, 0, 0, 4]⟩
private def a12_u1u2N1 : Alg12 := ⟨[], [0, 0, 1], [], [], [], [-2], [], [], [0, 2], [0, 0, 0, 1], [], []⟩
private def a12_LHS : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 0, 0, 0, -11648, 0, 0, 0, 0, 58148, 0, 0, 0, 0, 168584, 0, 0, 0, 0, 87656, 0, 0, 0, 0, 21624, 0, 0, 0, 0, 2728, 0, 0, 0, 0, 168, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, -416, 0, 0, 0, 0, 10528, 0, 0, 0, 0, -55524, 0, 0, 0, 0, -111172, 0, 0, 0, 0, -6252, 0, 0, 0, 0, 8712, 0, 0, 0, 0, 1908, 0, 0, 0, 0, 148, 0, 0, 0, 0, 4], [0, 0, -32, 0, 0, 0, 0, 2368, 0, 0, 0, 0, -38560, 0, 0, 0, 0, 137928, 0, 0, 0, 0, 445788, 0, 0, 0, 0, 230272, 0, 0, 0, 0, 58364, 0, 0, 0, 0, 7644, 0, 0, 0, 0, 488, 0, 0, 0, 0, 12], [0, 0, 0, 0, 192, 0, 0, 0, 0, -2656, 0, 0, 0, 0, -18304, 0, 0, 0, 0, 229424, 0, 0, 0, 0, 409352, 0, 0, 0, 0, 173684, 0, 0, 0, 0, 34228, 0, 0, 0, 0, 3552, 0, 0, 0, 0, 188, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, -544, 0, 0, 0, 0, 13632, 0, 0, 0, 0, -58816, 0, 0, 0, 0, -268840, 0, 0, 0, 0, -146088, 0, 0, 0, 0, -38472, 0, 0, 0, 0, -5128, 0, 0, 0, 0, -328, 0, 0, 0, 0, -8], [0, 0, 0, 512, 0, 0, 0, 0, -12544, 0, 0, 0, 0, 59104, 0, 0, 0, 0, 187560, 0, 0, 0, 0, 16992, 0, 0, 0, 0, -14920, 0, 0, 0, 0, -3560, 0, 0, 0, 0, -288, 0, 0, 0, 0, -8], [32, 0, 0, 0, 0, -2624, 0, 0, 0, 0, 42240, 0, 0, 0, 0, -121632, 0, 0, 0, 0, -715920, 0, 0, 0, 0, -381640, 0, 0, 0, 0, -103320, 0, 0, 0, 0, -14336, 0, 0, 0, 0, -952, 0, 0, 0, 0, -24], [0, 0, -192, 0, 0, 0, 0, 1920, 0, 0, 0, 0, 34816, 0, 0, 0, 0, -299072, 0, 0, 0, 0, -652448, 0, 0, 0, 0, -297936, 0, 0, 0, 0, -62136, 0, 0, 0, 0, -6736, 0, 0, 0, 0, -368, 0, 0, 0, 0, -8], [0, 0, 0, 0, 96, 0, 0, 0, 0, -1280, 0, 0, 0, 0, -18336, 0, 0, 0, 0, 205180, 0, 0, 0, 0, 262608, 0, 0, 0, 0, 117600, 0, 0, 0, 0, 26144, 0, 0, 0, 0, 3040, 0, 0, 0, 0, 176, 0, 0, 0, 0, 4], [0, -96, 0, 0, 0, 0, 1376, 0, 0, 0, 0, 13184, 0, 0, 0, 0, -172380, 0, 0, 0, 0, -134932, 0, 0, 0, 0, 3996, 0, 0, 0, 0, 11776, 0, 0, 0, 0, 2180, 0, 0, 0, 0, 156, 0, 0, 0, 0, 4], [0, 0, 0, 192, 0, 0, 0, 0, 480, 0, 0, 0, 0, -83136, 0, 0, 0, 0, 536536, 0, 0, 0, 0, 687156, 0, 0, 0, 0, 309784, 0, 0, 0, 0, 70940, 0, 0, 0, 0, 8548, 0, 0, 0, 0, 512, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 1120, 0, 0, 0, 0, -22912, 0, 0, 0, 0, 58112, 0, 0, 0, 0, 588208, 0, 0, 0, 0, 618552, 0, 0, 0, 0, 224380, 0, 0, 0, 0, 40276, 0, 0, 0, 0, 3904, 0, 0, 0, 0, 196, 0, 0, 0, 0, 4]⟩
private def a12_FG : Alg12 := ⟨[0, 0, 0, 0, 2, 0, 0, 0, 0, -1], [], [], [], [0, 0, -1, 0, 0, 0, 0, 3], [], [], [], [-1, 0, 0, 0, 0, 8], [], [], []⟩
private def a12_F3c : Alg12 := ⟨[], [0, 0, 0, 0, 3], [0, -1, 0, 0, 0, 0, 1], [0, 0, 0, -1], [], [0, 0, -2], [0, 0, 0, 0, -2], [0, 4], [], [1, 0, 0, 0, 0, 3], [0, 0, -5, 0, 0, 0, 0, 1], [0, 0, 0, 0, -2]⟩
private def a12_DF3 : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, -4], [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -3], [0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1], [0, 0, 0, 0, -7], [0, 0, 0, 0, 0, 0, 6], [0, 0, 0, -4, 0, 0, 0, 0, 6], [-2, 0, 0, 0, 0, -4, 0, 0, 0, 0, 2], [0, 0, 12, 0, 0, 0, 0, -2], [0, 0, 0, 0, -8, 0, 0, 0, 0, -4], [0, 8, 0, 0, 0, 0, -2, 0, 0, 0, 0, -3], [0, 0, 0, -17, 0, 0, 0, 0, -4, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, -9]⟩
private def a12_G3_0 : Alg12 := ⟨[], [], [-1], [], [], [0, 6], [], [], [0, 0, -4], [], [0, -8], []⟩
private def a12_G3_1a : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [0, 0, 1], [], []⟩
private def a12_G3_1b : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [1], [], []⟩
private def a12_G3_2a : Alg12 := ⟨[], [], [], [], [], [], [], [], [0, 0, 2], [], [], []⟩
private def a12_G3_2b : Alg12 := ⟨[], [], [], [], [], [1], [], [], [], [], [], []⟩
private def a12_G3_3a : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [], [0, 6], []⟩
private def a12_G3_4a : Alg12 := ⟨[], [], [], [], [], [], [], [], [], [], [4], []⟩
private def a12_G3_5a : Alg12 := ⟨[], [], [], [], [], [], [-2], [], [], [], [], []⟩
private def a12_G3 : Alg12 := ⟨[], [0, 0, 0, 0, -2], [0, -1, 0, 0, 0, 0, 1], [0, 0, 0, -6], [], [0, 0, 8], [0, 0, 0, 0, -2], [0, 4], [], [-4, 0, 0, 0, 0, -2], [0, 0, 5, 0, 0, 0, 0, 1], [0, 0, 0, 0, -2]⟩
private def a12_Ra : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 20], [], [0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40], [0, 0, 4, 0, 0, 0, 0, -52], [], [0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 24, 0, 0, 0, 0, 4], [0, 0, 0, 8, 0, 0, 0, 0, -72, 0, 0, 0, 0, -16], [-4, 0, 0, 0, 0, 40, 0, 0, 0, 0, 16], []⟩
private def a12_Rb : Alg12 := ⟨[0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 315, 0, 0, 0, 0, 134, 0, 0, 0, 0, 21, 0, 0, 0, 0, 1], [0, 0, 0, -25, 0, 0, 0, 0, -190, 0, 0, 0, 0, 34, 0, 0, 0, 0, 16, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, -42, 0, 0, 0, 0, 897, 0, 0, 0, 0, 399, 0, 0, 0, 0, 63, 0, 0, 0, 0, 3], [0, 0, -8, 0, 0, 0, 0, 224, 0, 0, 0, 0, 682, 0, 0, 0, 0, 223, 0, 0, 0, 0, 26, 0, 0, 0, 0, 1], [0, 0, 0, 0, -24, 0, 0, 0, 0, -466, 0, 0, 0, 0, -164, 0, 0, 0, 0, -32, 0, 0, 0, 0, -2], [0, 24, 0, 0, 0, 0, 314, 0, 0, 0, 0, -70, 0, 0, 0, 0, -30, 0, 0, 0, 0, -2], [0, 0, 0, 72, 0, 0, 0, 0, -1332, 0, 0, 0, 0, -486, 0, 0, 0, 0, -96, 0, 0, 0, 0, -6], [8, 0, 0, 0, 0, -248, 0, 0, 0, 0, -928, 0, 0, 0, 0, -308, 0, 0, 0, 0, -42, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 515, 0, 0, 0, 0, 178, 0, 0, 0, 0, 23, 0, 0, 0, 0, 1], [0, 0, 0, 0, -159, 0, 0, 0, 0, -208, 0, 0, 0, 0, 60, 0, 0, 0, 0, 18, 0, 0, 0, 0, 1], [0, -24, 0, 0, 0, 0, 306, 0, 0, 0, 0, 1491, 0, 0, 0, 0, 531, 0, 0, 0, 0, 69, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 0, 0, 0, 744, 0, 0, 0, 0, 1054, 0, 0, 0, 0, 277, 0, 0, 0, 0, 28, 0, 0, 0, 0, 1]⟩

private lemma h12_D2 : a12_D.mul5 a12_D = (a12_D2.mulU1pow 5).trim := by rfl
private lemma h12_D3 : a12_D.mul5 a12_D2 = (a12_D3.mulU1pow 4).trim := by rfl
private lemma h12_N2 : a12_N.mul5 a12_N = (a12_N2.mulU1pow 4).trim := by rfl
private lemma h12_ND2 : a12_N.mul5 a12_D2 = (a12_ND2.mulU1pow 4).trim := by rfl
private lemma h12_u3sqD3 : a12_u3sq.mul5 a12_D3 = (a12_u3sqD3.mulU1pow 4).trim := by rfl
private lemma h12_u3sqD : a12_u3sq.mul5 a12_D = (a12_u3sqD.mulU1pow 5).trim := by rfl
private lemma h12_Nu3D : (a12_N.add a12_u3sqD).trim = a12_Nu3D := by rfl
private lemma h12_u3N2 : a12_u3.mul5 a12_N2 = (a12_u3N2.mulU1pow 5).trim := by rfl
private lemma h12_t3 : a12_Nu3D.mul5 a12_u3N2 = (a12_t3.mulU1pow 4).trim := by rfl
private lemma h12_p36 : ((a12_ND2.mulU1pow 1).sub a12_u3sqD3 |>.sub a12_t3).trim = Alg12.zero := by rfl
private lemma h12_L1 : a12_1u2u3.mul5 a12_u1DmN = (a12_L1.mulU1pow 5).trim := by rfl
private lemma h12_L2a : a12_u2.mul5 a12_u2pu1sq = (a12_L2a.mulU1pow 5).trim := by rfl
private lemma h12_L2 : a12_L2a.mul5 a12_L2b = (a12_L2.mulU1pow 5).trim := by rfl
private lemma h12_L1sq : a12_L1.mul5 a12_L1 = (a12_L1sq.mulU1pow 4).trim := by rfl
private lemma h12_L12 : a12_L2.mul5 a12_L1sq = (a12_L12.mulU1pow 3).trim := by rfl
private lemma h12_LHSa : a12_L12.mul5 a12_L12 = (a12_LHSa.mulU1pow 3).trim := by rfl
private lemma h12_u1u2N1 : a12_u1u2.mul5 a12_N1 = (a12_u1u2N1.mulU1pow 6).trim := by rfl
private lemma h12_LHS : a12_u1u2N1.mul5 a12_LHSa = (a12_LHS.mulU1pow 4).trim := by rfl
private lemma h12_FG : a12_F1.mul5 a12_G1 = (a12_FG.mulU1pow 4).trim := by rfl
private lemma h12_F3c : a12_F3a.mul5 a12_F3b = (a12_F3c.mulU1pow 4).trim := by rfl
private lemma h12_DF3 : a12_D.mul5 a12_F3c = (a12_DF3.mulU1pow 4).trim := by rfl
private lemma h12_G3 : ((a12_G3_0.mulU1pow 5).add (a12_G3_1a.mul5 a12_G3_1b) |>.add (a12_G3_2a.mul5 a12_G3_2b) |>.add (a12_G3_3a.mul5 a12_G3_2b) |>.add (a12_G3_4a.mul5 a12_u3sq) |>.add (a12_G3_5a.mul5 a12_u3)).trim = (a12_G3.mulU1pow 4).trim := by rfl
private lemma h12_Ra : a12_D2.mul5 a12_FG = (a12_Ra.mulU1pow 4).trim := by rfl
private lemma h12_Rb : a12_G3.mul5 a12_DF3 = (a12_Rb.mulU1pow 4).trim := by rfl
private lemma h12_RHS : a12_Ra.mul5 a12_Rb = (a12_LHS.mulU1pow 3).trim := by rfl

private lemma eq11_step_p36_alg {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (he : eq11_eq11 u1 u3 = 0) :
    u1 ^ 20 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2 - u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3 -
      u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) = 0 := by
  have ev_D : a12_D.eval u1 u2 u3 = eq11_D u1 u2 u3 := by simp [a12_D, Alg12.eval, Poly1.eval, eq11_D]; ring
  have ev_N : a12_N.eval u1 u2 u3 = eq11_N u1 u2 u3 := by simp [a12_N, Alg12.eval, Poly1.eval, eq11_N]; ring
  have ev_u3 : a12_u3.eval u1 u2 u3 = u3 := by simp [a12_u3, Alg12.eval, Poly1.eval]
  have ev_u3sq : a12_u3sq.eval u1 u2 u3 = u3 ^ 2 := by simp [a12_u3sq, Alg12.eval, Poly1.eval]
  have hD2 := congrArg (Alg12.eval u1 u2 u3) h12_D2
  have hD3 := congrArg (Alg12.eval u1 u2 u3) h12_D3
  have hN2 := congrArg (Alg12.eval u1 u2 u3) h12_N2
  have hND2 := congrArg (Alg12.eval u1 u2 u3) h12_ND2
  have hu3D3 := congrArg (Alg12.eval u1 u2 u3) h12_u3sqD3
  have hu3D := congrArg (Alg12.eval u1 u2 u3) h12_u3sqD
  have hNu3D := congrArg (Alg12.eval u1 u2 u3) h12_Nu3D
  have hu3N2 := congrArg (Alg12.eval u1 u2 u3) h12_u3N2
  have ht3 := congrArg (Alg12.eval u1 u2 u3) h12_t3
  have hp36 := congrArg (Alg12.eval u1 u2 u3) h12_p36
  simp only [Alg12.eval_mul5 hp he, Alg12.eval_trim, Alg12.eval_mulU1pow, Alg12.eval_add,
    Alg12.eval_sub, Alg12.eval_zero, ev_D, ev_N, ev_u3, ev_u3sq] at hD2 hD3 hN2 hND2 hu3D3 hu3D hNu3D hu3N2 ht3 hp36
  have eND2 : u1 ^ 10 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2) = u1 ^ 9 * a12_ND2.eval u1 u2 u3 := by
    calc u1 ^ 10 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2)
        = u1 ^ 5 * eq11_N u1 u2 u3 * (u1 ^ 5 * eq11_D u1 u2 u3 * eq11_D u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_N u1 u2 u3 * (u1 ^ 5 * a12_D2.eval u1 u2 u3) := by rw [hD2]
      _ = u1 ^ 5 * (u1 ^ 5 * eq11_N u1 u2 u3 * a12_D2.eval u1 u2 u3) := by ring
      _ = u1 ^ 5 * (u1 ^ 4 * a12_ND2.eval u1 u2 u3) := by rw [hND2]
      _ = u1 ^ 9 * a12_ND2.eval u1 u2 u3 := by ring
  have eD3 : u1 ^ 10 * (eq11_D u1 u2 u3) ^ 3 = u1 ^ 9 * a12_D3.eval u1 u2 u3 := by
    calc u1 ^ 10 * (eq11_D u1 u2 u3) ^ 3
        = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 5 * eq11_D u1 u2 u3 * eq11_D u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 5 * a12_D2.eval u1 u2 u3) := by rw [hD2]
      _ = u1 ^ 5 * (u1 ^ 5 * eq11_D u1 u2 u3 * a12_D2.eval u1 u2 u3) := by ring
      _ = u1 ^ 5 * (u1 ^ 4 * a12_D3.eval u1 u2 u3) := by rw [hD3]
      _ = u1 ^ 9 * a12_D3.eval u1 u2 u3 := by ring
  have eu3D3 : u1 ^ 15 * (u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3) = u1 ^ 13 * a12_u3sqD3.eval u1 u2 u3 := by
    calc u1 ^ 15 * (u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3)
        = u1 ^ 5 * u3 ^ 2 * (u1 ^ 10 * (eq11_D u1 u2 u3) ^ 3) := by ring
      _ = u1 ^ 5 * u3 ^ 2 * (u1 ^ 9 * a12_D3.eval u1 u2 u3) := by rw [eD3]
      _ = u1 ^ 9 * (u1 ^ 5 * u3 ^ 2 * a12_D3.eval u1 u2 u3) := by ring
      _ = u1 ^ 9 * (u1 ^ 4 * a12_u3sqD3.eval u1 u2 u3) := by rw [hu3D3]
      _ = u1 ^ 13 * a12_u3sqD3.eval u1 u2 u3 := by ring
  have eu3N2 : u1 ^ 10 * (u3 * (eq11_N u1 u2 u3) ^ 2) = u1 ^ 9 * a12_u3N2.eval u1 u2 u3 := by
    calc u1 ^ 10 * (u3 * (eq11_N u1 u2 u3) ^ 2)
        = u1 ^ 5 * u3 * (u1 ^ 5 * eq11_N u1 u2 u3 * eq11_N u1 u2 u3) := by ring
      _ = u1 ^ 5 * u3 * (u1 ^ 4 * a12_N2.eval u1 u2 u3) := by rw [hN2]
      _ = u1 ^ 4 * (u1 ^ 5 * u3 * a12_N2.eval u1 u2 u3) := by ring
      _ = u1 ^ 4 * (u1 ^ 5 * a12_u3N2.eval u1 u2 u3) := by rw [hu3N2]
      _ = u1 ^ 9 * a12_u3N2.eval u1 u2 u3 := by ring
  have eNu3D : u1 ^ 5 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3) = u1 ^ 5 * a12_Nu3D.eval u1 u2 u3 := by
    calc u1 ^ 5 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)
        = u1 ^ 5 * eq11_N u1 u2 u3 + (u1 ^ 5 * u3 ^ 2 * eq11_D u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_N u1 u2 u3 + (u1 ^ 5 * a12_u3sqD.eval u1 u2 u3) := by rw [hu3D]
      _ = u1 ^ 5 * (eq11_N u1 u2 u3 + a12_u3sqD.eval u1 u2 u3) := by ring
      _ = u1 ^ 5 * a12_Nu3D.eval u1 u2 u3 := by rw [hNu3D]
  have et3 : u1 ^ 20 * (u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) =
      u1 ^ 18 * a12_t3.eval u1 u2 u3 := by
    calc u1 ^ 20 * (u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3))
        = u1 ^ 5 * (u1 ^ 5 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) *
            (u1 ^ 10 * (u3 * (eq11_N u1 u2 u3) ^ 2)) := by ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_Nu3D.eval u1 u2 u3) * (u1 ^ 9 * a12_u3N2.eval u1 u2 u3) := by
            rw [eNu3D, eu3N2]
      _ = u1 ^ 14 * (u1 ^ 5 * a12_Nu3D.eval u1 u2 u3 * a12_u3N2.eval u1 u2 u3) := by ring
      _ = u1 ^ 14 * (u1 ^ 4 * a12_t3.eval u1 u2 u3) := by rw [ht3]
      _ = u1 ^ 18 * a12_t3.eval u1 u2 u3 := by ring
  calc u1 ^ 20 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2 - u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3 -
          u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3))
      = u1 ^ 10 * (u1 ^ 10 * (eq11_N u1 u2 u3 * (eq11_D u1 u2 u3) ^ 2)) -
        u1 ^ 5 * (u1 ^ 15 * (u3 ^ 2 * (eq11_D u1 u2 u3) ^ 3)) -
        u1 ^ 20 * (u3 * (eq11_N u1 u2 u3) ^ 2 * (eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3)) := by ring
    _ = u1 ^ 10 * (u1 ^ 9 * a12_ND2.eval u1 u2 u3) -
        u1 ^ 5 * (u1 ^ 13 * a12_u3sqD3.eval u1 u2 u3) -
        u1 ^ 18 * a12_t3.eval u1 u2 u3 := by rw [eND2, eu3D3, et3]
    _ = u1 ^ 18 * (u1 ^ 1 * a12_ND2.eval u1 u2 u3 - a12_u3sqD3.eval u1 u2 u3 - a12_t3.eval u1 u2 u3) := by ring
    _ = 0 := by rw [hp36, mul_zero]

private lemma eq11_poly_master_alg {A : Type*} [CommRing A] {u1 u2 u3 : A}
    (hp : eq11_p12 u1 u2 = 0) (he : eq11_eq11 u1 u3 = 0) :
    u1 ^ 75 * ((((1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) ^ 2 *
        (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 *
        (u1 * u2 * eq11_N1 u1 u2 u3)) =
      u1 ^ 75 * ((eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
        eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) := by
  have ev_D : a12_D.eval u1 u2 u3 = eq11_D u1 u2 u3 := by simp [a12_D, Alg12.eval, Poly1.eval, eq11_D]; ring
  have ev_N1 : a12_N1.eval u1 u2 u3 = eq11_N1 u1 u2 u3 := by simp [a12_N1, Alg12.eval, Poly1.eval, eq11_N1]; ring
  have ev_F1 : a12_F1.eval u1 u2 u3 = eq11_F1 u1 u2 := by simp [a12_F1, Alg12.eval, Poly1.eval, eq11_F1]; ring
  have ev_G1 : a12_G1.eval u1 u2 u3 = eq11_G1 u1 u2 := by simp [a12_G1, Alg12.eval, Poly1.eval, eq11_G1]; ring
  have ev_1u2u3 : a12_1u2u3.eval u1 u2 u3 = 1 + u2 * u3 := by simp [a12_1u2u3, Alg12.eval, Poly1.eval]; ring
  have ev_u1DmN : a12_u1DmN.eval u1 u2 u3 = u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3 := by
    simp [a12_u1DmN, Alg12.eval, Poly1.eval, eq11_D, eq11_N]; ring
  have ev_u2 : a12_u2.eval u1 u2 u3 = u2 := by simp [a12_u2, Alg12.eval, Poly1.eval]
  have ev_u2pu1sq : a12_u2pu1sq.eval u1 u2 u3 = u2 + u1 ^ 2 := by simp [a12_u2pu1sq, Alg12.eval, Poly1.eval]; ring
  have ev_L2b : a12_L2b.eval u1 u2 u3 = u1 * u2 * u3 - u1 + u3 ^ 2 := by simp [a12_L2b, Alg12.eval, Poly1.eval]; ring
  have ev_u1u2 : a12_u1u2.eval u1 u2 u3 = u1 * u2 := by simp [a12_u1u2, Alg12.eval, Poly1.eval]
  have ev_F3a : a12_F3a.eval u1 u2 u3 = u1 ^ 2 * u2 ^ 2 + u1 * u2 * u3 - u3 ^ 2 := by
    simp [a12_F3a, Alg12.eval, Poly1.eval]; ring
  have ev_F3b : a12_F3b.eval u1 u2 u3 = u2 ^ 2 * u3 ^ 2 - 3 * u2 * u3 + 1 := by
    simp [a12_F3b, Alg12.eval, Poly1.eval]; ring
  have hL1 := congrArg (Alg12.eval u1 u2 u3) h12_L1
  have hL2a := congrArg (Alg12.eval u1 u2 u3) h12_L2a
  have hL2 := congrArg (Alg12.eval u1 u2 u3) h12_L2
  have hL1sq := congrArg (Alg12.eval u1 u2 u3) h12_L1sq
  have hL12 := congrArg (Alg12.eval u1 u2 u3) h12_L12
  have hLHSa := congrArg (Alg12.eval u1 u2 u3) h12_LHSa
  have hu12N1 := congrArg (Alg12.eval u1 u2 u3) h12_u1u2N1
  have hLHS := congrArg (Alg12.eval u1 u2 u3) h12_LHS
  have hD2 := congrArg (Alg12.eval u1 u2 u3) h12_D2
  have hFG := congrArg (Alg12.eval u1 u2 u3) h12_FG
  have hF3c := congrArg (Alg12.eval u1 u2 u3) h12_F3c
  have hDF3 := congrArg (Alg12.eval u1 u2 u3) h12_DF3
  have hG3 := congrArg (Alg12.eval u1 u2 u3) h12_G3
  have hRa := congrArg (Alg12.eval u1 u2 u3) h12_Ra
  have hRb := congrArg (Alg12.eval u1 u2 u3) h12_Rb
  have hRHS := congrArg (Alg12.eval u1 u2 u3) h12_RHS
  simp only [Alg12.eval_mul5 hp he, Alg12.eval_trim, Alg12.eval_mulU1pow, Alg12.eval_add,
    ev_D, ev_N1, ev_F1, ev_G1, ev_1u2u3, ev_u1DmN, ev_u2, ev_u2pu1sq, ev_L2b, ev_u1u2,
    ev_F3a, ev_F3b] at hL1 hL2a hL2 hL1sq hL12 hLHSa hu12N1 hLHS hD2 hFG hF3c hDF3 hG3 hRa hRb hRHS
  have hG3' : u1 ^ 5 * eq11_G3c u1 u2 u3 = u1 ^ 4 * a12_G3.eval u1 u2 u3 := by
    have hG3L : u1 ^ 5 * a12_G3_0.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_1a.eval u1 u2 u3 * a12_G3_1b.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_2a.eval u1 u2 u3 * a12_G3_2b.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_3a.eval u1 u2 u3 * a12_G3_2b.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_4a.eval u1 u2 u3 * a12_u3sq.eval u1 u2 u3 +
        u1 ^ 5 * a12_G3_5a.eval u1 u2 u3 * a12_u3.eval u1 u2 u3 = u1 ^ 5 * eq11_G3c u1 u2 u3 := by
      simp [a12_G3_0, a12_G3_1a, a12_G3_1b, a12_G3_2a, a12_G3_2b, a12_G3_3a, a12_G3_4a, a12_G3_5a,
        a12_u3sq, a12_u3, Alg12.eval, Poly1.eval, eq11_G3c]; ring
    rw [← hG3L]; exact hG3
  have hF3c' : u1 ^ 5 * eq11_F3c u1 u2 u3 = u1 ^ 4 * a12_F3c.eval u1 u2 u3 := by
    simpa [eq11_F3c, mul_assoc] using hF3c
  -- Chain LHS to u1^67 * a12_LHS.eval
  set L1 := (1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)
  set L2 := u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2)
  have eL2 : u1 ^ 10 * L2 = u1 ^ 10 * a12_L2.eval u1 u2 u3 := by
    calc u1 ^ 10 * L2 = u1 ^ 5 * (u1 ^ 5 * u2 * (u2 + u1 ^ 2)) * (u1 * u2 * u3 - u1 + u3 ^ 2) := by
            dsimp [L2]; ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L2a.eval u1 u2 u3) * (u1 * u2 * u3 - u1 + u3 ^ 2) := by rw [hL2a]
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L2a.eval u1 u2 u3 * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L2.eval u1 u2 u3) := by rw [hL2]
      _ = u1 ^ 10 * a12_L2.eval u1 u2 u3 := by ring
  have eL1sq : u1 ^ 15 * L1 ^ 2 = u1 ^ 14 * a12_L1sq.eval u1 u2 u3 := by
    calc u1 ^ 15 * L1 ^ 2
        = u1 ^ 5 * (u1 ^ 5 * (1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) *
            (u1 ^ 5 * (1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) := by
            dsimp [L1]; ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_L1.eval u1 u2 u3) * (u1 ^ 5 * a12_L1.eval u1 u2 u3) := by rw [hL1]
      _ = u1 ^ 10 * (u1 ^ 5 * a12_L1.eval u1 u2 u3 * a12_L1.eval u1 u2 u3) := by ring
      _ = u1 ^ 10 * (u1 ^ 4 * a12_L1sq.eval u1 u2 u3) := by rw [hL1sq]
      _ = u1 ^ 14 * a12_L1sq.eval u1 u2 u3 := by ring
  have eL12 : u1 ^ 30 * (L1 ^ 2 * L2) = u1 ^ 27 * a12_L12.eval u1 u2 u3 := by
    calc u1 ^ 30 * (L1 ^ 2 * L2) = u1 ^ 5 * (u1 ^ 10 * L2) * (u1 ^ 15 * L1 ^ 2) := by ring
      _ = u1 ^ 5 * (u1 ^ 10 * a12_L2.eval u1 u2 u3) * (u1 ^ 14 * a12_L1sq.eval u1 u2 u3) := by
            rw [eL2, eL1sq]
      _ = u1 ^ 24 * (u1 ^ 5 * a12_L2.eval u1 u2 u3 * a12_L1sq.eval u1 u2 u3) := by ring
      _ = u1 ^ 24 * (u1 ^ 3 * a12_L12.eval u1 u2 u3) := by rw [hL12]
      _ = u1 ^ 27 * a12_L12.eval u1 u2 u3 := by ring
  have eLHSa : u1 ^ 65 * (L1 ^ 2 * L2) ^ 2 = u1 ^ 57 * a12_LHSa.eval u1 u2 u3 := by
    calc u1 ^ 65 * (L1 ^ 2 * L2) ^ 2 = u1 ^ 5 * (u1 ^ 30 * (L1 ^ 2 * L2)) * (u1 ^ 30 * (L1 ^ 2 * L2)) := by ring
      _ = u1 ^ 5 * (u1 ^ 27 * a12_L12.eval u1 u2 u3) * (u1 ^ 27 * a12_L12.eval u1 u2 u3) := by rw [eL12]
      _ = u1 ^ 54 * (u1 ^ 5 * a12_L12.eval u1 u2 u3 * a12_L12.eval u1 u2 u3) := by ring
      _ = u1 ^ 54 * (u1 ^ 3 * a12_LHSa.eval u1 u2 u3) := by rw [hLHSa]
      _ = u1 ^ 57 * a12_LHSa.eval u1 u2 u3 := by ring
  have eLHS : u1 ^ 75 * ((L1 ^ 2 * L2) ^ 2 * (u1 * u2 * eq11_N1 u1 u2 u3)) =
      u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by
    calc u1 ^ 75 * ((L1 ^ 2 * L2) ^ 2 * (u1 * u2 * eq11_N1 u1 u2 u3))
        = u1 ^ 5 * (u1 ^ 5 * (u1 * u2) * eq11_N1 u1 u2 u3) * (u1 ^ 65 * (L1 ^ 2 * L2) ^ 2) := by ring
      _ = u1 ^ 5 * (u1 ^ 6 * a12_u1u2N1.eval u1 u2 u3) * (u1 ^ 57 * a12_LHSa.eval u1 u2 u3) := by
            rw [hu12N1, eLHSa]
      _ = u1 ^ 63 * (u1 ^ 5 * a12_u1u2N1.eval u1 u2 u3 * a12_LHSa.eval u1 u2 u3) := by ring
      _ = u1 ^ 63 * (u1 ^ 4 * a12_LHS.eval u1 u2 u3) := by rw [hLHS]
      _ = u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by ring
  -- Chain RHS to u1^32 * a12_LHS.eval (then multiply by u1^35!)
  have eRa : u1 ^ 15 * ((eq11_D u1 u2 u3) ^ 2 * eq11_F1 u1 u2 * eq11_G1 u1 u2) =
      u1 ^ 13 * a12_Ra.eval u1 u2 u3 := by
    calc u1 ^ 15 * ((eq11_D u1 u2 u3) ^ 2 * eq11_F1 u1 u2 * eq11_G1 u1 u2)
        = u1 ^ 5 * (u1 ^ 5 * eq11_D u1 u2 u3 * eq11_D u1 u2 u3) *
            (u1 ^ 5 * eq11_F1 u1 u2 * eq11_G1 u1 u2) := by ring
      _ = u1 ^ 5 * (u1 ^ 5 * a12_D2.eval u1 u2 u3) * (u1 ^ 4 * a12_FG.eval u1 u2 u3) := by
            rw [hD2, hFG]
      _ = u1 ^ 9 * (u1 ^ 5 * a12_D2.eval u1 u2 u3 * a12_FG.eval u1 u2 u3) := by ring
      _ = u1 ^ 9 * (u1 ^ 4 * a12_Ra.eval u1 u2 u3) := by rw [hRa]
      _ = u1 ^ 13 * a12_Ra.eval u1 u2 u3 := by ring
  have eDF3 : u1 ^ 10 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3) = u1 ^ 8 * a12_DF3.eval u1 u2 u3 := by
    calc u1 ^ 10 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3)
        = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 5 * eq11_F3c u1 u2 u3) := by ring
      _ = u1 ^ 5 * eq11_D u1 u2 u3 * (u1 ^ 4 * a12_F3c.eval u1 u2 u3) := by rw [hF3c']
      _ = u1 ^ 4 * (u1 ^ 5 * eq11_D u1 u2 u3 * a12_F3c.eval u1 u2 u3) := by ring
      _ = u1 ^ 4 * (u1 ^ 4 * a12_DF3.eval u1 u2 u3) := by rw [hDF3]
      _ = u1 ^ 8 * a12_DF3.eval u1 u2 u3 := by ring
  have eRb : u1 ^ 20 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) =
      u1 ^ 16 * a12_Rb.eval u1 u2 u3 := by
    calc u1 ^ 20 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3)
        = u1 ^ 5 * (u1 ^ 5 * eq11_G3c u1 u2 u3) * (u1 ^ 10 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3)) := by ring
      _ = u1 ^ 5 * (u1 ^ 4 * a12_G3.eval u1 u2 u3) * (u1 ^ 8 * a12_DF3.eval u1 u2 u3) := by
            rw [hG3', eDF3]
      _ = u1 ^ 12 * (u1 ^ 5 * a12_G3.eval u1 u2 u3 * a12_DF3.eval u1 u2 u3) := by ring
      _ = u1 ^ 12 * (u1 ^ 4 * a12_Rb.eval u1 u2 u3) := by rw [hRb]
      _ = u1 ^ 16 * a12_Rb.eval u1 u2 u3 := by ring
  have eRHS : u1 ^ 75 * ((eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
        eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) = u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by
    calc u1 ^ 75 * ((eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
            eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3)
        = u1 ^ 35 * (u1 ^ 5 * (u1 ^ 15 * ((eq11_D u1 u2 u3) ^ 2 * eq11_F1 u1 u2 * eq11_G1 u1 u2)) *
            (u1 ^ 20 * (eq11_D u1 u2 u3 * eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3))) := by ring
      _ = u1 ^ 35 * (u1 ^ 5 * (u1 ^ 13 * a12_Ra.eval u1 u2 u3) * (u1 ^ 16 * a12_Rb.eval u1 u2 u3)) := by
            rw [eRa, eRb]
      _ = u1 ^ 64 * (u1 ^ 5 * a12_Ra.eval u1 u2 u3 * a12_Rb.eval u1 u2 u3) := by ring
      _ = u1 ^ 64 * (u1 ^ 3 * a12_LHS.eval u1 u2 u3) := by rw [hRHS]
      _ = u1 ^ 67 * a12_LHS.eval u1 u2 u3 := by ring
  exact eLHS.trans eRHS.symm

private lemma eq11_bridge_hF3_poly {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    (eq11_N1 u1 u2 u3) ^ 2 + 4 * u3 * eq11_N1 u1 u2 u3 * eq11_D u1 u2 u3 -
      u3 ^ 2 * (eq11_D u1 u2 u3) ^ 2 = 4 * eq11_F3c u1 u2 u3 := by
  simp [eq11_N1, eq11_D, eq11_F3c]; ring

private lemma eq11_bridge_hG3_poly {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    u3 ^ 2 * (eq11_D u1 u2 u3) ^ 2 + u3 * eq11_N1 u1 u2 u3 * eq11_D u1 u2 u3 -
      (eq11_N1 u1 u2 u3) ^ 2 = eq11_G3c u1 u2 u3 := by
  simp [eq11_N1, eq11_D, eq11_G3c]; ring

private lemma eq11_bridge_hL2_poly {A : Type*} [CommRing A] (u1 u2 u3 : A) :
    eq11_N u1 u2 u3 + u3 ^ 2 * eq11_D u1 u2 u3 =
      -2 * u3 * (u2 * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by
  simp [eq11_N, eq11_D]; ring

private lemma eq11_bridge_hLHS {A : Type*} [CommRing A] {u1 u2 u3 u6 D N N1 : A}
    (hk1 : u1 * u2 ^ 2 * (u2 + u1 ^ 2) = u2 - u1 ^ 2)
    (hk3 : u3 * u6 ^ 2 * (u6 + u3 ^ 2) = u6 - u3 ^ 2)
    (hu6 : u6 * D = N) (hN : N = u3 * N1)
    (hL2p : N + u3 ^ 2 * D = -2 * u3 * (u2 * (u1 * u2 * u3 - u1 + u3 ^ 2))) :
    let k1 := u1 * u2 ^ 2
    let k3 := u3 * u6 ^ 2
    (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
        ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4) =
      64 * u1 * u3 ^ 5 *
        ((((1 + u2 * u3) * (u1 * D - N)) ^ 2 *
          (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 * (u1 * u2 * N1)) := by
  intro k1 k3
  have h1mk1 : (1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2 = 4 * u1 ^ 2 * u2 := by
    calc (1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2
        = (u2 + u1 ^ 2) ^ 2 - (k1 * (u2 + u1 ^ 2)) ^ 2 := by ring
      _ = (u2 + u1 ^ 2) ^ 2 - (u2 - u1 ^ 2) ^ 2 := by rw [hk1]
      _ = 4 * u1 ^ 2 * u2 := by ring
  have h1mk3 : (1 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D = 4 * u3 ^ 3 * N1 := by
    calc (1 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D
        = ((u6 + u3 ^ 2) ^ 2 - (k3 * (u6 + u3 ^ 2)) ^ 2) * D := by ring
      _ = ((u6 + u3 ^ 2) ^ 2 - (u6 - u3 ^ 2) ^ 2) * D := by rw [hk3]
      _ = 4 * u3 ^ 2 * (u6 * D) := by ring
      _ = 4 * u3 ^ 2 * (u3 * N1) := by rw [hu6, hN]
      _ = 4 * u3 ^ 3 * N1 := by ring
  have hL2 : (u2 + u1 ^ 2) * (u6 + u3 ^ 2) * D =
      -2 * u3 * (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by
    calc (u2 + u1 ^ 2) * (u6 + u3 ^ 2) * D = (u2 + u1 ^ 2) * (u6 * D + u3 ^ 2 * D) := by ring
      _ = (u2 + u1 ^ 2) * (N + u3 ^ 2 * D) := by rw [hu6]
      _ = (u2 + u1 ^ 2) * (-2 * u3 * (u2 * (u1 * u2 * u3 - u1 + u3 ^ 2))) := by rw [hL2p]
      _ = -2 * u3 * (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2)) := by ring
  have hL1 : (1 + u2 * u3) * (u1 - u6) * D = (1 + u2 * u3) * (u1 * D - N) := by
    calc (1 + u2 * u3) * (u1 - u6) * D = (1 + u2 * u3) * (u1 * D - u6 * D) := by ring
      _ = (1 + u2 * u3) * (u1 * D - N) := by rw [hu6]
  have hstep1 : ∀ (P1 P3 D A1 A3 Q : A),
      P1 ^ 4 * P3 ^ 4 * D ^ 7 * (A1 * A3 * Q ^ 4) =
        (A1 * P1 ^ 2) * (A3 * P3 ^ 2 * D) * (P1 * P3 * D) ^ 2 * (Q * D) ^ 4 := by
    intro P1 P3 D A1 A3 Q; ring
  have hstep2 : ∀ (u1 u2 u3 N1 X1 X2 : A),
      (4 * u1 ^ 2 * u2) * (4 * u3 ^ 3 * N1) * (-2 * u3 * X2) ^ 2 * X1 ^ 4 =
        64 * u1 * u3 ^ 5 * ((X1 ^ 2 * X2) ^ 2 * (u1 * u2 * N1)) := by
    intro u1 u2 u3 N1 X1 X2; ring
  calc (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
          ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4)
      = ((1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2) * ((1 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D) *
          ((u2 + u1 ^ 2) * (u6 + u3 ^ 2) * D) ^ 2 *
          ((1 + u2 * u3) * (u1 - u6) * D) ^ 4 := hstep1 _ _ _ _ _ _
    _ = (4 * u1 ^ 2 * u2) * (4 * u3 ^ 3 * N1) *
          (-2 * u3 * (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 *
          ((1 + u2 * u3) * (u1 * D - N)) ^ 4 := by rw [h1mk1, h1mk3, hL2, hL1]
    _ = 64 * u1 * u3 ^ 5 *
          ((((1 + u2 * u3) * (u1 * D - N)) ^ 2 *
            (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 * (u1 * u2 * N1)) :=
          hstep2 _ _ _ _ _ _

private lemma eq11_bridge_hRHS {A : Type*} [CommRing A] {u1 u2 u3 u6 D N N1 F1 G1 F3 G3 : A}
    (hk1 : u1 * u2 ^ 2 * (u2 + u1 ^ 2) = u2 - u1 ^ 2)
    (hk3 : u3 * u6 ^ 2 * (u6 + u3 ^ 2) = u6 - u3 ^ 2)
    (hu6 : u6 * D = N) (hN : N = u3 * N1)
    (hF1p : (u2 + u1 ^ 2) ^ 2 + (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = F1)
    (hG1p : (u2 + u1 ^ 2) ^ 2 - 4 * (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = 4 * G1)
    (hF3p : N1 ^ 2 + 4 * u3 * N1 * D - u3 ^ 2 * D ^ 2 = 4 * F3)
    (hG3p : u3 ^ 2 * D ^ 2 + u3 * N1 * D - N1 ^ 2 = G3) :
    let k1 := u1 * u2 ^ 2
    let k3 := u3 * u6 ^ 2
    (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
        (u1 * u3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) =
      64 * u1 * u3 ^ 5 * (D ^ 3 * F1 * G1 * F3 * G3) := by
  intro k1 k3
  have hF1 : (1 + k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2 = F1 := by
    calc (1 + k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2
        = (u2 + u1 ^ 2) ^ 2 + (k1 * (u2 + u1 ^ 2)) * (u2 + u1 ^ 2) -
            (k1 * (u2 + u1 ^ 2)) ^ 2 := by ring
      _ = (u2 + u1 ^ 2) ^ 2 + (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 := by rw [hk1]
      _ = F1 := hF1p
  have hG1 : (1 - 4 * k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2 = 4 * G1 := by
    calc (1 - 4 * k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2
        = (u2 + u1 ^ 2) ^ 2 - 4 * (k1 * (u2 + u1 ^ 2)) * (u2 + u1 ^ 2) -
            (k1 * (u2 + u1 ^ 2)) ^ 2 := by ring
      _ = (u2 + u1 ^ 2) ^ 2 - 4 * (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 := by rw [hk1]
      _ = 4 * G1 := hG1p
  have hF3 : (1 + k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2 = 4 * u3 ^ 2 * F3 := by
    calc (1 + k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2
        = ((u6 + u3 ^ 2) ^ 2 + (k3 * (u6 + u3 ^ 2)) * (u6 + u3 ^ 2) -
            (k3 * (u6 + u3 ^ 2)) ^ 2) * D ^ 2 := by ring
      _ = ((u6 + u3 ^ 2) ^ 2 + (u6 - u3 ^ 2) * (u6 + u3 ^ 2) - (u6 - u3 ^ 2) ^ 2) * D ^ 2 := by
            rw [hk3]
      _ = (u6 * D) ^ 2 + 4 * u3 ^ 2 * (u6 * D) * D - u3 ^ 4 * D ^ 2 := by ring
      _ = u3 ^ 2 * (N1 ^ 2 + 4 * u3 * N1 * D - u3 ^ 2 * D ^ 2) := by rw [hu6, hN]; ring
      _ = 4 * u3 ^ 2 * F3 := by rw [hF3p]; ring
  have hG3 : (1 - 4 * k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2 = 4 * u3 ^ 2 * G3 := by
    calc (1 - 4 * k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2
        = ((u6 + u3 ^ 2) ^ 2 - 4 * (k3 * (u6 + u3 ^ 2)) * (u6 + u3 ^ 2) -
            (k3 * (u6 + u3 ^ 2)) ^ 2) * D ^ 2 := by ring
      _ = ((u6 + u3 ^ 2) ^ 2 - 4 * (u6 - u3 ^ 2) * (u6 + u3 ^ 2) - (u6 - u3 ^ 2) ^ 2) * D ^ 2 := by
            rw [hk3]
      _ = 4 * (u3 ^ 4 * D ^ 2 + u3 ^ 2 * (u6 * D) * D - (u6 * D) ^ 2) := by ring
      _ = 4 * u3 ^ 2 * (u3 ^ 2 * D ^ 2 + u3 * N1 * D - N1 ^ 2) := by rw [hu6, hN]; ring
      _ = 4 * u3 ^ 2 * G3 := by rw [hG3p]
  calc (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * D ^ 7 *
          (u1 * u3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
            (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2))
      = u1 * u3 * D ^ 3 * ((1 + k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2) *
          ((1 - 4 * k1 - k1 ^ 2) * (u2 + u1 ^ 2) ^ 2) *
          ((1 + k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2) *
          ((1 - 4 * k3 - k3 ^ 2) * (u6 + u3 ^ 2) ^ 2 * D ^ 2) := by ring
    _ = u1 * u3 * D ^ 3 * F1 * (4 * G1) * (4 * u3 ^ 2 * F3) * (4 * u3 ^ 2 * G3) := by
          rw [hF1, hG1, hF3, hG3]
    _ = 64 * u1 * u3 ^ 5 * (D ^ 3 * F1 * G1 * F3 * G3) := by ring

private lemma eq11_bridge_eq2 {A : Type*} [CommRing A] {u1 u2 u3 u6 : A}
    (hp : eq11_p12 u1 u2 = 0)
    (hp36 : u6 - u3 ^ 2 = u3 * u6 ^ 2 * (u6 + u3 ^ 2))
    (hu6 : u6 * eq11_D u1 u2 u3 = eq11_N u1 u2 u3)
    (hM : ((((1 + u2 * u3) * (u1 * eq11_D u1 u2 u3 - eq11_N u1 u2 u3)) ^ 2 *
        (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3 - u1 + u3 ^ 2))) ^ 2 *
        (u1 * u2 * eq11_N1 u1 u2 u3)) =
      (eq11_D u1 u2 u3) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
        eq11_F3c u1 u2 u3 * eq11_G3c u1 u2 u3) :
    let k1 := u1 * u2 ^ 2
    let k3 := u3 * u6 ^ 2
    (u2 + u1 ^ 2) ^ 4 * (u6 + u3 ^ 2) ^ 4 * (eq11_D u1 u2 u3) ^ 7 *
      ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4 -
        u1 * u3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) = 0 := by
  intro k1 k3
  have hN : eq11_N u1 u2 u3 = u3 * eq11_N1 u1 u2 u3 := by simp [eq11_N, eq11_N1]; ring
  have hk1 : u1 * u2 ^ 2 * (u2 + u1 ^ 2) = u2 - u1 ^ 2 := by
    have h : u2 - u1 ^ 2 - u1 * u2 ^ 2 * (u2 + u1 ^ 2) = 0 := hp
    linear_combination -h
  have hF1p : (u2 + u1 ^ 2) ^ 2 + (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = eq11_F1 u1 u2 := by
    simp [eq11_F1]; ring
  have hG1p : (u2 + u1 ^ 2) ^ 2 - 4 * (u2 - u1 ^ 2) * (u2 + u1 ^ 2) - (u2 - u1 ^ 2) ^ 2 = 4 * eq11_G1 u1 u2 := by
    simp [eq11_G1]; ring
  have hLHS := eq11_bridge_hLHS hk1 hp36.symm hu6 hN (eq11_bridge_hL2_poly u1 u2 u3)
  have hRHS := eq11_bridge_hRHS hk1 hp36.symm hu6 hN hF1p hG1p
    (eq11_bridge_hF3_poly u1 u2 u3) (eq11_bridge_hG3_poly u1 u2 u3)
  rw [mul_sub, hLHS, hRHS, hM, sub_self]

/-- Exact Equation (2) satisfied by the actual `(R̃(q³), R̃(q⁶))` in `ℤ⟦X⟧`, proved in 15 lines
from `LN_p236_id08_cleared`, `LN_p236_id09_cleared`, and `rr_param_k_master_int`. -/
private lemma eq11_eq2_actual :
    let R1 : ℤ⟦X⟧ := rogersCF ℤ
    let R2 : ℤ⟦X⟧ := (rogersCF ℤ).expand 2 (by decide)
    let R3 : ℤ⟦X⟧ := (rogersCF ℤ).expand 3 (by decide)
    let R6 : ℤ⟦X⟧ := (rogersCF ℤ).expand 6 (by decide)
    let k1 : ℤ⟦X⟧ := X * R1 * R2 ^ 2
    let k3 : ℤ⟦X⟧ := X ^ 3 * R3 * R6 ^ 2
    (1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4 =
      R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
        (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2) := by
  intro R1 R2 R3 R6 k1 k3
  set G1 := rogersG ℤ
  set H1 := rogersH ℤ
  set G2 := G1.expand 2 (by decide)
  set H2 := H1.expand 2 (by decide)
  set G3 := G1.expand 3 (by decide)
  set H3 := H1.expand 3 (by decide)
  set G6 := G1.expand 6 (by decide)
  set H6 := H1.expand 6 (by decide)
  set f1 := eulerProd ℤ
  set f2 := eulerProdPow ℤ 2
  set f3 := eulerProdPow ℤ 3
  set f5 := eulerProdPow ℤ 5
  set f6 := eulerProdPow ℤ 6
  set f10 := eulerProdPow ℤ 10
  set f15 := eulerProdPow ℤ 15
  set f30 := eulerProdPow ℤ 30
  -- From id08 * id09: G1 G2 G3 G6 * (1 + X R2 R3) * (R1 - X R6) = 1
  have h0809 : G1 * G2 * G3 * G6 * ((1 + X * R2 * R3) * (R1 - X * R6)) = 1 := by
    have h8 := LN_p236_id08_cleared ℤ
    have h9 := LN_p236_id09_cleared ℤ
    have hmul : (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) *
        ((G2 * G3 + X * (H2 * H3)) * (G6 * H1 - X * (G1 * H6))) =
        (negSubst ℤ (ramanujanChi ℤ) * (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) * 1 := by
      calc _ = (negSubst ℤ (ramanujanChi ℤ) * (G2 * G3 + X * (H2 * H3))) *
              ((negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) *
                (G6 * H1 - X * (G1 * H6))) := by ring
        _ = (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide) * negSubst ℤ (ramanujanChi ℤ) := by
              rw [h8, h9]
        _ = _ := by ring
    have hu : IsUnit (negSubst ℤ (ramanujanChi ℤ) *
        (negSubst ℤ (ramanujanChi ℤ)).expand 3 (by decide)) :=
      ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ)).mul
        ((isUnit_expand_iff ℤ (by decide)).mpr ((isUnit_negSubst_iff ℤ).mpr (isUnit_ramanujanChi ℤ)))
    have hprod1 := hu.mul_left_cancel hmul
    have hR1 : R1 * G1 = H1 := rogersCF_eq_rogersH_div_rogersG ℤ
    have hR2 : R2 * G2 = H2 := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 2 (by decide)) hR1
    have hR3 : R3 * G3 = H3 := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 3 (by decide)) hR1
    have hR6 : R6 * G6 = H6 := by
      simpa only [map_mul] using congrArg (PowerSeries.expand 6 (by decide)) hR1
    calc G1 * G2 * G3 * G6 * ((1 + X * R2 * R3) * (R1 - X * R6))
        = (G2 * G3 + X * ((R2 * G2) * (R3 * G3))) *
            (G6 * (R1 * G1) - X * (G1 * (R6 * G6))) := by ring
      _ = (G2 * G3 + X * (H2 * H3)) * (G6 * H1 - X * (G1 * H6)) := by rw [hR1, hR2, hR3, hR6]
      _ = 1 := hprod1
  -- (f1 * f2)^2 * R1 * R2^2 * (1 - k1^2) = (f5 * f10)^2 * (1 + k1 - k1^2) * (1 - 4*k1 - k1^2)
  have hf12 : (f1 * f2) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2)) =
      (f5 * f10) ^ 2 * ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)) := by
    have hψφ : ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ) = f1 * f2 := by
      apply ((isUnit_eulerProd ℤ).mul (isUnit_eulerProdPow ℤ (k := 2) (by decide))).mul_left_cancel
      calc f1 * f2 * (ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ))
          = (f1 * ramanujanPsi ℤ) * (negSubst ℤ (ramanujanPhi ℤ) * f2) := by ring
        _ = (f2 ^ 2) * (f1 ^ 2) := by
              rw [ramanujanPsi_mul_eulerProd ℤ, negSubst_ramanujanPhi_mul_eulerProdPow_two ℤ]
        _ = f1 * f2 * (f1 * f2) := by ring
    have hψφ5 : (ramanujanPsi ℤ).expand 5 (by decide) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) = f5 * f10 := by
      have h := congrArg (PowerSeries.expand 5 (by decide)) hψφ
      simpa only [map_mul, f1, f2, expand_eulerProdPow ℤ (m := 2) (n := 5) (by decide) (by decide),
        ← eulerProdPow_eq_expand ℤ (k := 5) (by decide)] using h
    have hpsi_k := rr_param_k_master_int.2.2.2.2.1
    have hphi_k := rr_param_k_master_int.2.2.2.2.2
    calc (f1 * f2) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2))
        = (ramanujanPsi ℤ * negSubst ℤ (ramanujanPhi ℤ)) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2)) := by
            rw [hψφ]
      _ = (R1 * R2 ^ 2 * (ramanujanPsi ℤ) ^ 2) *
            ((1 - k1 ^ 2) * (negSubst ℤ (ramanujanPhi ℤ)) ^ 2) := by ring
      _ = ((1 + k1 - k1 ^ 2) * ((ramanujanPsi ℤ).expand 5 (by decide)) ^ 2) *
            ((1 - 4 * k1 - k1 ^ 2) * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2) := by
            rw [← hpsi_k, hphi_k]
      _ = ((ramanujanPsi ℤ).expand 5 (by decide) *
            (negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide)) ^ 2 *
            ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)) := by ring
      _ = (f5 * f10) ^ 2 * ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)) := by rw [hψφ5]
  have hf36 : (f3 * f6) ^ 2 * (R3 * R6 ^ 2 * (1 - k3 ^ 2)) =
      (f15 * f30) ^ 2 * ((1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hf12
    have hR6' : R2.expand 3 (by decide) = R6 := expand_expand_eq ℤ (by decide) (by decide) _
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
      f1, f2, f5, f10, k1, R1, hR6',
      expand_eulerProdPow ℤ (m := 2) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      expand_eulerProdPow ℤ (m := 10) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using h
  -- G_j^2 * R_j * f_j = f_{5j} for j = 1, 2, 3, 6
  have hG1 : G1 ^ 2 * R1 * f1 = f5 := by
    have h1 := rogersG_mul_rogersH_mul_eulerProd ℤ
    rw [← rogersCF_eq_rogersH_div_rogersG ℤ] at h1
    calc G1 ^ 2 * R1 * f1 = G1 * (R1 * G1) * f1 := by ring
      _ = f5 := h1
  have hG2 : G2 ^ 2 * R2 * f2 = f10 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5,
      expand_eulerProdPow ℤ (m := 5) (n := 2) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 2) (by decide)] using h
  have hG3 : G3 ^ 2 * R3 * f3 = f15 := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5,
      expand_eulerProdPow ℤ (m := 5) (n := 3) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 3) (by decide)] using h
  have hG6 : G6 ^ 2 * R6 * f6 = f30 := by
    have h := congrArg (PowerSeries.expand 6 (by decide)) hG1
    simpa only [map_mul, map_pow, f1, f5,
      expand_eulerProdPow ℤ (m := 5) (n := 6) (by decide) (by decide),
      ← eulerProdPow_eq_expand ℤ (k := 6) (by decide)] using h
  have hGprod : (G1 * G2 * G3 * G6) ^ 4 * (R1 * R2 * R3 * R6) ^ 2 * (f1 * f2 * f3 * f6) ^ 2 =
      (f5 * f10 * f15 * f30) ^ 2 := by
    calc (G1 * G2 * G3 * G6) ^ 4 * (R1 * R2 * R3 * R6) ^ 2 * (f1 * f2 * f3 * f6) ^ 2
        = ((G1 ^ 2 * R1 * f1) * (G2 ^ 2 * R2 * f2) * (G3 ^ 2 * R3 * f3) * (G6 ^ 2 * R6 * f6)) ^ 2 := by
            ring
      _ = (f5 * f10 * f15 * f30) ^ 2 := by rw [hG1, hG2, hG3, hG6]
  have hu : IsUnit ((f5 * f10 * f15 * f30) ^ 2 * (R1 * R2 ^ 2 * R3 * R6 ^ 2)) := by
    have hf : IsUnit ((f5 * f10 * f15 * f30) ^ 2) :=
      ((((isUnit_eulerProdPow ℤ (k := 5) (by decide)).mul
        (isUnit_eulerProdPow ℤ (k := 10) (by decide))).mul
        (isUnit_eulerProdPow ℤ (k := 15) (by decide))).mul
        (isUnit_eulerProdPow ℤ (k := 30) (by decide))).pow 2
    have hR : IsUnit (R1 * R2 ^ 2 * R3 * R6 ^ 2) :=
      (((isUnit_rogersCF ℤ).mul
        (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 2)).mul
        ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ))).mul
        (((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow 2)
    exact hf.mul hR
  apply hu.mul_left_cancel
  have h4 := congrArg (· ^ 4) h0809
  rw [mul_pow, one_pow] at h4
  calc (f5 * f10 * f15 * f30) ^ 2 * (R1 * R2 ^ 2 * R3 * R6 ^ 2) *
          ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4)
      = ((G1 * G2 * G3 * G6) ^ 4 * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4) *
          (R1 * R2 * R3 * R6) ^ 2 *
          ((f1 * f2) ^ 2 * (R1 * R2 ^ 2 * (1 - k1 ^ 2))) *
          ((f3 * f6) ^ 2 * (R3 * R6 ^ 2 * (1 - k3 ^ 2))) := by
            rw [← hGprod]; ring
    _ = 1 * (R1 * R2 * R3 * R6) ^ 2 *
          ((f5 * f10) ^ 2 * ((1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2))) *
          ((f15 * f30) ^ 2 * ((1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2))) := by
            rw [h4, hf12, hf36]
    _ = (f5 * f10 * f15 * f30) ^ 2 * (R1 * R2 ^ 2 * R3 * R6 ^ 2) *
          (R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
            (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) := by ring

/-- Strong-induction uniqueness for `(R₃, R₆)` solving `p36` and Equation (2) over `ℤ⟦X⟧`. -/
private lemma eq11_pair_unique {R3 R6 R3' R6' : ℤ⟦X⟧}
    (hp : R6 - R3 ^ 2 = X ^ 3 * R3 * R6 ^ 2 * (R6 + R3 ^ 2))
    (hp' : R6' - R3' ^ 2 = X ^ 3 * R3' * R6' ^ 2 * (R6' + R3' ^ 2))
    (heq : let R1 := rogersCF ℤ; let R2 := (rogersCF ℤ).expand 2 (by decide)
      let k1 := X * R1 * R2 ^ 2; let k3 := X ^ 3 * R3 * R6 ^ 2
      (1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4 =
        R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2))
    (heq' : let R1 := rogersCF ℤ; let R2 := (rogersCF ℤ).expand 2 (by decide)
      let k1 := X * R1 * R2 ^ 2; let k3' := X ^ 3 * R3' * R6' ^ 2
      (1 - k1 ^ 2) * (1 - k3' ^ 2) * ((1 + X * R2 * R3') * (R1 - X * R6')) ^ 4 =
        R1 * R3' * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3' - k3' ^ 2) * (1 - 4 * k3' - k3' ^ 2)) :
    R3 = R3' ∧ R6 = R6' := by
  set R1 := rogersCF ℤ
  set R2 := (rogersCF ℤ).expand 2 (by decide)
  set k1 := X * R1 * R2 ^ 2
  set k3 := X ^ 3 * R3 * R6 ^ 2
  set k3' := X ^ 3 * R3' * R6' ^ 2
  have hmain : ∀ n, R3.coeff n = R3'.coeff n ∧ R6.coeff n = R6'.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hk3_eq : ∀ j ≤ n, k3.coeff j = k3'.coeff j := by
        intro j hj
        dsimp [k3, k3']
        rw [mul_assoc, mul_assoc]
        refine coeff_X_pow_mul_congr (k := 3) (by decide) fun i hi ↦ ?_
        exact coeff_mul_congr (fun l hl ↦ (ih l (by omega)).1)
          (coeff_pow_congr 2 (fun l hl ↦ (ih l (by omega)).2))
      have h1k3_eq : ∀ j ≤ n, (1 - k3 ^ 2).coeff j = (1 - k3' ^ 2).coeff j := by
        intro j hj
        rw [map_sub, map_sub, coeff_pow_congr 2 hk3_eq j hj]
      have hA_eq : ∀ j ≤ n, (1 + X * R2 * R3).coeff j = (1 + X * R2 * R3').coeff j := by
        intro j hj
        rw [map_add, map_add, mul_assoc, mul_assoc]
        congr 1
        refine coeff_X_mul_congr fun i hi ↦ ?_
        exact coeff_mul_congr (fun _ _ ↦ rfl) (fun l hl ↦ (ih l (by omega)).1)
      have hB_eq : ∀ j ≤ n, (R1 - X * R6).coeff j = (R1 - X * R6').coeff j := by
        intro j hj
        rw [map_sub, map_sub]
        congr 1
        exact coeff_X_mul_congr fun i hi ↦ (ih i (by omega)).2
      have hLHS_eq : ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + X * R2 * R3) * (R1 - X * R6)) ^ 4).coeff n =
          ((1 - k1 ^ 2) * (1 - k3' ^ 2) * ((1 + X * R2 * R3') * (R1 - X * R6')) ^ 4).coeff n := by
        refine coeff_mul_congr ?_ ?_
        · intro j hj
          exact coeff_mul_congr (fun _ _ ↦ rfl) (fun l hl ↦ h1k3_eq l (by omega))
        · intro j hj
          exact coeff_pow_congr 4
            (fun l hl ↦ coeff_mul_congr (fun i hi ↦ hA_eq i (by omega))
              (fun i hi ↦ hB_eq i (by omega))) j hj
      set C := R1 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2)
      set P3 := (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)
      set P3' := (1 + k3' - k3' ^ 2) * (1 - 4 * k3' - k3' ^ 2)
      have hP3_eq : ∀ j ≤ n, P3.coeff j = P3'.coeff j := by
        intro j hj
        refine coeff_mul_congr ?_ ?_
        · intro l hl
          simp only [map_add, map_sub, hk3_eq l (by omega), coeff_pow_congr 2 hk3_eq l (by omega)]
        · intro l hl
          simp only [map_sub, coeff_pow_congr 2 hk3_eq l (by omega),
            show (4 * k3).coeff l = (4 * k3').coeff l by
              exact coeff_mul_congr (fun _ _ ↦ rfl) (fun i hi ↦ hk3_eq i (by omega))]
      have hCP_eq : ∀ j ≤ n, (C * P3).coeff j = (C * P3').coeff j := by
        intro j hj
        exact coeff_mul_congr (fun _ _ ↦ rfl) (fun l hl ↦ hP3_eq l (by omega))
      have hCP0 : (C * P3').coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        have hk10 : k1.constantCoeff = 0 := by simp [k1]
        have hk3'0 : k3'.constantCoeff = 0 := by simp [k3']
        simp [C, P3', R1, hk10, hk3'0]
      have hR3n : R3.coeff n = R3'.coeff n := by
        have h1 : (R3 * (C * P3)).coeff n = (R3' * (C * P3')).coeff n := by
          have hr1 : R1 * R3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
              (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2) = R3 * (C * P3) := by dsimp [C, P3]; ring
          have hr2 : R1 * R3' * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
              (1 + k3' - k3' ^ 2) * (1 - 4 * k3' - k3' ^ 2) = R3' * (C * P3') := by
                dsimp [C, P3']; ring
          rw [← hr1, ← hr2, ← heq, ← heq']
          exact hLHS_eq
        have h2 : (R3 * (C * P3)).coeff n = (R3 * (C * P3')).coeff n :=
          coeff_mul_congr (fun _ _ ↦ rfl) hCP_eq
        rw [h2] at h1
        have hdiff : ((R3 - R3') * (C * P3')).coeff n = 0 := by
          rw [sub_mul, map_sub, h1, sub_self]
        rw [PowerSeries.coeff_mul] at hdiff
        have hsum : ∑ p ∈ HasAntidiagonal.antidiagonal n, (R3 - R3').coeff p.1 * (C * P3').coeff p.2 =
            (R3 - R3').coeff n * (C * P3').coeff 0 := by
          rw [Finset.sum_eq_single (n, 0)]
          · intro p hp hne
            rw [HasAntidiagonal.mem_antidiagonal] at hp
            have hlt : p.1 < n := by
              have : p.1 ≠ n := fun h ↦ hne (Prod.ext h (by omega))
              omega
            rw [map_sub, (ih p.1 hlt).1, sub_self, zero_mul]
          · intro hnot; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) hnot
        rw [hsum, hCP0, mul_one, map_sub] at hdiff
        exact sub_eq_zero.mp hdiff
      have hR3_le : ∀ j ≤ n, R3.coeff j = R3'.coeff j := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact hR3n
        · exact (ih j hlt).1
      have hR6n : R6.coeff n = R6'.coeff n := by
        have hassoc : ∀ a b c d : ℤ⟦X⟧, a * b * c * d = a * (b * c * d) := fun a b c d ↦ by
          rw [mul_assoc, mul_assoc, mul_assoc]
        have h1 : R6 = R3 ^ 2 + X ^ 3 * (R3 * R6 ^ 2 * (R6 + R3 ^ 2)) := by
          have h1' : R6 - R3 ^ 2 = X ^ 3 * (R3 * R6 ^ 2 * (R6 + R3 ^ 2)) := by
            rw [hp]; exact hassoc _ _ _ _
          exact eq_add_of_sub_eq' h1'
        have h2 : R6' = R3' ^ 2 + X ^ 3 * (R3' * R6' ^ 2 * (R6' + R3' ^ 2)) := by
          have h2' : R6' - R3' ^ 2 = X ^ 3 * (R3' * R6' ^ 2 * (R6' + R3' ^ 2)) := by
            rw [hp']; exact hassoc _ _ _ _
          exact eq_add_of_sub_eq' h2'
        rw [h1, h2, map_add, map_add, coeff_pow_congr 2 hR3_le n (le_refl n)]
        congr 1
        refine coeff_X_pow_mul_congr (k := 3) (by decide) fun i hi ↦ ?_
        refine coeff_mul_congr ?_ ?_
        · intro l hl
          exact coeff_mul_congr (fun j hj ↦ (ih j (by omega)).1)
            (coeff_pow_congr 2 (fun j hj ↦ (ih j (by omega)).2))
        · intro l hl
          rw [map_add, map_add, (ih l (by omega)).2,
            coeff_pow_congr 2 (fun j hj ↦ (ih j (by omega)).1) l (le_refl l)]
      exact ⟨hR3n, hR6n⟩
  exact ⟨PowerSeries.ext fun n ↦ (hmain n).1, PowerSeries.ext fun n ↦ (hmain n).2⟩

private lemma ring_R3s_of_fix {A : Type*} [CommRing A] {x r1 r3 : A}
    (h : r3 = r1 ^ 3 + x * (3 * r1 ^ 2 * r3 ^ 2 - x * (r1 * r3 ^ 3 * (r3 - r1 ^ 3)))) :
    (r3 - r1 ^ 3) * (1 + x ^ 2 * r1 * r3 ^ 3) = 3 * x * r1 ^ 2 * r3 ^ 2 := by
  linear_combination h

private lemma ring_eq11_heq11s {A : Type*} [CommRing A] {x r1 r3 : A}
    (h : (r3 - r1 ^ 3) * (1 + (x ^ 5) ^ 2 * r1 * r3 ^ 3) = 3 * x ^ 5 * r1 ^ 2 * r3 ^ 2) :
    eq11_eq11 (x * r1) (x ^ 3 * r3) = 0 := by
  dsimp [eq11_eq11]
  linear_combination x ^ 3 * h

private lemma ring_eq11_hu6D {A : Type*} [CommRing A] {x r1 r2 r3 r6 : A}
    (h : r6 * (1 - 2 * x ^ 5 * r2 * r3 - x ^ 5 * r1 * r2 ^ 2) =
      -r3 ^ 2 + 2 * r1 * r2 * r3 - x ^ 5 * r1 * r2 ^ 2 * r3 ^ 2) :
    (x ^ 6 * r6) * eq11_D (x * r1) (x ^ 2 * r2) (x ^ 3 * r3) =
      eq11_N (x * r1) (x ^ 2 * r2) (x ^ 3 * r3) := by
  dsimp [eq11_D, eq11_N]
  linear_combination x ^ 6 * h

private lemma ring_eq11_hp36_D3 {A : Type*} [CommRing A] {u3 u6 D N : A}
    (hu6 : u6 * D = N) (h0 : N * D ^ 2 - u3 ^ 2 * D ^ 3 - u3 * N ^ 2 * (N + u3 ^ 2 * D) = 0) :
    D ^ 3 * (u6 - u3 ^ 2 - u3 * u6 ^ 2 * (u6 + u3 ^ 2)) = 0 := by
  calc D ^ 3 * (u6 - u3 ^ 2 - u3 * u6 ^ 2 * (u6 + u3 ^ 2))
      = (u6 * D) * D ^ 2 - u3 ^ 2 * D ^ 3 - u3 * (u6 * D) ^ 2 * ((u6 * D) + u3 ^ 2 * D) := by ring
    _ = 0 := by rw [hu6, h0]

private lemma ring_eq11_hp36_expand {A : Type*} [CommRing A] {x r3 r6 : A}
    (h : x ^ 6 * r6 - (x ^ 3 * r3) ^ 2 =
      (x ^ 3 * r3) * (x ^ 6 * r6) ^ 2 * (x ^ 6 * r6 + (x ^ 3 * r3) ^ 2)) :
    x ^ 6 * (r6 - r3 ^ 2 - (x ^ 5) ^ 3 * r3 * r6 ^ 2 * (r6 + r3 ^ 2)) = 0 := by
  linear_combination h

private lemma ring_eq11_hfac32 {A : Type*} [CommRing A] {x r1 r2 r3 r6 D Δ : A} :
    x ^ 32 * ((r2 + r1 ^ 2) ^ 4 * (r6 + r3 ^ 2) ^ 4 * D ^ 7 * Δ) =
      (x ^ 2 * r2 + (x * r1) ^ 2) ^ 4 * (x ^ 6 * r6 + (x ^ 3 * r3) ^ 2) ^ 4 * D ^ 7 * Δ := by
  ring

private lemma ring_eq11_heq2_pull {A : Type*} [CommRing A] {x r1 r2 r3 r6 : A}
    (h : let u1 := x * r1; let u2 := x ^ 2 * r2; let u3 := x ^ 3 * r3; let u6 := x ^ 6 * r6
      (1 - (u1 * u2 ^ 2) ^ 2) * (1 - (u3 * u6 ^ 2) ^ 2) * ((1 + u2 * u3) * (u1 - u6)) ^ 4 -
        u1 * u3 * (1 + u1 * u2 ^ 2 - (u1 * u2 ^ 2) ^ 2) *
          (1 - 4 * (u1 * u2 ^ 2) - (u1 * u2 ^ 2) ^ 2) *
          (1 + u3 * u6 ^ 2 - (u3 * u6 ^ 2) ^ 2) *
          (1 - 4 * (u3 * u6 ^ 2) - (u3 * u6 ^ 2) ^ 2) = 0) :
    let k1 := x ^ 5 * r1 * r2 ^ 2
    let k3 := (x ^ 5) ^ 3 * r3 * r6 ^ 2
    x ^ 4 * ((1 - k1 ^ 2) * (1 - k3 ^ 2) * ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4 -
      r1 * r3 * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
        (1 + k3 - k3 ^ 2) * (1 - 4 * k3 - k3 ^ 2)) = 0 := by
  intro k1 k3
  have hk1 : k1 = (x * r1) * (x ^ 2 * r2) ^ 2 := by dsimp [k1]; ring
  have hk3 : k3 = (x ^ 3 * r3) * (x ^ 6 * r6) ^ 2 := by dsimp [k3]; ring
  have hL : x ^ 4 * ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4 =
      ((1 + (x ^ 2 * r2) * (x ^ 3 * r3)) * (x * r1 - x ^ 6 * r6)) ^ 4 := by ring
  have hR : x ^ 4 * (r1 * r3) = (x * r1) * (x ^ 3 * r3) := by ring
  rw [hk1, hk3]
  set K1 := (x * r1) * (x ^ 2 * r2) ^ 2
  set K3 := (x ^ 3 * r3) * (x ^ 6 * r6) ^ 2
  calc x ^ 4 * ((1 - K1 ^ 2) * (1 - K3 ^ 2) *
          ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4 -
          r1 * r3 * (1 + K1 - K1 ^ 2) * (1 - 4 * K1 - K1 ^ 2) *
            (1 + K3 - K3 ^ 2) * (1 - 4 * K3 - K3 ^ 2))
      = (1 - K1 ^ 2) * (1 - K3 ^ 2) * (x ^ 4 * ((1 + x ^ 5 * r2 * r3) * (r1 - x ^ 5 * r6)) ^ 4) -
          (x ^ 4 * (r1 * r3)) * (1 + K1 - K1 ^ 2) * (1 - 4 * K1 - K1 ^ 2) *
            (1 + K3 - K3 ^ 2) * (1 - 4 * K3 - K3 ^ 2) := by ring
    _ = 0 := by rw [hL, hR]; exact h

/-- Catalog ID: LN_p365_eq11
**Cubic Modular Equation Relating `R(q)` and `R(q³)`** (Book p. 365, eq. (11)) over any
commutative ring `R`: with `R₁ = R̃(q)` and `R₃ = R̃(q³)` (so `u = q^{1/5} R₁`, `v = q^{3/5} R₃`),
`(R₃ - R₁³) * (1 + q² R₁ R₃³) = 3 q R₁² R₃²`, equivalently `(v - u³)(1 + u v³) = 3 u² v²`. -/
theorem LN_p365_eq11 :
    let R1 : R⟦X⟧ := rogersCF R
    let R3 : R⟦X⟧ := (rogersCF R).expand 3 (by decide)
    (R3 - R1 ^ 3) * (1 + X ^ 2 * R1 * R3 ^ 3) = 3 * X * R1 ^ 2 * R3 ^ 2 := by
  intro R1 R3
  suffices hZ : let R1Z : ℤ⟦X⟧ := rogersCF ℤ
      let R3Z : ℤ⟦X⟧ := (rogersCF ℤ).expand 3 (by decide)
      (R3Z - R1Z ^ 3) * (1 + X ^ 2 * R1Z * R3Z ^ 3) = 3 * X * R1Z ^ 2 * R3Z ^ 2 by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [R1, R3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_expand, map_rogersCF] using h
  set R1Z := rogersCF ℤ
  set R2Z := (rogersCF ℤ).expand 2 (by decide)
  set R3Z := (rogersCF ℤ).expand 3 (by decide)
  set R6Z := (rogersCF ℤ).expand 6 (by decide)
  -- Construct R3s solving (R3s - R1Z^3)(1 + X^2 R1Z R3s^3) = 3 X R1Z^2 R3s^2
  let F : ℤ⟦X⟧ → ℤ⟦X⟧ := fun f ↦
    R1Z ^ 3 + X * (3 * R1Z ^ 2 * f ^ 2 - X * (R1Z * f ^ 3 * (f - R1Z ^ 3)))
  have hF_causal : ∀ f g n, (∀ j < n, f.coeff j = g.coeff j) → (F f).coeff n = (F g).coeff n := by
    intro f g n hfg
    dsimp only [F]
    rw [map_add, map_add]
    refine congrArg ((R1Z ^ 3).coeff n + ·) ?_
    refine coeff_X_mul_congr fun i hi ↦ ?_
    rw [map_sub, map_sub]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact coeff_mul_congr (fun _ _ ↦ rfl) (coeff_pow_congr 2 (fun j hj ↦ hfg j (by omega)))
    · refine coeff_X_mul_congr fun l hl ↦ ?_
      refine coeff_mul_congr ?_ ?_
      · intro m hm
        exact coeff_mul_congr (fun _ _ ↦ rfl) (coeff_pow_congr 3 (fun j hj ↦ hfg j (by omega)))
      · intro m hm
        rw [map_sub, map_sub, hfg m (by omega)]
  obtain ⟨R3s, hR3s_fix⟩ := exists_fixed_point_of_causal F hF_causal
  have hR3s_eq : (R3s - R1Z ^ 3) * (1 + X ^ 2 * R1Z * R3s ^ 3) = 3 * X * R1Z ^ 2 * R3s ^ 2 :=
    ring_R3s_of_fix hR3s_fix.symm
  have hR3s0 : R3s.constantCoeff = 1 := by
    have h := congrArg PowerSeries.constantCoeff hR3s_fix
    simp [F, R1Z] at h
    exact h.symm
  -- Define R6s := Ns * invOfUnit Ds 1
  set Ds : ℤ⟦X⟧ := 1 - 2 * X * R2Z * R3s - X * R1Z * R2Z ^ 2
  set Ns : ℤ⟦X⟧ := -R3s ^ 2 + 2 * R1Z * R2Z * R3s - X * R1Z * R2Z ^ 2 * R3s ^ 2
  have hDs0 : Ds.constantCoeff = 1 := by simp [Ds]
  set R6s : ℤ⟦X⟧ := Ns * PowerSeries.invOfUnit Ds 1
  have hR6s_mul : R6s * Ds = Ns := by
    dsimp [R6s]
    rw [mul_assoc, PowerSeries.invOfUnit_mul Ds 1 hDs0, mul_one]
  -- Lift to q ↦ q^5 variables u1, u2, u3s, u6s
  set u1 : ℤ⟦X⟧ := X * R1Z.expand 5 (by decide)
  set u2 : ℤ⟦X⟧ := X ^ 2 * (rogersCF ℤ).expand 10 (by decide)
  set u3s : ℤ⟦X⟧ := X ^ 3 * R3s.expand 5 (by decide)
  set u6s : ℤ⟦X⟧ := X ^ 6 * R6s.expand 5 (by decide)
  have hp12 : eq11_p12 u1 u2 = 0 := p12_expand5_int
  have heq11s : eq11_eq11 u1 u3s = 0 := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hR3s_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X] at h
    exact ring_eq11_heq11s h
  have hu6D : u6s * eq11_D u1 u2 u3s = eq11_N u1 u2 u3s := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) hR6s_mul
    have h10 : R2Z.expand 5 (by decide) = (rogersCF ℤ).expand 10 (by decide) :=
      expand_expand_eq ℤ (by decide) (by decide) _
    simp only [Ds, Ns, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_X, h10] at h
    exact ring_eq11_hu6D h
  -- Helper: cancel u1^m = X^m * (R1Z.expand 5)^m
  have cancel_u1_pow : ∀ (m : ℕ) {a b : ℤ⟦X⟧}, u1 ^ m * a = u1 ^ m * b → a = b := by
    intro m a b h
    have hR1u : IsUnit ((R1Z.expand 5 (by decide)) ^ m) :=
      ((isUnit_expand_iff ℤ (by decide)).mpr (isUnit_rogersCF ℤ)).pow m
    apply hR1u.mul_left_cancel
    refine mul_X_pow_cancel (k := m) ?_
    have hu1m : u1 ^ m = X ^ m * (R1Z.expand 5 (by decide)) ^ m := mul_pow X _ m
    simpa [hu1m, mul_assoc] using h
  -- Step 1: (R3s, R6s) satisfies p36
  have hp36_u : u6s - u3s ^ 2 = u3s * u6s ^ 2 * (u6s + u3s ^ 2) := by
    have hstep := eq11_step_p36_alg hp12 heq11s
    have h0 : eq11_N u1 u2 u3s * (eq11_D u1 u2 u3s) ^ 2 - u3s ^ 2 * (eq11_D u1 u2 u3s) ^ 3 -
        u3s * (eq11_N u1 u2 u3s) ^ 2 * (eq11_N u1 u2 u3s + u3s ^ 2 * eq11_D u1 u2 u3s) = 0 :=
      cancel_u1_pow 20 (by rw [hstep, mul_zero])
    have hD3 : (eq11_D u1 u2 u3s) ^ 3 *
        (u6s - u3s ^ 2 - u3s * u6s ^ 2 * (u6s + u3s ^ 2)) = 0 :=
      ring_eq11_hp36_D3 hu6D h0
    have hDu : IsUnit ((eq11_D u1 u2 u3s) ^ 3) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [eq11_D, u1, u2, u3s]
    exact sub_eq_zero.mp (hDu.mul_left_cancel (by simpa using hD3))
  have hp36s : R6s - R3s ^ 2 = X ^ 3 * R3s * R6s ^ 2 * (R6s + R3s ^ 2) := by
    refine expand_injective (k := 5) (by decide) ?_
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X]
    refine sub_eq_zero.mp ?_
    refine mul_X_pow_cancel (k := 6) ?_
    rw [mul_zero]
    exact ring_eq11_hp36_expand hp36_u
  -- Step 2: (R3s, R6s) satisfies Equation (2)
  have heq2s : let k1 := X * R1Z * R2Z ^ 2; let k3s := X ^ 3 * R3s * R6s ^ 2
      (1 - k1 ^ 2) * (1 - k3s ^ 2) * ((1 + X * R2Z * R3s) * (R1Z - X * R6s)) ^ 4 =
        R1Z * R3s * (1 + k1 - k1 ^ 2) * (1 - 4 * k1 - k1 ^ 2) *
          (1 + k3s - k3s ^ 2) * (1 - 4 * k3s - k3s ^ 2) := by
    intro k1 k3s
    have hM75 := eq11_poly_master_alg hp12 heq11s
    have hM : ((((1 + u2 * u3s) * (u1 * eq11_D u1 u2 u3s - eq11_N u1 u2 u3s)) ^ 2 *
          (u2 * (u2 + u1 ^ 2) * (u1 * u2 * u3s - u1 + u3s ^ 2))) ^ 2 *
          (u1 * u2 * eq11_N1 u1 u2 u3s)) =
        (eq11_D u1 u2 u3s) ^ 3 * eq11_F1 u1 u2 * eq11_G1 u1 u2 *
          eq11_F3c u1 u2 u3s * eq11_G3c u1 u2 u3s :=
      cancel_u1_pow 75 hM75
    have hbr := eq11_bridge_eq2 hp12 hp36_u hu6D hM
    -- Cancel D^7 (unit), (u2 + u1^2)^4 = X^8 * (R2 + R1^2)^4, (u6s + u3s^2)^4 = X^24 * (R6s + R3s^2)^4
    have hR6s0 : R6s.constantCoeff = 1 := by
      have h := congrArg PowerSeries.constantCoeff hR6s_mul
      rw [map_mul, hDs0, mul_one] at h
      have hN0 : Ns.constantCoeff = 1 := by
        simp [Ns, R1Z, R2Z, hR3s0, map_ofNat]
      exact h.trans hN0
    have hbr0 : (1 - (u1 * u2 ^ 2) ^ 2) * (1 - (u3s * u6s ^ 2) ^ 2) *
          ((1 + u2 * u3s) * (u1 - u6s)) ^ 4 -
        u1 * u3s * (1 + u1 * u2 ^ 2 - (u1 * u2 ^ 2) ^ 2) *
          (1 - 4 * (u1 * u2 ^ 2) - (u1 * u2 ^ 2) ^ 2) *
          (1 + u3s * u6s ^ 2 - (u3s * u6s ^ 2) ^ 2) *
          (1 - 4 * (u3s * u6s ^ 2) - (u3s * u6s ^ 2) ^ 2) = 0 := by
      set Δ := (1 - (u1 * u2 ^ 2) ^ 2) * (1 - (u3s * u6s ^ 2) ^ 2) *
            ((1 + u2 * u3s) * (u1 - u6s)) ^ 4 -
          u1 * u3s * (1 + u1 * u2 ^ 2 - (u1 * u2 ^ 2) ^ 2) *
            (1 - 4 * (u1 * u2 ^ 2) - (u1 * u2 ^ 2) ^ 2) *
            (1 + u3s * u6s ^ 2 - (u3s * u6s ^ 2) ^ 2) *
            (1 - 4 * (u3s * u6s ^ 2) - (u3s * u6s ^ 2) ^ 2)
      set A := ((rogersCF ℤ).expand 10 (by decide) + (R1Z.expand 5 (by decide)) ^ 2) ^ 4 *
          (R6s.expand 5 (by decide) + (R3s.expand 5 (by decide)) ^ 2) ^ 4 *
          (eq11_D u1 u2 u3s) ^ 7
      have hA0 : A.constantCoeff ≠ 0 := by
        have hD0 : (eq11_D u1 u2 u3s).constantCoeff = 1 := by simp [eq11_D, u1, u2, u3s]
        have : A.constantCoeff = 256 := by
          simp [A, R1Z, hR3s0, hR6s0, hD0]
        rw [this]; decide
      refine mul_left_cancel_of_constantCoeff_ne_zero hA0 ?_
      rw [mul_zero]
      refine mul_X_pow_cancel (k := 32) ?_
      rw [mul_zero]
      exact (ring_eq11_hfac32 (x := X) (r1 := R1Z.expand 5 (by decide))
        (r2 := (rogersCF ℤ).expand 10 (by decide)) (r3 := R3s.expand 5 (by decide))
        (r6 := R6s.expand 5 (by decide)) (D := eq11_D u1 u2 u3s) (Δ := Δ)).trans hbr
    refine expand_injective (k := 5) (by decide) ?_
    have h10 : R2Z.expand 5 (by decide) = (rogersCF ℤ).expand 10 (by decide) :=
      expand_expand_eq ℤ (by decide) (by decide) _
    simp only [k1, k3s, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      PowerSeries.expand_X, h10]
    refine sub_eq_zero.mp ?_
    refine mul_X_pow_cancel (k := 4) ?_
    rw [mul_zero]
    exact ring_eq11_heq2_pull hbr0
  -- Step 3: Actual (R3Z, R6Z) satisfies p36 and Equation (2)
  have hp36_act : R6Z - R3Z ^ 2 = X ^ 3 * R3Z * R6Z ^ 2 * (R6Z + R3Z ^ 2) := by
    have h := congrArg (PowerSeries.expand 3 (by decide)) (LN_p365_eq10a_cleared ℤ)
    have h6 : ((rogersCF ℤ).expand 2 (by decide)).expand 3 (by decide) = R6Z :=
      expand_expand_eq ℤ (by decide) (by decide) _
    simpa only [map_add, map_sub, map_mul, map_pow, PowerSeries.expand_X, h6] using h
  have huniq := eq11_pair_unique hp36_act hp36s eq11_eq2_actual heq2s
  rw [huniq.1]
  exact hR3s_eq

end RRCubicModular

end LostNotebook
