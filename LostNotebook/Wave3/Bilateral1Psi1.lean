/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.RamanujanTheta

/-!
# Bilateral `₁ψ₁` Summation and Heine–Eulerian Identities (Book pp. 8, 26, 27)

This module formalizes Ramanujan's Lost Notebook identities from Wave 3A Slice 8 over an
arbitrary commutative ring `R`:

* **`LN_p008_qs_01`** (`p008_qs_01`, Book p. 8): odd-denominator Heine/Eulerian transformation
  $$\sum_{n=0}^{\infty} \frac{(-q^2; q^2)_n}{(q; q^2)_{n+1}} q^{n+1}
    = \sum_{n=0}^{\infty} \frac{(-q; q^2)_n}{(q; q^2)_{n+1}^2} q^{(n+1)^2},$$
  proved via the 1-parameter $q$-difference equation $(1 - a)^2 F(a) = a + a(1 + a) F(a Q)$.
* **`LN_p026_qs_01`** (`p026_qs_01`, Book p. 26): product-to-alternating-series identity
  $$(x; x^2)_\infty \sum_{n=0}^{\infty} \frac{x^{2n^2 + n}}{(x^2; x^2)_n}
    = \sum_{n=0}^{\infty} \frac{(-1)^n x^{n(n+1)/2}}{(x^2; x^2)_n},$$
  proved via Euler's distinct-odd theorem `euler_odd_distinct`, Euler's $q$-exponential
  `euler_qBinom_alt`, and a direct 2-step recurrence for the alternating antidiagonal sum.
* **`LN_p027_qs_1psi1`** (`p027_qs_1psi1`, Book p. 27): **Ramanujan's bilateral `₁ψ₁` summation**
  $$\sum_{n=-\infty}^{\infty} \frac{(a; q^2)_n}{(b; q^2)_n} z^n
    = \frac{(q^2; q^2)_\infty (b/a; q^2)_\infty (a z; q^2)_\infty (q^2/(a z); q^2)_\infty}
           {(b; q^2)_\infty (q^2/a; q^2)_\infty (z; q^2)_\infty (b/(a z); q^2)_\infty},$$
  proved purely algebraically in formal power series over any `CommRing R` via a division-free
  first-order $q$-difference equation in $w = b/(a z)$ and the $q$-binomial theorem.
-/

@[expose] public section

open Finset PowerSeries LostNotebook

namespace LostNotebook.Wave3.Bilateral1Psi1

variable {R : Type*} [CommRing R]

/-! ### Shared Power-Series Stabilization Helpers -/

private lemma coeff_zero_of_forall_le_left {f g : R⟦X⟧} {d : ℕ}
    (hf : ∀ j ≤ d, f.coeff j = 0) : (f * g).coeff d = 0 := by
  rw [mul_comm]
  exact coeff_mul_eq_zero_of_right_forall_le hf

private lemma coeff_invOfUnit_eq_of_forall_coeff_eq {u v : R⟦X⟧}
    (hu : u.constantCoeff = 1) (hv : v.constantCoeff = 1) {d : ℕ}
    (h : ∀ j ≤ d, u.coeff j = v.coeff j) :
    ∀ j ≤ d, (PowerSeries.invOfUnit u 1).coeff j = (PowerSeries.invOfUnit v 1).coeff j := by
  have hdiff : PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1 =
      (v - u) * (PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1) := by
    have h1 := mul_invOfUnit_of_eq_one hu
    have h2 := mul_invOfUnit_of_eq_one hv
    calc PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1
        = PowerSeries.invOfUnit u 1 * (v * PowerSeries.invOfUnit v 1) -
            (u * PowerSeries.invOfUnit u 1) * PowerSeries.invOfUnit v 1 := by
              rw [h2, mul_one, h1, one_mul]
      _ = (v - u) * (PowerSeries.invOfUnit u 1 * PowerSeries.invOfUnit v 1) := by ring
  intro j hj
  rw [← sub_eq_zero, ← map_sub, hdiff]
  refine coeff_zero_of_forall_le_left fun k hk ↦ ?_
  rw [map_sub, sub_eq_zero]
  exact (h k (hk.trans hj)).symm

private lemma coeff_qPochhammer_eq_of_forall_coeff_eq {a₁ a₂ q : R⟦X⟧} {n d : ℕ}
    (ha : ∀ j ≤ d, a₁.coeff j = a₂.coeff j) :
    ∀ j ≤ d, (qPochhammer a₁ q n).coeff j = (qPochhammer a₂ q n).coeff j := by
  intro j hj
  unfold qPochhammer
  refine coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun k _ m hm ↦ ?_
  rw [map_sub, map_sub]
  congr 1
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun l hl ↦ ha l (hl.trans (hm.trans hj))) (fun _ _ ↦ rfl)

private lemma coeff_qPochhammerHom_eq_of_forall_coeff_eq {x₁ x₂ y q : R⟦X⟧} {n d : ℕ}
    (hx : ∀ j ≤ d, x₁.coeff j = x₂.coeff j) :
    ∀ j ≤ d, (qPochhammerHom x₁ y q n).coeff j = (qPochhammerHom x₂ y q n).coeff j := by
  intro j hj
  unfold qPochhammerHom
  refine coeff_finset_prod_eq_of_forall_coeff_eq _ _ _ fun k _ m hm ↦ ?_
  rw [map_sub, map_sub, hx m (hm.trans hj)]

private lemma coeff_qPochhammerInf_eq_of_forall_coeff_eq {a₁ a₂ q : R⟦X⟧} {d : ℕ}
    (ha : ∀ j ≤ d, a₁.coeff j = a₂.coeff j) :
    ∀ j ≤ d, (qPochhammerInf a₁ q).coeff j = (qPochhammerInf a₂ q).coeff j := by
  intro j hj
  rw [coeff_qPochhammerInf, coeff_qPochhammerInf]
  exact coeff_qPochhammer_eq_of_forall_coeff_eq ha j hj

private lemma coeff_qPochhammerHom_eq_zero_of_lt {x y q : R⟦X⟧}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) :
    ∀ n d, d < n → (qPochhammerHom x y q n).coeff d = 0 := by
  intro n
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd
    rw [qPochhammerHom_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = d := by simpa using hp
    by_cases hp2 : p.2 = 0
    · have hc : (x - y * q ^ n).coeff 0 = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, hx, hy, zero_mul, sub_zero]
      rw [hp2, hc, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma qPochhammerHom_one (x y q : R) : qPochhammerHom x y q 1 = x - y := by
  simp [qPochhammerHom]

private lemma coeff_mul_qPochhammerHom_eq_zero_of_lt {c x y q : R⟦X⟧}
    (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) {n d : ℕ} (hd : d < n) :
    (c * qPochhammerHom x y q n).coeff d = 0 :=
  coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
    coeff_qPochhammerHom_eq_zero_of_lt hx hy n j (lt_of_le_of_lt hj hd)

/-! ### Section 1: Book p. 8 (`LN_p008_qs_01`) -/

section Page8

/-- General 1-parameter LHS term `(-Q; Q)_n / (a; Q)_{n+1} * a^{n+1}`. -/
noncomputable def p008LHSTerm (Q a : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (-Q) Q n * PowerSeries.invOfUnit (qPochhammer a Q (n + 1)) 1 * a ^ (n + 1)

/-- General 1-parameter LHS series `L(Q, a) = ∑_{n ≥ 0} (-Q; Q)_n / (a; Q)_{n+1} * a^{n+1}`. -/
noncomputable def p008LHSGen (Q a : R⟦X⟧) : R⟦X⟧ :=
  psSum (p008LHSTerm Q a)

/-- General 1-parameter RHS term
`(-a; Q)_n / (a; Q)_{n+1}^2 * a^{n+1} * Q^{n(n+1)/2}`. -/
noncomputable def p008RHSTerm (Q a : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (-a) Q n * PowerSeries.invOfUnit (qPochhammer a Q (n + 1) ^ 2) 1 *
    (a ^ (n + 1) * Q ^ (n * (n + 1) / 2))

/-- General 1-parameter RHS series `G(Q, a)`. -/
noncomputable def p008RHSGen (Q a : R⟦X⟧) : R⟦X⟧ :=
  psSum (p008RHSTerm Q a)

private lemma coeff_p008LHSTerm_eq_zero_of_lt (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n d : ℕ) (hd : d < n) : (p008LHSTerm Q a n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt ha (by omega)

private lemma coeff_p008RHSTerm_eq_zero_of_lt (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n d : ℕ) (hd : d < n) : (p008RHSTerm Q a n).coeff d = 0 := by
  have hre : p008RHSTerm Q a n =
      (qPochhammer (-a) Q n * PowerSeries.invOfUnit (qPochhammer a Q (n + 1) ^ 2) 1 *
        Q ^ (n * (n + 1) / 2)) * a ^ (n + 1) := by
    unfold p008RHSTerm; ring
  rw [hre]
  exact coeff_mul_pow_eq_zero_of_lt ha (by omega)

private noncomputable def p008AuxTerm (Q a : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer (-Q) Q n * PowerSeries.invOfUnit (qPochhammer (a * Q) Q (n + 1)) 1 * a ^ (n + 1)

private noncomputable def p008Aux (Q a : R⟦X⟧) : R⟦X⟧ :=
  psSum (p008AuxTerm Q a)

private lemma coeff_p008AuxTerm_eq_zero_of_lt (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n d : ℕ) (hd : d < n) : (p008AuxTerm Q a n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt ha (by omega)

private lemma invOfUnit_one_sub_mul_qPochhammer {a Q : R⟦X⟧} (ha : a.constantCoeff = 0)
    (n : ℕ) :
    (1 - a) * PowerSeries.invOfUnit (qPochhammer a Q (n + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer (a * Q) Q n) 1 := by
  have h1a : (1 - a).constantCoeff = 1 := by simp [ha]
  have haQ : (a * Q).constantCoeff = 0 := by simp [ha]
  have hcc : (qPochhammer (a * Q) Q n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one haQ n
  rw [qPochhammer_succ', ← invOfUnit_mul_invOfUnit h1a hcc, ← mul_assoc,
    mul_invOfUnit_of_eq_one h1a, one_mul]

/-- Functional equation for `p008LHSGen`:
`(1 - a)^2 * L(Q, a) = a + a * (1 + a) * L(Q, a * Q)`. -/
theorem p008LHSGen_functional_eq (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0) :
    (1 - a) ^ 2 * p008LHSGen Q a = a + a * (1 + a) * p008LHSGen Q (a * Q) := by
  have haQ : (a * Q).constantCoeff = 0 := by simp [ha]
  have heq1 : (1 - a) * p008LHSGen Q a = a + a * p008Aux Q a + a * p008LHSGen Q (a * Q) := by
    rw [p008LHSGen, ← psSum_mul_left (1 - a) (coeff_p008LHSTerm_eq_zero_of_lt Q ha)]
    rw [psSum_succ (fun n d hd ↦ coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
      coeff_p008LHSTerm_eq_zero_of_lt Q ha n j (by omega))]
    have h0 : (1 - a) * p008LHSTerm Q a 0 = a := by
      unfold p008LHSTerm
      simp only [qPochhammer_zero, zero_add, qPochhammer_one, pow_one, one_mul]
      rw [← mul_assoc, mul_invOfUnit_of_eq_one (by simp [ha]), one_mul]
    rw [h0, p008Aux, p008LHSGen,
      ← psSum_mul_left a (coeff_p008AuxTerm_eq_zero_of_lt Q ha),
      ← psSum_mul_left a (coeff_p008LHSTerm_eq_zero_of_lt Q haQ),
      add_assoc, ← psSum_add]
    congr 1
    refine psSum_congr fun m ↦ ?_
    unfold p008LHSTerm p008AuxTerm
    have hinv := invOfUnit_one_sub_mul_qPochhammer (Q := Q) ha (m + 1)
    have hnum : qPochhammer (-Q) Q (m + 1) = qPochhammer (-Q) Q m * (1 + Q ^ (m + 1)) := by
      rw [qPochhammer_succ]
      have : 1 - -Q * Q ^ m = 1 + Q ^ (m + 1) := by rw [pow_succ']; ring
      rw [this]
    calc (1 - a) * (qPochhammer (-Q) Q (m + 1) *
            PowerSeries.invOfUnit (qPochhammer a Q (m + 1 + 1)) 1 * a ^ (m + 1 + 1))
        = qPochhammer (-Q) Q (m + 1) *
            ((1 - a) * PowerSeries.invOfUnit (qPochhammer a Q (m + 1 + 1)) 1) *
            a ^ (m + 2) := by ring
      _ = qPochhammer (-Q) Q m * (1 + Q ^ (m + 1)) *
            PowerSeries.invOfUnit (qPochhammer (a * Q) Q (m + 1)) 1 *
            (a * a ^ (m + 1)) := by
            rw [hinv, hnum, show a ^ (m + 2) = a * a ^ (m + 1) by rw [pow_succ']]
      _ = a * (qPochhammer (-Q) Q m *
            PowerSeries.invOfUnit (qPochhammer (a * Q) Q (m + 1)) 1 * a ^ (m + 1)) +
          a * (qPochhammer (-Q) Q m *
            PowerSeries.invOfUnit (qPochhammer (a * Q) Q (m + 1)) 1 * (a * Q) ^ (m + 1)) := by
            rw [mul_pow]; ring
  have heq2 : (1 - a) * p008LHSGen Q a = p008Aux Q a - a * p008LHSGen Q (a * Q) := by
    rw [p008LHSGen, p008Aux, p008LHSGen,
      ← psSum_mul_left (1 - a) (coeff_p008LHSTerm_eq_zero_of_lt Q ha),
      ← psSum_mul_left a (coeff_p008LHSTerm_eq_zero_of_lt Q haQ),
      ← psSum_sub]
    refine psSum_congr fun n ↦ ?_
    unfold p008LHSTerm p008AuxTerm
    have hinv1 := invOfUnit_one_sub_mul_qPochhammer (Q := Q) ha n
    have hcc1 : (qPochhammer (a * Q) Q n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one haQ n
    have hcc2 : (1 - a * Q * Q ^ n).constantCoeff = 1 := by simp [ha]
    have hinv2 : PowerSeries.invOfUnit (qPochhammer (a * Q) Q n) 1 =
        (1 - a * Q ^ (n + 1)) * PowerSeries.invOfUnit (qPochhammer (a * Q) Q (n + 1)) 1 := by
      rw [qPochhammer_succ, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
      have hmul : a * Q * Q ^ n = a * Q ^ (n + 1) := by rw [pow_succ']; ring
      rw [hmul]
      calc PowerSeries.invOfUnit (qPochhammer (a * Q) Q n) 1
          = PowerSeries.invOfUnit (qPochhammer (a * Q) Q n) 1 *
              ((1 - a * Q ^ (n + 1)) * PowerSeries.invOfUnit (1 - a * Q ^ (n + 1)) 1) := by
                rw [mul_invOfUnit_of_eq_one (by simp [ha]), mul_one]
        _ = (1 - a * Q ^ (n + 1)) *
              (PowerSeries.invOfUnit (qPochhammer (a * Q) Q n) 1 *
                PowerSeries.invOfUnit (1 - a * Q ^ (n + 1)) 1) := by ring
    calc (1 - a) * (qPochhammer (-Q) Q n *
            PowerSeries.invOfUnit (qPochhammer a Q (n + 1)) 1 * a ^ (n + 1))
        = qPochhammer (-Q) Q n *
            ((1 - a) * PowerSeries.invOfUnit (qPochhammer a Q (n + 1)) 1) * a ^ (n + 1) := by ring
      _ = qPochhammer (-Q) Q n *
            ((1 - a * Q ^ (n + 1)) *
              PowerSeries.invOfUnit (qPochhammer (a * Q) Q (n + 1)) 1) * a ^ (n + 1) := by
            rw [hinv1, hinv2]
      _ = qPochhammer (-Q) Q n *
            PowerSeries.invOfUnit (qPochhammer (a * Q) Q (n + 1)) 1 * a ^ (n + 1) -
          a * (qPochhammer (-Q) Q n *
            PowerSeries.invOfUnit (qPochhammer (a * Q) Q (n + 1)) 1 * (a * Q) ^ (n + 1)) := by
            rw [mul_pow]; ring
  linear_combination heq1 - a * heq2

/-- Functional equation for `p008RHSGen`:
`(1 - a)^2 * G(Q, a) = a + a * (1 + a) * G(Q, a * Q)`. -/
theorem p008RHSGen_functional_eq (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0) :
    (1 - a) ^ 2 * p008RHSGen Q a = a + a * (1 + a) * p008RHSGen Q (a * Q) := by
  have haQ : (a * Q).constantCoeff = 0 := by simp [ha]
  rw [p008RHSGen, ← psSum_mul_left ((1 - a) ^ 2) (coeff_p008RHSTerm_eq_zero_of_lt Q ha)]
  rw [psSum_succ (fun n d hd ↦ coeff_mul_eq_zero_of_right_forall_le fun j hj ↦
    coeff_p008RHSTerm_eq_zero_of_lt Q ha n j (by omega))]
  have h0 : (1 - a) ^ 2 * p008RHSTerm Q a 0 = a := by
    unfold p008RHSTerm
    simp only [qPochhammer_zero, zero_add, qPochhammer_one, pow_one,
      Nat.zero_div, pow_zero, mul_one, one_mul]
    rw [← mul_assoc, mul_invOfUnit_of_eq_one (by simp [ha]), one_mul]
  rw [h0, p008RHSGen, ← psSum_mul_left (a * (1 + a)) (coeff_p008RHSTerm_eq_zero_of_lt Q haQ)]
  congr 1
  refine psSum_congr fun m ↦ ?_
  unfold p008RHSTerm
  have h1a2 : ((1 - a) ^ 2).constantCoeff = 1 := by simp [ha]
  have hcc2 : (qPochhammer (a * Q) Q (m + 1) ^ 2).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one haQ (m + 1)]
  have hinv : (1 - a) ^ 2 * PowerSeries.invOfUnit (qPochhammer a Q (m + 1 + 1) ^ 2) 1 =
      PowerSeries.invOfUnit (qPochhammer (a * Q) Q (m + 1) ^ 2) 1 := by
    rw [qPochhammer_succ', mul_pow, ← invOfUnit_mul_invOfUnit h1a2 hcc2, ← mul_assoc,
      mul_invOfUnit_of_eq_one h1a2, one_mul]
  have hnum : qPochhammer (-a) Q (m + 1) = (1 + a) * qPochhammer (-(a * Q)) Q m := by
    rw [qPochhammer_succ']
    have h1 : 1 - -a = 1 + a := by ring
    have h2 : -a * Q = -(a * Q) := by ring
    rw [h1, h2]
  have htri : (m + 1) * (m + 1 + 1) / 2 = (m + 1) + m * (m + 1) / 2 := by
    have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    nlinarith
  calc (1 - a) ^ 2 * (qPochhammer (-a) Q (m + 1) *
          PowerSeries.invOfUnit (qPochhammer a Q (m + 1 + 1) ^ 2) 1 *
          (a ^ (m + 1 + 1) * Q ^ ((m + 1) * (m + 1 + 1) / 2)))
      = qPochhammer (-a) Q (m + 1) *
          ((1 - a) ^ 2 * PowerSeries.invOfUnit (qPochhammer a Q (m + 1 + 1) ^ 2) 1) *
          (a * a ^ (m + 1) * (Q ^ (m + 1) * Q ^ (m * (m + 1) / 2))) := by
            rw [htri, pow_add, pow_succ']; ring
    _ = a * (1 + a) * (qPochhammer (-(a * Q)) Q m *
          PowerSeries.invOfUnit (qPochhammer (a * Q) Q (m + 1) ^ 2) 1 *
          ((a * Q) ^ (m + 1) * Q ^ (m * (m + 1) / 2))) := by
            rw [hinv, hnum, mul_pow]; ring

/-- General 1-parameter Page 8 identity over any `CommRing R`. -/
theorem p008_gen (Q : R⟦X⟧) {a : R⟦X⟧} (ha : a.constantCoeff = 0) :
    p008LHSGen Q a = p008RHSGen Q a := by
  let D : R⟦X⟧ → R⟦X⟧ := fun t ↦ p008LHSGen Q t - p008RHSGen Q t
  have hstep : ∀ t : R⟦X⟧, t.constantCoeff = 0 →
      D t = PowerSeries.invOfUnit ((1 - t) ^ 2) 1 * (1 + t) * t * D (t * Q) := by
    intro t ht
    have h1t : ((1 - t) ^ 2).constantCoeff = 1 := by simp [ht]
    apply (isUnit_of_constantCoeff_eq_one h1t).mul_left_cancel
    have hL := p008LHSGen_functional_eq Q ht
    have hR := p008RHSGen_functional_eq Q ht
    dsimp only [D]
    rw [mul_sub, hL, hR]
    calc (t + t * (1 + t) * p008LHSGen Q (t * Q)) -
            (t + t * (1 + t) * p008RHSGen Q (t * Q))
        = (1 - t) ^ 2 * PowerSeries.invOfUnit ((1 - t) ^ 2) 1 *
            ((1 + t) * t * (p008LHSGen Q (t * Q) - p008RHSGen Q (t * Q))) := by
              rw [mul_invOfUnit_of_eq_one h1t, one_mul]; ring
      _ = (1 - t) ^ 2 * (PowerSeries.invOfUnit ((1 - t) ^ 2) 1 * (1 + t) * t *
            (p008LHSGen Q (t * Q) - p008RHSGen Q (t * Q))) := by ring
  have hiter : ∀ N : ℕ, ∀ t : R⟦X⟧, t.constantCoeff = 0 →
      ∃ C : R⟦X⟧, D t = C * t ^ N := by
    intro N
    induction N with
    | zero => intro t _; exact ⟨D t, by simp⟩
    | succ N ih =>
      intro t ht
      have htQ : (t * Q).constantCoeff = 0 := by simp [ht]
      obtain ⟨C, hC⟩ := ih (t * Q) htQ
      refine ⟨PowerSeries.invOfUnit ((1 - t) ^ 2) 1 * (1 + t) * C * Q ^ N, ?_⟩
      rw [hstep t ht, hC, mul_pow, pow_succ']
      ring
  rw [← sub_eq_zero]
  ext d
  obtain ⟨C, hC⟩ := hiter (d + 1) a ha
  change (D a).coeff d = 0
  rw [hC]
  exact coeff_mul_pow_eq_zero_of_lt ha (by omega)

/-- Left-hand side of `LN_p008_qs_01`:
`∑_{n ≥ 0} (-X^2; X^2)_n / (X; X^2)_{n+1} * X^{n+1}`. -/
noncomputable def p008SeriesLHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 * X ^ (n + 1)

/-- Right-hand side of `LN_p008_qs_01`:
`∑_{n ≥ 0} (-X; X^2)_n / (X; X^2)_{n+1}^2 * X^{(n+1)^2}`. -/
noncomputable def p008SeriesRHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    qPochhammer (-(X : R⟦X⟧)) (X ^ 2) n *
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) 1 *
      X ^ ((n + 1) * (n + 1))

/-- Catalog ID: LN_p008_qs_01 -/
theorem p008_qs_01 : p008SeriesLHS R = p008SeriesRHS R := by
  have ha : (X : R⟦X⟧).constantCoeff = 0 := by simp
  have h := p008_gen ((X : R⟦X⟧) ^ 2) ha
  have hL : p008SeriesLHS R = p008LHSGen ((X : R⟦X⟧) ^ 2) X := rfl
  have hR : p008SeriesRHS R = p008RHSGen ((X : R⟦X⟧) ^ 2) X := by
    unfold p008SeriesRHS p008RHSGen
    refine psSum_congr fun n ↦ ?_
    unfold p008RHSTerm
    congr 1
    rw [← pow_mul, ← pow_add]
    congr 1
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    nlinarith
  rw [hL, hR, h]

end Page8

/-! ### Section 2: Book p. 26 (`LN_p026_qs_01`) -/

section Page26

private lemma invOfUnit_qPochhammer_succ_mul {q : R⟦X⟧} (hq : q.constantCoeff = 0) (k : ℕ) :
    (1 - q ^ (k + 1)) * PowerSeries.invOfUnit (qPochhammer q q (k + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer q q k) 1 := by
  have hcc1 : (qPochhammer q q k).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hq k
  have hcc2 : (1 - q ^ (k + 1)).constantCoeff = 1 := by simp [hq]
  have hqsucc : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q ^ (k + 1)) := by
    rw [qPochhammer_succ, pow_succ']
  rw [hqsucc, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
  calc (1 - q ^ (k + 1)) * (PowerSeries.invOfUnit (qPochhammer q q k) 1 *
          PowerSeries.invOfUnit (1 - q ^ (k + 1)) 1)
      = ((1 - q ^ (k + 1)) * PowerSeries.invOfUnit (1 - q ^ (k + 1)) 1) *
          PowerSeries.invOfUnit (qPochhammer q q k) 1 := by ring
    _ = PowerSeries.invOfUnit (qPochhammer q q k) 1 := by
          rw [mul_invOfUnit_of_eq_one hcc2, one_mul]

/-- Alternating antidiagonal sum `A(q, N) = ∑_{k ≤ N} (-1)^k / ((q; q)_k (q; q)_{N - k})`. -/
private noncomputable def altAntidiag (q : R⟦X⟧) (N : ℕ) : R⟦X⟧ :=
  ∑ k ∈ Finset.range (N + 1),
    (-1 : R⟦X⟧) ^ k * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
      PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1

/-- Two-step recurrence `(1 - q^{M+2}) * A(q, M + 2) = A(q, M)` over any `CommRing R`. -/
private lemma altAntidiag_step {q : R⟦X⟧} (hq : q.constantCoeff = 0) (M : ℕ) :
    (1 - q ^ (M + 2)) * altAntidiag q (M + 2) = altAntidiag q M := by
  unfold altAntidiag
  rw [Finset.mul_sum]
  have hsplit : ∀ k ∈ Finset.range (M + 2 + 1),
      (1 - q ^ (M + 2)) * ((-1 : R⟦X⟧) ^ k * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
        PowerSeries.invOfUnit (qPochhammer q q (M + 2 - k)) 1) =
      (-1 : R⟦X⟧) ^ k * ((1 - q ^ k) * PowerSeries.invOfUnit (qPochhammer q q k) 1) *
        PowerSeries.invOfUnit (qPochhammer q q (M + 2 - k)) 1 +
      (-1 : R⟦X⟧) ^ k * q ^ k * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
        ((1 - q ^ (M + 2 - k)) * PowerSeries.invOfUnit (qPochhammer q q (M + 2 - k)) 1) := by
    intro k hk
    have hle : k ≤ M + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : q ^ k * q ^ (M + 2 - k) = q ^ (M + 2) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have h1 : (1 : R⟦X⟧) - q ^ (M + 2) = (1 - q ^ k) + q ^ k * (1 - q ^ (M + 2 - k)) := by
      rw [mul_sub, mul_one, hpow]; ring
    rw [h1]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- First sum: k = 0 vanishes; shift k = j + 1
  have hsum1 : ∑ k ∈ Finset.range (M + 2 + 1),
      (-1 : R⟦X⟧) ^ k * ((1 - q ^ k) * PowerSeries.invOfUnit (qPochhammer q q k) 1) *
        PowerSeries.invOfUnit (qPochhammer q q (M + 2 - k)) 1 =
      ∑ j ∈ Finset.range (M + 1 + 1),
        (-1 : R⟦X⟧) ^ (j + 1) * PowerSeries.invOfUnit (qPochhammer q q j) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (M + 1 - j)) 1 := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [invOfUnit_qPochhammer_succ_mul hq j]
    have hsub : M + 2 - (j + 1) = M + 1 - j := by omega
    rw [hsub]
  -- Second sum: k = M + 2 vanishes
  have hsum2 : ∑ k ∈ Finset.range (M + 2 + 1),
      (-1 : R⟦X⟧) ^ k * q ^ k * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
        ((1 - q ^ (M + 2 - k)) * PowerSeries.invOfUnit (qPochhammer q q (M + 2 - k)) 1) =
      ∑ k ∈ Finset.range (M + 1 + 1),
        (-1 : R⟦X⟧) ^ k * q ^ k * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (M + 1 - k)) 1 := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : M + 2 - k = (M + 1 - k) + 1 := by omega
    rw [hsub, invOfUnit_qPochhammer_succ_mul hq (M + 1 - k)]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  have hcomb : ∑ k ∈ Finset.range (M + 1 + 1),
      ((-1 : R⟦X⟧) ^ (k + 1) * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (M + 1 - k)) 1 +
        (-1 : R⟦X⟧) ^ k * q ^ k * PowerSeries.invOfUnit (qPochhammer q q k) 1 *
          PowerSeries.invOfUnit (qPochhammer q q (M + 1 - k)) 1) =
      ∑ k ∈ Finset.range (M + 1 + 1),
        (-1 : R⟦X⟧) ^ (k + 1) * ((1 - q ^ k) * PowerSeries.invOfUnit (qPochhammer q q k) 1) *
          PowerSeries.invOfUnit (qPochhammer q q (M + 1 - k)) 1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  rw [hcomb, Finset.sum_range_succ']
  simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [invOfUnit_qPochhammer_succ_mul hq j]
  have hsub : M + 1 - (j + 1) = M - j := by omega
  have hsign : (-1 : R⟦X⟧) ^ (j + 1 + 1) = (-1 : R⟦X⟧) ^ j := by rw [pow_succ, pow_succ]; ring
  rw [hsub, hsign]

private lemma altAntidiag_even {q : R⟦X⟧} (hq : q.constantCoeff = 0) (m : ℕ) :
    altAntidiag q (2 * m) = PowerSeries.invOfUnit (qPochhammer (q ^ 2) (q ^ 2) m) 1 := by
  induction m with
  | zero =>
    simp [altAntidiag, invOfUnit_one_eq_one]
  | succ m ih =>
    have hq2 : (q ^ 2).constantCoeff = 0 := by simp [hq]
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m]
    have h1 : (1 - q ^ (2 * m + 2)).constantCoeff = 1 := by simp [hq]
    apply (isUnit_of_constantCoeff_eq_one h1).mul_left_cancel
    rw [altAntidiag_step hq (2 * m), ih]
    have hpow : q ^ (2 * m + 2) = (q ^ 2) ^ (m + 1) := by
      rw [← pow_mul, h2m]
    rw [hpow, invOfUnit_qPochhammer_succ_mul hq2 m]

private lemma altAntidiag_odd {q : R⟦X⟧} (hq : q.constantCoeff = 0) (m : ℕ) :
    altAntidiag q (2 * m + 1) = 0 := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, altAntidiag, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, qPochhammer_zero,
      invOfUnit_one_eq_one]
    ring
  | succ m ih =>
    have h2m : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2m]
    have h1 : (1 - q ^ ((2 * m + 1) + 2)).constantCoeff = 1 := by simp [hq]
    apply (isUnit_of_constantCoeff_eq_one h1).mul_left_cancel
    rw [altAntidiag_step hq (2 * m + 1), ih, mul_zero]

/-- Left-hand side series factor of `LN_p026_qs_01`:
`∑_{n ≥ 0} X^{2 n^2 + n} / (X^2; X^2)_n`. -/
noncomputable def p026SeriesLHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 * X ^ (2 * n * n + n)

/-- Right-hand side of `LN_p026_qs_01`:
`∑_{n ≥ 0} (-1)^n X^{n(n+1)/2} / (X^2; X^2)_n`. -/
noncomputable def p026SeriesRHS (R : Type*) [CommRing R] : R⟦X⟧ :=
  psSum fun n ↦
    (-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
      X ^ (n * (n + 1) / 2)

private lemma coeff_p026LHSTerm_eq_zero_of_lt (n d : ℕ) (hd : d < n) :
    (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
      X ^ (2 * n * n + n)).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt (by simp) (by nlinarith)

private lemma coeff_p026RHSTerm_eq_zero_of_lt (n d : ℕ) (hd : d < n) :
    ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 *
      X ^ (n * (n + 1) / 2)).coeff d = 0 := by
  have hle : n ≤ n * (n + 1) / 2 := by
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    nlinarith
  exact coeff_mul_pow_eq_zero_of_lt (by simp) (by omega)

/-- Catalog ID: LN_p026_qs_01 -/
theorem p026_qs_01 :
    qPochhammerInf (X : R⟦X⟧) (X ^ 2) * p026SeriesLHS R = p026SeriesRHS R := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := by simp
  have hnegX : (-(X : R⟦X⟧)).constantCoeff = 0 := by simp
  -- Multiply both sides by the unit `(-X; X)_∞` using Euler's `euler_odd_distinct`.
  apply (isUnit_qPochhammerInf hnegX).mul_left_cancel
  have heuler : qPochhammerInf (-(X : R⟦X⟧)) X * qPochhammerInf X (X ^ 2) = 1 := by
    rw [mul_comm]; exact euler_odd_distinct R
  rw [← mul_assoc, heuler, one_mul]
  -- Expand `(-X; X)_∞ * p026SeriesRHS R` as a double sum and reindex by `N = n + m`.
  rw [p026SeriesRHS, ← psSum_mul_left (qPochhammerInf (-(X : R⟦X⟧)) X)
    coeff_p026RHSTerm_eq_zero_of_lt]
  have hterm : ∀ n : ℕ,
      qPochhammerInf (-(X : R⟦X⟧)) X *
        ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 *
          X ^ (n * (n + 1) / 2)) =
      psSum fun m ↦
        (-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
          X ^ ((n + m) * (n + m + 1) / 2) := by
    intro n
    have hshift := qPochhammerInf_eq_qPochhammer_mul_shift (a := -(X : R⟦X⟧)) hX n
    have hsplit : qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n =
        qPochhammer (X : R⟦X⟧) X n * qPochhammer (-(X : R⟦X⟧)) X n :=
      (qPochhammer_neg_mul (X : R⟦X⟧) X n).symm
    have hcc1 : (qPochhammer (X : R⟦X⟧) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hX n
    have hcc2 : (qPochhammer (-(X : R⟦X⟧)) X n).constantCoeff = 1 :=
      constantCoeff_qPochhammer_eq_one hnegX n
    have hcancel : qPochhammerInf (-(X : R⟦X⟧)) X *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1 =
        qPochhammerInf (-(X : R⟦X⟧) * X ^ n) X *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 := by
      rw [hshift, hsplit, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
      calc qPochhammer (-(X : R⟦X⟧)) X n * qPochhammerInf (-X * X ^ n) X *
            (PowerSeries.invOfUnit (qPochhammer X X n) 1 *
              PowerSeries.invOfUnit (qPochhammer (-X) X n) 1)
          = (qPochhammer (-X) X n * PowerSeries.invOfUnit (qPochhammer (-X) X n) 1) *
              (qPochhammerInf (-X * X ^ n) X * PowerSeries.invOfUnit (qPochhammer X X n) 1) := by
                ring
        _ = qPochhammerInf (-X * X ^ n) X * PowerSeries.invOfUnit (qPochhammer X X n) 1 := by
              rw [mul_invOfUnit_of_eq_one hcc2, one_mul]
    have hz : (-(X : R⟦X⟧) * X ^ n).constantCoeff = 0 := by simp
    have heul := (euler_qBinom_alt (R := R) hX hz).symm
    calc qPochhammerInf (-(X : R⟦X⟧)) X *
          ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 *
            X ^ (n * (n + 1) / 2))
        = (-1 : R⟦X⟧) ^ n *
            (qPochhammerInf (-(X : R⟦X⟧)) X *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) 1) *
            X ^ (n * (n + 1) / 2) := by ring
      _ = ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
            X ^ (n * (n + 1) / 2)) * qPochhammerInf (-(X : R⟦X⟧) * X ^ n) X := by
            rw [hcancel]; ring
      _ = ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
            X ^ (n * (n + 1) / 2)) *
            psSum (fun m ↦ (-1 : R⟦X⟧) ^ m * X ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 * (-X * X ^ n) ^ m) := by
            rw [heul]
      _ = psSum (fun m ↦ ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
            X ^ (n * (n + 1) / 2)) *
            ((-1 : R⟦X⟧) ^ m * X ^ (m * (m - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 * (-X * X ^ n) ^ m)) := by
            rw [← psSum_mul_left _ (fun m d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd)]
      _ = psSum fun m ↦
            (-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
              X ^ ((n + m) * (n + m + 1) / 2) := by
            refine psSum_congr fun m ↦ ?_
            have hnegm : (-X * X ^ n) ^ m = (-1 : R⟦X⟧) ^ m * X ^ (m * (n + 1)) := by
              have h1 : -(X : R⟦X⟧) * X ^ n = (-1 : R⟦X⟧) * X ^ (n + 1) := by
                rw [pow_succ']; ring
              rw [h1, mul_pow, ← pow_mul, mul_comm (n + 1) m]
            have hsign : (-1 : R⟦X⟧) ^ m * (-1 : R⟦X⟧) ^ m = 1 := by
              rw [← mul_pow]; norm_num
            have hexp : n * (n + 1) / 2 + m * (m - 1) / 2 + m * (n + 1) =
                (n + m) * (n + m + 1) / 2 := by
              have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
                Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
              have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
                rcases m with _ | m
                · simp
                · simpa [mul_comm] using
                    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
              have h3 : 2 * ((n + m) * (n + m + 1) / 2) = (n + m) * (n + m + 1) :=
                Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + m)).two_dvd
              rcases m with _ | m
              · simp
              · simp only [Nat.add_sub_cancel] at h2 ⊢
                nlinarith
            rw [hnegm]
            calc (-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer X X n) 1 *
                  X ^ (n * (n + 1) / 2) *
                  ((-1) ^ m * X ^ (m * (m - 1) / 2) * PowerSeries.invOfUnit (qPochhammer X X m) 1 *
                    ((-1) ^ m * X ^ (m * (n + 1))))
                = (-1) ^ n * PowerSeries.invOfUnit (qPochhammer X X n) 1 *
                    PowerSeries.invOfUnit (qPochhammer X X m) 1 *
                    ((-1) ^ m * (-1) ^ m) *
                    (X ^ (n * (n + 1) / 2) * X ^ (m * (m - 1) / 2) * X ^ (m * (n + 1))) := by ring
              _ = (-1) ^ n * PowerSeries.invOfUnit (qPochhammer X X n) 1 *
                    PowerSeries.invOfUnit (qPochhammer X X m) 1 *
                    X ^ ((n + m) * (n + m + 1) / 2) := by
                    rw [hsign, mul_one, ← pow_add, ← pow_add, hexp]
  rw [psSum_congr hterm]
  -- Compare coefficient `d` of both sides via antidiagonal reindexing `N = n + m`.
  ext d
  rw [p026SeriesLHS, coeff_psSum, coeff_psSum, map_sum, map_sum]
  simp_rw [coeff_psSum, map_sum]
  -- Reindex the double sum over `range (d + 1) × range (d + 1)` by `N = n + m ≤ d`.
  have hzero_gt : ∀ n m : ℕ, d < n + m →
      ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
        X ^ ((n + m) * (n + m + 1) / 2)).coeff d = 0 := by
    intro n m hgt
    have hle : n + m ≤ (n + m) * (n + m + 1) / 2 := by
      have h2 : 2 * ((n + m) * (n + m + 1) / 2) = (n + m) * (n + m + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + m)).two_dvd
      nlinarith
    exact coeff_mul_pow_eq_zero_of_lt hX (by omega)
  have hdiag :
      ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
        ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
          X ^ ((n + m) * (n + m + 1) / 2)).coeff d =
      ∑ N ∈ Finset.range (d + 1),
        (altAntidiag (X : R⟦X⟧) N * X ^ (N * (N + 1) / 2)).coeff d := by
    let F : ℕ → ℕ → R := fun n m ↦
      ((-1 : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
        X ^ ((n + m) * (n + m + 1) / 2)).coeff d
    have hRHS_eq : ∀ N : ℕ,
        (altAntidiag (X : R⟦X⟧) N * X ^ (N * (N + 1) / 2)).coeff d =
          ∑ n ∈ Finset.range (N + 1), F n (N - n) := by
      intro N
      unfold altAntidiag
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      dsimp only [F]
      rw [Nat.add_sub_of_le hle]
    simp_rw [hRHS_eq]
    -- Both sides sum `F n m` over `{(n, m) | n + m ≤ d}` (other terms in the square vanish).
    have hsq : ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), F n m =
        ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 ≤ d),
          F p.1 p.2 := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have hgt : d < p.1 + p.2 := by
        simp only [Finset.mem_filter, not_and, not_le] at hnot
        exact hnot hp
      exact hzero_gt p.1 p.2 hgt
    have htri : ∑ N ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (N + 1), F n (N - n) =
        ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 ≤ d),
          F p.1 p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun s ↦ (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro s₁ hs₁ s₂ hs₂ heq
        rcases s₁ with ⟨N₁, n₁⟩; rcases s₂ with ⟨N₂, n₂⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hn, hdiff⟩ := heq
        subst hn
        have hN : N₁ = N₂ := by omega
        subst hN; rfl
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
        · exact Prod.ext rfl (by dsimp only; omega)
      · intro _ _; rfl
    rw [hsq, htri]
  rw [hdiag]
  -- Evaluate `altAntidiag X N` on even (`N = 2k`) and odd (`N = 2k + 1`) indices.
  have hsplit_ev :
      ∑ N ∈ Finset.range (d + 1), (altAntidiag (X : R⟦X⟧) N * X ^ (N * (N + 1) / 2)).coeff d =
      ∑ k ∈ Finset.range (d + 1),
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          X ^ (2 * k * k + k)).coeff d := by
    have hev_term : ∀ k : ℕ,
        altAntidiag (X : R⟦X⟧) (2 * k) * X ^ (2 * k * (2 * k + 1) / 2) =
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
            X ^ (2 * k * k + k) := by
      intro k
      rw [altAntidiag_even hX k]
      congr 1; congr 1
      have h2 : 2 * (2 * k * (2 * k + 1) / 2) = 2 * k * (2 * k + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (2 * k)).two_dvd
      nlinarith
    -- Keep only even `N` in `range (d + 1)` and match with `k` where `2 * k ≤ d`.
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun N ↦ Even N)]
    have hodd_zero : ∑ N ∈ (Finset.range (d + 1)).filter (fun N ↦ ¬Even N),
        (altAntidiag (X : R⟦X⟧) N * X ^ (N * (N + 1) / 2)).coeff d = 0 := by
      refine Finset.sum_eq_zero fun N hN ↦ ?_
      have hne : ¬Even N := (Finset.mem_filter.mp hN).2
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hne
      rw [altAntidiag_odd hX m, zero_mul, map_zero]
    rw [hodd_zero, add_zero]
    have hsub : ∑ k ∈ (Finset.range (d + 1)).filter (fun k ↦ 2 * k ≤ d),
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          X ^ (2 * k * k + k)).coeff d =
        ∑ k ∈ Finset.range (d + 1),
        (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) 1 *
          X ^ (2 * k * k + k)).coeff d := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
      have hgt : d < 2 * k := by
        simp only [Finset.mem_filter, not_and, not_le] at hnot
        exact hnot hk
      exact coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)
    rw [← hsub]
    symm
    refine Finset.sum_nbij (fun k ↦ 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, ⟨k, by omega⟩⟩
    · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hN
      obtain ⟨k, rfl⟩ := hN.2
      refine ⟨k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · intro k _; rw [hev_term k]
  exact hsplit_ev.symm

end Page26

/-! ### Section 3: Book p. 27 — Ramanujan's Bilateral `₁ψ₁` Summation (`LN_p027_qs_1psi1`) -/

section Ramanujan1Psi1

/-- Nonnegative-index term `(a; q)_n / (b; q)_n * z^n` of Ramanujan's bilateral `₁ψ₁` series. -/
noncomputable def bilat1Psi1PosTerm (a b q z : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer b q n) 1 * z ^ n

/-- Shifted negative-index term (index `n = -(j + 1)`) of Ramanujan's bilateral `₁ψ₁` series:
`((a; q)_{-(j+1)} / (b; q)_{-(j+1)}) * z^{-(j+1)} = (∏_{k ≤ j} (w - r * q^k)) / (c; q)_{j+1}`,
where `q = a * z * r`, `b = a * z * w`, `c = q / a = z * r`, `w = b / (a * z)`, `r = q / (a * z)`. -/
noncomputable def bilat1Psi1NegTerm (r q c w : R⟦X⟧) (j : ℕ) : R⟦X⟧ :=
  qPochhammerHom w r q (j + 1) * PowerSeries.invOfUnit (qPochhammer c q (j + 1)) 1

/-- Ramanujan's bilateral `₁ψ₁` series in division-free parameters `(a, r, z, w)`
(with `q = a * z * r`, `b = a * z * w`, `q / a = z * r`, `b / (a * z) = w`, `q / (a * z) = r`). -/
noncomputable def bilat1Psi1 (a r z w : R⟦X⟧) : R⟦X⟧ :=
  psSum (bilat1Psi1PosTerm a (a * z * w) (a * z * r) z) +
    psSum (bilat1Psi1NegTerm r (a * z * r) (z * r) w)

private lemma coeff_bilat1Psi1PosTerm_eq_zero_of_lt (a b q : R⟦X⟧) {z : R⟦X⟧}
    (hz : z.constantCoeff = 0) (n d : ℕ) (hd : d < n) :
    (bilat1Psi1PosTerm a b q z n).coeff d = 0 :=
  coeff_mul_pow_eq_zero_of_lt hz hd

private lemma coeff_bilat1Psi1NegTerm_eq_zero_of_lt (r c : R⟦X⟧) {q w : R⟦X⟧}
    (hq : q.constantCoeff = 0) (hw : w.constantCoeff = 0) (j d : ℕ) (hd : d < j) :
    (bilat1Psi1NegTerm r q c w j).coeff d = 0 := by
  unfold bilat1Psi1NegTerm
  have hre : qPochhammerHom w r q (j + 1) * PowerSeries.invOfUnit (qPochhammer c q (j + 1)) 1 =
      ((w - r) * PowerSeries.invOfUnit (qPochhammer c q (j + 1)) 1) *
        qPochhammerHom w (r * q) q j := by
    rw [qPochhammerHom_succ']; ring
  rw [hre]
  exact coeff_mul_qPochhammerHom_eq_zero_of_lt hw (by simp [hq]) hd

private lemma qPochhammerHom_mul_left_shift (w r q : R⟦X⟧) (n : ℕ) :
    qPochhammerHom (w * q) r q (n + 1) = (w * q - r) * q ^ n * qPochhammerHom w r q n := by
  rw [qPochhammerHom_succ']
  have hscale : qPochhammerHom (w * q) (r * q) q n = q ^ n * qPochhammerHom w r q n := by
    rw [mul_comm w q, mul_comm r q, qPochhammerHom_scale]
  rw [hscale]
  ring

/-- Auxiliary bilateral series `T̃(a, r, z, w)` used to prove the 1st-order `q`-difference
equation for `bilat1Psi1`. -/
private noncomputable def bilat1Psi1Aux (a r z w : R⟦X⟧) : R⟦X⟧ :=
  let q := a * z * r
  let b := a * z * w
  a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z)) +
    ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 +
      psSum fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
        PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1)

private lemma invOfUnit_qPochhammer_succ_left_cancel {b q : R⟦X⟧}
    (hb : b.constantCoeff = 0) (n : ℕ) :
    (1 - b) * PowerSeries.invOfUnit (qPochhammer b q n) 1 =
      (1 - b * q ^ n) * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 := by
  have h1b : (1 - b).constantCoeff = 1 := by simp [hb]
  have hbq : (b * q).constantCoeff = 0 := by simp [hb]
  have hcc1 : (qPochhammer b q n).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hb n
  have hcc2 : (qPochhammer (b * q) q n).constantCoeff = 1 := constantCoeff_qPochhammer_eq_one hbq n
  apply (isUnit_of_constantCoeff_eq_one hcc1).mul_left_cancel
  apply (isUnit_of_constantCoeff_eq_one hcc2).mul_left_cancel
  have hshift : qPochhammer b q n * (1 - b * q ^ n) = (1 - b) * qPochhammer (b * q) q n := by
    rw [← qPochhammer_succ, qPochhammer_succ']
  calc qPochhammer (b * q) q n * (qPochhammer b q n *
          ((1 - b) * PowerSeries.invOfUnit (qPochhammer b q n) 1))
      = qPochhammer (b * q) q n * (1 - b) *
          (qPochhammer b q n * PowerSeries.invOfUnit (qPochhammer b q n) 1) := by ring
    _ = (1 - b) * qPochhammer (b * q) q n := by rw [mul_invOfUnit_of_eq_one hcc1, mul_one]; ring
    _ = qPochhammer b q n * (1 - b * q ^ n) := hshift.symm
    _ = qPochhammer b q n * (1 - b * q ^ n) *
          (qPochhammer (b * q) q n * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1) := by
            rw [mul_invOfUnit_of_eq_one hcc2, mul_one]
    _ = qPochhammer (b * q) q n * (qPochhammer b q n *
          ((1 - b * q ^ n) * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1)) := by ring

/-- First-order `q`-difference equation for `bilat1Psi1` in `w`:
`(1 - w) * (1 - a * z * w) * bilat1Psi1 a r z w = (1 - z * w) * bilat1Psi1 a r z (w * q)`. -/
theorem bilat1Psi1_functional_eq (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    let q := a * z * r
    (1 - w) * (1 - a * z * w) * bilat1Psi1 a r z w =
      (1 - z * w) * bilat1Psi1 a r z (w * q) := by
  intro q
  set b : R⟦X⟧ := a * z * w
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hb : b.constantCoeff = 0 := by simp [b, hz]
  have hzr : (z * r).constantCoeff = 0 := by simp [hz]
  have hwq : (w * q).constantCoeff = 0 := by simp [hw]
  have hqz : (q * z).constantCoeff = 0 := by simp [hz]
  have hbwq : a * z * (w * q) = b * q := by simp only [b]; ring
  have haux_ord : ∀ j d, d < j →
      ((b - 1) * qPochhammerHom w r q (j + 1) *
        PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1).coeff d = 0 := by
    intro j d hd
    have hre : (b - 1) * qPochhammerHom w r q (j + 1) *
          PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 =
        ((b - 1) * (w - r) * PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) *
          qPochhammerHom w (r * q) q j := by
      rw [qPochhammerHom_succ']; ring
    rw [hre]
    exact coeff_mul_qPochhammerHom_eq_zero_of_lt hw (by simp [hq]) hd
  -- Equation 1: (1 - b) * S(w) = S(w * q) - w * T̃(w)
  have heq1 : (1 - b) * bilat1Psi1 a r z w =
      bilat1Psi1 a r z (w * q) - w * bilat1Psi1Aux a r z w := by
    -- Positive part of Equation 1
    have hpos1 : (1 - b) * psSum (bilat1Psi1PosTerm a b q z) =
        psSum (bilat1Psi1PosTerm a (b * q) q z) -
          w * (a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z))) := by
      rw [← psSum_mul_left (1 - b) (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a b q hz),
        show w * (a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z))) =
          (w * (a * z)) * psSum (bilat1Psi1PosTerm a (b * q) q (q * z)) by ring,
        ← psSum_mul_left (w * (a * z)) (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a (b * q) q hqz),
        ← psSum_sub]
      refine psSum_congr fun n ↦ ?_
      unfold bilat1Psi1PosTerm
      have hcancel := invOfUnit_qPochhammer_succ_left_cancel (q := q) hb n
      calc (1 - b) * (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer b q n) 1 * z ^ n)
          = qPochhammer a q n *
              ((1 - b) * PowerSeries.invOfUnit (qPochhammer b q n) 1) * z ^ n := by ring
        _ = qPochhammer a q n *
              ((1 - b * q ^ n) * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1) * z ^ n := by
              rw [hcancel]
        _ = qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 * z ^ n -
            w * (a * z) * (qPochhammer a q n *
              PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 * (q * z) ^ n) := by
              rw [mul_pow]; simp only [b]; ring
    -- Negative part of Equation 1
    have hneg1 : (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w) =
        psSum (bilat1Psi1NegTerm r q (z * r) (w * q)) -
          w * ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 +
            psSum fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
      rw [psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hw),
        psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hwq),
        mul_add, mul_add]
      have h0 : (1 - b) * bilat1Psi1NegTerm r q (z * r) w 0 =
          bilat1Psi1NegTerm r q (z * r) (w * q) 0 -
            w * ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1) := by
        unfold bilat1Psi1NegTerm
        simp only [zero_add, qPochhammerHom_one, qPochhammer_one]
        have hnum : (1 - b) * (w - r) = (w * q - r) - w * (b - 1) := by
          simp only [b, q]; ring
        calc (1 - b) * ((w - r) * PowerSeries.invOfUnit (1 - z * r) 1)
            = ((1 - b) * (w - r)) * PowerSeries.invOfUnit (1 - z * r) 1 := by ring
          _ = ((w * q - r) - w * (b - 1)) * PowerSeries.invOfUnit (1 - z * r) 1 := by rw [hnum]
          _ = (w * q - r) * PowerSeries.invOfUnit (1 - z * r) 1 -
                w * ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1) := by ring
      have hrest : (1 - b) * psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) w (j + 1)) =
          psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) (w * q) (j + 1)) -
            w * psSum (fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
        rw [← psSum_mul_left (1 - b) (fun j d hd ↦
              coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hw (j + 1) d (by omega)),
          ← psSum_mul_left w haux_ord, ← psSum_sub]
        refine psSum_congr fun j ↦ ?_
        unfold bilat1Psi1NegTerm
        have hstep1 : qPochhammerHom w r q (j + 1 + 1) =
            qPochhammerHom w r q (j + 1) * (w - r * q ^ (j + 1)) :=
          qPochhammerHom_succ w r q (j + 1)
        have hstep2 : qPochhammerHom (w * q) r q (j + 1 + 1) =
            (w * q - r) * q ^ (j + 1) * qPochhammerHom w r q (j + 1) :=
          qPochhammerHom_mul_left_shift w r q (j + 1)
        have hcoeff : (1 - b) * (w - r * q ^ (j + 1)) =
            (w * q - r) * q ^ (j + 1) - w * (b - 1) := by
          have hqr : b * r = w * q := by simp only [b, q]; ring
          have hpow : q ^ (j + 1) = q * q ^ j := pow_succ' q j
          calc (1 - b) * (w - r * q ^ (j + 1))
              = w - r * q ^ (j + 1) - b * w + (b * r) * q ^ (j + 1) := by ring
            _ = w - r * q ^ (j + 1) - b * w + (w * q) * q ^ (j + 1) := by rw [hqr]
            _ = (w * q - r) * q ^ (j + 1) - w * (b - 1) := by ring
        rw [hstep1, hstep2]
        calc (1 - b) * (qPochhammerHom w r q (j + 1) * (w - r * q ^ (j + 1)) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1)
            = ((1 - b) * (w - r * q ^ (j + 1))) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 := by ring
          _ = ((w * q - r) * q ^ (j + 1) - w * (b - 1)) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 := by rw [hcoeff]
          _ = (w * q - r) * q ^ (j + 1) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 -
              w * ((b - 1) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by ring
      rw [h0, hrest]; ring
    dsimp only [bilat1Psi1, bilat1Psi1Aux]
    rw [hbwq, mul_add, hpos1, hneg1]; ring
  -- Equation 2: (1 - b) * S(w) = z * S(w * q) - T̃(w)
  have heq2 : (1 - b) * bilat1Psi1 a r z w =
      z * bilat1Psi1 a r z (w * q) - bilat1Psi1Aux a r z w := by
    -- Positive part of Equation 2 (splits off n = 0 term `1 - b`)
    have hpos2 : (1 - b) * psSum (bilat1Psi1PosTerm a b q z) =
        (1 - b) + (z * psSum (bilat1Psi1PosTerm a (b * q) q z) -
          a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z))) := by
      rw [psSum_succ (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a b q hz), mul_add]
      have h0 : (1 - b) * bilat1Psi1PosTerm a b q z 0 = 1 - b := by
        simp [bilat1Psi1PosTerm, invOfUnit_one_eq_one]
      rw [h0]
      congr 1
      rw [← psSum_mul_left (1 - b) (fun n d hd ↦
            coeff_bilat1Psi1PosTerm_eq_zero_of_lt a b q hz (n + 1) d (by omega)),
        ← psSum_mul_left z (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a (b * q) q hz),
        ← psSum_mul_left (a * z) (coeff_bilat1Psi1PosTerm_eq_zero_of_lt a (b * q) q hqz),
        ← psSum_sub]
      refine psSum_congr fun m ↦ ?_
      unfold bilat1Psi1PosTerm
      have hinv := invOfUnit_one_sub_mul_qPochhammer (Q := q) hb m
      calc (1 - b) * (qPochhammer a q (m + 1) *
              PowerSeries.invOfUnit (qPochhammer b q (m + 1)) 1 * z ^ (m + 1))
          = qPochhammer a q (m + 1) *
              ((1 - b) * PowerSeries.invOfUnit (qPochhammer b q (m + 1)) 1) * z ^ (m + 1) := by
                ring
        _ = (qPochhammer a q m * (1 - a * q ^ m)) *
              PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 * (z * z ^ m) := by
              rw [hinv, qPochhammer_succ, pow_succ']
        _ = z * (qPochhammer a q m * PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 * z ^ m) -
            a * z * (qPochhammer a q m *
              PowerSeries.invOfUnit (qPochhammer (b * q) q m) 1 * (q * z) ^ m) := by
              rw [mul_pow]; ring
    -- Negative part of Equation 2 (absorbs `1 - b` from n = 0!)
    have hneg2 : (1 - b) + (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w) =
        z * psSum (bilat1Psi1NegTerm r q (z * r) (w * q)) -
          ((b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 +
            psSum fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
      rw [psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hwq), mul_add]
      have h0 : 1 - b = z * bilat1Psi1NegTerm r q (z * r) (w * q) 0 -
          (b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 := by
        unfold bilat1Psi1NegTerm
        simp only [zero_add, qPochhammerHom_one, qPochhammer_one]
        have hnum : z * (w * q - r) - (b - 1) = (1 - b) * (1 - z * r) := by
          simp only [b, q]; ring
        calc 1 - b
            = (1 - b) * ((1 - z * r) * PowerSeries.invOfUnit (1 - z * r) 1) := by
                rw [mul_invOfUnit_of_eq_one (by simp [hz]), mul_one]
          _ = ((1 - b) * (1 - z * r)) * PowerSeries.invOfUnit (1 - z * r) 1 := by ring
          _ = (z * (w * q - r) - (b - 1)) * PowerSeries.invOfUnit (1 - z * r) 1 := by rw [← hnum]
          _ = z * ((w * q - r) * PowerSeries.invOfUnit (1 - z * r) 1) -
                (b - 1) * PowerSeries.invOfUnit (1 - z * r) 1 := by ring
      have hrest : (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w) =
          z * psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) (w * q) (j + 1)) -
            psSum (fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) := by
        rw [← psSum_mul_left (1 - b) (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hw),
          ← psSum_mul_left z (fun j d hd ↦
            coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hwq (j + 1) d (by omega)),
          ← psSum_sub]
        refine psSum_congr fun j ↦ ?_
        unfold bilat1Psi1NegTerm
        have hcc1 : (qPochhammer (z * r) q (j + 1)).constantCoeff = 1 :=
          constantCoeff_qPochhammer_eq_one hzr (j + 1)
        have hcc2 : (1 - z * r * q ^ (j + 1)).constantCoeff = 1 := by simp [hz]
        have hinv : PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 1)) 1 =
            (1 - z * r * q ^ (j + 1)) *
              PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 := by
          conv_rhs => rw [show j + 2 = (j + 1) + 1 by omega, qPochhammer_succ,
            ← invOfUnit_mul_invOfUnit hcc1 hcc2]
          calc PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 1)) 1
              = PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 1)) 1 *
                  ((1 - z * r * q ^ (j + 1)) *
                    PowerSeries.invOfUnit (1 - z * r * q ^ (j + 1)) 1) := by
                    rw [mul_invOfUnit_of_eq_one hcc2, mul_one]
            _ = (1 - z * r * q ^ (j + 1)) *
                  (PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 1)) 1 *
                    PowerSeries.invOfUnit (1 - z * r * q ^ (j + 1)) 1) := by ring
        have hstep2 : qPochhammerHom (w * q) r q (j + 1 + 1) =
            (w * q - r) * q ^ (j + 1) * qPochhammerHom w r q (j + 1) :=
          qPochhammerHom_mul_left_shift w r q (j + 1)
        have hcoeff : (1 - b) * (1 - z * r * q ^ (j + 1)) =
            z * ((w * q - r) * q ^ (j + 1)) - (b - 1) := by
          have hbzr : b * (z * r) = z * w * q := by simp only [b, q]; ring
          calc (1 - b) * (1 - z * r * q ^ (j + 1))
              = 1 - b - z * r * q ^ (j + 1) + (b * (z * r)) * q ^ (j + 1) := by ring
            _ = 1 - b - z * r * q ^ (j + 1) + (z * w * q) * q ^ (j + 1) := by rw [hbzr]
            _ = z * ((w * q - r) * q ^ (j + 1)) - (b - 1) := by ring
        rw [hinv, hstep2]
        calc (1 - b) * (qPochhammerHom w r q (j + 1) *
                ((1 - z * r * q ^ (j + 1)) *
                  PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1))
            = ((1 - b) * (1 - z * r * q ^ (j + 1))) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 := by ring
          _ = (z * ((w * q - r) * q ^ (j + 1)) - (b - 1)) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 := by rw [hcoeff]
          _ = z * ((w * q - r) * q ^ (j + 1) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1) -
              (b - 1) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1 := by ring
      calc (1 - b) + (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w)
          = (z * bilat1Psi1NegTerm r q (z * r) (w * q) 0 -
              (b - 1) * PowerSeries.invOfUnit (1 - z * r) 1) +
            (z * psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) (w * q) (j + 1)) -
              psSum (fun j ↦ (b - 1) * qPochhammerHom w r q (j + 1) *
                PowerSeries.invOfUnit (qPochhammer (z * r) q (j + 2)) 1)) := by rw [← h0, hrest]
        _ = _ := by ring
    dsimp only [bilat1Psi1, bilat1Psi1Aux]
    rw [hbwq, mul_add, hpos2]
    calc (1 - b) + (z * psSum (bilat1Psi1PosTerm a (b * q) q z) -
              a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z))) +
            (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w)
        = (z * psSum (bilat1Psi1PosTerm a (b * q) q z) -
              a * z * psSum (bilat1Psi1PosTerm a (b * q) q (q * z))) +
            ((1 - b) + (1 - b) * psSum (bilat1Psi1NegTerm r q (z * r) w)) := by ring
      _ = _ := by rw [hneg2]; ring
  -- Eliminate `bilat1Psi1Aux`: Equation 1 - w * Equation 2!
  linear_combination heq1 - w * heq2

/-- The cleared-denominator bilateral `₁ψ₁` product `F(a, r, z, w)`. -/
private noncomputable def bilat1Psi1Cleared (a r z w : R⟦X⟧) : R⟦X⟧ :=
  let q := a * z * r
  qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
    qPochhammerInf z q * qPochhammerInf w q * bilat1Psi1 a r z w

private lemma bilat1Psi1Cleared_step (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    bilat1Psi1Cleared a r z w = (1 - z * w) * bilat1Psi1Cleared a r z (w * (a * z * r)) := by
  set q := a * z * r
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hfe := bilat1Psi1_functional_eq a r hz hw
  dsimp only [bilat1Psi1Cleared]
  have h1 : qPochhammerInf (a * z * w) q = (1 - a * z * w) * qPochhammerInf (a * z * (w * q)) q := by
    rw [qPochhammerInf_shift hq]
    have : a * z * w * q = a * z * (w * q) := by ring
    rw [this]
  have h2 : qPochhammerInf w q = (1 - w) * qPochhammerInf (w * q) q :=
    qPochhammerInf_shift hq
  calc qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
          qPochhammerInf z q * qPochhammerInf w q * bilat1Psi1 a r z w
      = qPochhammerInf (a * z * (w * q)) q * qPochhammerInf (z * r) q *
          qPochhammerInf z q * qPochhammerInf (w * q) q *
          ((1 - w) * (1 - a * z * w) * bilat1Psi1 a r z w) := by rw [h1, h2]; ring
    _ = qPochhammerInf (a * z * (w * q)) q * qPochhammerInf (z * r) q *
          qPochhammerInf z q * qPochhammerInf (w * q) q *
          ((1 - z * w) * bilat1Psi1 a r z (w * q)) := by rw [hfe]
    _ = (1 - z * w) * (qPochhammerInf (a * z * (w * q)) q * qPochhammerInf (z * r) q *
          qPochhammerInf z q * qPochhammerInf (w * q) q * bilat1Psi1 a r z (w * q)) := by ring

private lemma bilat1Psi1Cleared_eq_mul_zero (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    bilat1Psi1Cleared a r z w =
      qPochhammerInf (z * w) (a * z * r) * bilat1Psi1Cleared a r z 0 := by
  set q := a * z * r
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hiter : ∀ N : ℕ, ∀ w' : R⟦X⟧, w'.constantCoeff = 0 →
      bilat1Psi1Cleared a r z w' =
        qPochhammer (z * w') q N * bilat1Psi1Cleared a r z (w' * q ^ N) := by
    intro N
    induction N with
    | zero => intro w' _; simp
    | succ N ih =>
      intro w' hw'
      have hw'q : (w' * q).constantCoeff = 0 := by simp [hw']
      rw [bilat1Psi1Cleared_step a r hz hw', ih (w' * q) hw'q]
      have h1 : z * (w' * q) = z * w' * q := by ring
      have h2 : w' * q * q ^ N = w' * q ^ (N + 1) := by rw [pow_succ']; ring
      rw [h1, h2, ← mul_assoc, ← qPochhammer_succ']
  ext d
  set N := d + 1
  rw [hiter N w hw]
  have hwN_zero : ∀ j ≤ d, (w * q ^ N).coeff j = (0 : R⟦X⟧).coeff j := by
    intro j hj
    rw [map_zero]
    exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hazwN_zero : ∀ j ≤ d, (a * z * (w * q ^ N)).coeff j = (0 : R⟦X⟧).coeff j := by
    intro j hj
    rw [map_zero]
    have hre : a * z * (w * q ^ N) = (a * z * w) * q ^ N := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq (by omega)
  have hF_eq : ∀ j ≤ d,
      (bilat1Psi1Cleared a r z (w * q ^ N)).coeff j = (bilat1Psi1Cleared a r z 0).coeff j := by
    intro j hj
    unfold bilat1Psi1Cleared
    refine coeff_mul_eq_of_forall_coeff_eq ?_ ?_
    · intro k hk
      refine coeff_mul_eq_of_forall_coeff_eq ?_
        (fun l hl ↦ coeff_qPochhammerInf_eq_of_forall_coeff_eq hwN_zero l (hl.trans (hk.trans hj)))
      intro l hl
      refine coeff_mul_eq_of_forall_coeff_eq ?_ (fun _ _ ↦ rfl)
      intro m hm
      exact coeff_mul_eq_of_forall_coeff_eq
        (fun i hi ↦ by
          rw [mul_zero]
          exact coeff_qPochhammerInf_eq_of_forall_coeff_eq hazwN_zero i
            (hi.trans (hm.trans (hl.trans (hk.trans hj)))))
        (fun _ _ ↦ rfl)
    · intro k hk
      unfold bilat1Psi1
      rw [map_add, map_add]
      congr 1
      · rw [coeff_psSum, coeff_psSum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        unfold bilat1Psi1PosTerm
        refine coeff_mul_eq_of_forall_coeff_eq ?_ (fun _ _ ↦ rfl)
        intro l hl
        refine coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) ?_
        intro m hm
        rw [mul_zero]
        exact coeff_invOfUnit_eq_of_forall_coeff_eq
          (constantCoeff_qPochhammer_eq_one (by simp [hz]) n)
          (constantCoeff_qPochhammer_eq_one (by simp) n)
          (coeff_qPochhammer_eq_of_forall_coeff_eq hazwN_zero)
          m (hm.trans (hl.trans (hk.trans hj)))
      · rw [coeff_psSum, coeff_psSum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        unfold bilat1Psi1NegTerm
        exact coeff_mul_eq_of_forall_coeff_eq
          (fun l hl ↦ coeff_qPochhammerHom_eq_of_forall_coeff_eq hwN_zero l (hl.trans (hk.trans hj)))
          (fun _ _ ↦ rfl)
  exact coeff_mul_eq_of_forall_coeff_eq
    (fun j hj ↦ coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega))
    hF_eq

/-- Evaluation of `bilat1Psi1Cleared` at `w = r * q` via the `q`-binomial theorem. -/
private lemma bilat1Psi1Cleared_at_r_mul_q (a r : R⟦X⟧) {z : R⟦X⟧} (hz : z.constantCoeff = 0) :
    let q := a * z * r
    bilat1Psi1Cleared a r z (r * q) =
      qPochhammerInf q q * qPochhammerInf (z * (r * q)) q *
        qPochhammerInf (a * z) q * qPochhammerInf r q := by
  intro q
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hzr : (z * r).constantCoeff = 0 := by simp [hz]
  have hrq : (r * q).constantCoeff = 0 := by simp [hq]
  have hazrq : a * z * (r * q) = q ^ 2 := by simp only [q]; ring
  -- Step A: All negative terms `j ≥ 1` vanish at `w = r * q` because factor `k = 1` is `r*q - r*q = 0`.
  have hneg_rq : psSum (bilat1Psi1NegTerm r q (z * r) (r * q)) =
      -(r * (1 - q)) * PowerSeries.invOfUnit (1 - z * r) 1 := by
    rw [psSum_succ (coeff_bilat1Psi1NegTerm_eq_zero_of_lt r (z * r) hq hrq)]
    have hrest_zero : psSum (fun j ↦ bilat1Psi1NegTerm r q (z * r) (r * q) (j + 1)) = 0 := by
      have h0 : ∀ j, bilat1Psi1NegTerm r q (z * r) (r * q) (j + 1) = 0 := fun j ↦ by
        unfold bilat1Psi1NegTerm
        have hhom : qPochhammerHom (r * q) r q (j + 1 + 1) = 0 := by
          rw [qPochhammerHom_succ', qPochhammerHom_succ', sub_self, zero_mul, mul_zero]
        rw [hhom, zero_mul]
      rw [psSum_congr h0]
      ext d; simp [coeff_psSum]
    rw [hrest_zero, add_zero]
    unfold bilat1Psi1NegTerm
    simp only [zero_add, qPochhammerHom_one, qPochhammer_one]
    congr 1; ring
  -- Step B: Key 3-line identity linking `∑ (a; q)_n / (q; q)_{n+1} * z^n` to `qBinomSeries a q z`.
  set S1 : R⟦X⟧ := psSum fun n ↦
    qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * z ^ n
  have hS1_ord : ∀ n d, d < n →
      (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * z ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hz hd
  have hkey : (1 - z * r) * S1 - r = (1 - r) * qBinomSeries a q z := by
    have hdiff : S1 - qBinomSeries a q z =
        z * r * S1 - r * (qBinomSeries a q z - 1) := by
      have hqb_succ : qBinomSeries a q z - 1 =
          psSum fun n ↦ qBinomTerm a q z (n + 1) := by
        rw [qBinomSeries, psSum_succ (coeff_qBinomTerm_eq_zero_of_lt a q hz)]
        have h0 : qBinomTerm a q z 0 = 1 := by simp [qBinomTerm, invOfUnit_one_eq_one]
        rw [h0]; ring
      rw [hqb_succ, qBinomSeries, ← psSum_sub,
        ← psSum_mul_left (z * r) hS1_ord,
        ← psSum_mul_left r (fun n d hd ↦ coeff_qBinomTerm_eq_zero_of_lt a q hz (n + 1) d (by omega)),
        ← psSum_sub]
      refine psSum_congr fun n ↦ ?_
      unfold qBinomTerm
      have hinv := invOfUnit_qPochhammer_succ_mul hq n
      have h1 : PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 -
          PowerSeries.invOfUnit (qPochhammer q q n) 1 =
          q ^ (n + 1) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 := by
        rw [← hinv]; ring
      have h2 : q ^ (n + 1) * z ^ n = r * (1 - (1 - a * q ^ n)) * z ^ (n + 1) := by
        rw [pow_succ', pow_succ']
        have : q = a * z * r := rfl
        calc q * q ^ n * z ^ n = (a * z * r) * q ^ n * z ^ n := by rw [← this]
          _ = r * (1 - (1 - a * q ^ n)) * (z * z ^ n) := by ring
      calc qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * z ^ n -
            qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 * z ^ n
          = qPochhammer a q n *
              (PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 -
                PowerSeries.invOfUnit (qPochhammer q q n) 1) * z ^ n := by ring
        _ = qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 *
              (q ^ (n + 1) * z ^ n) := by rw [h1]; ring
        _ = qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 *
              (r * (1 - (1 - a * q ^ n)) * z ^ (n + 1)) := by rw [h2]
        _ = z * r * (qPochhammer a q n * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 * z ^ n) -
            r * (qPochhammer a q (n + 1) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 *
              z ^ (n + 1)) := by
              rw [qPochhammer_succ a q n, pow_succ' z n]; ring
    linear_combination hdiff
  -- Step C: Link `S_+(r * q) = (1 - q) * S1` and combine with `qBinom_mul_qPochhammerInf`.
  have hpos_rq : psSum (bilat1Psi1PosTerm a (q ^ 2) q z) = (1 - q) * S1 := by
    rw [← psSum_mul_left (1 - q) hS1_ord]
    refine psSum_congr fun n ↦ ?_
    unfold bilat1Psi1PosTerm
    have hinv := invOfUnit_one_sub_mul_qPochhammer (a := q) (Q := q) hq n
    have hqq : q * q = q ^ 2 := by ring
    rw [hqq] at hinv
    rw [← hinv]; ring
  have h1zr : (1 - z * r).constantCoeff = 1 := by simp [hz]
  have hS_comb : (1 - z * r) * bilat1Psi1 a r z (r * q) =
      (1 - q) * (1 - r) * qBinomSeries a q z := by
    unfold bilat1Psi1
    rw [hazrq, hpos_rq, hneg_rq, mul_add]
    calc (1 - z * r) * ((1 - q) * S1) +
            (1 - z * r) * (-(r * (1 - q)) * PowerSeries.invOfUnit (1 - z * r) 1)
        = (1 - q) * ((1 - z * r) * S1 -
            r * ((1 - z * r) * PowerSeries.invOfUnit (1 - z * r) 1)) := by ring
      _ = (1 - q) * ((1 - z * r) * S1 - r) := by rw [mul_invOfUnit_of_eq_one h1zr, mul_one]
      _ = (1 - q) * ((1 - r) * qBinomSeries a q z) := by rw [hkey]
      _ = (1 - q) * (1 - r) * qBinomSeries a q z := by ring
  dsimp only [bilat1Psi1Cleared]
  have hq_shift : qPochhammerInf q q = (1 - q) * qPochhammerInf (q ^ 2) q := by
    rw [qPochhammerInf_shift hq, sq]
  have hzr_shift : qPochhammerInf (z * r) q = (1 - z * r) * qPochhammerInf (z * (r * q)) q := by
    rw [qPochhammerInf_shift hq, mul_assoc]
  have hr_shift : qPochhammerInf r q = (1 - r) * qPochhammerInf (r * q) q :=
    qPochhammerInf_shift hq
  have hqb := qBinom_mul_qPochhammerInf a hq hz
  rw [hazrq, hzr_shift]
  calc qPochhammerInf (q ^ 2) q * ((1 - z * r) * qPochhammerInf (z * (r * q)) q) *
          qPochhammerInf z q * qPochhammerInf (r * q) q * bilat1Psi1 a r z (r * q)
      = qPochhammerInf (q ^ 2) q * qPochhammerInf (z * (r * q)) q *
          qPochhammerInf z q * qPochhammerInf (r * q) q *
          ((1 - z * r) * bilat1Psi1 a r z (r * q)) := by ring
    _ = ((1 - q) * qPochhammerInf (q ^ 2) q) * qPochhammerInf (z * (r * q)) q *
          (qPochhammerInf z q * qBinomSeries a q z) *
          ((1 - r) * qPochhammerInf (r * q) q) := by rw [hS_comb]; ring
    _ = qPochhammerInf q q * qPochhammerInf (z * (r * q)) q *
          qPochhammerInf (a * z) q * qPochhammerInf r q := by
          rw [← hq_shift, hqb, ← hr_shift]

/-- **Ramanujan's Bilateral `₁ψ₁` Summation** (cleared-denominator master form over any
`CommRing R`, with `q = a * z * r` and `b = a * z * w`):
`(a z w; q)_∞ (z r; q)_∞ (z; q)_∞ (w; q)_∞ * ₁ψ₁(a; a z w; q, z)
  = (q; q)_∞ (z w; q)_∞ (a z; q)_∞ (r; q)_∞`. -/
theorem ramanujan_1psi1_cleared (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    let q := a * z * r
    qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
        qPochhammerInf z q * qPochhammerInf w q * bilat1Psi1 a r z w =
      qPochhammerInf q q * qPochhammerInf (z * w) q *
        qPochhammerInf (a * z) q * qPochhammerInf r q := by
  intro q
  have hq : q.constantCoeff = 0 := by simp [q, hz]
  have hrq : (r * q).constantCoeff = 0 := by simp [hq]
  have hF0 : bilat1Psi1Cleared a r z 0 =
      qPochhammerInf q q * qPochhammerInf (a * z) q * qPochhammerInf r q := by
    apply (isUnit_qPochhammerInf (a := z * (r * q)) (q := q) (by simp [hz])).mul_left_cancel
    rw [← bilat1Psi1Cleared_eq_mul_zero a r hz hrq, bilat1Psi1Cleared_at_r_mul_q a r hz]
    ring
  change bilat1Psi1Cleared a r z w = _
  rw [bilat1Psi1Cleared_eq_mul_zero a r hz hw, hF0]
  ring

/-- **Ramanujan's Bilateral `₁ψ₁` Summation** (unit-inverse master form over any `CommRing R`). -/
theorem ramanujan_1psi1 (a r : R⟦X⟧) {z w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) :
    let q := a * z * r
    bilat1Psi1 a r z w =
      qPochhammerInf q q * qPochhammerInf (z * w) q *
        qPochhammerInf (a * z) q * qPochhammerInf r q *
        PowerSeries.invOfUnit
          (qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
            qPochhammerInf z q * qPochhammerInf w q) 1 := by
  intro q
  have hcc : (qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
      qPochhammerInf z q * qPochhammerInf w q).constantCoeff = 1 := by
    simp [hz, hw]
  apply (isUnit_of_constantCoeff_eq_one hcc).mul_left_cancel
  rw [ramanujan_1psi1_cleared a r hz hw]
  calc qPochhammerInf q q * qPochhammerInf (z * w) q *
          qPochhammerInf (a * z) q * qPochhammerInf r q
      = (qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
            qPochhammerInf z q * qPochhammerInf w q *
          PowerSeries.invOfUnit
            (qPochhammerInf (a * z * w) q * qPochhammerInf (z * r) q *
              qPochhammerInf z q * qPochhammerInf w q) 1) *
          (qPochhammerInf q q * qPochhammerInf (z * w) q *
            qPochhammerInf (a * z) q * qPochhammerInf r q) := by
            rw [mul_invOfUnit_of_eq_one hcc, one_mul]
    _ = _ := by ring

/-- Catalog ID: LN_p027_qs_1psi1 -/
theorem p027_qs_1psi1 {a b z r w : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0)
    (hqr : a * z * r = X ^ 2) (hb : a * z * w = b) :
    psSum (bilat1Psi1PosTerm a b (X ^ 2) z) +
        psSum (bilat1Psi1NegTerm r (X ^ 2) (z * r) w) =
      qPochhammerInf (X ^ 2) (X ^ 2) * qPochhammerInf (z * w) (X ^ 2) *
        qPochhammerInf (a * z) (X ^ 2) * qPochhammerInf r (X ^ 2) *
        PowerSeries.invOfUnit
          (qPochhammerInf b (X ^ 2) * qPochhammerInf (z * r) (X ^ 2) *
            qPochhammerInf z (X ^ 2) * qPochhammerInf w (X ^ 2)) 1 := by
  have h := ramanujan_1psi1 a r hz hw
  unfold bilat1Psi1 at h
  dsimp only at h
  rw [hqr, hb] at h
  exact h

/-- Explicit `ℚ`-rational specialization matching the catalog CAS check
`(a, b, q_base, z) = (q/2, q^3/3, q^2, q)` (so `r = 2`, `w = (2/3) q`). -/
theorem p027_qs_1psi1_rational_sample :
    psSum (bilat1Psi1PosTerm (C (1 / 2 : ℚ) * X) (C (1 / 3 : ℚ) * X ^ 3) (X ^ 2) X) +
        psSum (bilat1Psi1NegTerm (C (2 : ℚ)) (X ^ 2) (C (2 : ℚ) * X) (C (2 / 3 : ℚ) * X)) =
      qPochhammerInf (X ^ 2) (X ^ 2) * qPochhammerInf (C (2 / 3 : ℚ) * X ^ 2) (X ^ 2) *
        qPochhammerInf (C (1 / 2 : ℚ) * X ^ 2) (X ^ 2) * qPochhammerInf (C (2 : ℚ)) (X ^ 2) *
        PowerSeries.invOfUnit
          (qPochhammerInf (C (1 / 3 : ℚ) * X ^ 3) (X ^ 2) *
            qPochhammerInf (C (2 : ℚ) * X) (X ^ 2) *
            qPochhammerInf X (X ^ 2) * qPochhammerInf (C (2 / 3 : ℚ) * X) (X ^ 2)) 1 := by
  have hz : (X : ℚ⟦X⟧).constantCoeff = 0 := by simp
  have hw : (C (2 / 3 : ℚ) * (X : ℚ⟦X⟧)).constantCoeff = 0 := by simp
  have hqr : (C (1 / 2 : ℚ) * (X : ℚ⟦X⟧)) * X * C (2 : ℚ) = X ^ 2 := by
    calc (C (1 / 2 : ℚ) * (X : ℚ⟦X⟧)) * X * C (2 : ℚ)
        = C ((1 / 2 : ℚ) * 2) * X ^ 2 := by rw [map_mul]; ring
      _ = X ^ 2 := by norm_num
  have hb : (C (1 / 2 : ℚ) * (X : ℚ⟦X⟧)) * X * (C (2 / 3 : ℚ) * X) = C (1 / 3 : ℚ) * X ^ 3 := by
    calc (C (1 / 2 : ℚ) * (X : ℚ⟦X⟧)) * X * (C (2 / 3 : ℚ) * X)
        = C ((1 / 2 : ℚ) * (2 / 3 : ℚ)) * X ^ 3 := by rw [map_mul]; ring
      _ = C (1 / 3 : ℚ) * X ^ 3 := by norm_num
  have h := p027_qs_1psi1 hz hw hqr hb
  have hzr : (X : ℚ⟦X⟧) * C (2 : ℚ) = C (2 : ℚ) * X := mul_comm _ _
  have hzw : (X : ℚ⟦X⟧) * (C (2 / 3 : ℚ) * X) = C (2 / 3 : ℚ) * X ^ 2 := by ring
  have haz : (C (1 / 2 : ℚ) * (X : ℚ⟦X⟧)) * X = C (1 / 2 : ℚ) * X ^ 2 := by ring
  rw [hzr, hzw, haz] at h
  exact h

end Ramanujan1Psi1

end LostNotebook.Wave3.Bilateral1Psi1
