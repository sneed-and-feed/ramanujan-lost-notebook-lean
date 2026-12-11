/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.QContinuedFraction

/-!
# Rogers–Ramanujan Continued Fraction: Finite Truncations & Schur Polynomials

Formalization of `LN_p057_finite_cf4` and `LN_p057_rec_slip` (formal disproof + corrected recurrence).
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped ArithmeticFunction.sigma Polynomial

namespace LostNotebook

section RRFinite

variable (R : Type*) [CommRing R]

/-! #### Finite Rogers–Ramanujan Continued Fraction & Schur Polynomials (`LN_p057_finite_cf4`, `LN_p057_rec_slip`) -/

/-- **Schur Polynomials** `P_n(a)` (Lost Notebook p. 57) in `R⟦X⟧`:
`P_0(a) = 1`, `P_1(a) = 1 + a q`, `P_{n+2}(a) = P_{n+1}(a) + a q^{n+2} P_n(a)`. -/
noncomputable def schurP (a : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | 1 => 1 + a * X
  | n + 2 => schurP a (n + 1) + a * X ^ (n + 2) * schurP a n

/-- Partial numerators `[1, a q, a q², ...]` for the finite Rogers–Ramanujan continued fraction. -/
noncomputable def rrFinA (a : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | k + 1 => a * X ^ (k + 1)

/-- Partial denominators `[1, ..., 1, 1 + ε]` (terminated at index `n`) for the finite
Rogers–Ramanujan continued fraction. -/
noncomputable def rrFinB (n : ℕ) (ε : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  if k = n then 1 + ε else 1

private lemma cfDen_rrFin_of_lt (a ε : R⟦X⟧) {n : ℕ} :
    ∀ k ≤ n, cfDen (rrFinA R a) (rrFinB R n ε) k = schurP R a (k - 1) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [schurP]
    | 1 =>
      have h0 : (0 : ℕ) ≠ n := by omega
      simp [cfDen, rrFinB, h0, schurP]
    | 2 =>
      have h0 : (0 : ℕ) ≠ n := by omega
      have h1 : (1 : ℕ) ≠ n := by omega
      simp [cfDen, rrFinA, rrFinB, h0, h1, schurP]
    | m + 3 =>
      have hm2 : m + 2 ≠ n := by omega
      rw [cfDen_succ_succ, rrFinB, ite_eq_right hm2, one_mul, rrFinA,
        ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl

private lemma cfNum_rrFin_of_lt (a ε : R⟦X⟧) {n : ℕ} :
    ∀ k, 1 ≤ k → k ≤ n → cfNum (rrFinA R a) (rrFinB R n ε) k =
      if k = 1 then 1 else schurP R (a * X) (k - 2) := by
  intro k hk1 hkn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp [cfNum, rrFinA]
    | 2 =>
      have h1 : (1 : ℕ) ≠ n := by omega
      simp [cfNum, rrFinA, rrFinB, h1, schurP]
    | 3 =>
      have h1 : (1 : ℕ) ≠ n := by omega
      have h2 : (2 : ℕ) ≠ n := by omega
      simp [cfNum, rrFinA, rrFinB, h1, h2, schurP]; ring
    | m + 4 =>
      have hm3 : m + 3 ≠ n := by omega
      rw [cfNum_succ_succ, rrFinB, ite_eq_right hm3, one_mul, rrFinA,
        ih (m + 3) (by omega) (by omega) (by omega), ih (m + 2) (by omega) (by omega) (by omega)]
      simp only [show m + 3 ≠ 1 by omega, show m + 2 ≠ 1 by omega, show m + 4 ≠ 1 by omega,
        ↓reduceIte, show m + 3 - 2 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show m + 4 - 2 = m + 2 by omega]
      rw [schurP]
      have hx : a * X ^ (m + 3) = a * X * X ^ (m + 2) := by ring
      rw [hx]

/-- **General Finite Rogers–Ramanujan Continued Fraction Formula** (Book p. 57):
for all `n ≥ 2` and any `a, ε ∈ R⟦X⟧`, the `(n + 1)`-st continuant numerator and denominator of
`1 / (1 + a q / (1 + a q² / ... / (1 + a qⁿ / (1 + ε))))` equal
`P_{n-1}(a q) + ε P_{n-2}(a q)` and `P_n(a) + ε P_{n-1}(a)` respectively. -/
theorem rrFiniteCF_num_den (a ε : R⟦X⟧) {n : ℕ} (hn : 2 ≤ n) :
    cfNum (rrFinA R a) (rrFinB R n ε) (n + 1) =
        schurP R (a * X) (n - 1) + ε * schurP R (a * X) (n - 2) ∧
      cfDen (rrFinA R a) (rrFinB R n ε) (n + 1) =
        schurP R a n + ε * schurP R a (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  constructor
  · rw [show m + 2 + 1 = (m + 1) + 2 by omega, cfNum_succ_succ, rrFinB, ite_eq_left rfl, rrFinA,
      cfNum_rrFin_of_lt R a ε (m + 2) (by omega) (le_refl _),
      cfNum_rrFin_of_lt R a ε (m + 1) (by omega) (by omega)]
    simp only [show m + 2 ≠ 1 by omega, ↓reduceIte, show m + 2 - 2 = m by omega,
      show m + 2 - 1 = m + 1 by omega]
    cases m with
    | zero =>
      simp [schurP]; ring
    | succ k =>
      simp only [show k + 1 + 1 ≠ 1 by omega, ↓reduceIte, show k + 1 + 1 - 2 = k by omega]
      have hrec : schurP R (a * X) (k + 2) =
          schurP R (a * X) (k + 1) + (a * X) * X ^ (k + 2) * schurP R (a * X) k := rfl
      rw [hrec]
      have hx : a * X ^ (k + 3) = a * X * X ^ (k + 2) := by ring
      rw [hx]; ring
  · rw [show m + 2 + 1 = (m + 1) + 2 by omega, cfDen_succ_succ, rrFinB, ite_eq_left rfl, rrFinA,
      cfDen_rrFin_of_lt R a ε (m + 2) (le_refl _),
      cfDen_rrFin_of_lt R a ε (m + 1) (by omega)]
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
    have hrec : schurP R a (m + 2) = schurP R a (m + 1) + a * X ^ (m + 2) * schurP R a m := rfl
    rw [hrec]; ring

/-- Catalog ID: LN_p057_finite_cf4
**Finite Rogers–Ramanujan Continued Fraction at `n = 4, a = 1, ε = q`** (Book p. 57) over any
commutative ring `R`:
`1 / (1 + q / (1 + q² / (1 + q³ / (1 + q⁴ / (1 + q))))) = (P_3(q) + q P_2(q)) / (P_4(1) + q P_3(1))`
with exact explicit numerator and denominator polynomials. -/
theorem LN_p057_finite_cf4 :
    cfNum (rrFinA R 1) (rrFinB R 4 X) 5 = schurP R X 3 + X * schurP R X 2 ∧
      cfDen (rrFinA R 1) (rrFinB R 4 X) 5 = schurP R 1 4 + X * schurP R 1 3 ∧
      schurP R X 3 + X * schurP R X 2 =
        (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 6) + X * (1 + X ^ 2 + X ^ 3) ∧
      schurP R 1 4 + X * schurP R 1 3 =
        (1 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) +
          X * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) := by
  have h := rrFiniteCF_num_den R (1 : R⟦X⟧) X (n := 4) (by decide)
  rw [one_mul] at h
  refine ⟨h.1, h.2, ?_, ?_⟩
  · simp only [schurP]; ring
  · simp only [schurP]; ring

/-- Catalog ID: LN_p057_finite_cf4
Convergent (`cfConv`) form of Book p. 57 finite continued fraction at `n = 4, a = 1, ε = q` over
any commutative ring `R`:
`cfConv (rrFinA R 1) (rrFinB R 4 X) 5 * (P_4(1) + q P_3(1)) = P_3(q) + q P_2(q)`. -/
theorem LN_p057_finite_cf4_cfConv :
    cfConv (rrFinA R 1) (rrFinB R 4 X) 5 * (schurP R 1 4 + X * schurP R 1 3) =
      schurP R X 3 + X * schurP R X 2 := by
  have h := LN_p057_finite_cf4 R
  rw [cfConv, ← h.2.1, mul_assoc, PowerSeries.invOfUnit_mul, mul_one, h.1]
  rw [h.2.1, h.2.2.2]
  simp

/-- Catalog ID: LN_p057_rec_slip
**Corrected Schur Polynomial Recurrence** (Book p. 57, line 18) over any commutative ring `R`:
`P_{n+2}(a) = P_{n+1}(a) + a q^{n+2} P_n(a)` (with `P_n(a)`, NOT `P_n(a q)`), together with the
explicit `n = 4, a = 1` instance. -/
theorem LN_p057_rec_slip_corrected (a : R⟦X⟧) (n : ℕ) :
    schurP R a (n + 2) = schurP R a (n + 1) + a * X ^ (n + 2) * schurP R a n :=
  rfl

/-- Catalog ID: LN_p057_rec_slip
**Exact Polynomial Discrepancy of Ramanujan's p. 57 Slip**: at `n = 4, a = 1`, Ramanujan's
manuscript recurrence `P_4(1) = P_3(1) + q⁴ P_2(q)` differs from the true `P_4(1)` by `q⁵ - q⁷`
(coefficient `+1` at `q⁵` and `-1` at `q⁷`). -/
theorem LN_p057_rec_slip_discrepancy :
    schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2) = X ^ 5 - X ^ 7 ∧
      (schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2)).coeff 5 = 1 ∧
      (schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2)).coeff 7 = -1 := by
  have hpoly : schurP R 1 4 - (schurP R 1 3 + X ^ 4 * schurP R X 2) = X ^ 5 - X ^ 7 := by
    simp only [schurP]; ring
  refine ⟨hpoly, ?_, ?_⟩
  · rw [hpoly, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp
  · rw [hpoly, map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp

/-- Catalog ID: LN_p057_rec_slip
**Formal Disproof of Ramanujan's Manuscript Slip** on Book p. 57, line 18 over any nontrivial
commutative ring `R`: `P_4(1) ≠ P_3(1) + q⁴ P_2(q)`. -/
theorem LN_p057_rec_slip_disproof [Nontrivial R] :
    schurP R 1 4 ≠ schurP R 1 3 + X ^ 4 * schurP R X 2 := by
  intro heq
  have h5 := (LN_p057_rec_slip_discrepancy R).2.1
  rw [heq, sub_self, map_zero] at h5
  exact one_ne_zero h5.symm

end RRFinite

end LostNotebook
