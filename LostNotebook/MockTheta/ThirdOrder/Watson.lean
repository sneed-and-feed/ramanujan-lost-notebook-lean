/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.ThirdOrder.Helpers

/-!
# Watson's Appell–Lerch Representations and Jacobi Lambert Series (Third-Order)

Generalized Fine transformation, Jacobi Lambert series for `φ_θ(-q)²` and `ψ_θ(q)²`, and
Watson's Appell–Lerch formulas for third-order `f, χ, ω, ρ`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

open LostNotebook.MockTheta.ThirdOrderInternal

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


end LostNotebook
