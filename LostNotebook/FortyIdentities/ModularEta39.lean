/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.FortyIdentities.ModularEta19

/-!
# Rogers-Blecksmith-Lambert Level-39 Eta-Quotient Identity (LN_p236_id23, Book p. 236)

This module formalizes **LN_p236_id23** (Berndt et al. Entry 3.19, Book p. 236 lines 24 & 26,
level 39):
2 x \big(G(x) G(x^{39}) + x^8 H(x) H(x^{39})\big) f(-x) f(-x^{39})
  = \phi(-x^3) \phi(-x^{13}) - \phi(-x) \phi(-x^{39}).
Proved completely elementarily over any commutative ring R via 2-adic lattice bijections
and sign-reversing involutions on the binary quadratic forms u² + 39 v² and 3 r² + 13 s²
(zero sorry, zero custom axioms), reusing the shared ThetaBridges and LatticeCoefficients
machinery from LostNotebook.FortyIdentities.ModularEta19.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.FortyIdentities.ModularEta

/-! ### `LN_p236_id22` and `LN_p236_id23` (Berndt et al. Entry 3.19, Level 39) -/

section Level39_LN_p236_id22_id23

/-- Alternating sign weight `t20(u, v)` for `Q(13, 3, 2)`:
`+s20(u)*s20(v)` when `u ≡ ±1 (10), v ≡ ±3 (10)`, `-s20(u)*s20(v)` when `u ≡ ±3 (10), v ≡ ±1 (10)`. -/
def t20 (u v : ℤ) : ℤ :=
  if (u % 10 = 1 ∨ u % 10 = 9) ∧ (v % 10 = 3 ∨ v % 10 = 7) then s20 u * s20 v
  else if (u % 10 = 3 ∨ u % 10 = 7) ∧ (v % 10 = 1 ∨ v % 10 = 9) then -(s20 u * s20 v)
  else 0

lemma s20_mul_factorized {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h5 : (u * u + 39 * (v * v)) % 5 = 0) :
    s20 u * s20 v =
      if u % 5 = 0 then 0
      else (if (u - v) % 4 = 0 then (1 : ℤ) else -1) *
           (if (u - v) % 5 = 0 then (1 : ℤ) else -1) := by
  have h5' : ((u % 20) * (u % 20) + 39 * ((v % 20) * (v % 20))) % 5 = 0 := by
    have hu20 : u = 20 * (u / 20) + u % 20 := by omega
    have hv20 : v = 20 * (v / 20) + v % 20 := by omega
    have heq : (u * u + 39 * (v * v)) % 5 =
        ((u % 20) * (u % 20) + 39 * ((v % 20) * (v % 20))) % 5 := by
      conv_lhs => rw [hu20, hv20]
      ring_nf; omega
    omega
  have hsub4 : (u - v) % 4 = (u % 20 - v % 20) % 4 := by omega
  have hsub5 : (u - v) % 5 = (u % 20 - v % 20) % 5 := by omega
  have hu5 : u % 5 = (u % 20) % 5 := by omega
  rw [hsub4, hsub5, hu5]
  unfold s20
  have ha : u % 20 = 1 ∨ u % 20 = 3 ∨ u % 20 = 5 ∨ u % 20 = 7 ∨ u % 20 = 9 ∨
      u % 20 = 11 ∨ u % 20 = 13 ∨ u % 20 = 15 ∨ u % 20 = 17 ∨ u % 20 = 19 := by omega
  have hb : v % 20 = 1 ∨ v % 20 = 3 ∨ v % 20 = 5 ∨ v % 20 = 7 ∨ v % 20 = 9 ∨
      v % 20 = 11 ∨ v % 20 = 13 ∨ v % 20 = 15 ∨ v % 20 = 17 ∨ v % 20 = 19 := by omega
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;>
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb <;>
  rw [ha, hb] at h5' ⊢ <;>
  first | omega | decide

lemma t20_factorized {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h5 : (13 * (u * u) + 3 * (v * v)) % 5 = 0) :
    t20 u v =
      if u % 5 = 0 then 0
      else (if (u - v) % 4 = 0 then (-1 : ℤ) else 1) *
           (if (3 * u - v) % 5 = 0 then (1 : ℤ) else -1) := by
  have h5' : (13 * ((u % 20) * (u % 20)) + 3 * ((v % 20) * (v % 20))) % 5 = 0 := by
    have hu20 : u = 20 * (u / 20) + u % 20 := by omega
    have hv20 : v = 20 * (v / 20) + v % 20 := by omega
    have heq : (13 * (u * u) + 3 * (v * v)) % 5 =
        (13 * ((u % 20) * (u % 20)) + 3 * ((v % 20) * (v % 20))) % 5 := by
      conv_lhs => rw [hu20, hv20]
      ring_nf; omega
    omega
  have hu10 : u % 10 = (u % 20) % 10 := by omega
  have hv10 : v % 10 = (v % 20) % 10 := by omega
  have hsub4 : (u - v) % 4 = (u % 20 - v % 20) % 4 := by omega
  have hsub5 : (3 * u - v) % 5 = (3 * (u % 20) - v % 20) % 5 := by omega
  have hu5 : u % 5 = (u % 20) % 5 := by omega
  unfold t20 s20
  rw [hu10, hv10, hsub4, hsub5, hu5]
  have ha : u % 20 = 1 ∨ u % 20 = 3 ∨ u % 20 = 5 ∨ u % 20 = 7 ∨ u % 20 = 9 ∨
      u % 20 = 11 ∨ u % 20 = 13 ∨ u % 20 = 15 ∨ u % 20 = 17 ∨ u % 20 = 19 := by omega
  have hb : v % 20 = 1 ∨ v % 20 = 3 ∨ v % 20 = 5 ∨ v % 20 = 7 ∨ v % 20 = 9 ∨
      v % 20 = 11 ∨ v % 20 = 13 ∨ v % 20 = 15 ∨ v % 20 = 17 ∨ v % 20 = 19 := by omega
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;>
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb <;>
  rw [ha, hb] at h5' ⊢ <;>
  first | omega | decide

/-- Modular reduction helpers to avoid repeated `conv_lhs` expansions. -/
private lemma mod5_sq_add_39_sq (a b : ℤ) :
    (a * a + 39 * (b * b)) % 5 = ((a % 5) * (a % 5) + 39 * ((b % 5) * (b % 5))) % 5 := by
  set qa := a / 5; set ra := a % 5; set qb := b / 5; set rb := b % 5
  have ha : a = 5 * qa + ra := by omega
  have hb : b = 5 * qb + rb := by omega
  have hexp : a * a + 39 * (b * b) =
      ra * ra + 39 * (rb * rb) + 5 * (2 * qa * ra + 5 * qa * qa + 78 * qb * rb + 195 * qb * qb) := by
    rw [ha, hb]; ring
  omega

private lemma mod5_13_sq_add_3_sq (a b : ℤ) :
    (13 * (a * a) + 3 * (b * b)) % 5 = (13 * ((a % 5) * (a % 5)) + 3 * ((b % 5) * (b % 5))) % 5 := by
  set qa := a / 5; set ra := a % 5; set qb := b / 5; set rb := b % 5
  have ha : a = 5 * qa + ra := by omega
  have hb : b = 5 * qb + rb := by omega
  have hexp : 13 * (a * a) + 3 * (b * b) =
      13 * (ra * ra) + 3 * (rb * rb) + 5 * (26 * qa * ra + 65 * qa * qa + 6 * qb * rb + 15 * qb * qb) := by
    rw [ha, hb]; ring
  omega

private lemma mod16_sq_add_39_sq (a b : ℤ) :
    (a * a + 39 * (b * b)) % 16 = ((a % 8) * (a % 8) + 39 * ((b % 8) * (b % 8))) % 16 := by
  set qa := a / 8; set ra := a % 8; set qb := b / 8; set rb := b % 8
  have ha : a = 8 * qa + ra := by omega
  have hb : b = 8 * qb + rb := by omega
  have hexp : a * a + 39 * (b * b) =
      ra * ra + 39 * (rb * rb) + 16 * (qa * ra + 4 * qa * qa + 39 * qb * rb + 156 * qb * qb) := by
    rw [ha, hb]; ring
  omega

private lemma mod16_13_sq_add_3_sq (a b : ℤ) :
    (13 * (a * a) + 3 * (b * b)) % 16 = (13 * ((a % 8) * (a % 8)) + 3 * ((b % 8) * (b % 8))) % 16 := by
  set qa := a / 8; set ra := a % 8; set qb := b / 8; set rb := b % 8
  have ha : a = 8 * qa + ra := by omega
  have hb : b = 8 * qb + rb := by omega
  have hexp : 13 * (a * a) + 3 * (b * b) =
      13 * (ra * ra) + 3 * (rb * rb) + 16 * (13 * qa * ra + 52 * qa * qa + 3 * qb * rb + 12 * qb * qb) := by
    rw [ha, hb]; ring
  omega

private lemma mod16_3_sq_add_13_sq (a b : ℤ) :
    (3 * (a * a) + 13 * (b * b)) % 16 = (3 * ((a % 8) * (a % 8)) + 13 * ((b % 8) * (b % 8))) % 16 := by
  set qa := a / 8; set ra := a % 8; set qb := b / 8; set rb := b % 8
  have ha : a = 8 * qa + ra := by omega
  have hb : b = 8 * qb + rb := by omega
  have hexp : 3 * (a * a) + 13 * (b * b) =
      3 * (ra * ra) + 13 * (rb * rb) + 16 * (3 * qa * ra + 12 * qa * qa + 13 * qb * rb + 52 * qb * qb) := by
    rw [ha, hb]; ring
  omega

private lemma mod5_sub_or_add_of_sq_add_39_sq {a b : ℤ} (h5 : (a * a + 39 * (b * b)) % 5 = 0) :
    (a - b) % 5 = 0 ∨ (a + b) % 5 = 0 := by
  have heq := mod5_sq_add_39_sq a b
  have h1 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have h2 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at heq <;> omega

private lemma mod5_3sub_or_3add_of_13_sq_add_3_sq {a b : ℤ} (h5 : (13 * (a * a) + 3 * (b * b)) % 5 = 0) :
    (3 * a - b) % 5 = 0 ∨ (3 * a + b) % 5 = 0 := by
  have heq := mod5_13_sq_add_3_sq a b
  have h1 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have h2 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at heq <;> omega

/-- Universal 2-adic stripping lemma: if `k` is odd and `k * y ≡ 2^r (mod 2^(r+1))`,
then `y ≡ 2^r (mod 2^(r+1))`. -/
private lemma odd_mul_eq_mod_two_pow :
    ∀ (r : ℕ) {k y : ℤ}, k % 2 = 1 → (k * y) % (2 ^ (r + 1)) = 2 ^ r →
      y % (2 ^ (r + 1)) = 2 ^ r
  | 0, k, y, hk, h => by
      set qk := k / 2
      have hk' : k = 2 * qk + 1 := by omega
      have hky : k * y = 2 * (qk * y) + y := by rw [hk']; ring
      simp only [pow_zero] at h ⊢
      omega
  | r + 1, k, y, hk, h => by
      have hp : (2 : ℤ) ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := by ring
      have hp' : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by ring
      have hy2 : y % 2 = 0 := by
        set qk := k / 2
        have hk' : k = 2 * qk + 1 := by omega
        have hky : k * y = 2 * (qk * y) + y := by rw [hk']; ring
        have h2 : (k * y) % 2 = 0 := by
          rw [hp] at h
          have : 2 ∣ (2 * (2 : ℤ) ^ (r + 1)) := dvd_mul_right 2 _
          have hdiv := Int.emod_emod_of_dvd (k * y) this
          rw [h, hp'] at hdiv; omega
        omega
      set y' := y / 2
      have hy : y = 2 * y' := by omega
      have hsub : (k * y') % (2 ^ (r + 1)) = 2 ^ r := by
        rw [hp, hy] at h
        have hky : k * (2 * y') = 2 * (k * y') := by ring
        rw [hky, Int.mul_emod_mul_of_pos (a := 2) _ _ (by decide)] at h
        have h2 : 2 * (k * y' % 2 ^ (r + 1)) = 2 * 2 ^ r := h.trans hp'
        omega
      have ih := odd_mul_eq_mod_two_pow r hk hsub
      rw [hp, hy, Int.mul_emod_mul_of_pos (a := 2) _ _ (by decide), ih, hp']

/-- Universal 2-adic dichotomy: if `x + y ≡ 2 (mod 4)` and `x * y ≡ 2^(r+1) (mod 2^(r+2))`
with `r ≥ 1`, then one of `x, y` is `≡ 2^r (mod 2^(r+1))`. -/
private lemma two_pow_of_mul_mod {x y : ℤ} {r : ℕ} (hr : 1 ≤ r)
    (hsum : (x + y) % 4 = 2) (hprod : (x * y) % (2 ^ (r + 2)) = 2 ^ (r + 1)) :
    x % (2 ^ (r + 1)) = 2 ^ r ∨ y % (2 ^ (r + 1)) = 2 ^ r := by
  have h4div : (4 : ℤ) ∣ 2 ^ (r + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    refine ⟨2 ^ m, ?_⟩; ring
  have h4div2 : (4 : ℤ) ∣ 2 ^ (r + 2) := by
    obtain ⟨t, ht⟩ := h4div; refine ⟨2 * t, ?_⟩; rw [pow_succ, ht]; ring
  have hxy4 : (x * y) % 4 = 0 := by
    have := Int.emod_emod_of_dvd (x * y) h4div2
    rw [hprod] at this
    have : (2 : ℤ) ^ (r + 1) % 4 = 0 := Int.emod_eq_zero_of_dvd h4div
    omega
  have hev : x % 2 = 0 ∧ y % 2 = 0 := by
    by_contra hnot
    have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    set qx := x / 2; set qy := y / 2
    have hx' : x = 2 * qx + 1 := by omega
    have hy' : y = 2 * qy + 1 := by omega
    have hxy : x * y = 2 * (2 * qx * qy + qx + qy) + 1 := by rw [hx', hy']; ring
    omega
  have hp : (2 : ℤ) ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
  have hp' : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by ring
  by_cases hx4 : x % 4 = 2
  · right
    set k := x / 2
    have hx : x = 2 * k := by omega
    have hk : k % 2 = 1 := by omega
    have hky : (k * y) % (2 ^ (r + 1)) = 2 ^ r := by
      rw [hp, hx, mul_assoc, Int.mul_emod_mul_of_pos (a := 2) _ _ (by decide)] at hprod
      have h2 : 2 * (k * y % 2 ^ (r + 1)) = 2 * 2 ^ r := hprod.trans hp'
      omega
    exact odd_mul_eq_mod_two_pow r hk hky
  · left
    have hy4 : y % 4 = 2 := by omega
    set k := y / 2
    have hy : y = 2 * k := by omega
    have hk : k % 2 = 1 := by omega
    have hkx : (k * x) % (2 ^ (r + 1)) = 2 ^ r := by
      rw [hp, mul_comm x y, hy, mul_assoc, Int.mul_emod_mul_of_pos (a := 2) _ _ (by decide)] at hprod
      have h2 : 2 * (k * x % 2 ^ (r + 1)) = 2 * 2 ^ r := hprod.trans hp'
      omega
    exact odd_mul_eq_mod_two_pow r hk hkx

/-- Pointwise mod-40 indicator identity for `P(1, 39, 8)` when `n` is odd:
`s20(u)*s20(v) = [u ≡ v (40)] + [u ≡ -v (40)] - [3u + 13v ≡ 0 (40)] - [3u - 13v ≡ 0 (40)]`. -/
lemma s20_mul_eq_indicators_39_odd {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h40 : (u * u + 39 * (v * v)) % 40 = 0)
    (hodd : ((u * u + 39 * (v * v)) / 40) % 2 = 1) :
    s20 u * s20 v =
      (if (u - v) % 40 = 0 then (1 : ℤ) else 0) +
      (if (u + v) % 40 = 0 then (1 : ℤ) else 0) -
      (if (3 * u + 13 * v) % 40 = 0 then (1 : ℤ) else 0) -
      (if (3 * u - 13 * v) % 40 = 0 then (1 : ℤ) else 0) := by
  have h5 : (u * u + 39 * (v * v)) % 5 = 0 := by omega
  have h8 : (u - v) % 8 = 0 ∨ (u + v) % 8 = 0 := by
    have hmod16 : (u * u + 39 * (v * v)) % 16 = 8 := by omega
    have h16 := mod16_sq_add_39_sq u v
    have ha : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    have hb : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      rw [ha, hb] at h16 <;> omega
  have hu5 : (u - v) % 5 = 0 ∨ (u + v) % 5 = 0 := mod5_sub_or_add_of_sq_add_39_sq h5
  rw [s20_mul_factorized hu hv h5]
  by_cases h0 : u % 5 = 0
  · have hv0 : v % 5 = 0 := by omega
    rcases h8 with h8 | h8
    · have h1 : (u - v) % 40 = 0 := by omega
      have h2 : (u + v) % 40 ≠ 0 := by omega
      have h3 : (3 * u + 13 * v) % 40 = 0 := by omega
      have h4 : (3 * u - 13 * v) % 40 ≠ 0 := by omega
      simp [h0, h1, h2, h3, h4]
    · have h1 : (u - v) % 40 ≠ 0 := by omega
      have h2 : (u + v) % 40 = 0 := by omega
      have h3 : (3 * u + 13 * v) % 40 ≠ 0 := by omega
      have h4 : (3 * u - 13 * v) % 40 = 0 := by omega
      simp [h0, h1, h2, h3, h4]
  · rw [ite_eq_right h0]
    rcases h8 with h8 | h8 <;> rcases hu5 with h5a | h5b
    · have h4 : (u - v) % 4 = 0 := by omega
      have h1 : (u - v) % 40 = 0 := by omega
      have h2 : (u + v) % 40 ≠ 0 := by omega
      have h3 : (3 * u + 13 * v) % 40 ≠ 0 := by omega
      have h4' : (3 * u - 13 * v) % 40 ≠ 0 := by omega
      simp [h4, h5a, h1, h2, h3, h4']
    · have h4 : (u - v) % 4 = 0 := by omega
      have h5n : (u - v) % 5 ≠ 0 := by omega
      have h1 : (u - v) % 40 ≠ 0 := by omega
      have h2 : (u + v) % 40 ≠ 0 := by omega
      have h3 : (3 * u + 13 * v) % 40 = 0 := by omega
      have h4' : (3 * u - 13 * v) % 40 ≠ 0 := by omega
      simp [h4, h5n, h1, h2, h3, h4']
    · have h4 : (u - v) % 4 ≠ 0 := by omega
      have h1 : (u - v) % 40 ≠ 0 := by omega
      have h2 : (u + v) % 40 ≠ 0 := by omega
      have h3 : (3 * u + 13 * v) % 40 ≠ 0 := by omega
      have h4' : (3 * u - 13 * v) % 40 = 0 := by omega
      simp [h4, h5a, h1, h2, h3, h4']
    · have h4 : (u - v) % 4 ≠ 0 := by omega
      have h5n : (u - v) % 5 ≠ 0 := by omega
      have h1 : (u - v) % 40 ≠ 0 := by omega
      have h2 : (u + v) % 40 = 0 := by omega
      have h3 : (3 * u + 13 * v) % 40 ≠ 0 := by omega
      have h4' : (3 * u - 13 * v) % 40 ≠ 0 := by omega
      simp [h4, h5n, h1, h2, h3, h4']

private lemma mod8_of_13_sq_add_3_sq_mod16_eq_8 {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : (13 * (a * a) + 3 * (b * b)) % 16 = 8) :
    (3 * a - b) % 8 = 0 ∨ (3 * a + b) % 8 = 0 := by
  have h16 := mod16_13_sq_add_3_sq a b
  have hsub : (3 * a - b) % 8 = (3 * (a % 8) - b % 8) % 8 := by omega
  have hadd : (3 * a + b) % 8 = (3 * (a % 8) + b % 8) % 8 := by omega
  rw [hsub, hadd]
  have ha' : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hb' : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb' <;>
    rw [ha', hb'] at h16 ⊢ <;> omega

/-- Pointwise mod-40 indicator identity for `Q(13, 3, 2)` when `n` is odd:
`t20(u, v) = [3u - v ≡ 0 (40)] + [3u + v ≡ 0 (40)] - [u + 3v ≡ 0 (40)] - [u - 3v ≡ 0 (40)]`. -/
lemma t20_eq_indicators_39_odd {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h40 : (13 * (u * u) + 3 * (v * v)) % 40 = 0)
    (hodd : ((13 * (u * u) + 3 * (v * v)) / 40) % 2 = 1) :
    t20 u v =
      (if (3 * u - v) % 40 = 0 then (1 : ℤ) else 0) +
      (if (3 * u + v) % 40 = 0 then (1 : ℤ) else 0) -
      (if (u + 3 * v) % 40 = 0 then (1 : ℤ) else 0) -
      (if (u - 3 * v) % 40 = 0 then (1 : ℤ) else 0) := by
  have h5 : (13 * (u * u) + 3 * (v * v)) % 5 = 0 := by omega
  have h8 : (3 * u - v) % 8 = 0 ∨ (3 * u + v) % 8 = 0 :=
    mod8_of_13_sq_add_3_sq_mod16_eq_8 hu hv (by omega)
  have hu5 : (3 * u - v) % 5 = 0 ∨ (3 * u + v) % 5 = 0 := mod5_3sub_or_3add_of_13_sq_add_3_sq h5
  rw [t20_factorized hu hv h5]
  clear h40 hodd h5
  by_cases h0 : u % 5 = 0
  · have hv0 : v % 5 = 0 := by omega
    rcases h8 with h8 | h8
    · have h1 : (3 * u - v) % 40 = 0 := by omega
      have h2 : (3 * u + v) % 40 ≠ 0 := by omega
      have h3 : (u + 3 * v) % 40 ≠ 0 := by omega
      have h4 : (u - 3 * v) % 40 = 0 := by omega
      simp [h0, h1, h2, h3, h4]
    · have h1 : (3 * u - v) % 40 ≠ 0 := by omega
      have h2 : (3 * u + v) % 40 = 0 := by omega
      have h3 : (u + 3 * v) % 40 = 0 := by omega
      have h4 : (u - 3 * v) % 40 ≠ 0 := by omega
      simp [h0, h1, h2, h3, h4]
  · rw [ite_eq_right h0]
    rcases h8 with h8 | h8 <;> rcases hu5 with h5a | h5b
    · have h4 : (u - v) % 4 ≠ 0 := by omega
      have h1 : (3 * u - v) % 40 = 0 := by omega
      have h2 : (3 * u + v) % 40 ≠ 0 := by omega
      have h3 : (u + 3 * v) % 40 ≠ 0 := by omega
      have h4' : (u - 3 * v) % 40 ≠ 0 := by omega
      simp [h4, h5a, h1, h2, h3, h4']
    · have h4 : (u - v) % 4 ≠ 0 := by omega
      have h5n : (3 * u - v) % 5 ≠ 0 := by omega
      have h1 : (3 * u - v) % 40 ≠ 0 := by omega
      have h2 : (3 * u + v) % 40 ≠ 0 := by omega
      have h3 : (u + 3 * v) % 40 ≠ 0 := by omega
      have h4' : (u - 3 * v) % 40 = 0 := by omega
      simp [h4, h5n, h1, h2, h3, h4']
    · have h4 : (u - v) % 4 = 0 := by omega
      have h1 : (3 * u - v) % 40 ≠ 0 := by omega
      have h2 : (3 * u + v) % 40 ≠ 0 := by omega
      have h3 : (u + 3 * v) % 40 = 0 := by omega
      have h4' : (u - 3 * v) % 40 ≠ 0 := by omega
      simp [h4, h5a, h1, h2, h3, h4']
    · have h4 : (u - v) % 4 = 0 := by omega
      have h5n : (3 * u - v) % 5 ≠ 0 := by omega
      have h1 : (3 * u - v) % 40 ≠ 0 := by omega
      have h2 : (3 * u + v) % 40 = 0 := by omega
      have h3 : (u + 3 * v) % 40 ≠ 0 := by omega
      have h4' : (u - 3 * v) % 40 ≠ 0 := by omega
      simp [h4, h5n, h1, h2, h3, h4']

/-- Lattice sum `LP(n) = ∑_{u, v odd, u² + 39 v² = 40 n} s20(u) s20(v)`. -/
def LP39 (n : ℕ) : ℤ :=
  let B : ℤ := 40 * (n : ℤ) + 40
  ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ)
    then s20 p.1 * s20 p.2 else 0

/-- Lattice sum `LQ(n) = ∑_{u, v odd, 13 u² + 3 v² = 40 n} t20(u, v)`. -/
def LQ39 (n : ℕ) : ℤ :=
  let B : ℤ := 40 * (n : ℤ) + 40
  ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 13 * (p.1 * p.1) + 3 * (p.2 * p.2) = 40 * (n : ℤ)
    then t20 p.1 p.2 else 0

/-- Alternating lattice count `R39(n) = 2 ∑_{3r² + 13s² = n} (-1)^{r+s} - 2 ∑_{x² + 39y² = n} (-1)^{x+y}`. -/
def R39 (n : ℕ) : ℤ :=
  let B : ℤ := 40 * (n : ℤ) + 40
  (∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ) then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) -
  (∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ) then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0)

/-- Helper: if `ι` is an involution on `S` preserving `P` and negating `w`, then `∑_{p ∈ S, P p} w p = 0`. -/
private lemma sum_eq_zero_of_sign_reversing_bij {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] (w : α → ℤ) (ι : α → α)
    (hmem : ∀ p ∈ S, P p → ι p ∈ S ∧ P (ι p))
    (hinv : ∀ p ∈ S, P p → ι (ι p) = p)
    (hneg : ∀ p ∈ S, P p → w (ι p) = -w p) :
    (∑ p ∈ S, if P p then w p else 0) = 0 := by
  rw [← Finset.sum_filter]
  have heq : (∑ p ∈ S.filter P, w p) = ∑ p ∈ S.filter P, w (ι p) := by
    refine Finset.sum_nbij' ι ι ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact hmem p hp.1 hp.2
    · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact hmem p hp.1 hp.2
    · intro p hp; rw [Finset.mem_filter] at hp; exact hinv p hp.1 hp.2
    · intro p hp; rw [Finset.mem_filter] at hp; exact hinv p hp.1 hp.2
    · intro p hp; rw [Finset.mem_filter] at hp; rw [hinv p hp.1 hp.2]
  have hneg_sum : (∑ p ∈ S.filter P, w (ι p)) = -(∑ p ∈ S.filter P, w p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact hneg p hp.1 hp.2
  linarith

/-- Auxiliary odd-odd and opposite-parity counts for proving `R39(4m) = -R39(m)`. -/
private def O313 (n : ℕ) : ℤ :=
  let B : ℤ := 40 * (n : ℤ) + 40
  ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ) then 1 else 0

private def O139 (n : ℕ) : ℤ :=
  let B : ℤ := 40 * (n : ℤ) + 40
  ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ) then 1 else 0

private def E313 (n : ℕ) : ℤ :=
  let B : ℤ := 40 * (n : ℤ) + 40
  ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if (p.1 + p.2) % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ) then 1 else 0

private def E139 (n : ℕ) : ℤ :=
  let B : ℤ := 40 * (n : ℤ) + 40
  ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
    if (p.1 + p.2) % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ) then 1 else 0

private lemma sq_mod_4_of_odd {a : ℤ} (h : a % 2 = 1) : (a * a) % 4 = 1 := by
  have := dvd_4_sq_sub_one h; omega

private lemma sq_mod_8_of_odd {a : ℤ} (h : a % 2 = 1) : (a * a) % 8 = 1 := by
  set q := a / 2
  have ha : a = 2 * q + 1 := by omega
  have hfac : a * a = 4 * (q * (q + 1)) + 1 := by rw [ha]; ring
  obtain ⟨t, ht⟩ := (Int.even_mul_succ_self q).two_dvd
  rw [hfac, ht]; omega

private lemma sum_3_13_mod_2 (a b : ℤ) : (3 * (a * a) + 13 * (b * b)) % 2 = (a + b) % 2 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
  rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
  (ring_nf; omega)

private lemma sum_1_39_mod_2 (a b : ℤ) : (a * a + 39 * (b * b)) % 2 = (a + b) % 2 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
  rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
  (ring_nf; omega)

private lemma not_mod4_eq_two_of_3_13 (a b : ℤ) : (3 * (a * a) + 13 * (b * b)) % 4 ≠ 2 := by
  have hpar := sum_3_13_mod_2 a b
  by_cases ha : a % 2 = 1
  · by_cases hb : b % 2 = 1
    · have s1 := sq_mod_4_of_odd ha; have s2 := sq_mod_4_of_odd hb; omega
    · omega
  · by_cases hb : b % 2 = 1
    · omega
    · set qa := a / 2; set qb := b / 2
      have ha' : a = 2 * qa := by omega
      have hb' : b = 2 * qb := by omega
      have h4 : 3 * (a * a) + 13 * (b * b) = 4 * (3 * (qa * qa) + 13 * (qb * qb)) := by
        rw [ha', hb']; ring
      omega

private lemma not_mod4_eq_two_of_1_39 (a b : ℤ) : (a * a + 39 * (b * b)) % 4 ≠ 2 := by
  have hpar := sum_1_39_mod_2 a b
  by_cases ha : a % 2 = 1
  · by_cases hb : b % 2 = 1
    · have s1 := sq_mod_4_of_odd ha; have s2 := sq_mod_4_of_odd hb; omega
    · omega
  · by_cases hb : b % 2 = 1
    · omega
    · set qa := a / 2; set qb := b / 2
      have ha' : a = 2 * qa := by omega
      have hb' : b = 2 * qb := by omega
      have h4 : a * a + 39 * (b * b) = 4 * (qa * qa + 39 * (qb * qb)) := by
        rw [ha', hb']; ring
      omega

/-- For `n ≡ 2 (mod 4)`, `R39 n = 0`. -/
private lemma R39_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) : R39 n = 0 := by
  unfold R39
  have h1 : ∀ p : ℤ × ℤ, 3 * (p.1 * p.1) + 13 * (p.2 * p.2) ≠ (n : ℤ) := by
    intro p hsq; have := not_mod4_eq_two_of_3_13 p.1 p.2; omega
  have h2 : ∀ p : ℤ × ℤ, p.1 * p.1 + 39 * (p.2 * p.2) ≠ (n : ℤ) := by
    intro p hsq; have := not_mod4_eq_two_of_1_39 p.1 p.2; omega
  simp [h1, h2]

/-- For `n ≡ 8 (mod 16)`, `O313 n = O139 n` via `(r, s) ↦ ((3r ± 13s)/4, ±(r ∓ s)/4)`. -/
private lemma O313_eq_O139_of_mod_16_eq_8 {n : ℕ} (hn : n % 16 = 8) :
    O313 n = O139 n := by
  unfold O313 O139
  set B : ℤ := 40 * (n : ℤ) + 40
  have hB0 : 0 ≤ B := by simp only [B]; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun p ↦ if (p.1 - p.2) % 4 = 0 then ((3 * p.1 + 13 * p.2) / 4, (p.1 - p.2) / 4)
             else ((3 * p.1 - 13 * p.2) / 4, -(p.1 + p.2) / 4))
    (fun q ↦ if (q.1 + q.2) % 4 = 0 then ((q.1 + 13 * q.2) / 4, (q.1 - 3 * q.2) / 4)
             else ((q.1 - 13 * q.2) / 4, -(q.1 + 3 * q.2) / 4)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a - b) % 4 = 0 →
        3 * (a * a) + 13 * (b * b) = (n : ℤ) →
        ((3 * a + 13 * b) / 4) % 2 = 1 ∧ ((a - b) / 4) % 2 = 1 ∧
        ((3 * a + 13 * b) / 4) * ((3 * a + 13 * b) / 4) +
          39 * (((a - b) / 4) * ((a - b) / 4)) = (n : ℤ) := by
      intro a b ha hb h4 hsq'
      set x := (3 * a + 13 * b) / 4
      set y := (a - b) / 4
      have hx : 4 * x = 3 * a + 13 * b := Int.mul_ediv_cancel' (by omega)
      have hy : 4 * y = a - b := Int.mul_ediv_cancel' (by omega)
      have hnsq : x * x + 39 * (y * y) = (n : ℤ) := by
        have h16 : 16 * (x * x + 39 * (y * y)) = 16 * (3 * (a * a) + 13 * (b * b)) := by
          calc 16 * (x * x + 39 * (y * y))
              = (4 * x) * (4 * x) + 39 * ((4 * y) * (4 * y)) := by ring
            _ = (3 * a + 13 * b) * (3 * a + 13 * b) + 39 * ((a - b) * (a - b)) := by rw [hx, hy]
            _ = 16 * (3 * (a * a) + 13 * (b * b)) := by ring
        omega
      have hodd1 : x % 2 = 1 := by
        by_contra hnot
        set u := x / 2; set v := y / 2
        have hx' : x = 2 * u := by omega
        have hy' : y = 2 * v := by omega
        have h4div : 4 * (u * u + 39 * (v * v)) = (n : ℤ) := by rw [← hnsq, hx', hy']; ring
        have := not_mod4_eq_two_of_1_39 u v
        omega
      exact ⟨hodd1, by omega, hnsq⟩
    by_cases h4 : (p.1 - p.2) % 4 = 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 h4 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h4]
      have h4' : (p.1 - -p.2) % 4 = 0 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h4' (by linarith)
      have he1 : 3 * p.1 + 13 * (-p.2) = 3 * p.1 - 13 * p.2 := by ring
      have he2 : p.1 - -p.2 = p.1 + p.2 := by ring
      rw [he1] at h1' hsq'; rw [he2] at h2' hsq'
      have hneg : -(p.1 + p.2) / 4 = -((p.1 + p.2) / 4) := by omega
      rw [hneg]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + b) % 4 = 0 →
        a * a + 39 * (b * b) = (n : ℤ) →
        ((a + 13 * b) / 4) % 2 = 1 ∧ ((a - 3 * b) / 4) % 2 = 1 ∧
        3 * (((a + 13 * b) / 4) * ((a + 13 * b) / 4)) +
          13 * (((a - 3 * b) / 4) * ((a - 3 * b) / 4)) = (n : ℤ) := by
      intro a b ha hb h4 hsq'
      set r := (a + 13 * b) / 4
      set s := (a - 3 * b) / 4
      have hr : 4 * r = a + 13 * b := Int.mul_ediv_cancel' (by omega)
      have hs : 4 * s = a - 3 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : 3 * (r * r) + 13 * (s * s) = (n : ℤ) := by
        have h16 : 16 * (3 * (r * r) + 13 * (s * s)) = 16 * (a * a + 39 * (b * b)) := by
          calc 16 * (3 * (r * r) + 13 * (s * s))
              = 3 * ((4 * r) * (4 * r)) + 13 * ((4 * s) * (4 * s)) := by ring
            _ = 3 * ((a + 13 * b) * (a + 13 * b)) + 13 * ((a - 3 * b) * (a - 3 * b)) := by rw [hr, hs]
            _ = 16 * (a * a + 39 * (b * b)) := by ring
        omega
      have hodd1 : r % 2 = 1 := by
        by_contra hnot
        set u := r / 2; set v := s / 2
        have hr' : r = 2 * u := by omega
        have hs' : s = 2 * v := by omega
        have h4div : 4 * (3 * (u * u) + 13 * (v * v)) = (n : ℤ) := by rw [← hnsq, hr', hs']; ring
        have := not_mod4_eq_two_of_3_13 u v
        omega
      exact ⟨hodd1, by omega, hnsq⟩
    by_cases h4 : (q.1 + q.2) % 4 = 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 q.2 h1 h2 h4 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h4]
      have h4' : (q.1 + -q.2) % 4 = 0 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 (-q.2) h1 (by omega) h4' (by linarith)
      have he1 : q.1 + 13 * (-q.2) = q.1 - 13 * q.2 := by ring
      have he2 : q.1 - 3 * (-q.2) = q.1 + 3 * q.2 := by ring
      rw [he1] at h1' hsq'; rw [he2] at h2' hsq'
      have hneg : -(q.1 + 3 * q.2) / 4 = -((q.1 + 3 * q.2) / 4) := by omega
      rw [hneg]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    by_cases h4 : (p.1 - p.2) % 4 = 0
    · rw [ite_eq_left h4]
      set x := (3 * p.1 + 13 * p.2) / 4; set y := (p.1 - p.2) / 4
      have hx : 4 * x = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 4 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (x + y) % 4 = 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      have h8ne : (p.1 + p.2) % 8 ≠ 0 := by
        have h16 := mod16_3_sq_add_13_sq p.1 p.2
        have hadd : (p.1 + p.2) % 8 = (p.1 % 8 + p.2 % 8) % 8 := by omega
        rw [hadd]
        have ha' : p.1 % 8 = 1 ∨ p.1 % 8 = 3 ∨ p.1 % 8 = 5 ∨ p.1 % 8 = 7 := by omega
        have hb' : p.2 % 8 = 1 ∨ p.2 % 8 = 3 ∨ p.2 % 8 = 5 ∨ p.2 % 8 = 7 := by omega
        rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb' <;>
          rw [ha', hb'] at h16 ⊢ <;> omega
      set x := (3 * p.1 - 13 * p.2) / 4; set y := -(p.1 + p.2) / 4
      have hx : 4 * x = 3 * p.1 - 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 4 * y = -(p.1 + p.2) := Int.mul_ediv_cancel' (by omega)
      have h4' : (x + y) % 4 ≠ 0 := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨h1, h2, hsq⟩
    by_cases h4 : (q.1 + q.2) % 4 = 0
    · rw [ite_eq_left h4]
      set r := (q.1 + 13 * q.2) / 4; set s := (q.1 - 3 * q.2) / 4
      have hr : 4 * r = q.1 + 13 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 4 * s = q.1 - 3 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (r - s) % 4 = 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      have h8eq : (q.1 - q.2) % 8 = 0 := by
        have h16 := mod16_sq_add_39_sq q.1 q.2
        have hsub : (q.1 - q.2) % 8 = (q.1 % 8 - q.2 % 8) % 8 := by omega
        have hadd4 : (q.1 + q.2) % 4 = (q.1 % 8 + q.2 % 8) % 4 := by omega
        rw [hsub]; rw [hadd4] at h4
        have ha' : q.1 % 8 = 1 ∨ q.1 % 8 = 3 ∨ q.1 % 8 = 5 ∨ q.1 % 8 = 7 := by omega
        have hb' : q.2 % 8 = 1 ∨ q.2 % 8 = 3 ∨ q.2 % 8 = 5 ∨ q.2 % 8 = 7 := by omega
        rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb' <;>
          rw [ha', hb'] at h16 h4 ⊢ <;> omega
      set r := (q.1 - 13 * q.2) / 4; set s := -(q.1 + 3 * q.2) / 4
      have hr : 4 * r = q.1 - 13 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 4 * s = -(q.1 + 3 * q.2) := Int.mul_ediv_cancel' (by omega)
      have h4' : (r - s) % 4 ≠ 0 := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro _ _; rfl

/-- Helper Part 2 for `O313 (16 * k)`: `(r ± s) % 16 = 8` bijects 1-to-1 with `O139 (4 * k)`. -/
private lemma O313_sixteen_mul_mod16_eq_8 (k : ℕ) :
    let B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
    (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
      if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
          ((p.1 - p.2) % 16 = 8 ∨ (p.1 + p.2) % 16 = 8) then (1 : ℤ) else 0) =
    O139 (4 * k) := by
  intro B16
  unfold O139
  set B4 : ℤ := 40 * ((4 * k : ℕ) : ℤ) + 40
  have hB16 : 0 ≤ B16 := by simp only [B16]; omega
  have hB4 : 0 ≤ B4 := by simp only [B4]; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun p ↦ if (p.1 - p.2) % 16 = 8 then ((3 * p.1 + 13 * p.2) / 8, (p.1 - p.2) / 8)
             else ((3 * p.1 - 13 * p.2) / 8, -(p.1 + p.2) / 8))
    (fun q ↦ if (q.1 - q.2) % 4 = 0 then ((q.1 + 13 * q.2) / 2, (q.1 - 3 * q.2) / 2)
             else ((q.1 - 13 * q.2) / 2, -(q.1 + 3 * q.2) / 2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq, h8⟩
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a - b) % 16 = 8 →
        3 * (a * a) + 13 * (b * b) = ((16 * k : ℕ) : ℤ) →
        ((3 * a + 13 * b) / 8) % 2 = 1 ∧ ((a - b) / 8) % 2 = 1 ∧
        ((3 * a + 13 * b) / 8) * ((3 * a + 13 * b) / 8) +
          39 * (((a - b) / 8) * ((a - b) / 8)) = ((4 * k : ℕ) : ℤ) := by
      intro a b ha hb h8' hsq'
      set x := (3 * a + 13 * b) / 8; set y := (a - b) / 8
      have hx : 8 * x = 3 * a + 13 * b := Int.mul_ediv_cancel' (by omega)
      have hy : 8 * y = a - b := Int.mul_ediv_cancel' (by omega)
      have hnsq : x * x + 39 * (y * y) = ((4 * k : ℕ) : ℤ) := by
        have h64 : 64 * (x * x + 39 * (y * y)) = 16 * (3 * (a * a) + 13 * (b * b)) := by
          calc 64 * (x * x + 39 * (y * y))
              = (8 * x) * (8 * x) + 39 * ((8 * y) * (8 * y)) := by ring
            _ = (3 * a + 13 * b) * (3 * a + 13 * b) + 39 * ((a - b) * (a - b)) := by rw [hx, hy]
            _ = 16 * (3 * (a * a) + 13 * (b * b)) := by ring
        push_cast at hsq' ⊢; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases hm : (p.1 - p.2) % 16 = 8
    · rw [ite_eq_left hm]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 hm hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right hm]
      have hm' : (p.1 - -p.2) % 16 = 8 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) hm' (by linarith)
      have he1 : 3 * p.1 + 13 * (-p.2) = 3 * p.1 - 13 * p.2 := by ring
      have he2 : p.1 - -p.2 = p.1 + p.2 := by ring
      rw [he1] at h1' hsq'; rw [he2] at h2' hsq'
      have hneg : -(p.1 + p.2) / 8 = -((p.1 + p.2) / 8) := by omega
      rw [hneg]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a - b) % 4 = 0 →
        a * a + 39 * (b * b) = ((4 * k : ℕ) : ℤ) →
        ((a + 13 * b) / 2) % 2 = 1 ∧ ((a - 3 * b) / 2) % 2 = 1 ∧
        3 * (((a + 13 * b) / 2) * ((a + 13 * b) / 2)) +
          13 * (((a - 3 * b) / 2) * ((a - 3 * b) / 2)) = ((16 * k : ℕ) : ℤ) ∧
        ((a + 13 * b) / 2 - (a - 3 * b) / 2) % 16 = 8 := by
      intro a b ha hb h4 hsq'
      set r := (a + 13 * b) / 2; set s := (a - 3 * b) / 2
      have hr : 2 * r = a + 13 * b := Int.mul_ediv_cancel' (by omega)
      have hs : 2 * s = a - 3 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : 3 * (r * r) + 13 * (s * s) = ((16 * k : ℕ) : ℤ) := by
        have h4m : 4 * (3 * (r * r) + 13 * (s * s)) = 16 * (a * a + 39 * (b * b)) := by
          calc 4 * (3 * (r * r) + 13 * (s * s))
              = 3 * ((2 * r) * (2 * r)) + 13 * ((2 * s) * (2 * s)) := by ring
            _ = 3 * ((a + 13 * b) * (a + 13 * b)) + 13 * ((a - 3 * b) * (a - 3 * b)) := by rw [hr, hs]
            _ = 16 * (a * a + 39 * (b * b)) := by ring
        push_cast at hsq' ⊢; omega
      exact ⟨by omega, by omega, hnsq, by omega⟩
    by_cases h4 : (q.1 - q.2) % 4 = 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq', h8'⟩ := hchk q.1 q.2 h1 h2 h4 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', h2', hsq', Or.inl h8'⟩
    · rw [ite_eq_right h4]
      have h4' : (q.1 - -q.2) % 4 = 0 := by omega
      obtain ⟨h1', h2', hsq', h8'⟩ := hchk q.1 (-q.2) h1 (by omega) h4' (by linarith)
      have he1 : q.1 + 13 * (-q.2) = q.1 - 13 * q.2 := by ring
      have he2 : q.1 - 3 * (-q.2) = q.1 + 3 * q.2 := by ring
      rw [he1] at h1' hsq' h8'; rw [he2] at h2' hsq' h8'
      have hneg : -(q.1 + 3 * q.2) / 2 = -((q.1 + 3 * q.2) / 2) := by omega
      rw [hneg]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', by omega, by linarith, Or.inr (by omega)⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, _, h8⟩
    by_cases hm : (p.1 - p.2) % 16 = 8
    · rw [ite_eq_left hm]
      set x := (3 * p.1 + 13 * p.2) / 8; set y := (p.1 - p.2) / 8
      have hx : 8 * x = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 8 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (x - y) % 4 = 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right hm]
      set x := (3 * p.1 - 13 * p.2) / 8; set y := -(p.1 + p.2) / 8
      have hx : 8 * x = 3 * p.1 - 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 8 * y = -(p.1 + p.2) := Int.mul_ediv_cancel' (by omega)
      have h4' : (x - y) % 4 ≠ 0 := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨h1, h2, _⟩
    by_cases h4 : (q.1 - q.2) % 4 = 0
    · rw [ite_eq_left h4]
      set r := (q.1 + 13 * q.2) / 2; set s := (q.1 - 3 * q.2) / 2
      have hr : 2 * r = q.1 + 13 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 2 * s = q.1 - 3 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hm' : (r - s) % 16 = 8 := by omega
      rw [ite_eq_left hm']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      set r := (q.1 - 13 * q.2) / 2; set s := -(q.1 + 3 * q.2) / 2
      have hr : 2 * r = q.1 - 13 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 2 * s = -(q.1 + 3 * q.2) := Int.mul_ediv_cancel' (by omega)
      have hm' : (r - s) % 16 ≠ 8 := by omega
      rw [ite_eq_right hm']
      ext <;> dsimp <;> omega
  · intro _ _; rfl

/-- Helper Part 1 for `O313 (16 * k)`: `(r ± s) % 16 = 0` bijects 2-to-1 with `E139 k`. -/
private lemma O313_sixteen_mul_div16 (k : ℕ) :
    let B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
    (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
      if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
          ((p.1 - p.2) % 16 = 0 ∨ (p.1 + p.2) % 16 = 0) then (1 : ℤ) else 0) =
    2 * E139 k := by
  intro B16
  unfold E139
  set B1 : ℤ := 40 * (k : ℤ) + 40
  have hB16 : 0 ≤ B16 := by simp only [B16]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  have hdisj : (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            ((p.1 - p.2) % 16 = 0 ∨ (p.1 + p.2) % 16 = 0) then (1 : ℤ) else 0) =
      (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 - p.2) % 16 = 0 then (1 : ℤ) else 0) +
      (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 + p.2) % 16 = 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
        3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ)
    · by_cases hm : (p.1 - p.2) % 16 = 0
      · have hp' : (p.1 + p.2) % 16 ≠ 0 := by omega
        rw [ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, Or.inl hm⟩,
          ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, hm⟩,
          ite_eq_right (fun h ↦ hp' h.2.2.2), add_zero]
      · by_cases hp' : (p.1 + p.2) % 16 = 0
        · rw [ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, Or.inr hp'⟩,
            ite_eq_right (fun h ↦ hm h.2.2.2),
            ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, hp'⟩, zero_add]
        · rw [ite_eq_right (fun h ↦ h.2.2.2.elim hm hp'),
            ite_eq_right (fun h ↦ hm h.2.2.2),
            ite_eq_right (fun h ↦ hp' h.2.2.2), add_zero]
    · have hn : ∀ Q : Prop, ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
          3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧ Q) :=
        fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right (hn _), ite_eq_right (hn _), ite_eq_right (hn _), add_zero]
  have hflip : (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 + p.2) % 16 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 - p.2) % 16 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    · intro p hp; refine ⟨(p.1, -p.2), ?_, by simp⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm16 : (p.1 - -p.2) % 16 = 0 ↔ (p.1 + p.2) % 16 = 0 := by omega
      simp only [hm2, hm16, neg_mul_neg]
  rw [hdisj, hflip, ← two_mul]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p ↦ ((3 * p.1 + 13 * p.2) / 16, (p.1 - p.2) / 16))
    (fun q ↦ (q.1 + 13 * q.2, q.1 - 3 * q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq, h16⟩
    set x := (3 * p.1 + 13 * p.2) / 16; set y := (p.1 - p.2) / 16
    have hx : 16 * x = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
    have hy : 16 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
    have hqsq : x * x + 39 * (y * y) = (k : ℤ) := by
      have h256 : 256 * (x * x + 39 * (y * y)) = 16 * (3 * (p.1 * p.1) + 13 * (p.2 * p.2)) := by
        calc 256 * (x * x + 39 * (y * y))
            = (16 * x) * (16 * x) + 39 * ((16 * y) * (16 * y)) := by ring
          _ = (3 * p.1 + 13 * p.2) * (3 * p.1 + 13 * p.2) + 39 * ((p.1 - p.2) * (p.1 - p.2)) := by
              rw [hx, hy]
          _ = 16 * (3 * (p.1 * p.1) + 13 * (p.2 * p.2)) := by ring
      push_cast at hsq; omega
    exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
      mem_Icc_of_sq_le hB1 (by nlinarith)⟩, by omega, hqsq⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨hodd, hsq⟩
    have hpsq : 3 * ((q.1 + 13 * q.2) * (q.1 + 13 * q.2)) +
        13 * ((q.1 - 3 * q.2) * (q.1 - 3 * q.2)) = ((16 * k : ℕ) : ℤ) := by
      push_cast; nlinarith
    exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
      mem_Icc_of_sq_le hB16 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨_, _, _, h16⟩
    set x := (3 * p.1 + 13 * p.2) / 16; set y := (p.1 - p.2) / 16
    have hx : 16 * x = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
    have hy : 16 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
    ext <;> dsimp <;> omega
  · intro q _
    ext <;> dsimp <;> omega
  · intro _ _; rfl

/-- Exact odd-odd identity at `16 k`: `O313 (16 * k) = O139 (4 * k) + 2 * E139 k`. -/
private lemma O313_sixteen_mul (k : ℕ) : O313 (16 * k) = O139 (4 * k) + 2 * E139 k := by
  unfold O313
  set B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
  have hmod8 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 →
      3 * (a * a) + 13 * (b * b) = ((16 * k : ℕ) : ℤ) →
      (a - b) % 8 = 0 ∨ (a + b) % 8 = 0 := by
    intro a b ha hb hsq
    have h16 : (3 * (a * a) + 13 * (b * b)) % 16 = 0 := by push_cast at hsq; omega
    have hmod := mod16_3_sq_add_13_sq a b
    have h1 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have h2 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hmod <;> omega
  rw [← O313_sixteen_mul_mod16_eq_8 k, ← O313_sixteen_mul_div16 k, add_comm]
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
      3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ)
  · have h8 := hmod8 p.1 p.2 hp.1 hp.2.1 hp.2.2
    by_cases h16 : (p.1 - p.2) % 16 = 0 ∨ (p.1 + p.2) % 16 = 0
    · have hnot : ¬ ((p.1 - p.2) % 16 = 8 ∨ (p.1 + p.2) % 16 = 8) := by omega
      rw [ite_eq_left hp, ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, h16⟩,
        ite_eq_right (fun h ↦ hnot h.2.2.2), add_zero]
    · have h16' : (p.1 - p.2) % 16 = 8 ∨ (p.1 + p.2) % 16 = 8 := by omega
      rw [ite_eq_left hp, ite_eq_right (fun h ↦ h16 h.2.2.2),
        ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, h16'⟩, zero_add]
  · have hn : ∀ Q : Prop, ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
        3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧ Q) :=
      fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right hp, ite_eq_right (hn _), ite_eq_right (hn _), add_zero]

/-- Helper Part 2 for `O139 (16 * k)`: `(x ± 3y) % 16 = 8` bijects 1-to-1 with `O313 (4 * k)`. -/
private lemma O139_sixteen_mul_mod16_eq_8 (k : ℕ) :
    let B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
    (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
      if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
          ((p.1 - 3 * p.2) % 16 = 8 ∨ (p.1 + 3 * p.2) % 16 = 8) then (1 : ℤ) else 0) =
    O313 (4 * k) := by
  intro B16
  unfold O313
  set B4 : ℤ := 40 * ((4 * k : ℕ) : ℤ) + 40
  have hB16 : 0 ≤ B16 := by simp only [B16]; omega
  have hB4 : 0 ≤ B4 := by simp only [B4]; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun p ↦ if (p.1 - 3 * p.2) % 16 = 8 then ((p.1 + 13 * p.2) / 8, (p.1 - 3 * p.2) / 8)
             else ((p.1 - 13 * p.2) / 8, -(p.1 + 3 * p.2) / 8))
    (fun q ↦ if (q.1 + q.2) % 4 = 0 then ((3 * q.1 + 13 * q.2) / 2, (q.1 - q.2) / 2)
             else ((3 * q.1 - 13 * q.2) / 2, -(q.1 + q.2) / 2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq, h8⟩
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a - 3 * b) % 16 = 8 →
        a * a + 39 * (b * b) = ((16 * k : ℕ) : ℤ) →
        ((a + 13 * b) / 8) % 2 = 1 ∧ ((a - 3 * b) / 8) % 2 = 1 ∧
        3 * (((a + 13 * b) / 8) * ((a + 13 * b) / 8)) +
          13 * (((a - 3 * b) / 8) * ((a - 3 * b) / 8)) = ((4 * k : ℕ) : ℤ) := by
      intro a b ha hb h8' hsq'
      set r := (a + 13 * b) / 8; set s := (a - 3 * b) / 8
      have hr : 8 * r = a + 13 * b := Int.mul_ediv_cancel' (by omega)
      have hs : 8 * s = a - 3 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : 3 * (r * r) + 13 * (s * s) = ((4 * k : ℕ) : ℤ) := by
        have h64 : 64 * (3 * (r * r) + 13 * (s * s)) = 16 * (a * a + 39 * (b * b)) := by
          calc 64 * (3 * (r * r) + 13 * (s * s))
              = 3 * ((8 * r) * (8 * r)) + 13 * ((8 * s) * (8 * s)) := by ring
            _ = 3 * ((a + 13 * b) * (a + 13 * b)) + 13 * ((a - 3 * b) * (a - 3 * b)) := by rw [hr, hs]
            _ = 16 * (a * a + 39 * (b * b)) := by ring
        push_cast at hsq' ⊢; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases hm : (p.1 - 3 * p.2) % 16 = 8
    · rw [ite_eq_left hm]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 hm hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right hm]
      have hm' : (p.1 - 3 * (-p.2)) % 16 = 8 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) hm' (by linarith)
      have he1 : p.1 + 13 * (-p.2) = p.1 - 13 * p.2 := by ring
      have he2 : p.1 - 3 * (-p.2) = p.1 + 3 * p.2 := by ring
      rw [he1] at h1' hsq'; rw [he2] at h2' hsq'
      have hneg : -(p.1 + 3 * p.2) / 8 = -((p.1 + 3 * p.2) / 8) := by omega
      rw [hneg]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + b) % 4 = 0 →
        3 * (a * a) + 13 * (b * b) = ((4 * k : ℕ) : ℤ) →
        ((3 * a + 13 * b) / 2) % 2 = 1 ∧ ((a - b) / 2) % 2 = 1 ∧
        ((3 * a + 13 * b) / 2) * ((3 * a + 13 * b) / 2) +
          39 * (((a - b) / 2) * ((a - b) / 2)) = ((16 * k : ℕ) : ℤ) ∧
        ((3 * a + 13 * b) / 2 - 3 * ((a - b) / 2)) % 16 = 8 := by
      intro a b ha hb h4 hsq'
      set x := (3 * a + 13 * b) / 2; set y := (a - b) / 2
      have hx : 2 * x = 3 * a + 13 * b := Int.mul_ediv_cancel' (by omega)
      have hy : 2 * y = a - b := Int.mul_ediv_cancel' (by omega)
      have hnsq : x * x + 39 * (y * y) = ((16 * k : ℕ) : ℤ) := by
        have h4m : 4 * (x * x + 39 * (y * y)) = 16 * (3 * (a * a) + 13 * (b * b)) := by
          calc 4 * (x * x + 39 * (y * y))
              = (2 * x) * (2 * x) + 39 * ((2 * y) * (2 * y)) := by ring
            _ = (3 * a + 13 * b) * (3 * a + 13 * b) + 39 * ((a - b) * (a - b)) := by rw [hx, hy]
            _ = 16 * (3 * (a * a) + 13 * (b * b)) := by ring
        push_cast at hsq' ⊢; omega
      exact ⟨by omega, by omega, hnsq, by omega⟩
    by_cases h4 : (q.1 + q.2) % 4 = 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq', h8'⟩ := hchk q.1 q.2 h1 h2 h4 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', h2', hsq', Or.inl h8'⟩
    · rw [ite_eq_right h4]
      have h4' : (q.1 + -q.2) % 4 = 0 := by omega
      obtain ⟨h1', h2', hsq', h8'⟩ := hchk q.1 (-q.2) h1 (by omega) h4' (by linarith)
      have he1 : 3 * q.1 + 13 * (-q.2) = 3 * q.1 - 13 * q.2 := by ring
      have he2 : q.1 - -q.2 = q.1 + q.2 := by ring
      rw [he1] at h1' hsq' h8'; rw [he2] at h2' hsq' h8'
      have hneg : -(q.1 + q.2) / 2 = -((q.1 + q.2) / 2) := by omega
      rw [hneg]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', by omega, by linarith, Or.inr (by omega)⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, _, h8⟩
    by_cases hm : (p.1 - 3 * p.2) % 16 = 8
    · rw [ite_eq_left hm]
      set r := (p.1 + 13 * p.2) / 8; set s := (p.1 - 3 * p.2) / 8
      have hr : 8 * r = p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 8 * s = p.1 - 3 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (r + s) % 4 = 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right hm]
      set r := (p.1 - 13 * p.2) / 8; set s := -(p.1 + 3 * p.2) / 8
      have hr : 8 * r = p.1 - 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 8 * s = -(p.1 + 3 * p.2) := Int.mul_ediv_cancel' (by omega)
      have h4' : (r + s) % 4 ≠ 0 := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨h1, h2, _⟩
    by_cases h4 : (q.1 + q.2) % 4 = 0
    · rw [ite_eq_left h4]
      set x := (3 * q.1 + 13 * q.2) / 2; set y := (q.1 - q.2) / 2
      have hx : 2 * x = 3 * q.1 + 13 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 2 * y = q.1 - q.2 := Int.mul_ediv_cancel' (by omega)
      have hm' : (x - 3 * y) % 16 = 8 := by omega
      rw [ite_eq_left hm']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      set x := (3 * q.1 - 13 * q.2) / 2; set y := -(q.1 + q.2) / 2
      have hx : 2 * x = 3 * q.1 - 13 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 2 * y = -(q.1 + q.2) := Int.mul_ediv_cancel' (by omega)
      have hm' : (x - 3 * y) % 16 ≠ 8 := by omega
      rw [ite_eq_right hm']
      ext <;> dsimp <;> omega
  · intro _ _; rfl

/-- Helper Part 1 for `O139 (16 * k)`: `(x ± 3y) % 16 = 0` bijects 2-to-1 with `E313 k`. -/
private lemma O139_sixteen_mul_div16 (k : ℕ) :
    let B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
    (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
      if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
          ((p.1 - 3 * p.2) % 16 = 0 ∨ (p.1 + 3 * p.2) % 16 = 0) then (1 : ℤ) else 0) =
    2 * E313 k := by
  intro B16
  unfold E313
  set B1 : ℤ := 40 * (k : ℤ) + 40
  have hB16 : 0 ≤ B16 := by simp only [B16]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  have hdisj : (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            ((p.1 - 3 * p.2) % 16 = 0 ∨ (p.1 + 3 * p.2) % 16 = 0) then (1 : ℤ) else 0) =
      (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 - 3 * p.2) % 16 = 0 then (1 : ℤ) else 0) +
      (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 + 3 * p.2) % 16 = 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
        p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ)
    · by_cases hm : (p.1 - 3 * p.2) % 16 = 0
      · have hp' : (p.1 + 3 * p.2) % 16 ≠ 0 := by omega
        rw [ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, Or.inl hm⟩,
          ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, hm⟩,
          ite_eq_right (fun h ↦ hp' h.2.2.2), add_zero]
      · by_cases hp' : (p.1 + 3 * p.2) % 16 = 0
        · rw [ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, Or.inr hp'⟩,
            ite_eq_right (fun h ↦ hm h.2.2.2),
            ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, hp'⟩, zero_add]
        · rw [ite_eq_right (fun h ↦ h.2.2.2.elim hm hp'),
            ite_eq_right (fun h ↦ hm h.2.2.2),
            ite_eq_right (fun h ↦ hp' h.2.2.2), add_zero]
    · have hn : ∀ Q : Prop, ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧ Q) :=
        fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right (hn _), ite_eq_right (hn _), ite_eq_right (hn _), add_zero]
  have hflip : (∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 + 3 * p.2) % 16 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ Finset.Icc (-B16) B16 ×ˢ Finset.Icc (-B16) B16,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧
            (p.1 - 3 * p.2) % 16 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    · intro p hp; refine ⟨(p.1, -p.2), ?_, by simp⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm16 : (p.1 - 3 * (-p.2)) % 16 = 0 ↔ (p.1 + 3 * p.2) % 16 = 0 := by omega
      simp only [hm2, hm16, neg_mul_neg]
  rw [hdisj, hflip, ← two_mul]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p ↦ ((p.1 + 13 * p.2) / 16, (p.1 - 3 * p.2) / 16))
    (fun q ↦ (3 * q.1 + 13 * q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq, h16⟩
    set r := (p.1 + 13 * p.2) / 16; set s := (p.1 - 3 * p.2) / 16
    have hr : 16 * r = p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
    have hs : 16 * s = p.1 - 3 * p.2 := Int.mul_ediv_cancel' (by omega)
    have hqsq : 3 * (r * r) + 13 * (s * s) = (k : ℤ) := by
      have h256 : 256 * (3 * (r * r) + 13 * (s * s)) = 16 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by
        calc 256 * (3 * (r * r) + 13 * (s * s))
            = 3 * ((16 * r) * (16 * r)) + 13 * ((16 * s) * (16 * s)) := by ring
          _ = 3 * ((p.1 + 13 * p.2) * (p.1 + 13 * p.2)) +
              13 * ((p.1 - 3 * p.2) * (p.1 - 3 * p.2)) := by rw [hr, hs]
          _ = 16 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by ring
      push_cast at hsq; omega
    exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
      mem_Icc_of_sq_le hB1 (by nlinarith)⟩, by omega, hqsq⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨hodd, hsq⟩
    have hpsq : (3 * q.1 + 13 * q.2) * (3 * q.1 + 13 * q.2) +
        39 * ((q.1 - q.2) * (q.1 - q.2)) = ((16 * k : ℕ) : ℤ) := by
      push_cast; nlinarith
    exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
      mem_Icc_of_sq_le hB16 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨_, _, _, h16⟩
    set r := (p.1 + 13 * p.2) / 16; set s := (p.1 - 3 * p.2) / 16
    have hr : 16 * r = p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
    have hs : 16 * s = p.1 - 3 * p.2 := Int.mul_ediv_cancel' (by omega)
    ext <;> dsimp <;> omega
  · intro q _
    ext <;> dsimp <;> omega
  · intro _ _; rfl

/-- Symmetric odd-odd identity at `16 k`: `O139 (16 * k) = O313 (4 * k) + 2 * E313 k`. -/
private lemma O139_sixteen_mul (k : ℕ) : O139 (16 * k) = O313 (4 * k) + 2 * E313 k := by
  unfold O139
  set B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
  have hmod8 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 →
      a * a + 39 * (b * b) = ((16 * k : ℕ) : ℤ) →
      (a - 3 * b) % 8 = 0 ∨ (a + 3 * b) % 8 = 0 := by
    intro a b ha hb hsq
    have h16 : (a * a + 39 * (b * b)) % 16 = 0 := by push_cast at hsq; omega
    have hmod := mod16_sq_add_39_sq a b
    have h1 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have h2 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hmod <;> omega
  rw [← O139_sixteen_mul_mod16_eq_8 k, ← O139_sixteen_mul_div16 k, add_comm]
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
      p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ)
  · have h8 := hmod8 p.1 p.2 hp.1 hp.2.1 hp.2.2
    by_cases h16 : (p.1 - 3 * p.2) % 16 = 0 ∨ (p.1 + 3 * p.2) % 16 = 0
    · have hnot : ¬ ((p.1 - 3 * p.2) % 16 = 8 ∨ (p.1 + 3 * p.2) % 16 = 8) := by omega
      rw [ite_eq_left hp, ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, h16⟩,
        ite_eq_right (fun h ↦ hnot h.2.2.2), add_zero]
    · have h16' : (p.1 - 3 * p.2) % 16 = 8 ∨ (p.1 + 3 * p.2) % 16 = 8 := by omega
      rw [ite_eq_left hp, ite_eq_right (fun h ↦ h16 h.2.2.2),
        ite_eq_left ⟨hp.1, hp.2.1, hp.2.2, h16'⟩, zero_add]
  · have hn : ∀ Q : Prop, ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
        p.1 * p.1 + 39 * (p.2 * p.2) = ((16 * k : ℕ) : ℤ) ∧ Q) :=
      fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right hp, ite_eq_right (hn _), ite_eq_right (hn _), add_zero]

/-- Even-even / odd-odd split for `3 r² + 13 s² = 4 m`. -/
private lemma split_313_four_mul (m : ℕ) :
    let B4 : ℤ := 40 * ((4 * m : ℕ) : ℤ) + 40
    let B1 : ℤ := 40 * (m : ℤ) + 40
    (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
      if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
      then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
    (∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
      if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) +
    2 * O313 (4 * m) := by
  intro B4 B1
  unfold O313
  have hB4 : 0 ≤ B4 := by simp only [B4]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  rw [Finset.mul_sum]
  have hsplit_e : (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
        if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
        then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
      (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
        if p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
        then (2 : ℤ) else 0) +
      (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
        then (2 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hsq : 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
    · have hpar := sum_3_13_mod_2 p.1 p.2
      have hev : Even (p.1 + p.2) := ⟨(p.1 + p.2) / 2, by push_cast at hsq; omega⟩
      rw [ite_eq_left hsq, Int.negOnePow_even _ hev]
      by_cases h1 : p.1 % 2 = 0
      · have h2 : p.2 % 2 = 0 := by push_cast at hsq; omega
        rw [ite_eq_left ⟨h1, h2, hsq⟩, ite_eq_right (fun h ↦ by omega), add_zero]; norm_num
      · have h1o : p.1 % 2 = 1 := by omega
        have h2o : p.2 % 2 = 1 := by push_cast at hsq; omega
        rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left ⟨h1o, h2o, hsq⟩, zero_add]; norm_num
    · rw [ite_eq_right hsq, ite_eq_right (fun h ↦ hsq h.2.2),
        ite_eq_right (fun h ↦ hsq h.2.2), add_zero]
  rw [hsplit_e]
  congr 1
  · rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ (p.1 / 2, p.2 / 2)) (fun q ↦ (2 * q.1, 2 * q.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨h1, h2, hsq⟩
      set qa := p.1 / 2; set qb := p.2 / 2
      have ha : p.1 = 2 * qa := by omega
      have hb : p.2 = 2 * qb := by omega
      have hqsq : 3 * (qa * qa) + 13 * (qb * qb) = (m : ℤ) := by
        have h4 : 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = 4 * (3 * (qa * qa) + 13 * (qb * qb)) := by
          rw [ha, hb]; ring
        push_cast at hsq; omega
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, hqsq⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      have hpsq : 3 * ((2 * q.1) * (2 * q.1)) + 13 * ((2 * q.2) * (2 * q.2)) = ((4 * m : ℕ) : ℤ) := by
        push_cast; nlinarith [hq.2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, by omega, by omega, hpsq⟩
    · intro p hp; rw [Finset.mem_filter] at hp; ext <;> dsimp <;> omega
    · intro q _; ext <;> dsimp <;> omega
    · intro _ _; rfl
  · refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring

/-- Even-even / odd-odd split for `x² + 39 y² = 4 m`. -/
private lemma split_139_four_mul (m : ℕ) :
    let B4 : ℤ := 40 * ((4 * m : ℕ) : ℤ) + 40
    let B1 : ℤ := 40 * (m : ℤ) + 40
    (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
      if p.1 * p.1 + 39 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
      then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
    (∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
      if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) +
    2 * O139 (4 * m) := by
  intro B4 B1
  unfold O139
  have hB4 : 0 ≤ B4 := by simp only [B4]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  rw [Finset.mul_sum]
  have hsplit_e : (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
        if p.1 * p.1 + 39 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
        then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
      (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
        if p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
        then (2 : ℤ) else 0) +
      (∑ p ∈ Finset.Icc (-B4) B4 ×ˢ Finset.Icc (-B4) B4,
        if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
        then (2 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hsq : p.1 * p.1 + 39 * (p.2 * p.2) = ((4 * m : ℕ) : ℤ)
    · have hpar := sum_1_39_mod_2 p.1 p.2
      have hev : Even (p.1 + p.2) := ⟨(p.1 + p.2) / 2, by push_cast at hsq; omega⟩
      rw [ite_eq_left hsq, Int.negOnePow_even _ hev]
      by_cases h1 : p.1 % 2 = 0
      · have h2 : p.2 % 2 = 0 := by push_cast at hsq; omega
        rw [ite_eq_left ⟨h1, h2, hsq⟩, ite_eq_right (fun h ↦ by omega), add_zero]; norm_num
      · have h1o : p.1 % 2 = 1 := by omega
        have h2o : p.2 % 2 = 1 := by push_cast at hsq; omega
        rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left ⟨h1o, h2o, hsq⟩, zero_add]; norm_num
    · rw [ite_eq_right hsq, ite_eq_right (fun h ↦ hsq h.2.2),
        ite_eq_right (fun h ↦ hsq h.2.2), add_zero]
  rw [hsplit_e]
  congr 1
  · rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ (p.1 / 2, p.2 / 2)) (fun q ↦ (2 * q.1, 2 * q.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨h1, h2, hsq⟩
      set qa := p.1 / 2; set qb := p.2 / 2
      have ha : p.1 = 2 * qa := by omega
      have hb : p.2 = 2 * qb := by omega
      have hqsq : qa * qa + 39 * (qb * qb) = (m : ℤ) := by
        have h4 : p.1 * p.1 + 39 * (p.2 * p.2) = 4 * (qa * qa + 39 * (qb * qb)) := by
          rw [ha, hb]; ring
        push_cast at hsq; omega
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, hqsq⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      have hpsq : (2 * q.1) * (2 * q.1) + 39 * ((2 * q.2) * (2 * q.2)) = ((4 * m : ℕ) : ℤ) := by
        push_cast; nlinarith [hq.2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, by omega, by omega, hpsq⟩
    · intro p hp; rw [Finset.mem_filter] at hp; ext <;> dsimp <;> omega
    · intro q _; ext <;> dsimp <;> omega
    · intro _ _; rfl
  · refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring

/-- Decomposition of `R39 (4 * m)` into even-even and odd-odd parts. -/
private lemma R39_four_mul_split (m : ℕ) :
    R39 (4 * m) = (if m % 2 = 1 then -R39 m else R39 m) + 2 * (O313 (4 * m) - O139 (4 * m)) := by
  have h1 := split_313_four_mul m
  have h2 := split_139_four_mul m
  dsimp only at h1 h2
  unfold R39
  dsimp only
  rw [h1, h2]
  set B1 : ℤ := 40 * (m : ℤ) + 40
  have hsign : (∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
        if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) -
      (∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
        if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) =
      if m % 2 = 1 then
        -((∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
            if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ)
            then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) -
          (∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
            if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ)
            then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0))
      else
        (∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
            if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ)
            then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) -
          (∑ p ∈ Finset.Icc (-B1) B1 ×ˢ Finset.Icc (-B1) B1,
            if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ)
            then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) := by
    by_cases hm : m % 2 = 1
    · rw [ite_eq_left hm]
      have ha : ∀ p : ℤ × ℤ, (if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ)
          then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
          -(if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) := by
        intro p; by_cases h : 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ)
        · have hpar := sum_3_13_mod_2 p.1 p.2
          have hodd : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
          rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_odd _ hodd]; norm_num
        · simp [h]
      have hb : ∀ p : ℤ × ℤ, (if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ)
          then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
          -(if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) := by
        intro p; by_cases h : p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ)
        · have hpar := sum_1_39_mod_2 p.1 p.2
          have hodd : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
          rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_odd _ hodd]; norm_num
        · simp [h]
      simp_rw [ha, hb, Finset.sum_neg_distrib]
      ring
    · rw [ite_eq_right hm]
      have ha : ∀ p : ℤ × ℤ, (if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ)
          then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
          (if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) := by
        intro p; by_cases h : 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (m : ℤ)
        · have hpar := sum_3_13_mod_2 p.1 p.2
          have hev : Even (p.1 + p.2) := ⟨(p.1 + p.2) / 2, by omega⟩
          rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_even _ hev]; norm_num
        · simp [h]
      have hb : ∀ p : ℤ × ℤ, (if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ)
          then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
          (if p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ) then (2 : ℤ) else 0) := by
        intro p; by_cases h : p.1 * p.1 + 39 * (p.2 * p.2) = (m : ℤ)
        · have hpar := sum_1_39_mod_2 p.1 p.2
          have hev : Even (p.1 + p.2) := ⟨(p.1 + p.2) / 2, by omega⟩
          rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_even _ hev]; norm_num
        · simp [h]
      simp_rw [ha, hb]
  linarith

/-- Key scaling theorem: `R39 (4 * m) = -R39 m` for ALL `m : ℕ` (proved by strong induction). -/
private lemma R39_four_mul : ∀ m : ℕ, R39 (4 * m) = -R39 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : R39 0 = 0 := by
        unfold R39
        have h1 : (∑ p ∈ Finset.Icc (-40 : ℤ) 40 ×ˢ Finset.Icc (-40 : ℤ) 40,
            if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = 0 then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) = 2 := by
          rw [Finset.sum_eq_single (0, 0)]
          · norm_num
          · intro p _ hne; apply ite_eq_right; intro hsq
            apply hne; exact Prod.ext (by nlinarith) (by nlinarith)
          · intro hnot; exact absurd (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) hnot
        have h2 : (∑ p ∈ Finset.Icc (-40 : ℤ) 40 ×ˢ Finset.Icc (-40 : ℤ) 40,
            if p.1 * p.1 + 39 * (p.2 * p.2) = 0 then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) = 2 := by
          rw [Finset.sum_eq_single (0, 0)]
          · norm_num
          · intro p _ hne; apply ite_eq_right; intro hsq
            apply hne; exact Prod.ext (by nlinarith) (by nlinarith)
          · intro hnot; exact absurd (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) hnot
        simpa using sub_eq_zero.mpr (h1.trans h2.symm)
      simp [h0]
    · by_cases hodd : m % 2 = 1
      · have hO1 : O313 (4 * m) = 0 := by
          unfold O313; refine Finset.sum_eq_zero fun p _ ↦ ?_; apply ite_eq_right
          rintro ⟨h1, h2, hsq⟩; have s1 := sq_mod_8_of_odd h1; have s2 := sq_mod_8_of_odd h2
          push_cast at hsq; omega
        have hO2 : O139 (4 * m) = 0 := by
          unfold O139; refine Finset.sum_eq_zero fun p _ ↦ ?_; apply ite_eq_right
          rintro ⟨h1, h2, hsq⟩; have s1 := sq_mod_8_of_odd h1; have s2 := sq_mod_8_of_odd h2
          push_cast at hsq; omega
        have hsp := R39_four_mul_split m
        rw [ite_eq_left hodd, hO1, hO2] at hsp
        linarith
      · by_cases hmod4 : m % 4 = 2
        · have hR0 := R39_mod_four_eq_two hmod4
          have hOeq := O313_eq_O139_of_mod_16_eq_8 (n := 4 * m) (by omega)
          have hsp := R39_four_mul_split m
          rw [ite_eq_right hodd, hR0, hOeq] at hsp
          linarith
        · have h4 : 4 ∣ m := by omega
          obtain ⟨k, rfl⟩ := h4
          have hklt : k < 4 * k := by omega
          have hih := ih k hklt
          have hsp1 := R39_four_mul_split (4 * k)
          have hsp2 := R39_four_mul_split k
          have hO3 := O313_sixteen_mul k
          have hO1 := O139_sixteen_mul k
          have h4k16 : 4 * (4 * k) = 16 * k := by ring
          rw [h4k16] at hsp1
          have hne : (4 * k) % 2 ≠ 1 := by omega
          rw [ite_eq_right hne, hO3, hO1] at hsp1
          by_cases hkodd : k % 2 = 1
          · have hRk : R39 k = -2 * (E313 k - E139 k) := by
              unfold R39 E313 E139
              dsimp only
              have h1 : ∀ p : ℤ × ℤ, (if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (k : ℤ)
                  then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
                  -2 * (if (p.1 + p.2) % 2 = 1 ∧ 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (k : ℤ)
                    then (1 : ℤ) else 0) := by
                intro p; by_cases h : 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (k : ℤ)
                · have hpar := sum_3_13_mod_2 p.1 p.2
                  have ho : (p.1 + p.2) % 2 = 1 := by omega
                  have hodd' : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
                  rw [ite_eq_left h, ite_eq_left ⟨ho, h⟩, Int.negOnePow_odd _ hodd']; norm_num
                · simp [h]
              have h2 : ∀ p : ℤ × ℤ, (if p.1 * p.1 + 39 * (p.2 * p.2) = (k : ℤ)
                  then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
                  -2 * (if (p.1 + p.2) % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = (k : ℤ)
                    then (1 : ℤ) else 0) := by
                intro p; by_cases h : p.1 * p.1 + 39 * (p.2 * p.2) = (k : ℤ)
                · have hpar := sum_1_39_mod_2 p.1 p.2
                  have ho : (p.1 + p.2) % 2 = 1 := by omega
                  have hodd' : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
                  rw [ite_eq_left h, ite_eq_left ⟨ho, h⟩, Int.negOnePow_odd _ hodd']; norm_num
                · simp [h]
              simp_rw [h1, h2, ← Finset.mul_sum]; ring
            rw [ite_eq_left hkodd] at hsp2
            rw [h4k16]; linarith
          · have hE3 : E313 k = 0 := by
              unfold E313; refine Finset.sum_eq_zero fun p _ ↦ ?_; apply ite_eq_right
              rintro ⟨ho, hsq⟩; have := sum_3_13_mod_2 p.1 p.2; omega
            have hE1 : E139 k = 0 := by
              unfold E139; refine Finset.sum_eq_zero fun p _ ↦ ?_; apply ite_eq_right
              rintro ⟨ho, hsq⟩; have := sum_1_39_mod_2 p.1 p.2; omega
            rw [ite_eq_right hkodd] at hsp2
            rw [h4k16]; linarith

/-- Case 1 (`n` odd): `LP39 n = R39 n` by the pointwise mod-40 indicator identity and 4 bijections. -/
private lemma LP39_eq_R39_of_odd {n : ℕ} (hn : n % 2 = 1) : LP39 n = R39 n := by
  unfold LP39 R39
  dsimp only
  set B : ℤ := 40 * (n : ℤ) + 40
  set S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by simp only [B]; omega
  have hL : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ)
        then s20 p.1 * s20 p.2 else 0) =
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (p.1 - p.2) % 40 = 0 then (1 : ℤ) else 0) +
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (p.1 + p.2) % 40 = 0 then (1 : ℤ) else 0) -
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (3 * p.1 + 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) -
      (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
          (3 * p.1 - 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ)
    · rw [ite_eq_left hp, s20_mul_eq_indicators_39_odd hp.1 hp.2.1 (by omega) (by rw [hp.2.2]; omega)]
      simp only [hp.1, hp.2.1, hp.2.2, true_and]
    · rw [ite_eq_right hp]
      have hnot : ∀ Q : Prop, ¬ (p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧ Q) := fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right (hnot _), ite_eq_right (hnot _), ite_eq_right (hnot _),
        ite_eq_right (hnot _)]
      ring
  rw [hL]
  have hflip1 : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (p.1 + p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (p.1 - p.2) % 40 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    · intro p hp; refine ⟨(p.1, -p.2), ?_, by simp⟩
      simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm40 : (p.1 - -p.2) % 40 = 0 ↔ (p.1 + p.2) % 40 = 0 := by omega
      simp only [hm2, hm40, neg_mul_neg]
  have hflip2 : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (3 * p.1 - 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (3 * p.1 + 13 * p.2) % 40 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    · intro p hp; refine ⟨(p.1, -p.2), ?_, by simp⟩
      simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, by omega, by omega⟩
    · intro p _
      have hm2 : (-p.2) % 2 = 1 ↔ p.2 % 2 = 1 := by omega
      have hm40 : (3 * p.1 + 13 * (-p.2)) % 40 = 0 ↔ (3 * p.1 - 13 * p.2) % 40 = 0 := by omega
      simp only [hm2, hm40, neg_mul_neg]
  have hBijX : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (p.1 - p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ q ∈ S, if q.1 * q.1 + 39 * (q.2 * q.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ ((p.1 + 39 * p.2) / 40, (p.1 - p.2) / 40))
      (fun q ↦ (q.1 + 39 * q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨_, _, hsq, h40⟩
      set x := (p.1 + 39 * p.2) / 40; set y := (p.1 - p.2) / 40
      have hx : 40 * x = p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 40 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
      have hqsq : x * x + 39 * (y * y) = (n : ℤ) := by
        have h1600 : 1600 * (x * x + 39 * (y * y)) = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by
          calc 1600 * (x * x + 39 * (y * y))
              = (40 * x) * (40 * x) + 39 * ((40 * y) * (40 * y)) := by ring
            _ = (p.1 + 39 * p.2) * (p.1 + 39 * p.2) + 39 * ((p.1 - p.2) * (p.1 - p.2)) := by
                rw [hx, hy]
            _ = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by ring
        omega
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, hqsq⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      have hpar := sum_1_39_mod_2 q.1 q.2
      have hpsq : (q.1 + 39 * q.2) * (q.1 + 39 * q.2) + 39 * ((q.1 - q.2) * (q.1 - q.2)) =
          40 * (n : ℤ) := by nlinarith [hq.2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨_, _, _, h40⟩
      set x := (p.1 + 39 * p.2) / 40; set y := (p.1 - p.2) / 40
      have hx : 40 * x = p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hy : 40 * y = p.1 - p.2 := Int.mul_ediv_cancel' (by omega)
      ext <;> dsimp <;> omega
    · intro q _; ext <;> dsimp <;> omega
    · intro _ _; rfl
  have hBijR : (∑ p ∈ S, if p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ) ∧
        (3 * p.1 + 13 * p.2) % 40 = 0 then (1 : ℤ) else 0) =
      ∑ q ∈ S, if 3 * (q.1 * q.1) + 13 * (q.2 * q.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p ↦ ((3 * p.1 + 13 * p.2) / 40, (-p.1 + 9 * p.2) / 40))
      (fun q ↦ (9 * q.1 - 13 * q.2, q.1 + 3 * q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨_, _, hsq, h40⟩
      have hd2 : 40 ∣ (-p.1 + 9 * p.2) := by
        have : 3 * (-p.1 + 9 * p.2) = -(3 * p.1 + 13 * p.2) + 40 * p.2 := by ring
        omega
      set r := (3 * p.1 + 13 * p.2) / 40; set s := (-p.1 + 9 * p.2) / 40
      have hr : 40 * r = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 40 * s = -p.1 + 9 * p.2 := Int.mul_ediv_cancel' hd2
      have hqsq : 3 * (r * r) + 13 * (s * s) = (n : ℤ) := by
        have h1600 : 1600 * (3 * (r * r) + 13 * (s * s)) = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by
          calc 1600 * (3 * (r * r) + 13 * (s * s))
              = 3 * ((40 * r) * (40 * r)) + 13 * ((40 * s) * (40 * s)) := by ring
            _ = 3 * ((3 * p.1 + 13 * p.2) * (3 * p.1 + 13 * p.2)) +
                13 * ((-p.1 + 9 * p.2) * (-p.1 + 9 * p.2)) := by rw [hr, hs]
            _ = 40 * (p.1 * p.1 + 39 * (p.2 * p.2)) := by ring
        omega
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, hqsq⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      have hpar := sum_3_13_mod_2 q.1 q.2
      have hpsq : (9 * q.1 - 13 * q.2) * (9 * q.1 - 13 * q.2) +
          39 * ((q.1 + 3 * q.2) * (q.1 + 3 * q.2)) = 40 * (n : ℤ) := by nlinarith [hq.2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, by omega, by omega, hpsq, by omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨_, _, _, h40⟩
      have hd2 : 40 ∣ (-p.1 + 9 * p.2) := by
        have : 3 * (-p.1 + 9 * p.2) = -(3 * p.1 + 13 * p.2) + 40 * p.2 := by ring
        omega
      set r := (3 * p.1 + 13 * p.2) / 40; set s := (-p.1 + 9 * p.2) / 40
      have hr : 40 * r = 3 * p.1 + 13 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs : 40 * s = -p.1 + 9 * p.2 := Int.mul_ediv_cancel' hd2
      ext <;> dsimp <;> omega
    · intro q _; ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [hflip1, hflip2, hBijX, hBijR]
  have hR1 : (∑ p ∈ S, if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ)
        then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
      -2 * ∑ p ∈ S, if 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : 3 * (p.1 * p.1) + 13 * (p.2 * p.2) = (n : ℤ)
    · have hpar := sum_3_13_mod_2 p.1 p.2
      have ho : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
      rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_odd _ ho]; norm_num
    · simp [h]
  have hR2 : (∑ p ∈ S, if p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ)
        then 2 * ((p.1 + p.2).negOnePow : ℤ) else 0) =
      -2 * ∑ p ∈ S, if p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1 * p.1 + 39 * (p.2 * p.2) = (n : ℤ)
    · have hpar := sum_1_39_mod_2 p.1 p.2
      have ho : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
      rw [ite_eq_left h, ite_eq_left h, Int.negOnePow_odd _ ho]; norm_num
    · simp [h]
  rw [hR1, hR2]
  ring

/-- Sign behavior of `s20(u)*s20(v)` under the `T`-scaling `(k*u', k*v') = (5a - 39b, a + 5b)`
for `k ∈ {8, 16, 32}`. -/
private lemma s20_mul_T_sign {a b u' v' k : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hu' : u' % 2 = 1) (hv' : v' % 2 = 1) (h5 : (a * a + 39 * (b * b)) % 5 = 0)
    (hk : k = 8 ∨ k = 16 ∨ k = 32)
    (hu : k * u' = 5 * a - 39 * b) (hv : k * v' = a + 5 * b) :
    s20 u' * s20 v' = if k = 32 then s20 a * s20 b else -(s20 a * s20 b) := by
  have h5' : (u' * u' + 39 * (v' * v')) % 5 = 0 := by
    have hsq : k * k * (u' * u' + 39 * (v' * v')) = 64 * (a * a + 39 * (b * b)) := by
      calc k * k * (u' * u' + 39 * (v' * v'))
          = (k * u') * (k * u') + 39 * ((k * v') * (k * v')) := by ring
        _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hu, hv]
        _ = 64 * (a * a + 39 * (b * b)) := by ring
    rcases hk with rfl | rfl | rfl <;> omega
  have hba := mod5_sub_or_add_of_sq_add_39_sq h5
  rw [s20_mul_factorized hu' hv' h5', s20_mul_factorized ha hb h5]
  clear h5 h5'
  have hdiff : k * (u' - v') = 4 * (k * v') - 64 * b := by linarith
  have hdiff5 : k * (u' - v') = 4 * (a - b) - 40 * b := by linarith
  rcases hk with rfl | rfl | rfl
  · have h4a : (a - b) % 4 ≠ 0 := by clear hu hba hdiff hdiff5; omega
    have h4u : (u' - v') % 4 = 0 := by
      have : u' - v' = 4 * v' - 8 * b := by linarith
      omega
    have h5eq : (u' - v') % 5 = 0 ↔ (a - b) % 5 = 0 := by
      clear ha hb hu' hv' hu hv hba hdiff h4a h4u; omega
    have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by
      have hb5 : u' % 5 = 0 ↔ b % 5 = 0 := by
        clear ha hb hu' hv' hv hba hdiff hdiff5 h4a h4u h5eq; omega
      have hab5 : b % 5 = 0 ↔ a % 5 = 0 := by
        rcases hba with h | h <;> (clear ha hb hu' hv' hu hv hdiff hdiff5 h4a h4u h5eq hb5; omega)
      exact hb5.trans hab5
    by_cases h0 : a % 5 = 0
    · simp [h0, ha5.mpr h0]
    · simp only [ite_eq_right h0, ite_eq_right (mt ha5.mp h0), ite_eq_right h4a, ite_eq_left h4u,
        h5eq, show ¬ ((8 : ℤ) = 32) by decide, ite_false]
      split_ifs <;> norm_num
  · have h4a : (a - b) % 4 ≠ 0 := by clear hu hba hdiff hdiff5; omega
    have h4u : (u' - v') % 4 = 0 := by
      have : u' - v' = 4 * v' - 4 * b := by linarith
      omega
    have h5eq : (u' - v') % 5 = 0 ↔ (a - b) % 5 = 0 := by
      clear ha hb hu' hv' hu hv hba hdiff h4a h4u; omega
    have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by
      have hb5 : u' % 5 = 0 ↔ b % 5 = 0 := by
        clear ha hb hu' hv' hv hba hdiff hdiff5 h4a h4u h5eq; omega
      have hab5 : b % 5 = 0 ↔ a % 5 = 0 := by
        rcases hba with h | h <;> (clear ha hb hu' hv' hu hv hdiff hdiff5 h4a h4u h5eq hb5; omega)
      exact hb5.trans hab5
    by_cases h0 : a % 5 = 0
    · simp [h0, ha5.mpr h0]
    · simp only [ite_eq_right h0, ite_eq_right (mt ha5.mp h0), ite_eq_right h4a, ite_eq_left h4u,
        h5eq, show ¬ ((16 : ℤ) = 32) by decide, ite_false]
      split_ifs <;> norm_num
  · have h4a : (a - b) % 4 ≠ 0 := by clear hu hba hdiff hdiff5; omega
    have h4u : (u' - v') % 4 ≠ 0 := by
      have : u' - v' = 4 * v' - 2 * b := by linarith
      clear ha hu' hv' hu hv hba hdiff hdiff5 h4a; omega
    have h5eq : (u' - v') % 5 = 0 ↔ (a - b) % 5 = 0 := by
      clear ha hb hu' hv' hu hv hba hdiff h4a h4u; omega
    have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by
      have hb5 : u' % 5 = 0 ↔ b % 5 = 0 := by
        clear ha hb hu' hv' hv hba hdiff hdiff5 h4a h4u h5eq; omega
      have hab5 : b % 5 = 0 ↔ a % 5 = 0 := by
        rcases hba with h | h <;> (clear ha hb hu' hv' hu hv hdiff hdiff5 h4a h4u h5eq hb5; omega)
      exact hb5.trans hab5
    by_cases h0 : a % 5 = 0
    · simp [h0, ha5.mpr h0]
    · simp only [ite_eq_right h0, ite_eq_right (mt ha5.mp h0), ite_eq_right h4a, ite_eq_right h4u,
        h5eq, ite_true]

/-- Case 2 (`n ≡ 2 mod 4`): `LP39 n = 0` via the sign-reversing involution `T / T⁻¹`. -/
private lemma LP39_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) : LP39 n = 0 := by
  unfold LP39
  set B : ℤ := 40 * (n : ℤ) + 40
  set S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by simp only [B]; omega
  have hmod16 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * (n : ℤ) →
      (a + 5 * b) % 16 = 8 ∨ (a - 5 * b) % 16 = 8 := by
    intro a b ha hb hsq
    have hprod : ((a + 5 * b) * (a - 5 * b)) % 32 = 16 := by
      have : (a + 5 * b) * (a - 5 * b) = (a * a + 39 * (b * b)) - 64 * (b * b) := by ring
      omega
    exact two_pow_of_mul_mod (r := 3) (by decide) (by omega) hprod
  refine sum_eq_zero_of_sign_reversing_bij S
    (fun p ↦ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ))
    (fun p ↦ s20 p.1 * s20 p.2)
    (fun p ↦ if (p.1 + 5 * p.2) % 8 = 0 then ((5 * p.1 - 39 * p.2) / 8, (p.1 + 5 * p.2) / 8)
             else ((5 * p.1 + 39 * p.2) / 8, (-p.1 + 5 * p.2) / 8)) ?_ ?_ ?_
  · intro p _ ⟨h1, h2, hsq⟩
    have hm16 := hmod16 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + 5 * b) % 16 = 8 →
        a * a + 39 * (b * b) = 40 * (n : ℤ) →
        ((5 * a - 39 * b) / 8) % 2 = 1 ∧ ((a + 5 * b) / 8) % 2 = 1 ∧
        ((5 * a - 39 * b) / 8) * ((5 * a - 39 * b) / 8) +
          39 * (((a + 5 * b) / 8) * ((a + 5 * b) / 8)) = 40 * (n : ℤ) := by
      intro a b ha hb h16 hsq'
      set u' := (5 * a - 39 * b) / 8; set v' := (a + 5 * b) / 8
      have hu : 8 * u' = 5 * a - 39 * b := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * v' = a + 5 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : u' * u' + 39 * (v' * v') = 40 * (n : ℤ) := by
        have h64 : 64 * (u' * u' + 39 * (v' * v')) = 64 * (a * a + 39 * (b * b)) := by
          calc 64 * (u' * u' + 39 * (v' * v'))
              = (8 * u') * (8 * u') + 39 * ((8 * v') * (8 * v')) := by ring
            _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hu, hv]
            _ = 64 * (a * a + 39 * (b * b)) := by ring
        omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h8 : (p.1 + 5 * p.2) % 8 = 0
    · rw [ite_eq_left h8]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h8]
      have h16' : (p.1 + 5 * (-p.2)) % 16 = 8 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h16' (by linarith)
      have he1 : 5 * p.1 - 39 * (-p.2) = 5 * p.1 + 39 * p.2 := by ring
      have he2 : (-p.1 + 5 * p.2) / 8 = -((p.1 + 5 * (-p.2)) / 8) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p _ ⟨h1, h2, hsq⟩
    have hm16 := hmod16 p.1 p.2 h1 h2 hsq
    by_cases h8 : (p.1 + 5 * p.2) % 8 = 0
    · rw [ite_eq_left h8]
      set u' := (5 * p.1 - 39 * p.2) / 8; set v' := (p.1 + 5 * p.2) / 8
      have hu : 8 * u' = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * v' = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h8' : (u' + 5 * v') % 8 ≠ 0 := by omega
      rw [ite_eq_right h8']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h8]
      set u' := (5 * p.1 + 39 * p.2) / 8; set v' := (-p.1 + 5 * p.2) / 8
      have hu : 8 * u' = 5 * p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * v' = -p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h8' : (u' + 5 * v') % 8 = 0 := by omega
      rw [ite_eq_left h8']
      ext <;> dsimp <;> omega
  · intro p _ ⟨h1, h2, hsq⟩
    have hm16 := hmod16 p.1 p.2 h1 h2 hsq
    by_cases h8 : (p.1 + 5 * p.2) % 8 = 0
    · rw [ite_eq_left h8]
      have hu : 8 * ((5 * p.1 - 39 * p.2) / 8) = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 8 * ((p.1 + 5 * p.2) / 8) = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs := s20_mul_T_sign h1 h2 (by omega) (by omega) (by omega) (Or.inl rfl) hu hv
      simpa using hs
    · rw [ite_eq_right h8]
      have hu : 8 * ((5 * p.1 + 39 * p.2) / 8) = 5 * p.1 - 39 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 8) (b := 5 * p.1 + 39 * p.2) (by omega); omega
      have hv : 8 * (-((-p.1 + 5 * p.2) / 8)) = p.1 + 5 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 8) (b := -p.1 + 5 * p.2) (by omega); omega
      have hs := s20_mul_T_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) (Or.inl rfl) hu hv
      simp only [show ¬ ((8 : ℤ) = 32) by decide, ite_false, s20_neg] at hs
      exact hs

/-- Case 3 (`n = 4 * m`, `m` odd): `LP39 (4 * m) = -LP39 m` via `T / 2`. -/
private lemma LP39_four_mul_of_odd {m : ℕ} (hm : m % 2 = 1) : LP39 (4 * m) = -LP39 m := by
  unfold LP39
  set B4 : ℤ := 40 * ((4 * m : ℕ) : ℤ) + 40
  set B1 : ℤ := 40 * (m : ℤ) + 40
  have hB4 : 0 ≤ B4 := by simp only [B4]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  have hmod32 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * ((4 * m : ℕ) : ℤ) →
      (a + 5 * b) % 32 = 16 ∨ (a - 5 * b) % 32 = 16 := by
    intro a b ha hb hsq
    have hprod : ((a + 5 * b) * (a - 5 * b)) % 64 = 32 := by
      have : (a + 5 * b) * (a - 5 * b) = (a * a + 39 * (b * b)) - 64 * (b * b) := by ring
      push_cast at hsq; omega
    exact two_pow_of_mul_mod (r := 4) (by decide) (by omega) hprod
  have hmod8 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * (m : ℤ) →
      (a - b) % 8 = 0 ∨ (a + b) % 8 = 0 := by
    intro a b ha hb hsq
    have h16 := mod16_sq_add_39_sq a b
    have ha' : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hb' : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases ha' with ha' | ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' | hb' <;>
      rw [ha', hb'] at h16 <;> omega
  refine Finset.sum_nbij'
    (fun p ↦ if (p.1 + 5 * p.2) % 32 = 16 then ((5 * p.1 - 39 * p.2) / 16, (p.1 + 5 * p.2) / 16)
             else ((5 * p.1 + 39 * p.2) / 16, (-p.1 + 5 * p.2) / 16))
    (fun q ↦ if (q.1 - q.2) % 4 = 0 then ((5 * q.1 + 39 * q.2) / 4, (-q.1 + 5 * q.2) / 4)
             else ((5 * q.1 - 39 * q.2) / 4, (q.1 + 5 * q.2) / 4)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm32 := hmod32 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + 5 * b) % 32 = 16 →
        a * a + 39 * (b * b) = 40 * ((4 * m : ℕ) : ℤ) →
        ((5 * a - 39 * b) / 16) % 2 = 1 ∧ ((a + 5 * b) / 16) % 2 = 1 ∧
        ((5 * a - 39 * b) / 16) * ((5 * a - 39 * b) / 16) +
          39 * (((a + 5 * b) / 16) * ((a + 5 * b) / 16)) = 40 * (m : ℤ) := by
      intro a b ha hb h32 hsq'
      set U := (5 * a - 39 * b) / 16; set V := (a + 5 * b) / 16
      have hU : 16 * U = 5 * a - 39 * b := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * V = a + 5 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : U * U + 39 * (V * V) = 40 * (m : ℤ) := by
        have h256 : 256 * (U * U + 39 * (V * V)) = 64 * (a * a + 39 * (b * b)) := by
          calc 256 * (U * U + 39 * (V * V))
              = (16 * U) * (16 * U) + 39 * ((16 * V) * (16 * V)) := by ring
            _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hU, hV]
            _ = 64 * (a * a + 39 * (b * b)) := by ring
        push_cast at hsq'; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 16
    · rw [ite_eq_left h32]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 h32 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h32]
      have h32' : (p.1 + 5 * (-p.2)) % 32 = 16 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h32' (by linarith)
      have he1 : 5 * p.1 - 39 * (-p.2) = 5 * p.1 + 39 * p.2 := by ring
      have he2 : (-p.1 + 5 * p.2) / 16 = -((p.1 + 5 * (-p.2)) / 16) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hm8 := hmod8 q.1 q.2 h1 h2 hsq
    have hchk : ∀ A B : ℤ, A % 2 = 1 → B % 2 = 1 → (A - B) % 8 = 0 →
        A * A + 39 * (B * B) = 40 * (m : ℤ) →
        ((5 * A + 39 * B) / 4) % 2 = 1 ∧ ((-A + 5 * B) / 4) % 2 = 1 ∧
        ((5 * A + 39 * B) / 4) * ((5 * A + 39 * B) / 4) +
          39 * (((-A + 5 * B) / 4) * ((-A + 5 * B) / 4)) = 40 * ((4 * m : ℕ) : ℤ) := by
      intro A B hA hB h8 hsq'
      set u := (5 * A + 39 * B) / 4; set v := (-A + 5 * B) / 4
      have hu : 4 * u = 5 * A + 39 * B := Int.mul_ediv_cancel' (by omega)
      have hv : 4 * v = -A + 5 * B := Int.mul_ediv_cancel' (by omega)
      have hnsq : u * u + 39 * (v * v) = 40 * ((4 * m : ℕ) : ℤ) := by
        have h16 : 16 * (u * u + 39 * (v * v)) = 64 * (A * A + 39 * (B * B)) := by
          calc 16 * (u * u + 39 * (v * v))
              = (4 * u) * (4 * u) + 39 * ((4 * v) * (4 * v)) := by ring
            _ = (5 * A + 39 * B) * (5 * A + 39 * B) + 39 * ((-A + 5 * B) * (-A + 5 * B)) := by rw [hu, hv]
            _ = 64 * (A * A + 39 * (B * B)) := by ring
        push_cast; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h4 : (q.1 - q.2) % 4 = 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 q.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h4]
      have h8' : (q.1 - (-q.2)) % 8 = 0 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 (-q.2) h1 (by omega) h8' (by linarith)
      have he1 : 5 * q.1 + 39 * (-q.2) = 5 * q.1 - 39 * q.2 := by ring
      have he2 : (q.1 + 5 * q.2) / 4 = -((-q.1 + 5 * (-q.2)) / 4) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB4 (by nlinarith),
        mem_Icc_of_sq_le hB4 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm32 := hmod32 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 16
    · rw [ite_eq_left h32]
      set U := (5 * p.1 - 39 * p.2) / 16; set V := (p.1 + 5 * p.2) / 16
      have hU : 16 * U = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * V = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (U - V) % 4 = 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h32]
      set U := (5 * p.1 + 39 * p.2) / 16; set V := (-p.1 + 5 * p.2) / 16
      have hU : 16 * U = 5 * p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * V = -p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (U - V) % 4 ≠ 0 := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hm8 := hmod8 q.1 q.2 h1 h2 hsq
    by_cases h4 : (q.1 - q.2) % 4 = 0
    · rw [ite_eq_left h4]
      set u := (5 * q.1 + 39 * q.2) / 4; set v := (-q.1 + 5 * q.2) / 4
      have hu : 4 * u = 5 * q.1 + 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 4 * v = -q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 = 16 := by omega
      rw [ite_eq_left h32']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      set u := (5 * q.1 - 39 * q.2) / 4; set v := (q.1 + 5 * q.2) / 4
      have hu : 4 * u = 5 * q.1 - 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 4 * v = q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 ≠ 16 := by omega
      rw [ite_eq_right h32']
      ext <;> dsimp <;> omega
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm32 := hmod32 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 16
    · rw [ite_eq_left h32]
      have hU : 16 * ((5 * p.1 - 39 * p.2) / 16) = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 16 * ((p.1 + 5 * p.2) / 16) = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs := s20_mul_T_sign h1 h2 (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)) hU hV
      simp only [show ¬ ((16 : ℤ) = 32) by decide, ite_false] at hs
      dsimp; linarith
    · rw [ite_eq_right h32]
      have hU : 16 * ((5 * p.1 + 39 * p.2) / 16) = 5 * p.1 - 39 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 16) (b := 5 * p.1 + 39 * p.2) (by omega); omega
      have hV : 16 * (-((-p.1 + 5 * p.2) / 16)) = p.1 + 5 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 16) (b := -p.1 + 5 * p.2) (by omega); omega
      have hs := s20_mul_T_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) (Or.inr (Or.inl rfl)) hU hV
      simp only [show ¬ ((16 : ℤ) = 32) by decide, ite_false, s20_neg] at hs
      dsimp; linarith

/-- Sign behavior of `s20(u)*s20(v)` under the `M`-involution `(32*u', 32*v') = (7a + 195b, 5a - 7b)`. -/
private lemma s20_mul_M_sign {a b u' v' : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hu' : u' % 2 = 1) (hv' : v' % 2 = 1) (h5 : (a * a + 39 * (b * b)) % 5 = 0)
    (hu : 32 * u' = 7 * a + 195 * b) (hv : 32 * v' = 5 * a - 7 * b) :
    s20 u' * s20 v' = -(s20 a * s20 b) := by
  have h5' : (u' * u' + 39 * (v' * v')) % 5 = 0 := by
    have h1024 : 1024 * (u' * u' + 39 * (v' * v')) = 1024 * (a * a + 39 * (b * b)) := by
      calc 1024 * (u' * u' + 39 * (v' * v'))
          = (32 * u') * (32 * u') + 39 * ((32 * v') * (32 * v')) := by ring
        _ = (7 * a + 195 * b) * (7 * a + 195 * b) + 39 * ((5 * a - 7 * b) * (5 * a - 7 * b)) := by
            rw [hu, hv]
        _ = 1024 * (a * a + 39 * (b * b)) := by ring
    omega
  have hba := mod5_sub_or_add_of_sq_add_39_sq h5
  rw [s20_mul_factorized hu' hv' h5', s20_mul_factorized ha hb h5]
  clear h5 h5'
  have ha5 : u' % 5 = 0 ↔ a % 5 = 0 := by clear ha hb hu' hv' hv hba; omega
  have h4a : (a - b) % 4 ≠ 0 := by clear hu' hv' hu hba ha5; omega
  have h4u : (u' - v') % 4 ≠ 0 := by
    have hrel : 5 * u' - 7 * v' = 32 * b := by linarith
    clear ha hb hu hv hba ha5 h4a; omega
  by_cases h0 : a % 5 = 0
  · simp [h0, ha5.mpr h0]
  · have h5u : (u' - v') % 5 = 0 ↔ (a + b) % 5 = 0 := by
      have hrel : 32 * (u' - v') = 2 * (a + b) + 200 * b := by linarith
      clear ha hb hu' hv' hu hv hba ha5 h4a h4u h0; omega
    have h5flip : (u' - v') % 5 = 0 ↔ (a - b) % 5 ≠ 0 := by
      rw [h5u]
      rcases hba with h | h <;> (clear ha hb hu' hv' hu hv ha5 h4a h4u h5u; omega)
    by_cases h5ab : (a - b) % 5 = 0
    · have h5u' : (u' - v') % 5 ≠ 0 := fun h ↦ h5flip.mp h h5ab
      simp [h0, mt ha5.mp h0, h4a, h4u, h5ab, h5u']
    · have h5u' : (u' - v') % 5 = 0 := h5flip.mpr h5ab
      simp [h0, mt ha5.mp h0, h4a, h4u, h5ab, h5u']

/-- Case 4 (`n ≡ 8 mod 16`): `LP39 n = 0` via the single sign-reversing involution `M`. -/
private lemma LP39_mod_16_eq_8 {n : ℕ} (hn : n % 16 = 8) : LP39 n = 0 := by
  unfold LP39
  set B : ℤ := 40 * (n : ℤ) + 40
  set S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB0 : 0 ≤ B := by simp only [B]; omega
  have hmod64 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * (n : ℤ) →
      (5 * a - 7 * b) % 64 = 32 ∨ (5 * a + 7 * b) % 64 = 32 := by
    intro a b ha hb hsq
    have hprod : ((5 * a - 7 * b) * (5 * a + 7 * b)) % 128 = 64 := by
      have : (5 * a - 7 * b) * (5 * a + 7 * b) = 25 * (a * a + 39 * (b * b)) - 1024 * (b * b) := by ring
      omega
    exact two_pow_of_mul_mod (r := 5) (by decide) (by omega) hprod
  refine sum_eq_zero_of_sign_reversing_bij S
    (fun p ↦ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 * p.1 + 39 * (p.2 * p.2) = 40 * (n : ℤ))
    (fun p ↦ s20 p.1 * s20 p.2)
    (fun p ↦ if (5 * p.1 - 7 * p.2) % 32 = 0
             then ((7 * p.1 + 195 * p.2) / 32, (5 * p.1 - 7 * p.2) / 32)
             else ((7 * p.1 - 195 * p.2) / 32, (-5 * p.1 - 7 * p.2) / 32)) ?_ ?_ ?_
  · intro p _ ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (5 * a - 7 * b) % 64 = 32 →
        a * a + 39 * (b * b) = 40 * (n : ℤ) →
        ((7 * a + 195 * b) / 32) % 2 = 1 ∧ ((5 * a - 7 * b) / 32) % 2 = 1 ∧
        ((7 * a + 195 * b) / 32) * ((7 * a + 195 * b) / 32) +
          39 * (((5 * a - 7 * b) / 32) * ((5 * a - 7 * b) / 32)) = 40 * (n : ℤ) := by
      intro a b ha hb h64 hsq'
      set u' := (7 * a + 195 * b) / 32; set v' := (5 * a - 7 * b) / 32
      have hdiv : 5 * (7 * a + 195 * b) - 7 * (5 * a - 7 * b) = 1024 * b := by ring
      have hu : 32 * u' = 7 * a + 195 * b := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * v' = 5 * a - 7 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : u' * u' + 39 * (v' * v') = 40 * (n : ℤ) := by
        have h1024 : 1024 * (u' * u' + 39 * (v' * v')) = 1024 * (a * a + 39 * (b * b)) := by
          calc 1024 * (u' * u' + 39 * (v' * v'))
              = (32 * u') * (32 * u') + 39 * ((32 * v') * (32 * v')) := by ring
            _ = (7 * a + 195 * b) * (7 * a + 195 * b) + 39 * ((5 * a - 7 * b) * (5 * a - 7 * b)) := by
                rw [hu, hv]
            _ = 1024 * (a * a + 39 * (b * b)) := by ring
        omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h32 : (5 * p.1 - 7 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h32]
      have h64' : (5 * p.1 - 7 * (-p.2)) % 64 = 32 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h64' (by linarith)
      have he1 : 7 * p.1 + 195 * (-p.2) = 7 * p.1 - 195 * p.2 := by ring
      have he2 : (-5 * p.1 - 7 * p.2) / 32 = -((5 * p.1 - 7 * (-p.2)) / 32) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB0 (by nlinarith),
        mem_Icc_of_sq_le hB0 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p _ ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (5 * p.1 - 7 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      set u' := (7 * p.1 + 195 * p.2) / 32; set v' := (5 * p.1 - 7 * p.2) / 32
      have hdiv : 5 * (7 * p.1 + 195 * p.2) - 7 * (5 * p.1 - 7 * p.2) = 1024 * p.2 := by ring
      have hu : 32 * u' = 7 * p.1 + 195 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * v' = 5 * p.1 - 7 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (5 * u' - 7 * v') % 32 = 0 := by omega
      rw [ite_eq_left h32']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h32]
      set u' := (7 * p.1 - 195 * p.2) / 32; set v' := (-5 * p.1 - 7 * p.2) / 32
      have hdiv : 5 * (7 * p.1 - 195 * p.2) + 7 * (-5 * p.1 - 7 * p.2) = -1024 * p.2 := by ring
      have hu : 32 * u' = 7 * p.1 - 195 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * v' = -5 * p.1 - 7 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (5 * u' - 7 * v') % 32 ≠ 0 := by omega
      rw [ite_eq_right h32']
      ext <;> dsimp <;> omega
  · intro p _ ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (5 * p.1 - 7 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      have hdiv : 5 * (7 * p.1 + 195 * p.2) - 7 * (5 * p.1 - 7 * p.2) = 1024 * p.2 := by ring
      have hu : 32 * ((7 * p.1 + 195 * p.2) / 32) = 7 * p.1 + 195 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 32 * ((5 * p.1 - 7 * p.2) / 32) = 5 * p.1 - 7 * p.2 := Int.mul_ediv_cancel' (by omega)
      exact s20_mul_M_sign h1 h2 (by omega) (by omega) (by omega) hu hv
    · rw [ite_eq_right h32]
      have hdiv : 5 * (7 * p.1 - 195 * p.2) + 7 * (-5 * p.1 - 7 * p.2) = -1024 * p.2 := by ring
      have hu : 32 * ((7 * p.1 - 195 * p.2) / 32) = 7 * p.1 + 195 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := 7 * p.1 - 195 * p.2) (by omega); omega
      have hv : 32 * (-((-5 * p.1 - 7 * p.2) / 32)) = 5 * p.1 - 7 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := -5 * p.1 - 7 * p.2) (by omega); omega
      have hs := s20_mul_M_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) hu hv
      rwa [s20_neg, s20_neg] at hs

/-- Case 5 (`n = 16 * k`): `LP39 (16 * k) = LP39 k` via `T / 4`. -/
private lemma LP39_sixteen_mul (k : ℕ) : LP39 (16 * k) = LP39 k := by
  unfold LP39
  set B16 : ℤ := 40 * ((16 * k : ℕ) : ℤ) + 40
  set B1 : ℤ := 40 * (k : ℤ) + 40
  have hB16 : 0 ≤ B16 := by simp only [B16]; omega
  have hB1 : 0 ≤ B1 := by simp only [B1]; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hmod64 : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → a * a + 39 * (b * b) = 40 * ((16 * k : ℕ) : ℤ) →
      (a + 5 * b) % 64 = 32 ∨ (a - 5 * b) % 64 = 32 := by
    intro a b ha hb hsq
    have hprod : ((a + 5 * b) * (a - 5 * b)) % 128 = 64 := by
      have : (a + 5 * b) * (a - 5 * b) = (a * a + 39 * (b * b)) - 64 * (b * b) := by ring
      have hb8 := sq_mod_8_of_odd hb
      push_cast at hsq; omega
    exact two_pow_of_mul_mod (r := 5) (by decide) (by omega) hprod
  refine Finset.sum_nbij'
    (fun p ↦ if (p.1 + 5 * p.2) % 32 = 0 then ((5 * p.1 - 39 * p.2) / 32, (p.1 + 5 * p.2) / 32)
             else ((5 * p.1 + 39 * p.2) / 32, (-p.1 + 5 * p.2) / 32))
    (fun q ↦ if (q.1 - q.2) % 4 ≠ 0 then ((5 * q.1 + 39 * q.2) / 2, (-q.1 + 5 * q.2) / 2)
             else ((5 * q.1 - 39 * q.2) / 2, (q.1 + 5 * q.2) / 2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    have hchk : ∀ a b : ℤ, a % 2 = 1 → b % 2 = 1 → (a + 5 * b) % 64 = 32 →
        a * a + 39 * (b * b) = 40 * ((16 * k : ℕ) : ℤ) →
        ((5 * a - 39 * b) / 32) % 2 = 1 ∧ ((a + 5 * b) / 32) % 2 = 1 ∧
        ((5 * a - 39 * b) / 32) * ((5 * a - 39 * b) / 32) +
          39 * (((a + 5 * b) / 32) * ((a + 5 * b) / 32)) = 40 * (k : ℤ) := by
      intro a b ha hb h64 hsq'
      set U := (5 * a - 39 * b) / 32; set V := (a + 5 * b) / 32
      have hU : 32 * U = 5 * a - 39 * b := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * V = a + 5 * b := Int.mul_ediv_cancel' (by omega)
      have hnsq : U * U + 39 * (V * V) = 40 * (k : ℤ) := by
        have h1024 : 1024 * (U * U + 39 * (V * V)) = 64 * (a * a + 39 * (b * b)) := by
          calc 1024 * (U * U + 39 * (V * V))
              = (32 * U) * (32 * U) + 39 * ((32 * V) * (32 * V)) := by ring
            _ = (5 * a - 39 * b) * (5 * a - 39 * b) + 39 * ((a + 5 * b) * (a + 5 * b)) := by rw [hU, hV]
            _ = 64 * (a * a + 39 * (b * b)) := by ring
        push_cast at hsq'; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 p.2 h1 h2 (by omega) hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h32]
      have h64' : (p.1 + 5 * (-p.2)) % 64 = 32 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk p.1 (-p.2) h1 (by omega) h64' (by linarith)
      have he1 : 5 * p.1 - 39 * (-p.2) = 5 * p.1 + 39 * p.2 := by ring
      have he2 : (-p.1 + 5 * p.2) / 32 = -((p.1 + 5 * (-p.2)) / 32) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB1 (by nlinarith),
        mem_Icc_of_sq_le hB1 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    rcases hq.2 with ⟨h1, h2, hsq⟩
    have hchk : ∀ A B : ℤ, A % 2 = 1 → B % 2 = 1 → (A - B) % 4 ≠ 0 →
        A * A + 39 * (B * B) = 40 * (k : ℤ) →
        ((5 * A + 39 * B) / 2) % 2 = 1 ∧ ((-A + 5 * B) / 2) % 2 = 1 ∧
        ((5 * A + 39 * B) / 2) * ((5 * A + 39 * B) / 2) +
          39 * (((-A + 5 * B) / 2) * ((-A + 5 * B) / 2)) = 40 * ((16 * k : ℕ) : ℤ) := by
      intro A B hA hB h4 hsq'
      set u := (5 * A + 39 * B) / 2; set v := (-A + 5 * B) / 2
      have hu : 2 * u = 5 * A + 39 * B := Int.mul_ediv_cancel' (by omega)
      have hv : 2 * v = -A + 5 * B := Int.mul_ediv_cancel' (by omega)
      have hnsq : u * u + 39 * (v * v) = 40 * ((16 * k : ℕ) : ℤ) := by
        have h4m : 4 * (u * u + 39 * (v * v)) = 64 * (A * A + 39 * (B * B)) := by
          calc 4 * (u * u + 39 * (v * v))
              = (2 * u) * (2 * u) + 39 * ((2 * v) * (2 * v)) := by ring
            _ = (5 * A + 39 * B) * (5 * A + 39 * B) + 39 * ((-A + 5 * B) * (-A + 5 * B)) := by rw [hu, hv]
            _ = 64 * (A * A + 39 * (B * B)) := by ring
        push_cast; omega
      exact ⟨by omega, by omega, hnsq⟩
    by_cases h4 : (q.1 - q.2) % 4 ≠ 0
    · rw [ite_eq_left h4]
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 q.2 h1 h2 h4 hsq
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', h2', hsq'⟩
    · rw [ite_eq_right h4]
      have h4' : (q.1 - (-q.2)) % 4 ≠ 0 := by omega
      obtain ⟨h1', h2', hsq'⟩ := hchk q.1 (-q.2) h1 (by omega) h4' (by linarith)
      have he1 : 5 * q.1 + 39 * (-q.2) = 5 * q.1 - 39 * q.2 := by ring
      have he2 : (q.1 + 5 * q.2) / 2 = -((-q.1 + 5 * (-q.2)) / 2) := by omega
      rw [he1] at h1' hsq'; rw [he2]
      exact ⟨Finset.mem_product.mpr ⟨mem_Icc_of_sq_le hB16 (by nlinarith),
        mem_Icc_of_sq_le hB16 (by nlinarith)⟩, h1', by omega, by linarith⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      set U := (5 * p.1 - 39 * p.2) / 32; set V := (p.1 + 5 * p.2) / 32
      have hU : 32 * U = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * V = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : (U - V) % 4 ≠ 0 := by omega
      rw [ite_eq_left h4']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h32]
      set U := (5 * p.1 + 39 * p.2) / 32; set V := (-p.1 + 5 * p.2) / 32
      have hU : 32 * U = 5 * p.1 + 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * V = -p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have h4' : ¬ ((U - V) % 4 ≠ 0) := by omega
      rw [ite_eq_right h4']
      ext <;> dsimp <;> omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨h1, h2, _⟩
    by_cases h4 : (q.1 - q.2) % 4 ≠ 0
    · rw [ite_eq_left h4]
      set u := (5 * q.1 + 39 * q.2) / 2; set v := (-q.1 + 5 * q.2) / 2
      have hu : 2 * u = 5 * q.1 + 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 2 * v = -q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 = 0 := by omega
      rw [ite_eq_left h32']
      ext <;> dsimp <;> omega
    · rw [ite_eq_right h4]
      set u := (5 * q.1 - 39 * q.2) / 2; set v := (q.1 + 5 * q.2) / 2
      have hu : 2 * u = 5 * q.1 - 39 * q.2 := Int.mul_ediv_cancel' (by omega)
      have hv : 2 * v = q.1 + 5 * q.2 := Int.mul_ediv_cancel' (by omega)
      have h32' : (u + 5 * v) % 32 ≠ 0 := by omega
      rw [ite_eq_right h32']
      ext <;> dsimp <;> omega
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨h1, h2, hsq⟩
    have hm64 := hmod64 p.1 p.2 h1 h2 hsq
    by_cases h32 : (p.1 + 5 * p.2) % 32 = 0
    · rw [ite_eq_left h32]
      have hU : 32 * ((5 * p.1 - 39 * p.2) / 32) = 5 * p.1 - 39 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hV : 32 * ((p.1 + 5 * p.2) / 32) = p.1 + 5 * p.2 := Int.mul_ediv_cancel' (by omega)
      have hs := s20_mul_T_sign h1 h2 (by omega) (by omega) (by omega) (Or.inr (Or.inr rfl)) hU hV
      simp only [ite_true] at hs
      exact hs.symm
    · rw [ite_eq_right h32]
      have hU : 32 * ((5 * p.1 + 39 * p.2) / 32) = 5 * p.1 - 39 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := 5 * p.1 + 39 * p.2) (by omega); omega
      have hV : 32 * (-((-p.1 + 5 * p.2) / 32)) = p.1 + 5 * (-p.2) := by
        have := Int.mul_ediv_cancel' (a := 32) (b := -p.1 + 5 * p.2) (by omega); omega
      have hs := s20_mul_T_sign h1 (by omega) (by omega) (by omega)
        (by rw [neg_mul_neg, hsq]; omega) (Or.inr (Or.inr rfl)) hU hV
      simp only [ite_true, s20_neg] at hs
      exact hs.symm

/-- Master Level-39 lattice identity 1: `LP39 n = R39 n` for ALL `n : ℕ`. -/
private lemma LP39_eq_R39 : ∀ n : ℕ, LP39 n = R39 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hL0 : LP39 0 = 0 := by
        unfold LP39
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun ⟨h1, _, hsq⟩ ↦ ?_
        have hpos := sq_pos_of_odd h1
        have hnonneg : 0 ≤ p.2 * p.2 := mul_self_nonneg p.2
        simp only [Nat.cast_zero, mul_zero] at hsq
        omega
      have hR0 : R39 0 = 0 := by
        have h := R39_four_mul 0
        rw [mul_zero] at h
        omega
      rw [hL0, hR0]
    · by_cases h1 : n % 2 = 1
      · exact LP39_eq_R39_of_odd h1
      · by_cases h2 : n % 4 = 2
        · rw [LP39_mod_four_eq_two h2, R39_mod_four_eq_two h2]
        · by_cases h4 : n % 8 = 4
          · set m := n / 4
            have hnm : n = 4 * m := by omega
            rw [hnm, LP39_four_mul_of_odd (by omega), R39_four_mul m, ih m (by omega)]
          · by_cases h8 : n % 16 = 8
            · rw [LP39_mod_16_eq_8 h8]
              set m := n / 4
              have hnm : n = 4 * m := by omega
              rw [hnm, R39_four_mul m, R39_mod_four_eq_two (by omega), neg_zero]
            · set k := n / 16
              have hnk : n = 16 * k := by omega
              have h16 : 16 * k = 4 * (4 * k) := by ring
              rw [hnk, LP39_sixteen_mul k, h16, R39_four_mul (4 * k), R39_four_mul k, neg_neg,
                ih k (by omega)]

/-- Coefficient formula for `φ(-q) = ∑_{r ∈ ℤ} (-1)^r q^{r²}`. -/
private lemma coeff_negSubst_ramanujanPhi_eq_sum {d : ℕ} {B : ℤ} (hB : (d : ℤ) ≤ B) :
    (negSubst ℤ (ramanujanPhi ℤ)).coeff d =
      ∑ r ∈ Finset.Icc (-B) B, if r * r = (d : ℤ) then (r.negOnePow : ℤ) else 0 := by
  rw [coeff_negSubst, coeff_ramanujanPhi_eq_sum hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r * r = (d : ℤ)
  · rw [ite_eq_left hr, ite_eq_left hr, mul_one]
    rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hd : Even d := by
        have h2 : (d : ℤ) = 2 * (2 * t * t) := by linarith
        refine ⟨(2 * t * t).toNat, ?_⟩
        have hnn : 0 ≤ 2 * t * t := by nlinarith
        omega
      rw [hd.neg_one_pow, show t + t = 2 * t by ring, Int.negOnePow_even _ ⟨t, by ring⟩]
      rfl
    · have hd : Odd d := by
        have h2 : (d : ℤ) = 2 * (2 * t * t + 2 * t) + 1 := by linarith
        refine ⟨(2 * t * t + 2 * t).toNat, ?_⟩
        have hnn : 0 ≤ 2 * t * t + 2 * t := by
          have : 0 ≤ (2 * t + 1) * (2 * t + 1) := mul_self_nonneg _
          omega
        omega
      rw [hd.neg_one_pow, Int.negOnePow_odd _ ⟨t, rfl⟩]
      rfl
  · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]

/-- Double-sum coefficient formula for `φ(-q^a) * φ(-q^b)`. -/
private lemma coeff_negPhi_expand_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) {B : ℤ}
    (hB : (n : ℤ) ≤ B) :
    ((negSubst ℤ (ramanujanPhi ℤ)).expand a ha *
      (negSubst ℤ (ramanujanPhi ℤ)).expand b hb).coeff n =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if (a : ℤ) * (p.1 * p.1) + (b : ℤ) * (p.2 * p.2) = (n : ℤ)
        then ((p.1 + p.2).negOnePow : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul]
  have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal n,
      ((negSubst ℤ (ramanujanPhi ℤ)).expand a ha).coeff kl.1 *
        ((negSubst ℤ (ramanujanPhi ℤ)).expand b hb).coeff kl.2 =
      if a ∣ kl.1 ∧ b ∣ kl.2 then
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if p.1 * p.1 = ((kl.1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((kl.2 / b : ℕ) : ℤ)
          then ((p.1 + p.2).negOnePow : ℤ) else 0
      else 0 := by
    intro kl hkl
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
    by_cases hdiv : a ∣ kl.1 ∧ b ∣ kl.2
    · rw [ite_eq_left hdiv]
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hdiv
      have hdi : kl.1 / a = i := by rw [hi, Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)]
      have hdj : kl.2 / b = j := by rw [hj, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hb)]
      have hiB : (i : ℤ) ≤ B := by
        have : i ≤ a * i := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero ha)
        omega
      have hjB : (j : ℤ) ≤ B := by
        have : j ≤ b * j := Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hb)
        omega
      rw [hi, hj, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← hi, ← hj, hdi, hdj,
        coeff_negSubst_ramanujanPhi_eq_sum hiB, coeff_negSubst_ramanujanPhi_eq_sum hjB,
        Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hp : x * x = (i : ℤ) ∧ y * y = (j : ℤ)
      · rw [ite_eq_left hp.1, ite_eq_left hp.2, ite_eq_left hp, Int.negOnePow_add, Units.val_mul]
      · rw [ite_eq_right hp]
        by_cases h1 : x * x = (i : ℤ)
        · have h2 : y * y ≠ (j : ℤ) := fun h2 ↦ hp ⟨h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    · rw [ite_eq_right hdiv]
      by_cases ha' : a ∣ kl.1
      · have hb' : ¬ b ∣ kl.2 := fun hb' ↦ hdiv ⟨ha', hb'⟩
        rw [PowerSeries.coeff_expand_of_not_dvd b hb _ hb', mul_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd a ha _ ha', zero_mul]
  rw [Finset.sum_congr rfl hstep]
  have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal n,
        if a ∣ kl.1 ∧ b ∣ kl.2 then
          ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
            if p.1 * p.1 = ((kl.1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((kl.2 / b : ℕ) : ℤ)
            then ((p.1 + p.2).negOnePow : ℤ) else 0
        else 0) =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        ∑ kl ∈ HasAntidiagonal.antidiagonal n,
          if (a ∣ kl.1 ∧ b ∣ kl.2) ∧
             (p.1 * p.1 = ((kl.1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((kl.2 / b : ℕ) : ℤ))
          then ((p.1 + p.2).negOnePow : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    split_ifs with hdiv
    · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [hdiv]
    · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [hdiv]
  rw [hcomm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : (a : ℤ) * (p.1 * p.1) + (b : ℤ) * (p.2 * p.2) = (n : ℤ)
  · rw [ite_eq_left hp]
    set d1 : ℕ := (p.1 * p.1).toNat
    set d2 : ℕ := (p.2 * p.2).toNat
    have hd1 : (d1 : ℤ) = p.1 * p.1 := Int.toNat_of_nonneg (mul_self_nonneg p.1)
    have hd2 : (d2 : ℤ) = p.2 * p.2 := Int.toNat_of_nonneg (mul_self_nonneg p.2)
    have hdm : a * d1 + b * d2 = n := by
      rw [← hd1, ← hd2] at hp
      exact_mod_cast hp
    rw [Finset.sum_eq_single (a * d1, b * d2)]
    · have hcond : (a ∣ a * d1 ∧ b ∣ b * d2) ∧
          (p.1 * p.1 = ((a * d1 / a : ℕ) : ℤ) ∧ p.2 * p.2 = ((b * d2 / b : ℕ) : ℤ)) := by
        refine ⟨⟨⟨d1, rfl⟩, ⟨d2, rfl⟩⟩, ?_, ?_⟩
        · rw [Nat.mul_div_cancel_left d1 (Nat.pos_of_ne_zero ha), hd1]
        · rw [Nat.mul_div_cancel_left d2 (Nat.pos_of_ne_zero hb), hd2]
      rw [ite_eq_left hcond]
    · intro kl _ hne
      apply ite_eq_right
      rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, h1, h2⟩
      rw [hi, Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)] at h1
      rw [hj, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hb)] at h2
      have hi' : i = d1 := by omega
      have hj' : j = d2 := by omega
      exact hne (Prod.ext (by rw [hi, hi']) (by rw [hj, hj']))
    · intro hnot
      exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    apply ite_eq_right
    rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, h1, h2⟩
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [hi, Nat.mul_div_cancel_left i (Nat.pos_of_ne_zero ha)] at h1
    rw [hj, Nat.mul_div_cancel_left j (Nat.pos_of_ne_zero hb)] at h2
    have heq : (a : ℤ) * (p.1 * p.1) + (b : ℤ) * (p.2 * p.2) = (n : ℤ) := by
      rw [h1, h2]; exact_mod_cast (by omega : a * i + b * j = n)
    exact hp heq

/-- Double-sum coefficient formula for the RHS of `LN_p236_id23`: `2 * coeff n RHS = R39 n`. -/
private lemma two_mul_coeff_rhs_id23 (n : ℕ) :
    2 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) *
          (negSubst ℤ (ramanujanPhi ℤ)).expand 13 (by decide) -
        negSubst ℤ (ramanujanPhi ℤ) *
          (negSubst ℤ (ramanujanPhi ℤ)).expand 39 (by decide)).coeff n = R39 n := by
  have hexp1 : (negSubst ℤ (ramanujanPhi ℤ)).expand 1 (by decide) = negSubst ℤ (ramanujanPhi ℤ) := by
    ext k; simp
  set B : ℤ := 40 * (n : ℤ) + 40
  have hB : (n : ℤ) ≤ B := by simp only [B]; omega
  have h1 := coeff_negPhi_expand_mul (a := 3) (b := 13) (by decide) (by decide) n hB
  have h2 := coeff_negPhi_expand_mul (a := 1) (b := 39) (by decide) (by decide) n hB
  rw [hexp1] at h2
  rw [map_sub, mul_sub, h1, h2, Finset.mul_sum, Finset.mul_sum]
  unfold R39
  dsimp only
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Nat.cast_ofNat]
    split_ifs with h <;> simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    split_ifs with h <;> simp

/-- Double-sum coefficient formula for the LHS of `LN_p236_id23`: `2 * coeff n LHS = LP39 n`. -/
private lemma two_mul_coeff_lhs_id23 (n : ℕ) :
    let P39 : ℤ⟦X⟧ :=
      jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 39 (by decide) +
        X ^ 8 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 39 (by decide))
    2 * (2 * X * P39).coeff n = LP39 n := by
  intro P39
  have h2X : 2 * (2 * X * P39).coeff n = 4 * (X * P39).coeff n := by
    rw [mul_assoc, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    ring
  rw [h2X]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, mul_zero]
    symm
    unfold LP39
    refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun ⟨h1, _, hsq⟩ ↦ ?_
    have hpos := sq_pos_of_odd h1
    have hnonneg : 0 ≤ p.2 * p.2 := mul_self_nonneg p.2
    simp only [Nat.cast_zero, mul_zero] at hsq
    omega
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [P39, map_add, mul_add]
    unfold LP39
    set B : ℤ := 40 * ((m + 1 : ℕ) : ℤ) + 40
    have hB_ge : 40 * (m : ℤ) + 40 ≤ B := by simp only [B]; push_cast; omega
    have hGG : 4 * (jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 39 (by decide)).coeff m =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
              p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
          then s20 p.1 * s20 p.2 else 0 := by
      rw [PowerSeries.coeff_mul, Finset.mul_sum]
      have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal m,
          4 * ((jtpPowSeries ℤ 5 2).coeff kl.1 *
            ((jtpPowSeries ℤ 5 2).expand 39 (by decide)).coeff kl.2) =
          if 39 ∣ kl.2 then
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              if ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                 ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 1)
              then s20 p.1 * s20 p.2 else 0
          else 0 := by
        intro kl hkl
        have hsum : kl.1 + kl.2 = m := HasAntidiagonal.mem_antidiagonal.mp hkl
        by_cases h39 : 39 ∣ kl.2
        · rw [ite_eq_left h39]
          obtain ⟨j, hj⟩ := h39
          have hdiv : kl.2 / 39 = j := by omega
          rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv]
          have h1 := two_mul_coeff_jtpPowSeries_5_2 (d := kl.1) (B := B) (by omega)
          have h2 := two_mul_coeff_jtpPowSeries_5_2 (d := j) (B := B) (by omega)
          calc 4 * ((jtpPowSeries ℤ 5 2).coeff kl.1 * (jtpPowSeries ℤ 5 2).coeff j)
              = (2 * (jtpPowSeries ℤ 5 2).coeff kl.1) * (2 * (jtpPowSeries ℤ 5 2).coeff j) := by ring
            _ = (∑ u ∈ Finset.Icc (-B) B,
                  if (u % 10 = 1 ∨ u % 10 = 9) ∧ u * u = 40 * (kl.1 : ℤ) + 1 then s20 u else 0) *
                (∑ v ∈ Finset.Icc (-B) B,
                  if (v % 10 = 1 ∨ v % 10 = 9) ∧ v * v = 40 * (j : ℤ) + 1 then s20 v else 0) := by
                rw [h1, h2]
            _ = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                  (if (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1
                    then s20 p.1 else 0) *
                  (if (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * (j : ℤ) + 1
                    then s20 p.2 else 0) := by
                rw [Finset.sum_mul_sum, Finset.sum_product]
            _ = _ := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                split_ifs <;> simp_all
        · rw [ite_eq_right h39, PowerSeries.coeff_expand_of_not_dvd 39 (by decide) _ h39,
            mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hstep]
      have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal m,
            if 39 ∣ kl.2 then
              ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                if ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                   ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 1)
                then s20 p.1 * s20 p.2 else 0
            else 0) =
          ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
            ∑ kl ∈ HasAntidiagonal.antidiagonal m,
              if 39 ∣ kl.2 ∧
                 ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 1) ∧
                 ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 1)
              then s20 p.1 * s20 p.2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        split_ifs with h39
        · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h39]
        · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h39]
      rw [hcomm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : (p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
      · rw [ite_eq_left hp]
        rcases hp with ⟨hp1, hp2, hsq⟩
        have h40_1 : 40 ∣ (p.1 * p.1 - 1) := dvd_40_sq_sub_one hp1
        have h40_2 : 40 ∣ (p.2 * p.2 - 1) := dvd_40_sq_sub_one hp2
        have hnn1 : 0 ≤ (p.1 * p.1 - 1) / 40 := by
          have := sq_pos_of_odd (a := p.1) (by omega); omega
        have hnn2 : 0 ≤ (p.2 * p.2 - 1) / 40 := by
          have := sq_pos_of_odd (a := p.2) (by omega); omega
        set d1 : ℕ := ((p.1 * p.1 - 1) / 40).toNat
        set d2 : ℕ := ((p.2 * p.2 - 1) / 40).toNat
        have hd1 : p.1 * p.1 = 40 * (d1 : ℤ) + 1 := by
          obtain ⟨t, ht⟩ := h40_1
          have : (d1 : ℤ) = t := by simp only [d1]; omega
          omega
        have hd2 : p.2 * p.2 = 40 * (d2 : ℤ) + 1 := by
          obtain ⟨t, ht⟩ := h40_2
          have : (d2 : ℤ) = t := by simp only [d2]; omega
          omega
        have hdm : d1 + 39 * d2 = m := by push_cast at hsq; omega
        rw [Finset.sum_eq_single (d1, 39 * d2)]
        · have hcond : 39 ∣ 39 * d2 ∧
              ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ p.1 * p.1 = 40 * (d1 : ℤ) + 1) ∧
              ((p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧ p.2 * p.2 = 40 * ((39 * d2 / 39 : ℕ) : ℤ) + 1) := by
            refine ⟨⟨d2, rfl⟩, ⟨hp1, hd1⟩, ⟨hp2, ?_⟩⟩
            rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
          rw [ite_eq_left hcond]
        · intro kl _ hne
          apply ite_eq_right
          rintro ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩
          have hkl1 : kl.1 = d1 := by omega
          have hj2 : j = d2 := by
            rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2; omega
          exact hne (Prod.ext hkl1 (by omega))
        · intro hnot
          exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
      · rw [ite_eq_right hp]
        refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        apply ite_eq_right
        rintro ⟨⟨j, hj⟩, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
        rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
        apply hp
        refine ⟨hp1, hp2, ?_⟩
        push_cast; omega
    have hHH : 4 * (X ^ 8 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 39 (by decide))).coeff m =
        ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
          if (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
              p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
          then s20 p.1 * s20 p.2 else 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      by_cases hm8 : 8 ≤ m
      · rw [ite_eq_left hm8, PowerSeries.coeff_mul, Finset.mul_sum]
        have hstep : ∀ kl ∈ HasAntidiagonal.antidiagonal (m - 8),
            4 * ((jtpPowSeries ℤ 5 1).coeff kl.1 *
              ((jtpPowSeries ℤ 5 1).expand 39 (by decide)).coeff kl.2) =
            if 39 ∣ kl.2 then
              ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                if ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                   ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 9)
                then s20 p.1 * s20 p.2 else 0
            else 0 := by
          intro kl hkl
          have hsum : kl.1 + kl.2 = m - 8 := HasAntidiagonal.mem_antidiagonal.mp hkl
          by_cases h39 : 39 ∣ kl.2
          · rw [ite_eq_left h39]
            obtain ⟨j, hj⟩ := h39
            have hdiv : kl.2 / 39 = j := by omega
            rw [hj, PowerSeries.coeff_expand_mul, ← hj, hdiv]
            have h1 := two_mul_coeff_jtpPowSeries_5_1 (d := kl.1) (B := B) (by omega)
            have h2 := two_mul_coeff_jtpPowSeries_5_1 (d := j) (B := B) (by omega)
            calc 4 * ((jtpPowSeries ℤ 5 1).coeff kl.1 * (jtpPowSeries ℤ 5 1).coeff j)
                = (2 * (jtpPowSeries ℤ 5 1).coeff kl.1) * (2 * (jtpPowSeries ℤ 5 1).coeff j) := by ring
              _ = (∑ u ∈ Finset.Icc (-B) B,
                    if (u % 10 = 3 ∨ u % 10 = 7) ∧ u * u = 40 * (kl.1 : ℤ) + 9 then s20 u else 0) *
                  (∑ v ∈ Finset.Icc (-B) B,
                    if (v % 10 = 3 ∨ v % 10 = 7) ∧ v * v = 40 * (j : ℤ) + 9 then s20 v else 0) := by
                  rw [h1, h2]
              _ = ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                    (if (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9
                      then s20 p.1 else 0) *
                    (if (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * (j : ℤ) + 9
                      then s20 p.2 else 0) := by
                  rw [Finset.sum_mul_sum, Finset.sum_product]
              _ = _ := by
                  refine Finset.sum_congr rfl fun p _ ↦ ?_
                  split_ifs <;> simp_all
          · rw [ite_eq_right h39, PowerSeries.coeff_expand_of_not_dvd 39 (by decide) _ h39,
              mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hstep]
        have hcomm : (∑ kl ∈ HasAntidiagonal.antidiagonal (m - 8),
              if 39 ∣ kl.2 then
                ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
                  if ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                     ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 9)
                  then s20 p.1 * s20 p.2 else 0
              else 0) =
            ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
              ∑ kl ∈ HasAntidiagonal.antidiagonal (m - 8),
                if 39 ∣ kl.2 ∧
                   ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (kl.1 : ℤ) + 9) ∧
                   ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((kl.2 / 39 : ℕ) : ℤ) + 9)
                then s20 p.1 * s20 p.2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun kl _ ↦ ?_
          split_ifs with h39
          · refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h39]
          · refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm; simp [h39]
        rw [hcomm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : (p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
        · rw [ite_eq_left hp]
          rcases hp with ⟨hp1, hp2, hsq⟩
          have h40_1 : 40 ∣ (p.1 * p.1 - 9) := dvd_40_sq_sub_nine hp1
          have h40_2 : 40 ∣ (p.2 * p.2 - 9) := dvd_40_sq_sub_nine hp2
          have hnn1 : 0 ≤ (p.1 * p.1 - 9) / 40 := by
            have := sq_ge_nine_of_mod_ten hp1; omega
          have hnn2 : 0 ≤ (p.2 * p.2 - 9) / 40 := by
            have := sq_ge_nine_of_mod_ten hp2; omega
          set d1 : ℕ := ((p.1 * p.1 - 9) / 40).toNat
          set d2 : ℕ := ((p.2 * p.2 - 9) / 40).toNat
          have hd1 : p.1 * p.1 = 40 * (d1 : ℤ) + 9 := by
            obtain ⟨t, ht⟩ := h40_1
            have : (d1 : ℤ) = t := by simp only [d1]; omega
            omega
          have hd2 : p.2 * p.2 = 40 * (d2 : ℤ) + 9 := by
            obtain ⟨t, ht⟩ := h40_2
            have : (d2 : ℤ) = t := by simp only [d2]; omega
            omega
          have hdm : d1 + 39 * d2 = m - 8 := by push_cast at hsq; omega
          rw [Finset.sum_eq_single (d1, 39 * d2)]
          · have hcond : 39 ∣ 39 * d2 ∧
                ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ p.1 * p.1 = 40 * (d1 : ℤ) + 9) ∧
                ((p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧ p.2 * p.2 = 40 * ((39 * d2 / 39 : ℕ) : ℤ) + 9) := by
              refine ⟨⟨d2, rfl⟩, ⟨hp1, hd1⟩, ⟨hp2, ?_⟩⟩
              rw [Nat.mul_div_cancel_left d2 (by decide), hd2]
            rw [ite_eq_left hcond]
          · intro kl _ hne
            apply ite_eq_right
            rintro ⟨⟨j, hj⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩
            have hkl1 : kl.1 = d1 := by omega
            have hj2 : j = d2 := by
              rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2; omega
            exact hne (Prod.ext hkl1 (by omega))
          · intro hnot
            exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hdm) hnot
        · rw [ite_eq_right hp]
          refine Finset.sum_eq_zero fun kl hkl ↦ ?_
          apply ite_eq_right
          rintro ⟨⟨j, hj⟩, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
          have hsum := HasAntidiagonal.mem_antidiagonal.mp hkl
          rw [hj, Nat.mul_div_cancel_left j (by decide)] at h2
          apply hp
          refine ⟨hp1, hp2, ?_⟩
          push_cast; omega
      · rw [ite_eq_right hm8, mul_zero]
        refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
        apply ite_eq_right
        rintro ⟨hp1, hp2, hsq⟩
        have hge1 := sq_ge_nine_of_mod_ten hp1
        have hge2 := sq_ge_nine_of_mod_ten hp2
        push_cast at hsq
        omega
    rw [hGG, hHH, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hsq : p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
        p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)
    · rw [ite_eq_left hsq]
      rcases hsq with ⟨h1, h2, hsum⟩
      have h5 : (p.1 * p.1 + 19 * (p.2 * p.2)) % 5 = 0 := by omega
      have h10 := mod10_cases_of_sq_add_19_sq h1 h2 h5
      rcases h10 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hnot : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_left ⟨ha, hb, hsum⟩, ite_eq_right hnot, add_zero]
      · have hnot : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_right hnot, ite_eq_left ⟨ha, hb, hsum⟩, zero_add]
      · have hs0 : s20 p.1 = 0 := by
          unfold s20
          have : p.1 % 20 = 5 ∨ p.1 % 20 = 15 := by omega
          rcases this with h | h <;> simp [h]
        have hnot1 : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        have hnot3 : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
            p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := fun h ↦ by omega
        rw [ite_eq_right hnot1, ite_eq_right hnot3, hs0, zero_mul, add_zero]
    · rw [ite_eq_right hsq]
      have hnot1 : ¬ ((p.1 % 10 = 1 ∨ p.1 % 10 = 9) ∧ (p.2 % 10 = 1 ∨ p.2 % 10 = 9) ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := by
        rintro ⟨ha, hb, hs⟩; exact hsq ⟨by omega, by omega, hs⟩
      have hnot3 : ¬ ((p.1 % 10 = 3 ∨ p.1 % 10 = 7) ∧ (p.2 % 10 = 3 ∨ p.2 % 10 = 7) ∧
          p.1 * p.1 + 39 * (p.2 * p.2) = 40 * ((m + 1 : ℕ) : ℤ)) := by
        rintro ⟨ha, hb, hs⟩; exact hsq ⟨by omega, by omega, hs⟩
      rw [ite_eq_right hnot1, ite_eq_right hnot3, add_zero]

/-- Master integer theta-series form of `LN_p236_id23` in `ℤ⟦X⟧`. -/
theorem ln_p236_id23_theta_int :
    2 * X * (jtpPowSeries ℤ 5 2 * (jtpPowSeries ℤ 5 2).expand 39 (by decide) +
        X ^ 8 * (jtpPowSeries ℤ 5 1 * (jtpPowSeries ℤ 5 1).expand 39 (by decide))) =
      (negSubst ℤ (ramanujanPhi ℤ)).expand 3 (by decide) *
        (negSubst ℤ (ramanujanPhi ℤ)).expand 13 (by decide) -
      negSubst ℤ (ramanujanPhi ℤ) * (negSubst ℤ (ramanujanPhi ℤ)).expand 39 (by decide) := by
  ext n
  have hL := two_mul_coeff_lhs_id23 n
  have hR := two_mul_coeff_rhs_id23 n
  have hEq := LP39_eq_R39 n
  dsimp only at hL
  omega

/--
Catalog ID: LN_p236_id23
**Ramanujan's Level-39 Theta-Product Identity** (Book p. 236, lines 24 & 26; Berndt et al.
Entry 3.19, second equality), expressed faithfully over any commutative ring `R` (clearing `2 x`):
$$2 x \big(G(x) G(x^{39}) + x^8 H(x) H(x^{39})\big) f(-x) f(-x^{39})
  = \phi(-x^3) \phi(-x^{13}) - \phi(-x) \phi(-x^{39}).$$
Proved completely elementarily via 2-adic lattice bijections and involutions on the binary quadratic
forms `u² + 39 v²` and `3 r² + 13 s²` (zero `sorry`, zero custom axioms).
-/
theorem ln_p236_id23 (R : Type*) [CommRing R] :
    2 * X * ((rogersG R * (rogersG R).expand 39 (by decide) +
        X ^ 8 * (rogersH R * (rogersH R).expand 39 (by decide))) *
        eulerProd R * eulerProdPow R 39) =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
        (negSubst R (ramanujanPhi R)).expand 13 (by decide) -
      negSubst R (ramanujanPhi R) * (negSubst R (ramanujanPhi R)).expand 39 (by decide) := by
  have htheta :
      2 * X * (jtpPowSeries R 5 2 * (jtpPowSeries R 5 2).expand 39 (by decide) +
          X ^ 8 * (jtpPowSeries R 5 1 * (jtpPowSeries R 5 1).expand 39 (by decide))) =
        (negSubst R (ramanujanPhi R)).expand 3 (by decide) *
          (negSubst R (ramanujanPhi R)).expand 13 (by decide) -
        negSubst R (ramanujanPhi R) * (negSubst R (ramanujanPhi R)).expand 39 (by decide) := by
    have hZ := congrArg (PowerSeries.map (Int.castRingHom R)) ln_p236_id23_theta_int
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat, map_expand, map_negSubst,
      map_jtpPowSeries, map_ramanujanPhi] using hZ
  have hG39 : (rogersG R).expand 39 (by decide) * eulerProdPow R 39 =
      (jtpPowSeries R 5 2).expand 39 (by decide) := by
    rw [eulerProdPow_eq_expand R (by decide), ← map_mul, rogersG_mul_eulerProd_eq_theta]
  have hH39 : (rogersH R).expand 39 (by decide) * eulerProdPow R 39 =
      (jtpPowSeries R 5 1).expand 39 (by decide) := by
    rw [eulerProdPow_eq_expand R (by decide), ← map_mul, rogersH_mul_eulerProd_eq_theta]
  rw [← htheta]
  calc 2 * X * ((rogersG R * (rogersG R).expand 39 (by decide) +
          X ^ 8 * (rogersH R * (rogersH R).expand 39 (by decide))) *
          eulerProd R * eulerProdPow R 39)
      = 2 * X * ((rogersG R * eulerProd R) * ((rogersG R).expand 39 (by decide) * eulerProdPow R 39) +
          X ^ 8 * ((rogersH R * eulerProd R) * ((rogersH R).expand 39 (by decide) * eulerProdPow R 39))) := by
        ring
    _ = 2 * X * (jtpPowSeries R 5 2 * (jtpPowSeries R 5 2).expand 39 (by decide) +
          X ^ 8 * (jtpPowSeries R 5 1 * (jtpPowSeries R 5 1).expand 39 (by decide))) := by
        rw [rogersG_mul_eulerProd_eq_theta, rogersH_mul_eulerProd_eq_theta, hG39, hH39]

end Level39_LN_p236_id22_id23

end LostNotebook.FortyIdentities.ModularEta
