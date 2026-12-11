/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.FortyIdentities.ModularEta19

/-!
# Level-39 Eta-Quotient Identity (`LN_p236_id23`): Lattice Arithmetic & 2-Adic Scaling

Sign weights (`t20`), mod-40 indicator factorizations, lattice sums (`LP39`, `LQ39`, `R39`),
and 2-adic scaling / 4-divisibility lemmas for the level-39 quadratic forms `u² + 39 v²` and
`3 r² + 13 s²`.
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

lemma mod16_sq_add_39_sq (a b : ℤ) :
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

lemma mod5_sub_or_add_of_sq_add_39_sq {a b : ℤ} (h5 : (a * a + 39 * (b * b)) % 5 = 0) :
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
lemma two_pow_of_mul_mod {x y : ℤ} {r : ℕ} (hr : 1 ≤ r)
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
lemma sum_eq_zero_of_sign_reversing_bij {α : Type*} [DecidableEq α] (S : Finset α)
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

lemma sq_mod_8_of_odd {a : ℤ} (h : a % 2 = 1) : (a * a) % 8 = 1 := by
  set q := a / 2
  have ha : a = 2 * q + 1 := by omega
  have hfac : a * a = 4 * (q * (q + 1)) + 1 := by rw [ha]; ring
  obtain ⟨t, ht⟩ := (Int.even_mul_succ_self q).two_dvd
  rw [hfac, ht]; omega

lemma sum_3_13_mod_2 (a b : ℤ) : (3 * (a * a) + 13 * (b * b)) % 2 = (a + b) % 2 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
  rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
  (ring_nf; omega)

lemma sum_1_39_mod_2 (a b : ℤ) : (a * a + 39 * (b * b)) % 2 = (a + b) % 2 := by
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
lemma R39_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) : R39 n = 0 := by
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
lemma R39_four_mul : ∀ m : ℕ, R39 (4 * m) = -R39 m := by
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


end Level39_LN_p236_id22_id23

end LostNotebook.FortyIdentities.ModularEta
