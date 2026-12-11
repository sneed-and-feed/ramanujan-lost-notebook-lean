/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.LowCoeff

/-!
# Wave 3A Slice 2: Book pp. 36–39 Mod-3 Partial Theta Identities and Three Ramanujan Slips

This module formalizes six catalog entries from `catalog/pages/lost_notebook_partial_theta.json`
over any commutative ring `R` (with specializations to `ℤ` and `ℚ` for the manuscript slips):

* **`LN_p038_pt_dissect_slip`** (Book p. 38, eq. (ii)):
  Formal disproof of Ramanujan's parameter slip `dissect 3 1 (ψ_a(x)) = a ψ_a(x³)` via
  `LostNotebook.Core.LowCoeff` (`Low3`, exact degree-3 discrepancy `a⁴ - a²`, equal to `12`
  at `a = 2 ∈ ℤ` and `-3/16` at `a = 1/2 ∈ ℚ`), together with the proof of the exact corrected
  3-dissection `dissect 3 1 (ψ_a(x)) = a ψ_{a³}(x³)` (and `dissect 3 2 (ψ_a(x)) = 0`).
* **`LN_p038_pt_mod3_1_slip`** (Book p. 38, third entry):
  Proof of the exact corrected mod-3 partial-theta Eulerian identity (via a universal 2-parameter
  `q`-difference identity and `rogers_fine_identity`), plus formal disproof of Ramanujan's literal
  `ψ_a(x⁹)` slip (exact degree-10 discrepancy `9/32` at `a = 1/2 ∈ ℚ` and `-36` at `a = 2 ∈ ℤ`).
* **`LN_p038_pt_mod3_2_slip`** (Book p. 38, fourth entry):
  Proof of the twin corrected mod-3 partial-theta Eulerian identity and formal disproof of the
  inherited `ψ_a(x⁹)` slip (exact degree-10 discrepancy `-9/32` at `a = 1/2 ∈ ℚ`).
* **`LN_p039_pt_sum`** (Book p. 39, second entry):
  Sum of the two mod-3 partial-theta Eulerian series (where the `±½(ψ_a(x) - 3ax ψ_{a³}(x⁹))`
  terms cancel cleanly), yielding `1 - a²x³ + a³x⁶ - a⁵x¹⁵ + a⁶x²¹ - ⋯`.
* **`LN_p036_pt_bot`** (Book p. 36, bottom entry):
  Parametric Rogers–Fine identity relating `∑ (-1)^n a^{2n} x^{n²} / (a²x²; x²)_n` to
  `1 - a ∑_{n≥1} a^n x^n / (-ax; x)_n`.
* **`LN_p037_pt_bot`** (Book p. 37, bottom entry):
  False-theta Eulerian identity `∑ (-1)^n (x^{6n²+4n} + x^{6n²+8n+2}) = ∑ x^n / (-x; x²)_{n+1}`,
  proved by combining `rogers_fine_identity` with our master mod-3 theorem at `(c, y) = (-x², x⁴)`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.Wave3.PartialThetaMod3

open LostNotebook LostNotebook.Core.LowCoeff

/-! ### Section 1: Parametric Partial Theta `ψ_a(x)` and Exact Mod-3 Dissection -/

section PartialThetaPsi

variable {R : Type*} [CommRing R]

open Classical in
/-- Parametric triangular partial theta series `ψ_a(x) = ∑_{n ≥ 0} a^n x^{n(n+1)/2}` in `R⟦X⟧`. -/
noncomputable def partialThetaPsi (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ if h : ∃ n : ℕ, triNat n = d then a ^ h.choose else 0

open Classical in
@[simp]
theorem coeff_partialThetaPsi (a : R) (d : ℕ) :
    (partialThetaPsi a).coeff d = if h : ∃ n : ℕ, triNat n = d then a ^ h.choose else 0 :=
  PowerSeries.coeff_mk d _

theorem coeff_partialThetaPsi_triNat (a : R) (n : ℕ) :
    (partialThetaPsi a).coeff (triNat n) = a ^ n := by
  classical
  rw [coeff_partialThetaPsi]
  have hex : ∃ k : ℕ, triNat k = triNat n := ⟨n, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact triNat_injective hex.choose_spec

theorem coeff_partialThetaPsi_of_not_triNat (a : R) {d : ℕ} (h : ¬ ∃ n : ℕ, triNat n = d) :
    (partialThetaPsi a).coeff d = 0 := by
  classical
  rw [coeff_partialThetaPsi, dite_eq_right h]

theorem partialThetaPsi_one : partialThetaPsi (1 : R) = ramanujanPsi R := by
  classical
  ext d
  rw [coeff_partialThetaPsi, coeff_ramanujanPsi]
  split_ifs with h <;> simp

lemma triNat_le_self_mul (n : ℕ) : n ≤ triNat n := by
  have h := two_mul_triNat n
  nlinarith

lemma triNat_three_mul (m : ℕ) : triNat (3 * m) = 3 * (m * (3 * m + 1) / 2) := by
  have h1 := two_mul_triNat (3 * m)
  have h2 : 2 ∣ m * (3 * m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  have h3 := Nat.mul_div_cancel' h2
  nlinarith

lemma triNat_three_mul_add_one (m : ℕ) : triNat (3 * m + 1) = 9 * triNat m + 1 := by
  have h1 := two_mul_triNat (3 * m + 1)
  have h2 := two_mul_triNat m
  nlinarith

lemma triNat_three_mul_add_two (m : ℕ) : triNat (3 * m + 2) = 3 * ((3 * m + 2) * (m + 1) / 2) := by
  have h1 := two_mul_triNat (3 * m + 2)
  have h2 : 2 ∣ (3 * m + 2) * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(3 * k + 1) * (k + k + 1), by ring⟩
    · exact ⟨(3 * (2 * k + 1) + 2) * (k + 1), by ring⟩
  have h3 := Nat.mul_div_cancel' h2
  nlinarith

lemma triNat_mod_three_ne_two (n : ℕ) : triNat n % 3 ≠ 2 := by
  have hdiv := Nat.div_add_mod n 3
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  set m := n / 3
  interval_cases hr : n % 3
  · have hn : n = 3 * m := by omega
    rw [hn, triNat_three_mul]; omega
  · have hn : n = 3 * m + 1 := by omega
    rw [hn, triNat_three_mul_add_one]; omega
  · have hn : n = 3 * m + 2 := by omega
    rw [hn, triNat_three_mul_add_two]; omega

lemma low_partialThetaPsi (a : R) : Low (partialThetaPsi a) 1 a := by
  refine ⟨?_, ?_⟩
  · simpa [triNat] using coeff_partialThetaPsi_triNat a 0
  · simpa [triNat] using coeff_partialThetaPsi_triNat a 1

lemma low3_partialThetaPsi (a : R) : Low3 (partialThetaPsi a) 1 a 0 (a ^ 2) := by
  have hlow := low_partialThetaPsi a
  refine ⟨hlow.1, hlow.2, ?_, ?_⟩
  · apply coeff_partialThetaPsi_of_not_triNat
    rintro ⟨n, hn⟩
    have h2 := two_mul_triNat n
    rw [hn] at h2
    rcases n with _ | _ | n <;> nlinarith
  · simpa [triNat] using coeff_partialThetaPsi_triNat a 2

lemma low3_dissect_one_partialThetaPsi (a : R) :
    Low3 (dissect 3 1 (partialThetaPsi a)) a 0 0 (a ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_dissect]
    simpa [triNat] using coeff_partialThetaPsi_triNat a 1
  · rw [coeff_dissect]
    apply coeff_partialThetaPsi_of_not_triNat
    rintro ⟨n, hn⟩
    have h2 := two_mul_triNat n
    rw [hn] at h2
    rcases n with _ | _ | _ | n <;> nlinarith
  · rw [coeff_dissect]
    apply coeff_partialThetaPsi_of_not_triNat
    rintro ⟨n, hn⟩
    have h2 := two_mul_triNat n
    rw [hn] at h2
    rcases n with _ | _ | _ | _ | n <;> nlinarith
  · rw [coeff_dissect]
    simpa [triNat] using coeff_partialThetaPsi_triNat a 4

lemma low3_dissect_one_slip_rhs (a : R) :
    Low3 (PowerSeries.C a * (partialThetaPsi a).expand 3 (by decide)) a 0 0 (a ^ 2) := by
  have hexp := low3_expand_three (low_partialThetaPsi a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_C_mul, hexp.1, mul_one]
  · rw [PowerSeries.coeff_C_mul, hexp.2.1, mul_zero]
  · rw [PowerSeries.coeff_C_mul, hexp.2.2.1, mul_zero]
  · rw [PowerSeries.coeff_C_mul, hexp.2.2.2, sq]

/-- Book p. 38, eq. (i): the `3m + 2` dissection of `ψ_a(x)` vanishes identically over any `R`. -/
theorem dissect_two_partialThetaPsi (a : R) :
    dissect 3 2 (partialThetaPsi a) = 0 := by
  ext d
  rw [coeff_dissect, map_zero]
  apply coeff_partialThetaPsi_of_not_triNat
  rintro ⟨n, hn⟩
  have hmod := triNat_mod_three_ne_two n
  omega

/-- Catalog ID: LN_p038_pt_dissect_slip
Corrected general-`a` form of Book p. 38, eq. (ii) over any commutative ring `R`:
extracting the `3d + 1` coefficients of `ψ_a(x) = ∑_{n≥0} a^n x^{n(n+1)/2}` yields
`a * ψ_{a³}(x³)` (corresponding to `3 a x ψ_{a³}(x⁹)` in root-of-unity form, NOT `3 a x ψ_a(x⁹)`). -/
theorem LN_p038_pt_dissect_corrected (a : R) :
    dissect 3 1 (partialThetaPsi a) =
      PowerSeries.C a * (partialThetaPsi (a ^ 3)).expand 3 (by decide) := by
  ext d
  rw [coeff_dissect, PowerSeries.coeff_C_mul]
  by_cases hdiv : 3 ∣ d
  · obtain ⟨k, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul]
    by_cases hk : ∃ m : ℕ, triNat m = k
    · obtain ⟨m, rfl⟩ := hk
      have htri : 3 * (3 * triNat m) + 1 = triNat (3 * m + 1) := by
        rw [triNat_three_mul_add_one]; ring
      rw [htri, coeff_partialThetaPsi_triNat, coeff_partialThetaPsi_triNat, pow_succ', pow_mul]
    · rw [coeff_partialThetaPsi_of_not_triNat (a ^ 3) hk, mul_zero]
      apply coeff_partialThetaPsi_of_not_triNat
      rintro ⟨n, hn⟩
      have hdiv3 := Nat.div_add_mod n 3
      have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
      set m := n / 3
      interval_cases hr : n % 3
      · have hne : n = 3 * m := by omega
        rw [hne, triNat_three_mul] at hn; omega
      · have hne : n = 3 * m + 1 := by omega
        rw [hne, triNat_three_mul_add_one] at hn
        exact hk ⟨m, by omega⟩
      · have hne : n = 3 * m + 2 := by omega
        rw [hne, triNat_three_mul_add_two] at hn; omega
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ hdiv, mul_zero]
    apply coeff_partialThetaPsi_of_not_triNat
    rintro ⟨n, hn⟩
    have hdiv3 := Nat.div_add_mod n 3
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    set m := n / 3
    interval_cases hr : n % 3
    · have hne : n = 3 * m := by omega
      rw [hne, triNat_three_mul] at hn; omega
    · have hne : n = 3 * m + 1 := by omega
      rw [hne, triNat_three_mul_add_one] at hn
      exact hdiv ⟨triNat m, by omega⟩
    · have hne : n = 3 * m + 2 := by omega
      rw [hne, triNat_three_mul_add_two] at hn; omega

/-- Catalog ID: LN_p038_pt_dissect_slip
Exact degree-3 discrepancy of Ramanujan's Book p. 38, eq. (ii) parameter slip over any
commutative ring `R`, computed via `LostNotebook.Core.LowCoeff.Low3`:
`(dissect 3 1 (ψ_a(x)) - a ψ_a(x³)).coeff 3 = a⁴ - a²`. -/
theorem LN_p038_pt_dissect_slip_coeff_three (a : R) :
    (dissect 3 1 (partialThetaPsi a) -
      PowerSeries.C a * (partialThetaPsi a).expand 3 (by decide)).coeff 3 = a ^ 4 - a ^ 2 := by
  have h := (low3_dissect_one_partialThetaPsi a).sub (low3_dissect_one_slip_rhs a)
  exact h.2.2.2

/-- Catalog ID: LN_p038_pt_dissect_slip
Formal disproof of Ramanujan's Book p. 38, eq. (ii) parameter slip for any `a : R` with
`a⁴ ≠ a²`, via `ne_of_low3_coeff_three_ne`. -/
theorem LN_p038_pt_dissect_slip_disproof {a : R} (ha : a ^ 4 ≠ a ^ 2) :
    dissect 3 1 (partialThetaPsi a) ≠
      PowerSeries.C a * (partialThetaPsi a).expand 3 (by decide) :=
  ne_of_low3_coeff_three_ne (low3_dissect_one_partialThetaPsi a) (low3_dissect_one_slip_rhs a) ha

/-- Catalog ID: LN_p038_pt_dissect_slip
Concrete disproof over `ℤ` at `a = 2` (exact degree-3 discrepancy `2⁴ - 2² = 12 ≠ 0`). -/
theorem LN_p038_pt_dissect_slip_disproof_int :
    dissect 3 1 (partialThetaPsi (2 : ℤ)) ≠
      PowerSeries.C (2 : ℤ) * (partialThetaPsi (2 : ℤ)).expand 3 (by decide) :=
  LN_p038_pt_dissect_slip_disproof (by norm_num)

/-- Catalog ID: LN_p038_pt_dissect_slip
Concrete disproof over `ℚ` at the catalog test point `a = 1/2` (exact degree-3 discrepancy
`-3/16 ≠ 0`, matching `cas_discrepancy`). -/
theorem LN_p038_pt_dissect_slip_disproof_rat :
    dissect 3 1 (partialThetaPsi ((1 : ℚ) / 2)) ≠
      PowerSeries.C ((1 : ℚ) / 2) * (partialThetaPsi ((1 : ℚ) / 2)).expand 3 (by decide) :=
  LN_p038_pt_dissect_slip_disproof (by norm_num)

/-- The `n ≡ 0 (mod 3)` slice of `ψ_a(x)`: `∑_{m≥0} a^{3m} x^{3m(3m+1)/2}`. -/
noncomputable def psiMod3_0 (a : R) : R⟦X⟧ :=
  psSum fun m ↦ PowerSeries.C (a ^ (3 * m)) * (X : R⟦X⟧) ^ triNat (3 * m)

/-- The `n ≡ 1 (mod 3)` slice of `ψ_a(x)`: `∑_{m≥0} a^{3m+1} x^{(3m+1)(3m+2)/2}`. -/
noncomputable def psiMod3_1 (a : R) : R⟦X⟧ :=
  psSum fun m ↦ PowerSeries.C (a ^ (3 * m + 1)) * (X : R⟦X⟧) ^ triNat (3 * m + 1)

/-- The `n ≡ 2 (mod 3)` slice of `ψ_a(x)`: `∑_{m≥0} a^{3m+2} x^{(3m+2)(3m+3)/2}`. -/
noncomputable def psiMod3_2 (a : R) : R⟦X⟧ :=
  psSum fun m ↦ PowerSeries.C (a ^ (3 * m + 2)) * (X : R⟦X⟧) ^ triNat (3 * m + 2)

lemma psiMod3_1_eq (a : R) :
    psiMod3_1 a = PowerSeries.C a * X * (partialThetaPsi (a ^ 3)).expand 9 (by decide) := by
  ext d
  rw [psiMod3_1, coeff_psSum, map_sum, mul_assoc, PowerSeries.coeff_C_mul]
  cases d with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add,
      show triNat 1 = 1 by rfl, pow_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right (by decide : (0 : ℕ) ≠ 1), mul_zero, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    have hterm : ∀ m ∈ Finset.range (k + 2),
        (PowerSeries.C (a ^ (3 * m + 1)) * (X : R⟦X⟧) ^ triNat (3 * m + 1)).coeff (k + 1) =
        if 9 * triNat m = k then a ^ (3 * m + 1) else 0 := by
      intro m _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, triNat_three_mul_add_one]
      by_cases h : 9 * triNat m = k
      · rw [ite_eq_left (by omega : k + 1 = 9 * triNat m + 1), ite_eq_left h, mul_one]
      · rw [ite_eq_right (by omega : k + 1 ≠ 9 * triNat m + 1), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases h9 : 9 ∣ k
    · obtain ⟨t, rfl⟩ := h9
      rw [PowerSeries.coeff_expand_mul]
      by_cases ht : ∃ m : ℕ, triNat m = t
      · obtain ⟨m, rfl⟩ := ht
        have hm_mem : m ∈ Finset.range (9 * triNat m + 2) := by
          rw [Finset.mem_range]
          have := triNat_le_self_mul m
          omega
        rw [Finset.sum_eq_single m]
        · rw [ite_eq_left rfl, coeff_partialThetaPsi_triNat, pow_succ', pow_mul]
        · intro b _ hne
          rw [ite_eq_right]
          intro heq
          exact hne (triNat_injective (by omega))
        · intro hnot; exact absurd hm_mem hnot
      · rw [coeff_partialThetaPsi_of_not_triNat (a ^ 3) ht, mul_zero]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [ite_eq_right]
        intro heq
        exact ht ⟨m, by omega⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd 9 (by decide) _ h9, mul_zero]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [ite_eq_right]
      intro heq
      exact h9 ⟨triNat m, heq.symm⟩

lemma partialThetaPsi_eq_sum_mod3 (a : R) :
    partialThetaPsi a = psiMod3_0 a + psiMod3_1 a + psiMod3_2 a := by
  ext d
  rw [map_add, map_add, psiMod3_0, psiMod3_1, psiMod3_2, coeff_psSum, coeff_psSum, coeff_psSum,
    map_sum, map_sum, map_sum]
  have hterm : ∀ r : ℕ, ∀ m ∈ Finset.range (d + 1),
      (PowerSeries.C (a ^ (3 * m + r)) * (X : R⟦X⟧) ^ triNat (3 * m + r)).coeff d =
      if triNat (3 * m + r) = d then a ^ (3 * m + r) else 0 := by
    intro r m _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : triNat (3 * m + r) = d
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  have h0 : ∑ m ∈ Finset.range (d + 1),
        (PowerSeries.C (a ^ (3 * m)) * (X : R⟦X⟧) ^ triNat (3 * m)).coeff d =
      ∑ m ∈ Finset.range (d + 1), if triNat (3 * m) = d then a ^ (3 * m) else 0 :=
    Finset.sum_congr rfl fun m hm ↦ by simpa using hterm 0 m hm
  rw [h0, Finset.sum_congr rfl (hterm 1), Finset.sum_congr rfl (hterm 2)]
  by_cases hd : ∃ n : ℕ, triNat n = d
  · obtain ⟨n, rfl⟩ := hd
    rw [coeff_partialThetaPsi_triNat]
    have hdiv := Nat.div_add_mod n 3
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    set m := n / 3
    have hm_le : m ≤ triNat n := by
      have := triNat_le_self_mul n
      omega
    have hm_mem : m ∈ Finset.range (triNat n + 1) := Finset.mem_range.mpr (by omega)
    have hsum_eq : ∀ r : ℕ, r < 3 →
        (∑ k ∈ Finset.range (triNat n + 1),
          if triNat (3 * k + r) = triNat n then a ^ (3 * k + r) else 0) =
        if n % 3 = r then a ^ n else 0 := by
      intro r hr
      by_cases hmr : n % 3 = r
      · rw [ite_eq_left hmr, Finset.sum_eq_single m]
        · have hn : 3 * m + r = n := by omega
          rw [hn, ite_eq_left rfl]
        · intro k _ hne
          rw [ite_eq_right]
          intro heq
          have := triNat_injective heq
          omega
        · intro hnot; exact absurd hm_mem hnot
      · rw [ite_eq_right hmr]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ite_eq_right]
        intro heq
        have := triNat_injective heq
        omega
    have hs0 := hsum_eq 0 (by decide)
    simp only [Nat.add_zero] at hs0
    rw [hs0, hsum_eq 1 (by decide), hsum_eq 2 (by decide)]
    interval_cases n % 3 <;> simp
  · rw [coeff_partialThetaPsi_of_not_triNat a hd]
    have hz : ∀ r : ℕ, (∑ m ∈ Finset.range (d + 1),
        if triNat (3 * m + r) = d then a ^ (3 * m + r) else 0) = 0 := by
      intro r
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [ite_eq_right]
      intro h; exact hd ⟨3 * m + r, h⟩
    have hz0 := hz 0
    simp only [Nat.add_zero] at hz0
    rw [hz0, hz 1, hz 2, add_zero, add_zero]

end PartialThetaPsi

/-! ### Section 2: Master Two-Variable `q`-Difference & Rogers–Fine Identity `T(c, y)` -/

section MasterMod3

variable {R : Type*} [CommRing R]

/-- The Eulerian series `F(c, z, y) = ∑_{n≥0} (-1)^n c^n z^n y^{n(n-1)/2} / (-c; y)_{n+1}`. -/
noncomputable def qDiffLHS (c z y : R⟦X⟧) : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * c ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
    PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1

/-- The polynomial-product series `G(c, z, y) = ∑_{k≥0} (-1)^k (-z; y)_k c^k`. -/
noncomputable def qDiffRHS (c z y : R⟦X⟧) : R⟦X⟧ :=
  psSum fun k ↦ (-1 : R⟦X⟧) ^ k * qPochhammer (-z) y k * c ^ k

lemma qDiffLHS_func_eq {c : R⟦X⟧} (hc : c.constantCoeff = 0) (z y : R⟦X⟧) :
    (1 + c) * qDiffLHS c z y = 1 - c * z * qDiffLHS (c * y) z y := by
  have hord : ∀ c' : R⟦X⟧, c'.constantCoeff = 0 → ∀ n d, d < n →
      ((-1 : R⟦X⟧) ^ n * c' ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-c') y (n + 1)) 1).coeff d = 0 := by
    intro c' hc' n d hd
    have hre : (-1 : R⟦X⟧) ^ n * c' ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-c') y (n + 1)) 1 =
        ((-1 : R⟦X⟧) ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-c') y (n + 1)) 1) * c' ^ n := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hc' hd
  have hcy : (c * y).constantCoeff = 0 := by simp [hc]
  unfold qDiffLHS
  rw [psSum_succ (hord c hc), mul_add, ← psSum_mul_left (1 + c) (fun n d hd ↦ hord c hc (n + 1) d (by omega))]
  have h0 : (1 + c) * ((-1 : R⟦X⟧) ^ 0 * c ^ 0 * z ^ 0 * y ^ (0 * (0 - 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-c) y 1) 1) = 1 := by
    simp only [show 0 * (0 - 1) / 2 = 0 by rfl, pow_zero, one_mul, qPochhammer_one, sub_neg_eq_add]
    exact mul_invOfUnit_of_eq_one (by simp [hc])
  rw [h0, sub_eq_add_neg,
    show 1 + -((c * z) * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (c * y) ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-(c * y)) y (n + 1)) 1)) =
      1 + (-(c * z)) * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (c * y) ^ n * z ^ n * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-(c * y)) y (n + 1)) 1) by ring,
    ← psSum_mul_left (-(c * z)) (hord (c * y) hcy)]
  congr 1
  refine psSum_congr fun m ↦ ?_
  have hpoch : qPochhammer (-c) y (m + 2) = (1 + c) * qPochhammer (-(c * y)) y (m + 1) := by
    rw [qPochhammer_succ', sub_neg_eq_add, neg_mul]
  have hinv : (1 + c) * PowerSeries.invOfUnit (qPochhammer (-c) y (m + 2)) 1 =
      PowerSeries.invOfUnit (qPochhammer (-(c * y)) y (m + 1)) 1 := by
    rw [hpoch, ← invOfUnit_mul_invOfUnit (by simp [hc]) (constantCoeff_qPochhammer_eq_one (by simp [hc]) (m + 1)),
      ← mul_assoc, mul_invOfUnit_of_eq_one (by simp [hc]), one_mul]
  have hexp : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
    cases m with
    | zero => rfl
    | succ t =>
      simp only [Nat.add_sub_cancel]
      have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
      have h2 : 2 ∣ (t + 1) * t := by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
      omega
  calc (1 + c) * ((-1 : R⟦X⟧) ^ (m + 1) * c ^ (m + 1) * z ^ (m + 1) * y ^ ((m + 1) * (m + 1 - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-c) y (m + 2)) 1)
      = (-1 : R⟦X⟧) ^ (m + 1) * c ^ (m + 1) * z ^ (m + 1) * y ^ (m * (m - 1) / 2 + m) *
          ((1 + c) * PowerSeries.invOfUnit (qPochhammer (-c) y (m + 2)) 1) := by rw [hexp]; ring
    _ = -(c * z) * ((-1 : R⟦X⟧) ^ m * (c * y) ^ m * z ^ m * y ^ (m * (m - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-(c * y)) y (m + 1)) 1) := by
          rw [hinv, pow_succ, pow_succ, pow_succ, pow_add, mul_pow]; ring

lemma qDiffRHS_func_eq {c : R⟦X⟧} (hc : c.constantCoeff = 0) (z y : R⟦X⟧) :
    (1 + c) * qDiffRHS c z y = 1 - c * z * qDiffRHS (c * y) z y := by
  have hord : ∀ c' : R⟦X⟧, c'.constantCoeff = 0 → ∀ k d, d < k →
      ((-1 : R⟦X⟧) ^ k * qPochhammer (-z) y k * c' ^ k).coeff d = 0 :=
    fun c' hc' k d hd ↦ coeff_mul_pow_eq_zero_of_lt hc' hd
  have hcy : (c * y).constantCoeff = 0 := by simp [hc]
  -- Show `(1 + c) * G(c) + c * z * G(c * y) = 1`
  suffices hsum : (1 + c) * qDiffRHS c z y + c * z * qDiffRHS (c * y) z y = 1 by
    linear_combination hsum
  unfold qDiffRHS
  rw [add_mul, one_mul]
  conv_lhs =>
    arg 1; arg 1
    rw [psSum_succ (hord c hc)]
  simp only [pow_zero, qPochhammer_zero, mul_one]
  rw [← psSum_mul_left c (hord c hc), ← psSum_mul_left (c * z) (hord (c * y) hcy),
    add_assoc, add_assoc, ← psSum_add, ← psSum_add]
  have hzero : psSum (fun n ↦
      (-1 : R⟦X⟧) ^ (n + 1) * qPochhammer (-z) y (n + 1) * c ^ (n + 1) +
        (c * ((-1 : R⟦X⟧) ^ n * qPochhammer (-z) y n * c ^ n) +
          c * z * ((-1 : R⟦X⟧) ^ n * qPochhammer (-z) y n * (c * y) ^ n))) = 0 := by
    rw [show (0 : R⟦X⟧) = psSum (fun _ ↦ 0) by ext d; simp [coeff_psSum]]
    refine psSum_congr fun n ↦ ?_
    rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, pow_succ, pow_succ, mul_pow]
    ring
  rw [hzero, add_zero]

/-- Two-variable Eulerian `q`-difference identity over any `CommRing R`:
`∑_{n≥0} (-1)^n c^n z^n y^{n(n-1)/2} / (-c; y)_{n+1} = ∑_{k≥0} (-1)^k (-z; y)_k c^k`. -/
theorem qDiffLHS_eq_qDiffRHS {c : R⟦X⟧} (hc : c.constantCoeff = 0) (z y : R⟦X⟧) :
    qDiffLHS c z y = qDiffRHS c z y := by
  let D : R⟦X⟧ → R⟦X⟧ := fun w ↦ qDiffLHS w z y - qDiffRHS w z y
  have hD_fe : ∀ w : R⟦X⟧, w.constantCoeff = 0 → (1 + w) * D w = -(w * z) * D (w * y) := by
    intro w hw
    dsimp only [D]
    have h1 := qDiffLHS_func_eq hw z y
    have h2 := qDiffRHS_func_eq hw z y
    linear_combination h1 - h2
  have hcoeff : ∀ d : ℕ, ∀ w : R⟦X⟧, w.constantCoeff = 0 → (D w).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hw
      have hfe := congrArg (PowerSeries.coeff d) (hD_fe w hw)
      rw [add_mul, one_mul, map_add] at hfe
      have hwD : (w * D w).coeff d = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
        cases h1 : kl.1 with
        | zero =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff, hw, zero_mul]
        | succ k =>
          rw [ih kl.2 (by omega) w hw, mul_zero]
      have hrhs : (-(w * z) * D (w * y)).coeff d = 0 := by
        rw [show -(w * z) * D (w * y) = w * (-(z * D (w * y))) by ring, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        have hsum : kl.1 + kl.2 = d := HasAntidiagonal.mem_antidiagonal.mp hkl
        cases h1 : kl.1 with
        | zero =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff, hw, zero_mul]
        | succ k =>
          have hwy : (w * y).constantCoeff = 0 := by simp [hw]
          have h0 : (-(z * D (w * y))).coeff kl.2 = 0 := by
            rw [map_neg, neg_eq_zero]
            exact coeff_mul_eq_zero_of_right_forall_le fun j hj ↦ ih j (by omega) (w * y) hwy
          rw [h0, mul_zero]
      rw [hwD, add_zero, hrhs] at hfe
      exact hfe
  ext d
  exact sub_eq_zero.mp (hcoeff d c hc)

/-- **Master Mod-3 Partial Theta Identity** (over any `CommRing R`, `c(0) = y(0) = 0`):
$$\sum_{n=0}^\infty \frac{(-1)^n c^{2n} y^{n(n-1)/2}}{(-c; y)_{n+1}}
  = \sum_{m=0}^\infty c^{3m} y^{m(3m-1)/2} - \sum_{m=0}^\infty c^{3m+1} y^{m(3m+1)/2}.$$ -/
theorem master_mod3_T {c y : R⟦X⟧} (hc : c.constantCoeff = 0) (hy : y.constantCoeff = 0) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1) =
      psSum (fun m ↦ c ^ (3 * m) * y ^ (m * (3 * m - 1) / 2)) -
        psSum (fun m ↦ c ^ (3 * m + 1) * y ^ (m * (3 * m + 1) / 2)) := by
  have h1 : psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * y ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1) = qDiffLHS c c y := by
    unfold qDiffLHS
    refine psSum_congr fun n ↦ ?_
    rw [two_mul, pow_add]; ring
  rw [h1, qDiffLHS_eq_qDiffRHS hc c y]
  have hnc : (-c).constantCoeff = 0 := by simp [hc]
  have hrf := rogers_fine_identity (-c) (0 : R⟦X⟧) hy hnc
  have hord_rhs : ∀ k d, d < k → ((-1 : R⟦X⟧) ^ k * qPochhammer (-c) y k * c ^ k).coeff d = 0 :=
    fun k d hd ↦ coeff_mul_pow_eq_zero_of_lt hc hd
  have hstep1 : qDiffRHS c c y = 1 - c * ((1 + c) * rogersFineLHS (-c) 0 y (-c)) := by
    unfold qDiffRHS rogersFineLHS
    rw [psSum_succ hord_rhs]
    simp only [pow_zero, qPochhammer_zero, mul_one]
    rw [sub_eq_add_neg, show -(c * ((1 + c) * psSum (rogersFineLHSTerm (-c) 0 y (-c)))) =
      (-(c * (1 + c))) * psSum (rogersFineLHSTerm (-c) 0 y (-c)) by ring]
    rw [← psSum_mul_left (-(c * (1 + c))) (coeff_rogersFineLHSTerm_eq_zero_of_lt (-c) 0 y hnc)]
    congr 1
    refine psSum_congr fun k ↦ ?_
    unfold rogersFineLHSTerm
    simp only [zero_mul, qPochhammer_zero_left, invOfUnit_one_eq_one, mul_one]
    rw [qPochhammer_succ', sub_neg_eq_add, show (-c : R⟦X⟧) ^ k = (-1 : R⟦X⟧) ^ k * c ^ k by
      rw [show (-c : R⟦X⟧) = (-1) * c by ring, mul_pow], pow_succ, pow_succ]
    ring
  have hrf_simp : (1 + c) * rogersFineRHS (-c) 0 y (-c) =
      psSum (fun n ↦ c ^ (3 * n) * y ^ (n * (3 * n + 1) / 2) * (1 - c ^ 2 * y ^ (2 * n + 1))) := by
    unfold rogersFineRHS
    rw [← psSum_mul_left (1 + c) (coeff_rogersFineRHSTerm_eq_zero_of_lt (-c) 0 y hnc)]
    refine psSum_congr fun n ↦ ?_
    unfold rogersFineRHSTerm
    simp only [zero_mul, qPochhammer_zero_left, one_mul]
    have hhom : qPochhammerHom (0 : R⟦X⟧) (-c * -c * y) y n =
        (-1 : R⟦X⟧) ^ n * c ^ (2 * n) * y ^ (n * (n + 1) / 2) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [qPochhammerHom_succ, ih]
        have hexp : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
          have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
          have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
          omega
        rw [hexp, pow_add, pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_succ]
        ring
    have hpoch_split : qPochhammer (-c) y (n + 1) = (1 + c) * qPochhammer (-c * y) y n := by
      rw [qPochhammer_succ', sub_neg_eq_add]
    have hcancel : (1 + c) * qPochhammer (-c * y) y n *
        PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1 = 1 := by
      rw [← hpoch_split, mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hnc (n + 1))]
    have hexp2 : n * (n + 1) / 2 + n * n = n * (3 * n + 1) / 2 := by
      have h2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
      have h1 : n * (3 * n + 1) = n * (n + 1) + 2 * (n * n) := by ring
      omega
    have hnc_pow : (-c : R⟦X⟧) ^ n = (-1 : R⟦X⟧) ^ n * c ^ n := by
      rw [show (-c : R⟦X⟧) = (-1) * c by ring, mul_pow]
    calc (1 + c) * (qPochhammer (-c * y) y n * qPochhammerHom 0 (-c * -c * y) y n *
          (-c) ^ n * y ^ (n * n) * (1 - -c * -c * y ^ (2 * n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1)
        = ((1 + c) * qPochhammer (-c * y) y n * PowerSeries.invOfUnit (qPochhammer (-c) y (n + 1)) 1) *
            (((-1 : R⟦X⟧) ^ n * (-1 : R⟦X⟧) ^ n) * (c ^ (2 * n) * c ^ n) *
              (y ^ (n * (n + 1) / 2) * y ^ (n * n)) * (1 - c ^ 2 * y ^ (2 * n + 1))) := by
              rw [hhom, hnc_pow]; ring
      _ = c ^ (3 * n) * y ^ (n * (3 * n + 1) / 2) * (1 - c ^ 2 * y ^ (2 * n + 1)) := by
            rw [hcancel, one_mul, ← mul_pow, show (-1 : R⟦X⟧) * -1 = 1 by ring, one_pow, one_mul,
              ← pow_add, show 2 * n + n = 3 * n by ring, ← pow_add, hexp2]
  rw [hstep1, hrf, hrf_simp]
  have hordA : ∀ m d, d < m → (c ^ (3 * m) * y ^ (m * (3 * m - 1) / 2)).coeff d = 0 := by
    intro m d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hc (by omega)
  have hordB : ∀ n d, d < n → (c ^ (3 * n) * y ^ (n * (3 * n + 1) / 2) *
      (1 - c ^ 2 * y ^ (2 * n + 1))).coeff d = 0 := by
    intro n d hd
    have hre : c ^ (3 * n) * y ^ (n * (3 * n + 1) / 2) * (1 - c ^ 2 * y ^ (2 * n + 1)) =
        (y ^ (n * (3 * n + 1) / 2) * (1 - c ^ 2 * y ^ (2 * n + 1))) * c ^ (3 * n) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hc (by omega)
  rw [← psSum_mul_left c hordB]
  have hsplit_sum : psSum (fun n ↦ c * (c ^ (3 * n) * y ^ (n * (3 * n + 1) / 2) *
        (1 - c ^ 2 * y ^ (2 * n + 1)))) =
      psSum (fun n ↦ c ^ (3 * n + 1) * y ^ (n * (3 * n + 1) / 2)) -
        psSum (fun n ↦ c ^ (3 * (n + 1)) * y ^ ((n + 1) * (3 * (n + 1) - 1) / 2)) := by
    rw [← psSum_sub]
    refine psSum_congr fun n ↦ ?_
    have hexp : (n + 1) * (3 * (n + 1) - 1) / 2 = n * (3 * n + 1) / 2 + (2 * n + 1) := by
      have h2 : 2 ∣ n * (3 * n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have h1 : (n + 1) * (3 * (n + 1) - 1) = n * (3 * n + 1) + 2 * (2 * n + 1) := by
        rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega]; ring
      omega
    rw [hexp, pow_add, show 3 * (n + 1) = 3 * n + 3 by ring, pow_add, pow_add]
    ring
  rw [hsplit_sum]
  conv_rhs =>
    arg 1
    rw [psSum_succ hordA]
  simp only [Nat.mul_zero, pow_zero, one_mul]
  ring

end MasterMod3

/-! ### Section 3: Book pp. 38–39 Mod-3 Partial Theta Identities and Slips
    (`LN_p038_pt_mod3_1_slip`, `LN_p038_pt_mod3_2_slip`, `LN_p039_pt_sum`) -/

section Mod3Identities

variable {R : Type*} [CommRing R]

/-- First Book p. 38 mod-3 Eulerian partial-theta series:
`∑_{n≥0} (-1)^n a^{2n} x^{n(3n+1)/2} / (-ax; x³)_{n+1}`. -/
noncomputable def mod3Series1 (a : R) : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n)) * (X : R⟦X⟧) ^ (n * (3 * n + 1) / 2) *
    PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) (X ^ 3) (n + 1)) 1

/-- Second Book p. 38 mod-3 Eulerian partial-theta series:
`∑_{n≥0} (-1)^n a^{2n+1} x^{n(3n+5)/2 + 1} / (-ax²; x³)_{n+1}`. -/
noncomputable def mod3Series2 (a : R) : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n + 1)) * (X : R⟦X⟧) ^ (n * (3 * n + 5) / 2 + 1) *
    PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1

/-- The Book p. 38–39 alternating mod-3 pentagonal series:
`1 - a²x³ + a³x⁶ - a⁵x¹⁵ + a⁶x²¹ - ⋯ = ψ^{(0)}_a(x) - ψ^{(2)}_a(x)`. -/
noncomputable def mod3PentSeries (a : R) : R⟦X⟧ :=
  psiMod3_0 a - psiMod3_2 a

lemma mod3Series1_eq (a : R) : mod3Series1 a = psiMod3_0 a - psiMod3_1 a := by
  have hc : (PowerSeries.C a * (X : R⟦X⟧)).constantCoeff = 0 := by simp
  have hy : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have h := master_mod3_T hc hy
  have hLHS : mod3Series1 a = psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (PowerSeries.C a * X) ^ (2 * n) *
      (X ^ 3) ^ (n * (n - 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) (X ^ 3) (n + 1)) 1) := by
    unfold mod3Series1
    refine psSum_congr fun n ↦ ?_
    have hexp : 2 * n + 3 * (n * (n - 1) / 2) = n * (3 * n + 1) / 2 := by
      have h2 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have h2' : 2 ∣ n * (3 * n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have hmul : 2 * (2 * n) + 3 * (n * (n - 1)) = n * (3 * n + 1) := by
        cases n with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [mul_pow, ← map_pow, ← pow_mul, ← hexp, pow_add]
    ring
  have hRHS1 : psSum (fun m ↦ (PowerSeries.C a * (X : R⟦X⟧)) ^ (3 * m) *
      ((X : R⟦X⟧) ^ 3) ^ (m * (3 * m - 1) / 2)) = psiMod3_0 a := by
    unfold psiMod3_0
    refine psSum_congr fun m ↦ ?_
    have hexp : 3 * m + 3 * (m * (3 * m - 1) / 2) = triNat (3 * m) := by
      have h2 : 2 ∣ m * (3 * m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + t + 1) * (3 * t + 1), by rw [show 3 * (t + t + 1) - 1 = 6 * t + 2 by omega]; ring⟩
          · exact ⟨(t + 1) * (6 * t + 5), by rw [show 3 * (2 * t + 1 + 1) - 1 = 6 * t + 5 by omega]; ring⟩
      have ht := two_mul_triNat (3 * m)
      have hmul : 2 * (3 * m) + 3 * (m * (3 * m - 1)) = (3 * m) * (3 * m + 1) := by
        cases m with
        | zero => simp
        | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
      omega
    rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, ← pow_add, hexp]
  have hRHS2 : psSum (fun m ↦ (PowerSeries.C a * (X : R⟦X⟧)) ^ (3 * m + 1) *
      ((X : R⟦X⟧) ^ 3) ^ (m * (3 * m + 1) / 2)) = psiMod3_1 a := by
    unfold psiMod3_1
    refine psSum_congr fun m ↦ ?_
    have hexp : 3 * m + 1 + 3 * (m * (3 * m + 1) / 2) = triNat (3 * m + 1) := by
      have h2 : 2 ∣ m * (3 * m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have h2' := Nat.mul_div_cancel' h2
      have ht := two_mul_triNat (3 * m + 1)
      have hmul : 2 * (3 * m + 1) + 3 * (m * (3 * m + 1)) = (3 * m + 1) * (3 * m + 2) := by ring
      nlinarith
    rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, ← pow_add, hexp]
  rw [hLHS, h, hRHS1, hRHS2]

lemma mod3Series2_eq (a : R) : mod3Series2 a = psiMod3_1 a - psiMod3_2 a := by
  have hc : (PowerSeries.C a * (X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hy : ((X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  have h := congrArg (PowerSeries.C a * (X : R⟦X⟧) * ·) (master_mod3_T hc hy)
  have hordL : ∀ n d, d < n → ((-1 : R⟦X⟧) ^ n * (PowerSeries.C a * X ^ 2) ^ (2 * n) *
      (X ^ 3) ^ (n * (n - 1) / 2) *
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1).coeff d = 0 := by
    intro n d hd
    have hre : (-1 : R⟦X⟧) ^ n * (PowerSeries.C a * (X : R⟦X⟧) ^ 2) ^ (2 * n) *
          (X ^ 3) ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1 =
        ((-1 : R⟦X⟧) ^ n * (X ^ 3) ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1) *
          (PowerSeries.C a * X ^ 2) ^ (2 * n) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hc (by omega)
  have hordR1 : ∀ m d, d < m → ((PowerSeries.C a * (X : R⟦X⟧) ^ 2) ^ (3 * m) *
      ((X : R⟦X⟧) ^ 3) ^ (m * (3 * m - 1) / 2)).coeff d = 0 := by
    intro m d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hc (by omega)
  have hordR2 : ∀ m d, d < m → ((PowerSeries.C a * (X : R⟦X⟧) ^ 2) ^ (3 * m + 1) *
      ((X : R⟦X⟧) ^ 3) ^ (m * (3 * m + 1) / 2)).coeff d = 0 := by
    intro m d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hc (by omega)
  rw [mul_sub, ← psSum_mul_left (PowerSeries.C a * X) hordL,
    ← psSum_mul_left (PowerSeries.C a * X) hordR1,
    ← psSum_mul_left (PowerSeries.C a * X) hordR2] at h
  have hLHS : psSum (fun n ↦ PowerSeries.C a * X *
      ((-1 : R⟦X⟧) ^ n * (PowerSeries.C a * X ^ 2) ^ (2 * n) * (X ^ 3) ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1)) =
      mod3Series2 a := by
    unfold mod3Series2
    refine psSum_congr fun n ↦ ?_
    have hexp : 1 + 2 * (2 * n) + 3 * (n * (n - 1) / 2) = n * (3 * n + 5) / 2 + 1 := by
      have h2 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have h2' : 2 ∣ n * (3 * n + 5) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 5), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 4), by ring⟩
      have hmul : 2 * (2 * (2 * n)) + 3 * (n * (n - 1)) = n * (3 * n + 5) := by
        cases n with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul]
    calc PowerSeries.C a * X * ((-1 : R⟦X⟧) ^ n * (PowerSeries.C (a ^ (2 * n)) * X ^ (2 * (2 * n))) *
          X ^ (3 * (n * (n - 1) / 2)) *
          PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1)
        = (-1 : R⟦X⟧) ^ n * (PowerSeries.C a * PowerSeries.C (a ^ (2 * n))) *
            (X ^ 1 * X ^ (2 * (2 * n)) * X ^ (3 * (n * (n - 1) / 2))) *
            PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X ^ 2)) (X ^ 3) (n + 1)) 1 := by
              rw [pow_one]; ring
      _ = _ := by
            rw [← map_mul, ← pow_succ', ← pow_add, ← pow_add, hexp]
  have hRHS1 : psSum (fun m ↦ PowerSeries.C a * X *
      ((PowerSeries.C a * (X : R⟦X⟧) ^ 2) ^ (3 * m) * ((X : R⟦X⟧) ^ 3) ^ (m * (3 * m - 1) / 2))) =
      psiMod3_1 a := by
    unfold psiMod3_1
    refine psSum_congr fun m ↦ ?_
    have hexp : 1 + 2 * (3 * m) + 3 * (m * (3 * m - 1) / 2) = triNat (3 * m + 1) := by
      have h2 : 2 ∣ m * (3 * m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + t + 1) * (3 * t + 1), by rw [show 3 * (t + t + 1) - 1 = 6 * t + 2 by omega]; ring⟩
          · exact ⟨(t + 1) * (6 * t + 5), by rw [show 3 * (2 * t + 1 + 1) - 1 = 6 * t + 5 by omega]; ring⟩
      have h2' := Nat.mul_div_cancel' h2
      have ht := two_mul_triNat (3 * m + 1)
      have hmul : 2 * (1 + 2 * (3 * m)) + 3 * (m * (3 * m - 1)) = (3 * m + 1) * (3 * m + 2) := by
        cases m with
        | zero => simp
        | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
      nlinarith
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul]
    calc PowerSeries.C a * X * (PowerSeries.C (a ^ (3 * m)) * X ^ (2 * (3 * m)) *
          X ^ (3 * (m * (3 * m - 1) / 2)))
        = (PowerSeries.C a * PowerSeries.C (a ^ (3 * m))) *
            (X ^ 1 * X ^ (2 * (3 * m)) * X ^ (3 * (m * (3 * m - 1) / 2))) := by rw [pow_one]; ring
      _ = _ := by rw [← map_mul, ← pow_succ', ← pow_add, ← pow_add, hexp]
  have hRHS2 : psSum (fun m ↦ PowerSeries.C a * X *
      ((PowerSeries.C a * (X : R⟦X⟧) ^ 2) ^ (3 * m + 1) * ((X : R⟦X⟧) ^ 3) ^ (m * (3 * m + 1) / 2))) =
      psiMod3_2 a := by
    unfold psiMod3_2
    refine psSum_congr fun m ↦ ?_
    have hexp : 1 + 2 * (3 * m + 1) + 3 * (m * (3 * m + 1) / 2) = triNat (3 * m + 2) := by
      have h2 : 2 ∣ m * (3 * m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have h2' := Nat.mul_div_cancel' h2
      have ht := two_mul_triNat (3 * m + 2)
      have hmul : 2 * (1 + 2 * (3 * m + 1)) + 3 * (m * (3 * m + 1)) = (3 * m + 2) * (3 * m + 3) := by ring
      nlinarith
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul]
    calc PowerSeries.C a * X * (PowerSeries.C (a ^ (3 * m + 1)) * X ^ (2 * (3 * m + 1)) *
          X ^ (3 * (m * (3 * m + 1) / 2)))
        = (PowerSeries.C a * PowerSeries.C (a ^ (3 * m + 1))) *
            (X ^ 1 * X ^ (2 * (3 * m + 1)) * X ^ (3 * (m * (3 * m + 1) / 2))) := by rw [pow_one]; ring
      _ = _ := by rw [← map_mul, ← pow_succ', ← pow_add, ← pow_add, hexp]
  rw [hLHS, hRHS1, hRHS2] at h
  exact h

/-- Catalog ID: LN_p039_pt_sum
Book p. 39, second entry (over any commutative ring `R` and parameter `a : R`):
the sum of the two Book p. 38 mod-3 partial-theta series equals
`1 - a²x³ + a³x⁶ - a⁵x¹⁵ + a⁶x²¹ - ⋯`. -/
theorem LN_p039_pt_sum (a : R) :
    mod3Series1 a + mod3Series2 a = mod3PentSeries a := by
  rw [mod3Series1_eq, mod3Series2_eq, mod3PentSeries]
  ring

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Exact corrected form of Book p. 38, third entry (2× division-free form over any `CommRing R`):
`2 * mod3Series1 a = mod3PentSeries a + (ψ_a(x) - 3 a x ψ_{a³}(x⁹))`. -/
theorem LN_p038_pt_mod3_1_corrected (a : R) :
    2 * mod3Series1 a =
      mod3PentSeries a +
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi (a ^ 3)).expand 9 (by decide)) := by
  have h1 := mod3Series1_eq a
  have hsum := partialThetaPsi_eq_sum_mod3 a
  have hpsi1 := psiMod3_1_eq a
  unfold mod3PentSeries
  linear_combination 2 * h1 - hsum - 3 * hpsi1

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Exact corrected form of Book p. 38, fourth entry (2× division-free form over any `CommRing R`):
`2 * mod3Series2 a = mod3PentSeries a - (ψ_a(x) - 3 a x ψ_{a³}(x⁹))`. -/
theorem LN_p038_pt_mod3_2_corrected (a : R) :
    2 * mod3Series2 a =
      mod3PentSeries a -
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi (a ^ 3)).expand 9 (by decide)) := by
  have h2 := mod3Series2_eq a
  have hsum := partialThetaPsi_eq_sum_mod3 a
  have hpsi1 := psiMod3_1_eq a
  unfold mod3PentSeries
  linear_combination 2 * h2 + hsum + 3 * hpsi1

lemma coeff_ten_slip_diff (a : R) :
    (3 * PowerSeries.C a * X *
      ((partialThetaPsi a).expand 9 (by decide) -
        (partialThetaPsi (a ^ 3)).expand 9 (by decide))).coeff 10 =
      3 * (a ^ 2 - a ^ 4) := by
  have hlow : Low (partialThetaPsi a - partialThetaPsi (a ^ 3)) 0 (a - a ^ 3) := by
    simpa using (low_partialThetaPsi a).sub (low_partialThetaPsi (a ^ 3))
  have hexp : (partialThetaPsi a).expand 9 (by decide) -
      (partialThetaPsi (a ^ 3)).expand 9 (by decide) =
      (partialThetaPsi a - partialThetaPsi (a ^ 3)).expand 9 (by decide) :=
    (map_sub _ _ _).symm
  have h9 := PowerSeries.coeff_expand_mul 9 (by decide)
    (partialThetaPsi a - partialThetaPsi (a ^ 3)) 1
  simp only [mul_one, hlow.2] at h9
  rw [hexp, show (3 : R⟦X⟧) * PowerSeries.C a * X = PowerSeries.C (3 * a) * X by
      rw [map_mul, map_ofNat],
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, h9]
  ring

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Exact degree-10 discrepancy of Ramanujan's Book p. 38, third entry parameter slip (2× form over
any `CommRing R`): replacing `ψ_{a³}(x⁹)` with `ψ_a(x⁹)` yields discrepancy `3(a² - a⁴)` at `x¹⁰`. -/
theorem LN_p038_pt_mod3_1_slip_coeff_ten (a : R) :
    (2 * mod3Series1 a -
      (mod3PentSeries a +
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)))).coeff 10 =
      3 * (a ^ 2 - a ^ 4) := by
  have hdiff : 2 * mod3Series1 a -
      (mod3PentSeries a +
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide))) =
      3 * PowerSeries.C a * X *
        ((partialThetaPsi a).expand 9 (by decide) -
          (partialThetaPsi (a ^ 3)).expand 9 (by decide)) := by
    have h := LN_p038_pt_mod3_1_corrected a
    linear_combination h
  rw [hdiff, coeff_ten_slip_diff]

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Formal disproof of Ramanujan's Book p. 38, third entry slip for any `a : R` with `3(a² - a⁴) ≠ 0`. -/
theorem LN_p038_pt_mod3_1_slip_disproof {a : R} (ha : 3 * (a ^ 2 - a ^ 4) ≠ 0) :
    2 * mod3Series1 a ≠
      mod3PentSeries a +
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)) := by
  intro h
  have hc := LN_p038_pt_mod3_1_slip_coeff_ten a
  rw [h, sub_self, map_zero] at hc
  exact ha hc.symm

/-- Catalog ID: LN_p038_pt_mod3_1_slip
Concrete disproof over `ℚ` at the catalog test point `a = 1/2` (matching `cas_discrepancy`:
`(LHS - RHS_slip).coeff 10 = 9/32 ≠ 0`). -/
theorem LN_p038_pt_mod3_1_slip_disproof_rat :
    mod3Series1 ((1 : ℚ) / 2) ≠
      PowerSeries.C ((1 : ℚ) / 2) * mod3PentSeries ((1 : ℚ) / 2) +
        PowerSeries.C ((1 : ℚ) / 2) *
          (partialThetaPsi ((1 : ℚ) / 2) -
            3 * PowerSeries.C ((1 : ℚ) / 2) * X *
              (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide)) := by
  intro h
  apply LN_p038_pt_mod3_1_slip_disproof (a := (1 : ℚ) / 2) (by norm_num)
  have h2 : (2 : ℚ⟦X⟧) * PowerSeries.C ((1 : ℚ) / 2) = 1 := by
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, ← map_mul]
    norm_num
  calc 2 * mod3Series1 ((1 : ℚ) / 2)
      = (2 * PowerSeries.C ((1 : ℚ) / 2)) * mod3PentSeries ((1 : ℚ) / 2) +
          (2 * PowerSeries.C ((1 : ℚ) / 2)) *
            (partialThetaPsi ((1 : ℚ) / 2) -
              3 * PowerSeries.C ((1 : ℚ) / 2) * X *
                (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide)) := by rw [h]; ring
    _ = _ := by rw [h2, one_mul, one_mul]

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Exact degree-10 discrepancy of Ramanujan's Book p. 38, fourth entry parameter slip (2× form over
any `CommRing R`): replacing `ψ_{a³}(x⁹)` with `ψ_a(x⁹)` yields discrepancy `-3(a² - a⁴)` at `x¹⁰`. -/
theorem LN_p038_pt_mod3_2_slip_coeff_ten (a : R) :
    (2 * mod3Series2 a -
      (mod3PentSeries a -
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)))).coeff 10 =
      -(3 * (a ^ 2 - a ^ 4)) := by
  have hdiff : 2 * mod3Series2 a -
      (mod3PentSeries a -
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide))) =
      -(3 * PowerSeries.C a * X *
        ((partialThetaPsi a).expand 9 (by decide) -
          (partialThetaPsi (a ^ 3)).expand 9 (by decide))) := by
    have h := LN_p038_pt_mod3_2_corrected a
    linear_combination h
  rw [hdiff, map_neg, coeff_ten_slip_diff]

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Formal disproof of Ramanujan's Book p. 38, fourth entry slip for any `a : R` with `3(a² - a⁴) ≠ 0`. -/
theorem LN_p038_pt_mod3_2_slip_disproof {a : R} (ha : 3 * (a ^ 2 - a ^ 4) ≠ 0) :
    2 * mod3Series2 a ≠
      mod3PentSeries a -
        (partialThetaPsi a - 3 * PowerSeries.C a * X * (partialThetaPsi a).expand 9 (by decide)) := by
  intro h
  have hc := LN_p038_pt_mod3_2_slip_coeff_ten a
  rw [h, sub_self, map_zero] at hc
  exact ha (neg_eq_zero.mp hc.symm)

/-- Catalog ID: LN_p038_pt_mod3_2_slip
Concrete disproof over `ℚ` at the catalog test point `a = 1/2` (matching `cas_discrepancy`:
`(LHS - RHS_slip).coeff 10 = -9/32 ≠ 0`). -/
theorem LN_p038_pt_mod3_2_slip_disproof_rat :
    mod3Series2 ((1 : ℚ) / 2) ≠
      PowerSeries.C ((1 : ℚ) / 2) * mod3PentSeries ((1 : ℚ) / 2) -
        PowerSeries.C ((1 : ℚ) / 2) *
          (partialThetaPsi ((1 : ℚ) / 2) -
            3 * PowerSeries.C ((1 : ℚ) / 2) * X *
              (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide)) := by
  intro h
  apply LN_p038_pt_mod3_2_slip_disproof (a := (1 : ℚ) / 2) (by norm_num)
  have h2 : (2 : ℚ⟦X⟧) * PowerSeries.C ((1 : ℚ) / 2) = 1 := by
    rw [show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from rfl, ← map_mul]
    norm_num
  calc 2 * mod3Series2 ((1 : ℚ) / 2)
      = (2 * PowerSeries.C ((1 : ℚ) / 2)) * mod3PentSeries ((1 : ℚ) / 2) -
          (2 * PowerSeries.C ((1 : ℚ) / 2)) *
            (partialThetaPsi ((1 : ℚ) / 2) -
              3 * PowerSeries.C ((1 : ℚ) / 2) * X *
                (partialThetaPsi ((1 : ℚ) / 2)).expand 9 (by decide)) := by rw [h]; ring
    _ = _ := by rw [h2, one_mul, one_mul]

end Mod3Identities

/-! ### Section 4: Book p. 36 Bottom and Book p. 37 Bottom Partial-Theta Identities
    (`LN_p036_pt_bot`, `LN_p037_pt_bot`) -/

section BottomIdentities

variable {R : Type*} [CommRing R]

private lemma p036_pt_bot_rhs_step (a : R) :
    PowerSeries.C (a ^ 2) * (X : R⟦X⟧) * PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
        rogersFineLHS (0 : R⟦X⟧) (-(PowerSeries.C a * X)) X (PowerSeries.C a * X) =
      PowerSeries.C a * psSum (fun n ↦ PowerSeries.C (a ^ (n + 1)) * (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1) := by
  have hax : (PowerSeries.C a * (X : R⟦X⟧)).constantCoeff = 0 := by simp
  have h1ax : (1 + PowerSeries.C a * (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hord_l := coeff_rogersFineLHSTerm_eq_zero_of_lt (0 : R⟦X⟧) (-(PowerSeries.C a * X)) X hax
  have hord_tail : ∀ n d, d < n → (PowerSeries.C (a ^ (n + 1)) * (X : R⟦X⟧) ^ (n + 1) *
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1).coeff d = 0 := by
    intro n d hd
    have hre : PowerSeries.C (a ^ (n + 1)) * (X : R⟦X⟧) ^ (n + 1) *
          PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1 =
        (PowerSeries.C (a ^ (n + 1)) *
          PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1) *
          X ^ (n + 1) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by omega)
  rw [rogersFineLHS, ← psSum_mul_left _ hord_l, ← psSum_mul_left (PowerSeries.C a) hord_tail]
  refine psSum_congr fun n ↦ ?_
  unfold rogersFineLHSTerm
  simp only [zero_mul, qPochhammer_zero_left, one_mul]
  have hinv : PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X) * X) X n) 1 =
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1 := by
    rw [invOfUnit_mul_invOfUnit h1ax (constantCoeff_qPochhammer_eq_one (by simp) n)]
    congr 1
    rw [qPochhammer_succ', sub_neg_eq_add]
  have ha2 : PowerSeries.C (a ^ 2) * PowerSeries.C (a ^ n) =
      PowerSeries.C a * PowerSeries.C (a ^ (n + 1)) := by
    rw [← map_mul, ← map_mul, pow_succ']; congr 1; ring
  rw [mul_pow, ← map_pow]
  calc PowerSeries.C (a ^ 2) * X * PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
        (PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X) * X) X n) 1 *
          (PowerSeries.C (a ^ n) * X ^ n))
      = (PowerSeries.C (a ^ 2) * PowerSeries.C (a ^ n)) * (X * X ^ n) *
          (PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
            PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X) * X) X n) 1) := by ring
    _ = PowerSeries.C a * (PowerSeries.C (a ^ (n + 1)) * X ^ (n + 1) *
          PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1) := by
          rw [ha2, ← pow_succ', hinv]; ring

private lemma p036_pt_bot_lhs_step (a : R) :
    PowerSeries.C (a ^ 2) * (X : R⟦X⟧) * PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
        rogersFineRHS (0 : R⟦X⟧) (-(PowerSeries.C a * X)) X (PowerSeries.C a * X) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * (n + 1))) *
        (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
        PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) (n + 1)) 1) := by
  have hax : (PowerSeries.C a * (X : R⟦X⟧)).constantCoeff = 0 := by simp
  have h1ax : (1 + PowerSeries.C a * (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hord_r := coeff_rogersFineRHSTerm_eq_zero_of_lt (0 : R⟦X⟧) (-(PowerSeries.C a * X)) X hax
  rw [rogersFineRHS, ← psSum_mul_left _ hord_r]
  refine psSum_congr fun n ↦ ?_
  unfold rogersFineRHSTerm
  simp only [zero_mul, qPochhammer_zero_left, one_mul, sub_zero, mul_one]
  have hhom : qPochhammerHom (-(PowerSeries.C a * (X : R⟦X⟧))) 0 X n =
      (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ n) * X ^ n := by
    simp only [qPochhammerHom, zero_mul, sub_zero, Finset.prod_const, Finset.card_range,
      show -(PowerSeries.C a * (X : R⟦X⟧)) = (-1) * PowerSeries.C a * X by ring, mul_pow,
      ← map_pow]
  have hinv : PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
      PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X) * X) X n *
        qPochhammer (PowerSeries.C a * X) X (n + 1)) 1 =
      PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) (n + 1)) 1 := by
    have hcc_prod : (qPochhammer (-(PowerSeries.C a * X) * X) X n *
        qPochhammer (PowerSeries.C a * X) X (n + 1)).constantCoeff = 1 := by
      rw [map_mul, constantCoeff_qPochhammer_eq_one (by simp) n,
        constantCoeff_qPochhammer_eq_one hax (n + 1), one_mul]
    rw [invOfUnit_mul_invOfUnit h1ax hcc_prod]
    congr 1
    have h1 : (1 + PowerSeries.C a * X) * qPochhammer (-(PowerSeries.C a * X) * X) X n =
        qPochhammer (-(PowerSeries.C a * X)) X (n + 1) := by
      rw [qPochhammer_succ', sub_neg_eq_add]
    rw [← mul_assoc, h1, mul_comm, qPochhammer_neg_mul, mul_pow, ← map_pow]
  have ha_exp : PowerSeries.C (a ^ 2) * PowerSeries.C (a ^ n) * PowerSeries.C (a ^ n) =
      PowerSeries.C (a ^ (2 * (n + 1))) := by
    rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, show 2 + n + n = 2 * (n + 1) by ring]
  have hx_exp : (X : R⟦X⟧) * X ^ n * X ^ n * X ^ (n * n) = X ^ ((n + 1) * (n + 1)) := by
    rw [← pow_succ', ← pow_add, ← pow_add, show n + 1 + n + n * n = (n + 1) * (n + 1) by ring]
  rw [hhom, mul_pow, ← map_pow]
  calc PowerSeries.C (a ^ 2) * X * PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
        ((-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ n) * X ^ n *
          (PowerSeries.C (a ^ n) * X ^ n) * X ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X) * X) X n *
            qPochhammer (PowerSeries.C a * X) X (n + 1)) 1)
      = (-1 : R⟦X⟧) ^ n * (PowerSeries.C (a ^ 2) * PowerSeries.C (a ^ n) * PowerSeries.C (a ^ n)) *
          (X * X ^ n * X ^ n * X ^ (n * n)) *
          (PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 *
            PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X) * X) X n *
              qPochhammer (PowerSeries.C a * X) X (n + 1)) 1) := by ring
    _ = _ := by rw [hinv, ha_exp, hx_exp]

/-- Catalog ID: LN_p036_pt_bot
Book p. 36, bottom entry (over any commutative ring `R` and parameter `a : R`):
`1 - a²x/(1-a²x²) + a⁴x⁴/((1-a²x²)(1-a²x⁴)) - ⋯ = 1 - a(ax/(1+ax) + a²x²/((1+ax)(1+ax²)) + ⋯)`. -/
theorem LN_p036_pt_bot (a : R) :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n)) * (X : R⟦X⟧) ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) n) 1) =
      1 - PowerSeries.C a * psSum (fun n ↦ PowerSeries.C (a ^ (n + 1)) * (X : R⟦X⟧) ^ (n + 1) *
        PowerSeries.invOfUnit (qPochhammer (-(PowerSeries.C a * X)) X (n + 1)) 1) := by
  have hax : (PowerSeries.C a * (X : R⟦X⟧)).constantCoeff = 0 := by simp
  have hrf := congrArg
    (PowerSeries.C (a ^ 2) * (X : R⟦X⟧) * PowerSeries.invOfUnit (1 + PowerSeries.C a * X) 1 * ·)
    (rogers_fine_identity (0 : R⟦X⟧) (-(PowerSeries.C a * X)) PowerSeries.constantCoeff_X hax)
  rw [p036_pt_bot_rhs_step a, p036_pt_bot_lhs_step a] at hrf
  have hord_LHS : ∀ n d, d < n → ((-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n)) *
      (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) n) 1).coeff d = 0 := by
    intro n d hd
    have hre : (-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n)) * (X : R⟦X⟧) ^ (n * n) *
          PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) n) 1 =
        ((-1 : R⟦X⟧) ^ n * PowerSeries.C (a ^ (2 * n)) *
          PowerSeries.invOfUnit (qPochhammer (PowerSeries.C (a ^ 2) * X ^ 2) (X ^ 2) n) 1) *
          X ^ (n * n) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt PowerSeries.constantCoeff_X (by nlinarith)
  rw [psSum_succ hord_LHS]
  simp only [pow_zero, Nat.mul_zero, map_one, one_mul, qPochhammer_zero, invOfUnit_one_eq_one]
  rw [hrf, sub_eq_add_neg, ← psSum_neg]
  congr 1
  refine psSum_congr fun n ↦ ?_
  rw [pow_succ]; ring

/-- Catalog ID: LN_p037_pt_bot
Book p. 37, bottom entry (over any commutative ring `R`):
`1 + x² - x¹⁰ - x¹⁶ + ⋯ = 1/(1+x) + x/((1+x)(1+x³)) + x²/((1+x)(1+x³)(1+x⁵)) + ⋯`,
where the LHS is `∑_{n≥0} (-1)^n x^{6n²+4n} + x² ∑_{n≥0} (-1)^n x^{6n²+8n}`. -/
theorem LN_p037_pt_bot (R : Type*) [CommRing R] :
    psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 4 * n)) +
      (X : R⟦X⟧) ^ 2 * psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 8 * n)) =
    psSum (fun n ↦ (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1X : (1 + (X : R⟦X⟧)).constantCoeff = 1 := by simp
  have hrf := rogers_fine_identity (0 : R⟦X⟧) (-X) hX2 hX
  set pref : R⟦X⟧ := PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1
  have hpref := congrArg (pref * ·) hrf
  rw [rogersFineLHS, rogersFineRHS,
    ← psSum_mul_left pref (coeff_rogersFineLHSTerm_eq_zero_of_lt _ _ _ hX),
    ← psSum_mul_left pref (coeff_rogersFineRHSTerm_eq_zero_of_lt _ _ _ hX)] at hpref
  have hRHS_eq : psSum (fun n ↦ pref * rogersFineLHSTerm (0 : R⟦X⟧) (-X) (X ^ 2) X n) =
      psSum (fun n ↦ (X : R⟦X⟧) ^ n *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1) := by
    refine psSum_congr fun n ↦ ?_
    unfold rogersFineLHSTerm
    simp only [pref, zero_mul, qPochhammer_zero_left, one_mul]
    have hinv : PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
        PowerSeries.invOfUnit (qPochhammer (-X * X ^ 2) (X ^ 2) n) 1 =
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1 := by
      rw [invOfUnit_mul_invOfUnit h1X (constantCoeff_qPochhammer_eq_one (by simp) n)]
      congr 1
      rw [qPochhammer_succ', sub_neg_eq_add]
    rw [← mul_assoc, hinv, mul_comm]
  have hMID_eq : psSum (fun n ↦ pref * rogersFineRHSTerm (0 : R⟦X⟧) (-X) (X ^ 2) X n) =
      psSum (fun n ↦ (-1 : R⟦X⟧) ^ n * (-(X ^ 2 : R⟦X⟧)) ^ (2 * n) *
        ((X : R⟦X⟧) ^ 4) ^ (n * (n - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-(-(X ^ 2 : R⟦X⟧))) (X ^ 4) (n + 1)) 1) := by
    refine psSum_congr fun n ↦ ?_
    unfold rogersFineRHSTerm
    simp only [pref, zero_mul, qPochhammer_zero_left, one_mul, sub_zero, mul_one, neg_neg]
    have hhom : qPochhammerHom (-X : R⟦X⟧) 0 (X ^ 2) n = (-1 : R⟦X⟧) ^ n * X ^ n := by
      simp only [qPochhammerHom, zero_mul, sub_zero, Finset.prod_const, Finset.card_range,
        show (-X : R⟦X⟧) = (-1) * X by ring, mul_pow]
    have hinv : PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
        PowerSeries.invOfUnit (qPochhammer (-X * X ^ 2) (X ^ 2) n * qPochhammer X (X ^ 2) (n + 1)) 1 =
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 4) (n + 1)) 1 := by
      rw [invOfUnit_mul_invOfUnit h1X (by simp [constantCoeff_qPochhammer_eq_one, hX])]
      congr 1
      have h1 : (1 + (X : R⟦X⟧)) * qPochhammer (-X * X ^ 2) (X ^ 2) n =
          qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1) := by
        rw [qPochhammer_succ', sub_neg_eq_add]
      rw [← mul_assoc, h1, mul_comm, qPochhammer_neg_mul, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring]
    have hneg2 : (-(X ^ 2 : R⟦X⟧)) ^ (2 * n) = (X : R⟦X⟧) ^ (4 * n) := by
      rw [pow_mul, neg_sq, ← pow_mul, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]
    have hexp : 4 * n + 4 * (n * (n - 1) / 2) = n + n + 2 * (n * n) := by
      have h2 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have hmul : 2 * (4 * n) + 4 * (n * (n - 1)) = 2 * (n + n + 2 * (n * n)) := by
        cases n with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [hhom, hneg2, ← pow_mul, ← pow_mul]
    calc PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
          ((-1 : R⟦X⟧) ^ n * X ^ n * X ^ n * X ^ (2 * (n * n)) *
            PowerSeries.invOfUnit (qPochhammer (-X * X ^ 2) (X ^ 2) n * qPochhammer X (X ^ 2) (n + 1)) 1)
        = (-1 : R⟦X⟧) ^ n * (X ^ n * X ^ n * X ^ (2 * (n * n))) *
            (PowerSeries.invOfUnit (1 + (X : R⟦X⟧)) 1 *
              PowerSeries.invOfUnit (qPochhammer (-X * X ^ 2) (X ^ 2) n *
                qPochhammer X (X ^ 2) (n + 1)) 1) := by ring
      _ = _ := by
            rw [hinv, ← pow_add, ← pow_add, ← hexp, pow_add]; ring
  have hT := master_mod3_T (c := -((X : R⟦X⟧) ^ 2)) (y := (X : R⟦X⟧) ^ 4) (by simp) (by simp)
  rw [← hRHS_eq, hpref, hMID_eq, hT]
  have hord2 : ∀ n d, d < n → ((-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (6 * n * n + 8 * n)).coeff d = 0 := by
    intro n d hd
    exact coeff_mul_pow_eq_zero_of_lt hX (by nlinarith)
  rw [← psSum_mul_left ((X : R⟦X⟧) ^ 2) hord2, sub_eq_add_neg, ← psSum_neg]
  congr 1
  · refine psSum_congr fun m ↦ ?_
    have hpow : (-(X ^ 2 : R⟦X⟧)) ^ (3 * m) = (-1 : R⟦X⟧) ^ m * X ^ (6 * m) := by
      rw [show (-(X ^ 2 : R⟦X⟧)) = (-1) * X ^ 2 by ring, mul_pow, ← pow_mul,
        show (-1 : R⟦X⟧) ^ (3 * m) = ((-1) ^ 3) ^ m by rw [pow_mul],
        show (-1 : R⟦X⟧) ^ 3 = -1 by ring, show 2 * (3 * m) = 6 * m by ring]
    have hexp : 6 * m + 4 * (m * (3 * m - 1) / 2) = 6 * m * m + 4 * m := by
      have h2 : 2 ∣ m * (3 * m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + t + 1) * (3 * t + 1), by rw [show 3 * (t + t + 1) - 1 = 6 * t + 2 by omega]; ring⟩
          · exact ⟨(t + 1) * (6 * t + 5), by rw [show 3 * (2 * t + 1 + 1) - 1 = 6 * t + 5 by omega]; ring⟩
      have hmul : 6 * m + 2 * (m * (3 * m - 1)) = 6 * m * m + 4 * m := by
        cases m with
        | zero => simp
        | succ k => rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; ring
      omega
    rw [hpow, ← pow_mul, ← hexp, pow_add]
    ring
  · refine psSum_congr fun m ↦ ?_
    have hpow : -((-(X ^ 2 : R⟦X⟧)) ^ (3 * m + 1)) = (-1 : R⟦X⟧) ^ m * X ^ (6 * m + 2) := by
      rw [pow_succ, show (-(X ^ 2 : R⟦X⟧)) = (-1) * X ^ 2 by ring, mul_pow, ← pow_mul,
        show (-1 : R⟦X⟧) ^ (3 * m) = ((-1) ^ 3) ^ m by rw [pow_mul],
        show (-1 : R⟦X⟧) ^ 3 = -1 by ring, show 2 * (3 * m) = 6 * m by ring, pow_add]
      ring
    have hexp : 6 * m + 2 + 4 * (m * (3 * m + 1) / 2) = 2 + (6 * m * m + 8 * m) := by
      have h2 : 2 ∣ m * (3 * m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (3 * (k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
      have hmul : 6 * m + 2 + 2 * (m * (3 * m + 1)) = 2 + (6 * m * m + 8 * m) := by ring
      omega
    rw [← neg_mul, hpow, ← pow_mul, mul_assoc ((-1 : R⟦X⟧) ^ m), ← pow_add, hexp, pow_add]
    ring

end BottomIdentities

end LostNotebook.Wave3.PartialThetaMod3
