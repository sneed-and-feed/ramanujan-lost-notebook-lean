/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HeineBailey

/-!
# Appell–Lerch Sums, Hecke-Type Double Sums, Bailey-Pair Limits, and Mock Theta Functions

This module provides the shared algebraic infrastructure for Ramanujan's mock theta functions
(3rd, 5th, 6th, 7th, and 10th orders) over any commutative ring `R`, entirely within formal
power series `R⟦X⟧` (without requiring harmonic Maass forms or analytic convergence).

## Main definitions
* `LostNotebook.psBilateralSum f`: bilateral formal infinite sum `∑_{m ∈ ℤ} f m` in `R⟦X⟧`.
* `LostNotebook.appellLerchPos`, `LostNotebook.appellLerch`, `LostNotebook.appellLerchSymm`:
  canonical unilateral, bilateral, and symmetric Appell–Lerch sums in `R⟦X⟧`.
* `LostNotebook.heckeDoubleSumGen`, `LostNotebook.heckeDoubleSum`: canonical Hecke-type double
  sums `(∑_{r,s ≥ 0} - ∑_{r,s < 0}) ...` in `R⟦X⟧`.
* `LostNotebook.unitBaileyAlpha`, `LostNotebook.unitBaileyBeta`: the classical unit Bailey pair
  relative to `(1, X)`.
* Canonical 3rd-order mock theta functions (Ramanujan's Last Letter pp. 129–130 & Watson 1936):
  `f3, phi3, psi3, chi3, omega3, nu3, rho3`.
* Canonical 5th-order mock theta functions (Ramanujan's Last Letter pp. 130–131 & Lost Notebook):
  `f0_5, phi0_5, psi0_5, F0_5, chi0_5, f1_5, phi1_5, psi1_5, F1_5, chi1_5`.

## Main results
* `LostNotebook.psBilateralSum_shift_one`, `LostNotebook.psBilateralSum_shift`,
  `LostNotebook.psBilateralSum_neg_idx`, `LostNotebook.psBilateralSum_even_odd`: bilateral sum
  re-indexing identities.
* `LostNotebook.jtpPowSeries_eq_psBilateralSum`, `LostNotebook.ramanujanPhi_eq_psBilateralSum`:
  bridges to Wave 1 theta series.
* `LostNotebook.appellLerchPos_eq_double_sum`: Lambert/geometric double-sum expansion.
* `LostNotebook.fine_transform_zero`: Fine's mock-theta specialization of the Rogers–Fine identity.
* `LostNotebook.bailey_pair_limit`, `LostNotebook.bailey_pair_limit_one_param`,
  `LostNotebook.bailey_pair_limit_two_param`: limiting Bailey-pair-to-series identities.
* `LostNotebook.unitBaileyPair`: proves `(unitBaileyAlpha, unitBaileyBeta)` is a Bailey pair
  relative to `(1, X)`.
* `LostNotebook.chi3_eq_cyclotomic_sum`, `LostNotebook.rho3_eq_cyclotomic_sum`: cyclotomic
  denominator representations of `χ(q)` and `ρ(q)`.
-/

@[expose] public section

open Finset Filter Function PowerSeries
open scoped Polynomial PowerSeries.WithPiTopology Topology

namespace LostNotebook

/-! ### Bilateral Formal Infinite Sums (`psBilateralSum`) -/

section BilateralSums

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Bilateral formal infinite sum `∑_{m ∈ ℤ} f m = ∑_{n ≥ 0} f n + ∑_{m ≥ 0} f (-(m + 1))`
in `R⟦X⟧`. Exact whenever `(f m).coeff d = 0` for all `d < m.natAbs`. -/
noncomputable def psBilateralSum (f : ℤ → R⟦X⟧) : R⟦X⟧ :=
  psSum (fun n : ℕ ↦ f (n : ℤ)) + psSum (fun m : ℕ ↦ f (-(m + 1 : ℤ)))

theorem coeff_psBilateralSum_eq_Icc {f : ℤ → R⟦X⟧}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0) {d N : ℕ} (hN : d < N) :
    (psBilateralSum f).coeff d =
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m).coeff d := by
  have hf_pos : ∀ (n k : ℕ), k < n → (f (n : ℤ)).coeff k = 0 := fun n k hk ↦
    hf (n : ℤ) k (by simpa using hk)
  have hf_neg : ∀ (m k : ℕ), k < m → (f (-(m + 1 : ℤ))).coeff k = 0 := fun m k hk ↦ by
    apply hf (-(m + 1 : ℤ)) k
    have habs : (-(m + 1 : ℤ)).natAbs = m + 1 := by omega
    omega
  rw [psBilateralSum, map_add, coeff_psSum_eq_sum hf_pos (N := N + 1) (by omega),
    coeff_psSum_eq_sum hf_neg (N := N) hN, map_sum, map_sum, map_sum]
  have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      (Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (Finset.range N).image (fun m : ℕ ↦ -(m + 1 : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 z with hz | hz
      · left; exact ⟨z.toNat, by omega, by omega⟩
      · right; exact ⟨(-z - 1).toNat, by omega, by omega⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℤ)))
      ((Finset.range N).image (fun m : ℕ ↦ -(m + 1 : ℤ))) := by
    rw [Finset.disjoint_left]
    rintro z hz1 hz2
    simp only [Finset.mem_image, Finset.mem_range] at hz1 hz2
    rcases hz1 with ⟨n, _, rfl⟩
    rcases hz2 with ⟨m, _, hm⟩
    omega
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (g := fun n : ℕ ↦ (n : ℤ)) (fun _ _ _ _ h ↦ Int.ofNat.inj h),
    Finset.sum_image (g := fun m : ℕ ↦ -(m + 1 : ℤ)) (fun _ _ _ _ h ↦ by dsimp only at h; omega)]

theorem psBilateralSum_congr {f g : ℤ → R⟦X⟧} (h : ∀ m, f m = g m) :
    psBilateralSum f = psBilateralSum g := by
  simp [psBilateralSum, h]

theorem psBilateralSum_add (f g : ℤ → R⟦X⟧) :
    psBilateralSum (fun m ↦ f m + g m) = psBilateralSum f + psBilateralSum g := by
  unfold psBilateralSum
  rw [psSum_add, psSum_add]
  ring

theorem psBilateralSum_sub (f g : ℤ → R⟦X⟧) :
    psBilateralSum (fun m ↦ f m - g m) = psBilateralSum f - psBilateralSum g := by
  unfold psBilateralSum
  rw [psSum_sub, psSum_sub]
  ring

theorem psBilateralSum_neg (f : ℤ → R⟦X⟧) :
    psBilateralSum (fun m ↦ -f m) = -psBilateralSum f := by
  unfold psBilateralSum
  rw [psSum_neg, psSum_neg]
  ring

theorem psBilateralSum_mul_left (c : R⟦X⟧) {f : ℤ → R⟦X⟧}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0) :
    psBilateralSum (fun m ↦ c * f m) = c * psBilateralSum f := by
  unfold psBilateralSum
  rw [psSum_mul_left c (fun n k hk ↦ hf (n : ℤ) k (by simpa using hk)),
    psSum_mul_left c (fun m k hk ↦ hf (-(m + 1 : ℤ)) k (by omega)), mul_add]

theorem psBilateralSum_mul_right (c : R⟦X⟧) {f : ℤ → R⟦X⟧}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0) :
    psBilateralSum (fun m ↦ f m * c) = psBilateralSum f * c := by
  simpa [mul_comm] using psBilateralSum_mul_left c hf

theorem map_psBilateralSum (φ : R →+* S) (f : ℤ → R⟦X⟧) :
    PowerSeries.map φ (psBilateralSum f) = psBilateralSum (fun m ↦ PowerSeries.map φ (f m)) := by
  simp [psBilateralSum, map_psSum]

/-- Index-shift invariance by `+1`: `∑_{m ∈ ℤ} f (m + 1) = ∑_{m ∈ ℤ} f m`. -/
theorem psBilateralSum_shift_one {f : ℤ → R⟦X⟧}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0) :
    psBilateralSum (fun m ↦ f (m + 1)) = psBilateralSum f := by
  unfold psBilateralSum
  have h1 : psSum (fun n : ℕ ↦ f (n : ℤ)) = f 0 + psSum (fun n : ℕ ↦ f ((n : ℤ) + 1)) := by
    rw [psSum_succ (fun n k hk ↦ hf (n : ℤ) k (by simpa using hk))]
    exact congrArg (f 0 + ·) (psSum_congr fun n ↦ by push_cast; rfl)
  have h2 : psSum (fun m : ℕ ↦ f (-(m + 1 : ℤ) + 1)) =
      f 0 + psSum (fun m : ℕ ↦ f (-(m + 1 : ℤ))) := by
    have hord : ∀ (m k : ℕ), k < m → (f (-(m + 1 : ℤ) + 1)).coeff k = 0 := fun m k hk ↦ by
      apply hf (-(m + 1 : ℤ) + 1) k
      have habs : (-(m + 1 : ℤ) + 1).natAbs = m := by omega
      omega
    rw [psSum_succ hord]
    have h0 : f (-((0 : ℕ) + 1 : ℤ) + 1) = f 0 := by simp
    rw [h0]
    exact congrArg (f 0 + ·) (psSum_congr fun m ↦ congrArg f (by push_cast; ring))
  rw [h1, h2]
  ring

/-- Index-shift invariance by any integer `k : ℤ`: `∑_{m ∈ ℤ} f (m + k) = ∑_{m ∈ ℤ} f m`
whenever both `f` and its `k`-shift vanish below `m.natAbs`. -/
theorem psBilateralSum_shift {f : ℤ → R⟦X⟧} {k : ℤ}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0)
    (hfk : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f (m + k)).coeff d = 0) :
    psBilateralSum (fun m ↦ f (m + k)) = psBilateralSum f := by
  ext d
  set N := d + k.natAbs + 2
  rw [coeff_psBilateralSum_eq_Icc hfk (N := N) (by omega),
    coeff_psBilateralSum_eq_Icc hf (N := N + k.natAbs) (by omega), map_sum, map_sum]
  have himg : (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (· + k) ⊆
      Finset.Icc (-((N + k.natAbs : ℕ) : ℤ)) ((N + k.natAbs : ℕ) : ℤ) := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨m, ⟨h1, h2⟩, rfl⟩
    omega
  rw [← Finset.sum_image (f := fun z ↦ (f z).coeff d) (g := (· + k))
    (fun _ _ _ _ h ↦ add_right_cancel h)]
  refine Finset.sum_subset himg fun z hz hnot ↦ ?_
  simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hnot
  apply hf z d
  by_contra hle
  push Not at hle
  exact hnot (z - k) ⟨by omega, by omega⟩ (sub_add_cancel z k)

/-- Negation invariance: `∑_{m ∈ ℤ} f (-m) = ∑_{m ∈ ℤ} f m`. -/
theorem psBilateralSum_neg_idx {f : ℤ → R⟦X⟧}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0) :
    psBilateralSum (fun m ↦ f (-m)) = psBilateralSum f := by
  unfold psBilateralSum
  have h1 : psSum (fun n : ℕ ↦ f (-(n : ℤ))) = f 0 + psSum (fun m : ℕ ↦ f (-(m + 1 : ℤ))) := by
    rw [psSum_succ (fun n k hk ↦ hf (-(n : ℤ)) k (by simpa using hk))]
    have h0 : f (-((0 : ℕ) : ℤ)) = f 0 := by simp
    rw [h0]
    exact congrArg (f 0 + ·) (psSum_congr fun m ↦ by simp)
  have h2 : psSum (fun n : ℕ ↦ f (n : ℤ)) = f 0 + psSum (fun m : ℕ ↦ f (-(-(m + 1 : ℤ)))) := by
    rw [psSum_succ (fun n k hk ↦ hf (n : ℤ) k (by simpa using hk))]
    exact congrArg (f 0 + ·) (psSum_congr fun m ↦ by simp)
  rw [h1, h2]
  ring

/-- Even/odd splitting of a bilateral sum:
`∑_{m ∈ ℤ} f m = ∑_{m ∈ ℤ} f (2 m) + ∑_{m ∈ ℤ} f (2 m + 1)`. -/
theorem psBilateralSum_even_odd {f : ℤ → R⟦X⟧}
    (hf : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f m).coeff d = 0) :
    psBilateralSum f =
      psBilateralSum (fun m ↦ f (2 * m)) + psBilateralSum (fun m ↦ f (2 * m + 1)) := by
  have hf_even : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f (2 * m)).coeff d = 0 := fun m d hd ↦
    hf (2 * m) d (by omega)
  have hf_odd : ∀ (m : ℤ) (d : ℕ), d < m.natAbs → (f (2 * m + 1)).coeff d = 0 := fun m d hd ↦ by
    apply hf (2 * m + 1) d
    omega
  ext d
  rw [map_add, coeff_psBilateralSum_eq_Icc hf (N := 2 * (d + 1) + 1) (by omega),
    coeff_psBilateralSum_eq_Icc hf_even (N := d + 1) (by omega),
    coeff_psBilateralSum_eq_Icc hf_odd (N := d + 1) (by omega),
    map_sum, map_sum, map_sum]
  set M := d + 1
  have hsplit : Finset.Icc (-((2 * M + 1 : ℕ) : ℤ)) ((2 * M + 1 : ℕ) : ℤ) =
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m) ∪
        (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m + 1) ∪
        {-(2 * M + 1 : ℤ)} := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hlast : z = -(2 * M + 1 : ℤ)
      · right; exact hlast
      · left
        rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; exact ⟨k, by omega, by ring⟩
        · right; exact ⟨k, by omega, by ring⟩
    · rintro ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl) <;> omega
  have hdisj1 : Disjoint ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m))
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m + 1)) := by
    rw [Finset.disjoint_left]
    rintro z hz1 hz2
    simp only [Finset.mem_image] at hz1 hz2
    rcases hz1 with ⟨a, _, rfl⟩
    rcases hz2 with ⟨b, _, hb⟩
    omega
  have hdisj2 : Disjoint
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m) ∪
        (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun m ↦ 2 * m + 1))
      {-(2 * M + 1 : ℤ)} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨a, ha, h⟩ | ⟨b, hb, h⟩) <;> omega
  have hlast0 : (f (-(2 * M + 1 : ℤ))).coeff d = 0 := hf _ d (by omega)
  rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, hlast0,
    add_zero, Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]

/-- Bridge from Wave 1's `jtpPowSeries R k r` to `psBilateralSum`. -/
theorem jtpPowSeries_eq_psBilateralSum (R : Type*) [CommRing R] {k r : ℕ}
    (hr0 : 0 < r) (hrk : r < k) :
    jtpPowSeries R k r =
      psBilateralSum fun m ↦ (m.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ jtpPowExp k r m := by
  have hord : ∀ (m : ℤ) (d : ℕ), d < m.natAbs →
      ((m.negOnePow : R⟦X⟧) * (X : R⟦X⟧) ^ jtpPowExp k r m).coeff d = 0 := by
    intro m d hd
    have hgt : d < jtpPowExp k r m := by
      have hc := jtpPowExp_cast hr0 hrk m
      have h2 := two_mul_triInt m
      have hmul : (2 : ℤ) * (jtpPowExp k r m : ℤ) =
          m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by
        calc (2 : ℤ) * (jtpPowExp k r m : ℤ)
            = (k : ℤ) * ((2 : ℤ) * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by linarith
          _ = (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m := by rw [h2]
          _ = m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by ring
      rcases le_or_gt 0 m with h0 | h0
      · have hmge : (d + 1 : ℤ) ≤ m := by omega
        have hfac : (2 : ℤ) ≤ (k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ) := by nlinarith
        nlinarith
      · have hmle : m ≤ -(d + 1 : ℤ) := by omega
        have hfac : (k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ) ≤ -2 := by nlinarith
        nlinarith
    rw [mul_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hgt)]
  ext d
  rw [coeff_psBilateralSum_eq_Icc hord (N := d + 1) (by omega), map_sum, jtpPowSeries,
    PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hC : (m.negOnePow : R⟦X⟧) = PowerSeries.C (m.negOnePow : R) := by
    rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]
  rw [hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : jtpPowExp k r m = d
  · subst h; simp
  · have h' : d ≠ jtpPowExp k r m := Ne.symm h
    simp [h, h']

/-- Bridge from Wave 1's `ramanujanPhi R` to `psBilateralSum`:
`φ(q) = ∑_{m ∈ ℤ} q^{m²}`. -/
theorem ramanujanPhi_eq_psBilateralSum (R : Type*) [CommRing R] :
    ramanujanPhi R = psBilateralSum fun m ↦ (X : R⟦X⟧) ^ (m.natAbs * m.natAbs) := by
  have hord : ∀ (m : ℤ) (d : ℕ), d < m.natAbs →
      ((X : R⟦X⟧) ^ (m.natAbs * m.natAbs)).coeff d = 0 := fun m d hd ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]
  ext d
  rw [coeff_psBilateralSum_eq_Icc hord (N := d + 1) (by omega), map_sum, coeff_ramanujanPhi]
  simp_rw [PowerSeries.coeff_X_pow]
  by_cases hd0 : d = 0
  · subst hd0
    rw [ite_eq_left rfl, Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro m _ hne
      rw [ite_eq_right (by have : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne; positivity)]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr (by omega)) hnot
  · rw [ite_eq_right hd0]
    by_cases hsq : IsSquare d
    · rw [ite_eq_left hsq]
      obtain ⟨k, rfl⟩ := hsq
      have hk0 : k ≠ 0 := fun h ↦ hd0 (by simp [h])
      have hkle : k ≤ k * k := Nat.le_mul_self k
      have hmem1 : (k : ℤ) ∈ Finset.Icc (-((k * k + 1 : ℕ) : ℤ)) ((k * k + 1 : ℕ) : ℤ) :=
        Finset.mem_Icc.mpr (by omega)
      have hmem2 : -(k : ℤ) ∈ Finset.Icc (-((k * k + 1 : ℕ) : ℤ)) ((k * k + 1 : ℕ) : ℤ) :=
        Finset.mem_Icc.mpr (by omega)
      have hpair : ∑ m ∈ Finset.Icc (-((k * k + 1 : ℕ) : ℤ)) ((k * k + 1 : ℕ) : ℤ),
          (if k * k = m.natAbs * m.natAbs then (1 : R) else 0) =
          ∑ m ∈ ({(k : ℤ), -(k : ℤ)} : Finset ℤ),
            (if k * k = m.natAbs * m.natAbs then (1 : R) else 0) := by
        symm
        refine Finset.sum_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) ?_
        intro m _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [ite_eq_right]
        intro heq
        have habs : m.natAbs = k := by
          rcases lt_trichotomy m.natAbs k with hlt | heq' | hgt
          · exact absurd heq.symm (Nat.ne_of_lt (Nat.mul_lt_mul'' hlt hlt))
          · exact heq'
          · exact absurd heq.symm (Nat.ne_of_gt (Nat.mul_lt_mul'' hgt hgt))
        rcases Int.natAbs_eq m with hpos | hneg
        · exact hnot.1 (by omega)
        · exact hnot.2 (by omega)
      rw [hpair, Finset.sum_pair (by omega : (k : ℤ) ≠ -(k : ℤ))]
      simp; ring
    · rw [ite_eq_right hsq]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [ite_eq_right]
      intro heq
      exact hsq ⟨m.natAbs, heq⟩

end BilateralSums

/-! ### Canonical Appell–Lerch Sums and Hecke-Type Double Sums -/

section AppellLerchAndHecke

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Generalized unilateral Appell–Lerch sum:
`appellLerchPos ε c e q = ∑_{n ≥ 0} ε^n q^{e n} / (1 - c q^n)`. -/
noncomputable def appellLerchPos (ε c : R⟦X⟧) (e : ℕ → ℕ) (q : R⟦X⟧) : R⟦X⟧ :=
  psSum fun n ↦ ε ^ n * q ^ (e n) * PowerSeries.invOfUnit (1 - c * q ^ n) 1

/-- Canonical bilateral Appell–Lerch sum with quadratic weight `k`, linear shift `r`,
denominator step `m`, denominator shift `s` (`0 < s < m`, `r ≤ m`), and units `ε, εInv`, `c, cInv`:
$$\sum_{n=0}^{\infty} \frac{\varepsilon^n q^{k \cdot n(n+1)/2 + r n}}{1 - c q^{m n + s}}
  + \sum_{t=0}^{\infty} \frac{(-c^{-1} \varepsilon^{-1}) (\varepsilon^{-1})^t q^{k \cdot t(t+1)/2 + (m - r)(t + 1) - s}}{1 - c^{-1} q^{m(t + 1) - s}}.$$ -/
noncomputable def appellLerch (ε εInv c cInv : R⟦X⟧) (k r m s : ℕ) (q : R⟦X⟧) : R⟦X⟧ :=
  psSum (fun n ↦ ε ^ n * q ^ (k * triNat n + r * n) *
      PowerSeries.invOfUnit (1 - c * q ^ (m * n + s)) 1) +
    psSum (fun t ↦ (-cInv * εInv) * εInv ^ t *
      q ^ (k * triNat t + (m - r) * (t + 1) - s) *
      PowerSeries.invOfUnit (1 - cInv * q ^ (m * (t + 1) - s)) 1)

/-- Symmetric Watson-type Appell–Lerch sum (zero-shift `c = -1`, division-free over `ℤ`):
`appellLerchSymm ε e q = 1 + 2 * ∑_{n ≥ 1} ε^n q^{e n} / (1 + q^n)`.
For example, Watson's 3rd-order identity is
`eulerProd R * f3 R = 1 + 4 * ∑_{n ≥ 1} (-1)^n q^{n(3n+1)/2} / (1 + q^n)`. -/
noncomputable def appellLerchSymm (ε : R⟦X⟧) (e : ℕ → ℕ) (q : R⟦X⟧) : R⟦X⟧ :=
  1 + (2 : R) • psSum fun n ↦
    ε ^ (n + 1) * q ^ (e (n + 1)) * PowerSeries.invOfUnit (1 + q ^ (n + 1)) 1

/-- **Lambert / Geometric Double-Sum Expansion** of a unilateral Appell–Lerch sum:
`∑_{n ≥ 0} ε^n q^{e n} / (1 - c q^n) = ∑_{n ≥ 0} ∑_{j ≥ 0} ε^n c^j q^{e n + n j}`. -/
theorem appellLerchPos_eq_double_sum {ε c q : R⟦X⟧} {e : ℕ → ℕ}
    (hc : c.constantCoeff = 0) :
    appellLerchPos ε c e q =
      psSum fun n ↦ psSum fun j ↦ ε ^ n * c ^ j * q ^ (e n + n * j) := by
  unfold appellLerchPos
  refine psSum_congr fun n ↦ ?_
  have hcq : (c * q ^ n).constantCoeff = 0 := by simp [hc]
  have hgeom : PowerSeries.invOfUnit (1 - c * q ^ n) 1 =
      psSum fun j ↦ (c * q ^ n) ^ j := by
    have h1cq : (1 - c * q ^ n).constantCoeff = 1 := by simp [hcq]
    apply (isUnit_of_constantCoeff_eq_one h1cq).mul_left_cancel
    rw [mul_invOfUnit_of_eq_one h1cq, sub_mul, one_mul]
    have hord : ∀ j d, d < j → ((c * q ^ n) ^ j).coeff d = 0 := fun j d hd ↦
      coeff_pow_eq_zero_of_lt hcq hd
    conv_rhs =>
      arg 1
      rw [psSum_succ hord]
    rw [pow_zero, ← psSum_mul_left (c * q ^ n) hord, add_sub_assoc, ← psSum_sub]
    have hzero : psSum (fun j ↦ (c * q ^ n) ^ (j + 1) - c * q ^ n * (c * q ^ n) ^ j) = 0 := by
      ext d
      rw [coeff_psSum, map_sum, map_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pow_succ', sub_self, map_zero]
    rw [hzero, add_zero]
  rw [hgeom, ← psSum_mul_left (ε ^ n * q ^ (e n)) (fun j d hd ↦ coeff_pow_eq_zero_of_lt hcq hd)]
  refine psSum_congr fun j ↦ ?_
  rw [mul_pow, ← pow_mul, pow_add]
  ring

/-- General Hecke-type double sum `(∑_{r, s ≥ 0} - ∑_{r, s < 0}) f r s` in `R⟦X⟧`. -/
noncomputable def heckeDoubleSumGen (f : ℤ → ℤ → R⟦X⟧) : R⟦X⟧ :=
  psSum (fun r : ℕ ↦ psSum (fun s : ℕ ↦ f (r : ℤ) (s : ℤ))) -
    psSum (fun u : ℕ ↦ psSum (fun v : ℕ ↦ f (-(u + 1 : ℤ)) (-(v + 1 : ℤ))))

/-- Canonical Hickerson–Mortenson Hecke-type double sum `f_{a, b, c}(sx * q^α, sy * q^β, q)`:
$$\left(\sum_{r, s \ge 0} - \sum_{r, s < 0}\right) (-1)^{r+s} s_x^r s_y^s
  q^{a \binom{r}{2} + b r s + c \binom{s}{2} + \alpha r + \beta s}$$
written division-free in `R⟦X⟧` (valid whenever `α ≤ a + b` and `β ≤ b + c`). -/
noncomputable def heckeDoubleSum (a b c α β : ℕ) (sx sxInv sy syInv q : R⟦X⟧) : R⟦X⟧ :=
  psSum (fun r : ℕ ↦ psSum (fun s : ℕ ↦
      (-1 : R⟦X⟧) ^ (r + s) * sx ^ r * sy ^ s *
        q ^ (a * (r * (r - 1) / 2) + b * r * s + c * (s * (s - 1) / 2) + α * r + β * s))) -
    psSum (fun u : ℕ ↦ psSum (fun v : ℕ ↦
      (-1 : R⟦X⟧) ^ (u + v) * sxInv ^ (u + 1) * syInv ^ (v + 1) *
        q ^ (a * ((u + 1) * (u + 2) / 2) + b * (u + 1) * (v + 1) +
              c * ((v + 1) * (v + 2) / 2) - α * (u + 1) - β * (v + 1))))

theorem heckeDoubleSumGen_swap (f : ℤ → ℤ → R⟦X⟧) :
    heckeDoubleSumGen (fun r s ↦ f s r) = heckeDoubleSumGen f := by
  unfold heckeDoubleSumGen
  rw [psSum_swap (fun r s : ℕ ↦ f (s : ℤ) (r : ℤ)),
    psSum_swap (fun u v : ℕ ↦ f (-(v + 1 : ℤ)) (-(u + 1 : ℤ)))]

theorem heckeDoubleSumGen_add (f g : ℤ → ℤ → R⟦X⟧) :
    heckeDoubleSumGen (fun r s ↦ f r s + g r s) =
      heckeDoubleSumGen f + heckeDoubleSumGen g := by
  unfold heckeDoubleSumGen
  simp only [psSum_add]
  ring

theorem heckeDoubleSumGen_neg (f : ℤ → ℤ → R⟦X⟧) :
    heckeDoubleSumGen (fun r s ↦ -f r s) = -heckeDoubleSumGen f := by
  unfold heckeDoubleSumGen
  simp only [psSum_neg]
  ring

theorem map_heckeDoubleSumGen (φ : R →+* S) (f : ℤ → ℤ → R⟦X⟧) :
    PowerSeries.map φ (heckeDoubleSumGen f) =
      heckeDoubleSumGen (fun r s ↦ PowerSeries.map φ (f r s)) := by
  simp [heckeDoubleSumGen, map_psSum]

end AppellLerchAndHecke

/-! ### Fine's Mock-Theta Transformation, Bailey-Pair Limit Theorems, and Unit Bailey Pair -/

section WatsonFineBaileyEngine

variable {R : Type*} [CommRing R]

/-- **Fine's Mock-Theta Specialization of Rogers–Fine** (`a = 0`):
$$\sum_{n=0}^{\infty} \frac{t^n}{(b q; q)_n}
  = \sum_{n=0}^{\infty} \frac{b^n t^n q^{n^2}}{(b q; q)_n (t; q)_{n+1}}.$$ -/
theorem fine_transform_zero (b : R⟦X⟧) {q t : R⟦X⟧}
    (hq : q.constantCoeff = 0) (ht : t.constantCoeff = 0) :
    psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 * t ^ n) =
      psSum (fun n ↦ b ^ n * t ^ n * q ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer t q (n + 1)) 1) := by
  have h := rogers_fine_identity (0 : R⟦X⟧) b hq ht
  have hLHS : rogersFineLHS (0 : R⟦X⟧) b q t =
      psSum (fun n ↦ PowerSeries.invOfUnit (qPochhammer (b * q) q n) 1 * t ^ n) := by
    unfold rogersFineLHS
    refine psSum_congr fun n ↦ ?_
    simp [rogersFineLHSTerm]
  have hRHS : rogersFineRHS (0 : R⟦X⟧) b q t =
      psSum (fun n ↦ b ^ n * t ^ n * q ^ (n * n) *
        PowerSeries.invOfUnit (qPochhammer (b * q) q n * qPochhammer t q (n + 1)) 1) := by
    unfold rogersFineRHS
    refine psSum_congr fun n ↦ ?_
    simp [rogersFineRHSTerm, qPochhammerHom]
  rw [← hLHS, ← hRHS, h]

/-- **Limiting Bailey-Pair Theorem** (`n → ∞` limit of `bailey_lemma_weak`):
For ANY Bailey pair `(α, β)` relative to `(a, q)` with `q.constantCoeff = 0`:
$$(a q; q)_\infty \cdot \sum_{k=0}^\infty a^k q^{k^2} \beta_k = \sum_{r=0}^\infty a^r q^{r^2} \alpha_r.$$ -/
theorem bailey_pair_limit {a q : R⟦X⟧} (hq : q.constantCoeff = 0) {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair a q α β) :
    qPochhammerInf (a * q) q * psSum (fun k ↦ a ^ k * q ^ (k * k) * β k) =
      psSum (fun r ↦ a ^ r * q ^ (r * r) * α r) := by
  have hweak := bailey_lemma_weak hq hpair
  have haq : (a * q).constantCoeff = 0 := by simp [hq]
  have hord_k : ∀ k d, d < k → (a ^ k * q ^ (k * k) * β k).coeff d = 0 := by
    intro k d hd
    have hre : a ^ k * q ^ (k * k) * β k = (a ^ k * β k) * q ^ (k * k) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
  have hord_r : ∀ r d, d < r → (a ^ r * q ^ (r * r) * α r).coeff d = 0 := by
    intro r d hd
    have hre : a ^ r * q ^ (r * r) * α r = (a ^ r * α r) * q ^ (r * r) := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
  ext d
  set N := 2 * d + 1
  have hN := congrArg (fun f ↦ (qPochhammerInf q q * qPochhammerInf (a * q) q * f).coeff d) (hweak N)
  have hinv_eq : ∀ {u v : R⟦X⟧}, u.constantCoeff = 1 → v.constantCoeff = 1 →
      (∀ j ≤ d, u.coeff j = v.coeff j) →
      ∀ j ≤ d, (PowerSeries.invOfUnit u 1).coeff j = (PowerSeries.invOfUnit v 1).coeff j := by
    intro u v hu hv huv
    have hdiff : ∀ j ≤ d, (u * (PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1)).coeff j = 0 := by
      intro j hj
      rw [mul_sub, mul_invOfUnit_of_eq_one hu, map_sub]
      have h1 : (u * PowerSeries.invOfUnit v 1).coeff j = (v * PowerSeries.invOfUnit v 1).coeff j :=
        coeff_mul_eq_of_forall_coeff_eq (fun s hs ↦ huv s (hs.trans hj)) (fun _ _ ↦ rfl)
      rw [h1, mul_invOfUnit_of_eq_one hv, sub_self]
    intro j hj
    have hmul : (PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1).coeff j =
        (PowerSeries.invOfUnit u 1 * (u * (PowerSeries.invOfUnit u 1 - PowerSeries.invOfUnit v 1))).coeff j := by
      rw [← mul_assoc, invOfUnit_mul_of_eq_one hu, one_mul]
    rw [← sub_eq_zero, ← map_sub, hmul]
    exact coeff_mul_eq_zero_of_right_forall_le fun s hs ↦ hdiff s (hs.trans hj)
  have hLHS_N : (qPochhammerInf q q * qPochhammerInf (a * q) q *
      ∑ k ∈ Finset.range (N + 1),
        a ^ k * q ^ (k * k) * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k).coeff d =
      (qPochhammerInf (a * q) q * psSum (fun k ↦ a ^ k * q ^ (k * k) * β k)).coeff d := by
    rw [Finset.mul_sum, map_sum]
    have htrunc : (qPochhammerInf (a * q) q * psSum (fun k ↦ a ^ k * q ^ (k * k) * β k)).coeff d =
        ∑ k ∈ Finset.range (d + 1), (qPochhammerInf (a * q) q * (a ^ k * q ^ (k * k) * β k)).coeff d := by
      rw [← map_sum, ← Finset.mul_sum]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_k (by omega)
    rw [htrunc]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q *
            (a ^ k * q ^ (k * k) * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) =
          (qPochhammerInf q q * qPochhammerInf (a * q) q * a ^ k *
            PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) * q ^ (k * k) := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    · have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q *
            (a ^ k * q ^ (k * k) * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) =
          (qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1) *
            (qPochhammerInf (a * q) q * (a ^ k * q ^ (k * k) * β k)) := by ring
      rw [hre]
      have h1 : ∀ j ≤ d, (qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1).coeff j =
          (1 : R⟦X⟧).coeff j := by
        intro j hj
        have hqeq : ∀ s ≤ j, (qPochhammerInf q q).coeff s = (qPochhammer q q (N - k)).coeff s :=
          fun s hs ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
        rw [coeff_mul_eq_of_forall_coeff_eq hqeq (fun _ _ ↦ rfl),
          mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq _)]
      simpa using coeff_mul_eq_of_forall_coeff_eq h1 (fun _ _ ↦ rfl)
  have hRHS_N : (qPochhammerInf q q * qPochhammerInf (a * q) q *
      ∑ r ∈ Finset.range (N + 1),
        a ^ r * q ^ (r * r) * α r *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1).coeff d =
      (psSum (fun r ↦ a ^ r * q ^ (r * r) * α r)).coeff d := by
    rw [Finset.mul_sum, map_sum, coeff_psSum, map_sum]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q *
            (a ^ r * q ^ (r * r) * α r *
              PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) =
          (qPochhammerInf q q * qPochhammerInf (a * q) q * a ^ r * α r *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) *
            q ^ (r * r) := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q *
            (a ^ r * q ^ (r * r) * α r *
              PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) =
          ((qPochhammerInf q q * qPochhammerInf (a * q) q) *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) *
            (a ^ r * q ^ (r * r) * α r) := by ring
      rw [hre]
      have h1 : ∀ j ≤ d, ((qPochhammerInf q q * qPochhammerInf (a * q) q) *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1).coeff j =
          (1 : R⟦X⟧).coeff j := by
        intro j hj
        have hpeq : ∀ s ≤ j, (qPochhammerInf q q * qPochhammerInf (a * q) q).coeff s =
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)).coeff s := fun s hs ↦
          coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
        rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
          mul_invOfUnit_of_eq_one
            (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
      simpa using coeff_mul_eq_of_forall_coeff_eq h1 (fun _ _ ↦ rfl)
  rw [← hLHS_N, hN, hRHS_N]

/-- **1-Parameter Limiting Bailey-Pair Theorem** (`n → ∞` limit of `bailey_lemma_one_param`):
For ANY Bailey pair `(α, β)` relative to `(a, q)` with `a * q = ρ * c` and `c.constantCoeff = 0`:
$$(a q; q)_\infty \cdot \sum_{k=0}^\infty (\rho; q)_k (-c)^k q^{k(k-1)/2} \beta_k
  = (c; q)_\infty \cdot \sum_{r=0}^\infty \frac{(\rho; q)_r (-c)^r q^{r(r-1)/2}}{(c; q)_r} \alpha_r.$$ -/
theorem bailey_pair_limit_one_param {a ρ c q : R⟦X⟧}
    (hc : c.constantCoeff = 0) (hq : q.constantCoeff = 0) (haq : a * q = ρ * c)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair a q α β) :
    qPochhammerInf (a * q) q *
        psSum (fun k ↦ qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) * β k) =
      qPochhammerInf c q *
        psSum (fun r ↦ qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r) := by
  have h1 := bailey_lemma_one_param hc hq haq hpair
  have hnc : (-c).constantCoeff = 0 := by simp [hc]
  have hord_k : ∀ k d, d < k →
      (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) * β k).coeff d = 0 := by
    intro k d hd
    have hre : qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) * β k =
        (qPochhammer ρ q k * q ^ (k * (k - 1) / 2) * β k) * (-c) ^ k := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hnc hd
  have hord_r : ∀ r d, d < r →
      (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r).coeff d = 0 := by
    intro r d hd
    have hre : qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r =
        (qPochhammer ρ q r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r) * (-c) ^ r := by ring
    rw [hre]
    exact coeff_mul_pow_eq_zero_of_lt hnc hd
  ext d
  set N := 2 * d + 1
  have hN := congrArg (fun f ↦
    (qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q * f).coeff d) (h1 N)
  have hLHS_N : (qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
      (PowerSeries.invOfUnit (qPochhammer c q N) 1 *
        ∑ k ∈ Finset.range (N + 1),
          qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k)).coeff d =
      (qPochhammerInf (a * q) q *
        psSum (fun k ↦ qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) * β k)).coeff d := by
    rw [← mul_assoc, Finset.mul_sum, map_sum]
    have htrunc : (qPochhammerInf (a * q) q *
        psSum (fun k ↦ qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) * β k)).coeff d =
        ∑ k ∈ Finset.range (d + 1),
          (qPochhammerInf (a * q) q *
            (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) * β k)).coeff d := by
      rw [← map_sum, ← Finset.mul_sum]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_k (by omega)
    rw [htrunc]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · intro k _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
            PowerSeries.invOfUnit (qPochhammer c q N) 1 *
            (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) =
          (qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
            PowerSeries.invOfUnit (qPochhammer c q N) 1 *
            qPochhammer ρ q k * q ^ (k * (k - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) * (-c) ^ k := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt hnc (by omega)
    · have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
            PowerSeries.invOfUnit (qPochhammer c q N) 1 *
            (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1 * β k) =
          ((qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1) *
            (qPochhammerInf c q * PowerSeries.invOfUnit (qPochhammer c q N) 1)) *
            (qPochhammerInf (a * q) q *
              (qPochhammer ρ q k * (-c) ^ k * q ^ (k * (k - 1) / 2) * β k)) := by ring
      rw [hre]
      have h1_unit : ∀ j ≤ d,
          ((qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1) *
            (qPochhammerInf c q * PowerSeries.invOfUnit (qPochhammer c q N) 1)).coeff j =
          (1 : R⟦X⟧).coeff j := by
        intro j hj
        have hA : ∀ s ≤ j, (qPochhammerInf q q * PowerSeries.invOfUnit (qPochhammer q q (N - k)) 1).coeff s =
            (1 : R⟦X⟧).coeff s := fun s hs ↦ by
          rw [coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := N - k) (by omega)).symm)
            (fun _ _ ↦ rfl),
            mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq _)]
        have hB : ∀ s ≤ j, (qPochhammerInf c q * PowerSeries.invOfUnit (qPochhammer c q N) 1).coeff s =
            (1 : R⟦X⟧).coeff s := fun s hs ↦ by
          rw [coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (N := N) (by omega)).symm)
            (fun _ _ ↦ rfl),
            mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hc _)]
        simpa using coeff_mul_eq_of_forall_coeff_eq hA hB
      simpa using coeff_mul_eq_of_forall_coeff_eq h1_unit (fun _ _ ↦ rfl)
  have hRHS_N : (qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
      ∑ r ∈ Finset.range (N + 1),
        qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1).coeff d =
      (qPochhammerInf c q *
        psSum (fun r ↦ qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r)).coeff d := by
    rw [Finset.mul_sum, map_sum]
    have htrunc : (qPochhammerInf c q *
        psSum (fun r ↦ qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r)).coeff d =
        ∑ r ∈ Finset.range (d + 1),
          (qPochhammerInf c q *
            (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r)).coeff d := by
      rw [← map_sum, ← Finset.mul_sum]
      exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
        coeff_psSum_eq_sum hord_r (by omega)
    rw [htrunc]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1)) ?_).symm.trans
      (Finset.sum_congr rfl fun r hr ↦ ?_)
    · intro r _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
            (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r *
              PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) =
          (qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
            qPochhammer ρ q r * q ^ (r * (r - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) *
            (-c) ^ r := by ring
      rw [hre]
      exact coeff_mul_pow_eq_zero_of_lt hnc (by omega)
    · have hrle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hre : qPochhammerInf q q * qPochhammerInf (a * q) q * qPochhammerInf c q *
            (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r *
              PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) =
          ((qPochhammerInf q q * qPochhammerInf (a * q) q) *
            PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1) *
            (qPochhammerInf c q *
              (qPochhammer ρ q r * (-c) ^ r * q ^ (r * (r - 1) / 2) *
                PowerSeries.invOfUnit (qPochhammer c q r) 1 * α r)) := by ring
      rw [hre]
      have h1_unit : ∀ j ≤ d, ((qPochhammerInf q q * qPochhammerInf (a * q) q) *
          PowerSeries.invOfUnit (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)) 1).coeff j =
          (1 : R⟦X⟧).coeff j := by
        intro j hj
        have hpeq : ∀ s ≤ j, (qPochhammerInf q q * qPochhammerInf (a * q) q).coeff s =
            (qPochhammer q q (N - r) * qPochhammer (a * q) q (N + r)).coeff s := fun s hs ↦
          coeff_mul_eq_of_forall_coeff_eq
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
            (fun t ht ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm)
        rw [coeff_mul_eq_of_forall_coeff_eq hpeq (fun _ _ ↦ rfl),
          mul_invOfUnit_of_eq_one
            (by simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq])]
      simpa using coeff_mul_eq_of_forall_coeff_eq h1_unit (fun _ _ ↦ rfl)
  rw [← hLHS_N, hN, hRHS_N]

/-- The classical **unit Bailey pair** `(α, β)` relative to `(1, X)` in `R⟦X⟧`:
* `α_0 = 1`, `α_n = (-1)^n X^{n(n-1)/2} (1 + X^n)` for `n ≥ 1`,
* `β_0 = 1`, `β_n = 0` for `n ≥ 1`. -/
noncomputable def unitBaileyAlpha (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 1
  | n + 1 => (-1 : R⟦X⟧) ^ (n + 1) * (X : R⟦X⟧) ^ ((n + 1) * n / 2) * (1 + X ^ (n + 1))

noncomputable def unitBaileyBeta (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 1
  | _ + 1 => 0

/-- Proof that `(unitBaileyAlpha R, unitBaileyBeta R)` is a Bailey pair relative to `(1, X)`. -/
theorem unitBaileyPair (R : Type*) [CommRing R] :
    IsBaileyPair (1 : R⟦X⟧) (X : R⟦X⟧) (unitBaileyAlpha R) (unitBaileyBeta R) := by
  intro n
  cases n with
  | zero => simp [unitBaileyAlpha, unitBaileyBeta, invOfUnit_one_eq_one]
  | succ m =>
    set n := m + 1
    have hn0 : 0 < n := Nat.succ_pos m
    simp only [unitBaileyBeta, one_mul]
    -- Use Euler's 1st & 2nd identities in `(Polynomial R)⟦X⟧` at `Z = C Polynomial.X * X`
    let Cmap : R⟦X⟧ →+* (Polynomial R)⟦X⟧ := PowerSeries.map Polynomial.C
    let Q : (Polynomial R)⟦X⟧ := X
    let Z : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X * X
    have hQ : Q.constantCoeff = 0 := PowerSeries.constantCoeff_X
    have hZ : Z.constantCoeff = 0 := by simp [Z]
    have hQnZ : (Q ^ n * Z).constantCoeff = 0 := by simp [hZ]
    have he1 := euler_qBinom_zero hQ hQnZ
    have he2 := euler_qBinom_alt hQ hZ
    have hshift := qPochhammerInf_eq_qPochhammer_mul_shift (a := Z) hQ n
    -- `(Z; Q)_n = E_2(Z) * E_1(Q^n Z)`
    have hpoly : qPochhammer Z Q n =
        psSum (fun j ↦ (-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j) *
        psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k) := by
      apply (isUnit_qPochhammerInf (q := Q) hQnZ).mul_right_cancel
      have hcomm : Q ^ n * Z = Z * Q ^ n := mul_comm _ _
      calc qPochhammer Z Q n * qPochhammerInf (Q ^ n * Z) Q
          = qPochhammer Z Q n * qPochhammerInf (Z * Q ^ n) Q := by rw [hcomm]
        _ = qPochhammerInf Z Q := hshift.symm
        _ = psSum (fun j ↦ (-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j) * 1 := by
              rw [he2, mul_one]
        _ = psSum (fun j ↦ (-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j) *
            (qPochhammerInf (Q ^ n * Z) Q *
              psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k)) := by
              rw [he1]
        _ = _ := by ring
    -- Extract the `Polynomial.X ^ (2 * n)` coefficient at degree `d + (3 * n * n - n) / 2 + 2 * n`
    have hLHS_zero : ∀ k : ℕ, ((qPochhammer Z Q n).coeff k).coeff (2 * n) = 0 := by
      -- `qPochhammer Z Q n` has Polynomial.X degree ≤ n < 2 * n at every X-coefficient
      have hdeg : ∀ t : ℕ, ∀ k : ℕ, ∀ r : ℕ, t < r → ((qPochhammer Z Q t).coeff k).coeff r = 0 := by
        intro t
        induction t with
        | zero =>
          intro k r hr
          rw [qPochhammer_zero, PowerSeries.coeff_one]
          split_ifs
          · rw [Polynomial.coeff_one, ite_eq_right (by omega)]
          · simp
        | succ t ih =>
          intro k r hr
          rw [qPochhammer_succ, mul_sub, mul_one, map_sub, Polynomial.coeff_sub]
          have h1 : ((qPochhammer Z Q t).coeff k).coeff r = 0 := ih k r (by omega)
          have h2 : ((qPochhammer Z Q t * (Z * Q ^ t)).coeff k).coeff r = 0 := by
            have hre : qPochhammer Z Q t * (Z * Q ^ t) =
                PowerSeries.C Polynomial.X * (qPochhammer Z Q t * (X : (Polynomial R)⟦X⟧) ^ (t + 1)) := by
              simp only [Z, Q, pow_succ']; ring
            rw [hre, PowerSeries.coeff_C_mul, mul_comm]
            cases r with
            | zero => omega
            | succ r' =>
              rw [Polynomial.coeff_mul_X, mul_comm, PowerSeries.coeff_X_pow_mul']
              split_ifs with hk
              · exact ih (k - (t + 1)) r' (by omega)
              · simp
          rw [h1, h2, sub_self]
      intro k
      exact hdeg n k (2 * n) (by omega)
    have hcoeff_Cmap_Zpow : ∀ (f : R⟦X⟧) (s k : ℕ),
        ((Cmap f * Z ^ s).coeff k).coeff (2 * n) = if s = 2 * n then (f * X ^ (2 * n)).coeff k else 0 := by
      intro f s k
      have hZs : Z ^ s = PowerSeries.C (Polynomial.X ^ s) * (X : (Polynomial R)⟦X⟧) ^ s := by
        simp [Z, mul_pow]
      rw [hZs, show Cmap f * (PowerSeries.C (Polynomial.X ^ s) * X ^ s) =
          PowerSeries.C (Polynomial.X ^ s) * (Cmap f * X ^ s) by ring,
        PowerSeries.coeff_C_mul]
      have hCmapX : Cmap f * (X : (Polynomial R)⟦X⟧) ^ s = Cmap (f * X ^ s) := by
        simp [Cmap, map_mul, map_pow]
      rw [hCmapX, PowerSeries.coeff_map, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : s = 2 * n
      · subst h; simp
      · have h' : 2 * n ≠ s := Ne.symm h
        simp [h, h']
    -- Thus the bilateral sum `∑_{j=0}^{2n} (-1)^j X^{j(j-1)/2 + n(2n-j)} / ((X;X)_j (X;X)_{2n-j}) = 0`
    have hsum_zero : ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (j * (j - 1) / 2 + n * (2 * n - j)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X j * qPochhammer (X : R⟦X⟧) X (2 * n - j)) 1 = 0 := by
      ext d
      rw [map_zero]
      set D := d + 2 * n
      have h0 : ((qPochhammer Z Q n).coeff D).coeff (2 * n) = 0 := hLHS_zero D
      rw [hpoly] at h0
      have hord1 : ∀ j t, t < j →
          ((-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j).coeff t = 0 :=
        fun j t ht ↦ coeff_mul_pow_eq_zero_of_lt hZ ht
      have hord2 : ∀ k t, t < k →
          (PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k).coeff t = 0 :=
        fun k t ht ↦ coeff_mul_pow_eq_zero_of_lt hQnZ ht
      have htrunc : (psSum (fun j ↦ (-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j) *
          psSum (fun k ↦ PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k)).coeff D =
          ((∑ j ∈ Finset.range (D + 1), (-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j) *
            (∑ k ∈ Finset.range (D + 1), PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k)).coeff D :=
        coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ coeff_psSum_eq_sum hord1 (by omega))
          (fun t ht ↦ coeff_psSum_eq_sum hord2 (by omega))
      rw [htrunc, Finset.sum_mul_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum] at h0
      simp only [Polynomial.lcoeff_apply] at h0
      have hinner : ∀ j ∈ Finset.range (D + 1),
          ((∑ k ∈ Finset.range (D + 1),
            (-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j *
            (PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k)).coeff D).coeff (2 * n) =
          if j ≤ 2 * n then
            ((-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (j * (j - 1) / 2 + n * (2 * n - j)) *
              PowerSeries.invOfUnit
                (qPochhammer (X : R⟦X⟧) X j * qPochhammer (X : R⟦X⟧) X (2 * n - j)) 1).coeff d
          else 0 := by
        intro j _
        rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        have hterm : ∀ k ∈ Finset.range (D + 1),
            (((-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j *
              (PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k)).coeff D).coeff (2 * n) =
            if j + k = 2 * n then
              ((-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (j * (j - 1) / 2 + n * k) *
                PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X j * qPochhammer (X : R⟦X⟧) X k) 1 *
                X ^ (2 * n)).coeff D
            else 0 := by
          intro k _
          have hcc_j : (qPochhammer (X : R⟦X⟧) X j).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X j
          have hcc_k : (qPochhammer (X : R⟦X⟧) X k).constantCoeff = 1 :=
            constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X k
          have hinv := invOfUnit_mul_invOfUnit hcc_j hcc_k
          have hteq : (-1 : (Polynomial R)⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) *
                PowerSeries.invOfUnit (qPochhammer Q Q j) 1 * Z ^ j *
                (PowerSeries.invOfUnit (qPochhammer Q Q k) 1 * (Q ^ n * Z) ^ k) =
              Cmap ((-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (j * (j - 1) / 2 + n * k) *
                PowerSeries.invOfUnit
                  (qPochhammer (X : R⟦X⟧) X j * qPochhammer (X : R⟦X⟧) X k) 1) * Z ^ (j + k) := by
            rw [mul_pow (Q ^ n) Z k, ← pow_mul, pow_add, pow_add, ← hinv]
            simp only [Cmap, Q, map_mul, map_pow, map_neg, map_one, map_qPochhammer,
              PowerSeries.map_X, map_invOfUnit_of_eq_one _ hcc_j, map_invOfUnit_of_eq_one _ hcc_k]
            ring
          rw [hteq, hcoeff_Cmap_Zpow]
        rw [Finset.sum_congr rfl hterm]
        by_cases hj : j ≤ 2 * n
        · rw [ite_eq_left hj, Finset.sum_eq_single (2 * n - j)]
          · rw [ite_eq_left (by omega : j + (2 * n - j) = 2 * n), mul_comm,
              PowerSeries.coeff_X_pow_mul']
            simp [D]
          · intro k _ hne; rw [ite_eq_right (by omega)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [ite_eq_right hj]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl hinner] at h0
      rw [← h0, map_sum]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ D + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      · intro j _ hnot
        rw [Finset.mem_range, not_lt] at hnot
        rw [ite_eq_right (by omega)]
    -- Pair `j = n + r` and `j = n - r` and cancel the common factor `(-1)^n * X^{(3n^2 - n)/2}`
    set E := n * (3 * n - 1) / 2
    have hpair_eq : (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ E *
        ∑ r ∈ Finset.range (n + 1),
          unitBaileyAlpha R r *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1 =
        ∑ j ∈ Finset.range (2 * n + 1),
          (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (j * (j - 1) / 2 + n * (2 * n - j)) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X j * qPochhammer (X : R⟦X⟧) X (2 * n - j)) 1 := by
      have hexp_pos : ∀ r ≤ n, (n + r) * (n + r - 1) / 2 + n * (2 * n - (n + r)) = E + r * (r - 1) / 2 := by
        intro r hr
        have h2a : 2 ∣ (n + r) * (n + r - 1) := by
          cases h : n + r with
          | zero => simp
          | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
        have h2b : 2 ∣ n * (3 * n - 1) := by
          rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (3 * (t + t) - 1), by ring⟩
          · have hodd : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
            rw [ht, hodd]; exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
        have h2c : 2 ∣ r * (r - 1) := by
          cases r with
          | zero => simp
          | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
        have hmul : (n + r) * (n + r - 1) + 2 * (n * (2 * n - (n + r))) =
            n * (3 * n - 1) + r * (r - 1) := by
          have hsub1 : 2 * n - (n + r) = n - r := by omega
          rw [hsub1]
          zify [hr, show 1 ≤ n + r by omega, show 1 ≤ 3 * n by omega]
          cases r with
          | zero => simp; ring
          | succ r' => push_cast [show 1 ≤ r' + 1 by omega]; ring
        omega
      have hexp_neg : ∀ r ≤ n, (n - r) * (n - r - 1) / 2 + n * (2 * n - (n - r)) = E + r * (r + 1) / 2 := by
        intro r hr
        have h2a : 2 ∣ (n - r) * (n - r - 1) := by
          cases h : n - r with
          | zero => simp
          | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
        have h2b : 2 ∣ n * (3 * n - 1) := by
          rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (3 * (t + t) - 1), by ring⟩
          · have hodd : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
            rw [ht, hodd]; exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
        have h2c : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
        have hmul : (n - r) * (n - r - 1) + 2 * (n * (2 * n - (n - r))) =
            n * (3 * n - 1) + r * (r + 1) := by
          have hsub1 : 2 * n - (n - r) = n + r := by omega
          rw [hsub1]
          cases hnr : n - r with
          | zero =>
            have hreq : r = n := by omega
            subst hreq
            zify [show 1 ≤ 3 * n by omega]
            ring
          | succ t =>
            have hnt : n = t + 1 + r := by omega
            rw [hnt]
            simp only [Nat.add_sub_cancel]
            zify [show 1 ≤ 3 * (t + 1 + r) by omega]
            ring
        omega
      -- Split RHS into j = n, j = n + (k + 1) for k < n, and j = n - (k + 1) for k < n
      let g : ℕ → R⟦X⟧ := fun j ↦
        (-1 : R⟦X⟧) ^ j * (X : R⟦X⟧) ^ (j * (j - 1) / 2 + n * (2 * n - j)) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X j * qPochhammer (X : R⟦X⟧) X (2 * n - j)) 1
      have hsplit_rhs : ∑ j ∈ Finset.range (2 * n + 1), g j =
          g n + ∑ k ∈ Finset.range n, (g (n + (k + 1)) + g (n - (k + 1))) := by
        have hrange : Finset.range (2 * n + 1) =
            {n} ∪ ((Finset.range n).image (fun k ↦ n + (k + 1)) ∪
              (Finset.range n).image (fun k ↦ n - (k + 1))) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
          constructor
          · intro hj
            rcases lt_trichotomy j n with hlt | rfl | hgt
            · right; right; exact ⟨n - j - 1, by omega, by omega⟩
            · left; rfl
            · right; left; exact ⟨j - n - 1, by omega, by omega⟩
          · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
        have hd1 : Disjoint ({n} : Finset ℕ)
            ((Finset.range n).image (fun k ↦ n + (k + 1)) ∪
              (Finset.range n).image (fun k ↦ n - (k + 1))) := by
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
          rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> omega
        have hd2 : Disjoint ((Finset.range n).image (fun k ↦ n + (k + 1)))
            ((Finset.range n).image (fun k ↦ n - (k + 1))) := by
          rw [Finset.disjoint_left]
          rintro z hz1 hz2
          simp only [Finset.mem_image, Finset.mem_range] at hz1 hz2
          rcases hz1 with ⟨a, ha, rfl⟩
          rcases hz2 with ⟨b, hb, hb'⟩
          omega
        rw [hrange, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
          Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a ha b hb h ↦ by
            have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega),
          Finset.sum_add_distrib]
      change _ = ∑ j ∈ Finset.range (2 * n + 1), g j
      rw [hsplit_rhs, Finset.sum_range_succ', add_comm, mul_add, Finset.mul_sum]
      congr 1
      · simp only [g, unitBaileyAlpha, Nat.sub_zero, add_zero, one_mul]
        have h0 := hexp_pos 0 (Nat.zero_le n)
        simp only [add_zero, Nat.zero_mul, Nat.zero_div] at h0
        have h2n : 2 * n - n = n := by omega
        rw [h0, h2n]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < n := Finset.mem_range.mp hk
        have hkle : k + 1 ≤ n := by omega
        have h1 := hexp_pos (k + 1) hkle
        have h2 := hexp_neg (k + 1) hkle
        simp only [g, unitBaileyAlpha]
        have hsub1 : 2 * n - (n + (k + 1)) = n - (k + 1) := by omega
        have hsub2 : 2 * n - (n - (k + 1)) = n + (k + 1) := by omega
        have hmul_comm : qPochhammer (X : R⟦X⟧) X (n + (k + 1)) * qPochhammer (X : R⟦X⟧) X (n - (k + 1)) =
            qPochhammer (X : R⟦X⟧) X (n - (k + 1)) * qPochhammer (X : R⟦X⟧) X (n + (k + 1)) :=
          mul_comm _ _
        have hsign : (-1 : R⟦X⟧) ^ (n - (k + 1)) = (-1 : R⟦X⟧) ^ (n + (k + 1)) := by
          have hadd : n + (k + 1) = (n - (k + 1)) + 2 * (k + 1) := by omega
          rw [hadd, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hexp_shift : (k + 1) * (k + 1 + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
          have h2k : 2 ∣ (k + 1) * k := by simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
          have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          omega
        rw [h1, h2, hsub1, hsub2, hmul_comm, hsign, Nat.add_sub_cancel, hexp_shift,
          pow_add, pow_add, pow_add, pow_add]
        ring
    rw [hsum_zero] at hpair_eq
    -- Cancel `(-1)^n` and `X^E`
    have hmul_zero : (X : R⟦X⟧) ^ E *
        ∑ r ∈ Finset.range (n + 1),
          unitBaileyAlpha R r *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - r) * qPochhammer (X : R⟦X⟧) X (n + r)) 1 = 0 := by
      have hsq : (-1 : R⟦X⟧) ^ n * (-1 : R⟦X⟧) ^ n = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have h := congrArg ((-1 : R⟦X⟧) ^ n * ·) hpair_eq
      simpa [← mul_assoc, hsq] using h
    change (0 : R⟦X⟧) = _
    ext d
    have hd := congrArg (PowerSeries.coeff (d + E)) hmul_zero
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left E d), Nat.add_sub_cancel,
      map_zero] at hd
    simpa [map_zero] using hd.symm

end WatsonFineBaileyEngine

/-! ### Canonical Third-Order Mock Theta Functions (`f3, phi3, psi3, chi3, omega3, nu3, rho3`) -/

section MockThetaOrder3

variable (R : Type*) [CommRing R]

/-- 3rd-order mock theta function `f(q) = ∑_{n ≥ 0} q^{n²} / (-q; q)_n²`. -/
noncomputable def f3 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n ^ 2) 1

/-- 3rd-order mock theta function `φ(q) = ∑_{n ≥ 0} q^{n²} / (-q²; q²)_n`. -/
noncomputable def phi3 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n) 1

/-- 3rd-order mock theta function `ψ(q) = ∑_{n ≥ 1} q^{n²} / (q; q²)_n`. -/
noncomputable def psi3 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- 3rd-order mock theta function `χ(q) = ∑_{n ≥ 0} q^{n²} (-q; q)_n / (-q³; q³)_n
  = ∑_{n ≥ 0} q^{n²} / ∏_{k=1}^n (1 - q^k + q^{2k})`. -/
noncomputable def chi3 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) X n *
    PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 3) n) 1

/-- Watson's 3rd-order mock theta function `ω(q) = ∑_{n ≥ 0} q^{2n(n+1)} / (q; q²)_{n+1}²`. -/
noncomputable def omega3 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2) 1

/-- Watson's 3rd-order mock theta function `ν(q) = ∑_{n ≥ 0} q^{n(n+1)} / (-q; q²)_{n+1}`. -/
noncomputable def nu3 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- Watson's 3rd-order mock theta function `ρ(q) = ∑_{n ≥ 0} q^{2n(n+1)} (q; q²)_{n+1} / (q³; q⁶)_{n+1}
  = ∑_{n ≥ 0} q^{2n(n+1)} / ∏_{k=0}^n (1 + q^{2k+1} + q^{4k+2})`. -/
noncomputable def rho3 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n * (n + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 6) (n + 1)) 1

/-- Cyclotomic denominator representation of `χ(q)`:
`χ(q) = ∑_{n ≥ 0} q^{n²} / ∏_{k=0}^{n-1} (1 - q^{k+1} + q^{2(k+1)})`. -/
theorem chi3_eq_cyclotomic_sum :
    chi3 R = psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) *
      PowerSeries.invOfUnit (∏ k ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))) 1 := by
  unfold chi3
  refine psSum_congr fun n ↦ ?_
  have hfac : qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 3) n =
      qPochhammer (-X : R⟦X⟧) X n *
        ∏ k ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1))) := by
    unfold qPochhammer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1 : (X : R⟦X⟧) ^ 3 * (X ^ 3) ^ k = (X ^ (k + 1)) ^ 3 := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
    have h2 : (X : R⟦X⟧) * X ^ k = X ^ (k + 1) := (pow_succ' _ _).symm
    have h3 : (X : R⟦X⟧) ^ (2 * (k + 1)) = (X ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add, h1, h2, h3]
    ring
  have hcc1 : (qPochhammer (-X : R⟦X⟧) X n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  have hcc2 : (∏ k ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))).constantCoeff = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have h2 : 2 * (k + 1) ≠ 0 := by omega
    simp [map_pow, zero_pow h2]
  rw [hfac, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
  have hcancel := mul_invOfUnit_of_eq_one hcc1
  calc (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) X n *
        (PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1 *
          PowerSeries.invOfUnit (∏ k ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))) 1)
      = (X : R⟦X⟧) ^ (n * n) * (qPochhammer (-X : R⟦X⟧) X n * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1) *
          PowerSeries.invOfUnit (∏ k ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (k + 1) + X ^ (2 * (k + 1)))) 1 := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Cyclotomic denominator representation of `ρ(q)`:
`ρ(q) = ∑_{n ≥ 0} q^{2n(n+1)} / ∏_{k=0}^n (1 + q^{2k+1} + q^{4k+2})`. -/
theorem rho3_eq_cyclotomic_sum :
    rho3 R = psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
      PowerSeries.invOfUnit (∏ k ∈ Finset.range (n + 1), (1 + (X : R⟦X⟧) ^ (2 * k + 1) + X ^ (4 * k + 2))) 1 := by
  unfold rho3
  refine psSum_congr fun n ↦ ?_
  have hfac : qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 6) (n + 1) =
      qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) *
        ∏ k ∈ Finset.range (n + 1), (1 + (X : R⟦X⟧) ^ (2 * k + 1) + X ^ (4 * k + 2)) := by
    unfold qPochhammer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1 : (X : R⟦X⟧) ^ 3 * (X ^ 6) ^ k = (X ^ (2 * k + 1)) ^ 3 := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
    have h2 : (X : R⟦X⟧) * (X ^ 2) ^ k = X ^ (2 * k + 1) := by
      rw [← pow_mul, ← pow_succ']
    have h3 : (X : R⟦X⟧) ^ (4 * k + 2) = (X ^ (2 * k + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [h1, h2, h3]
    ring
  have hcc1 : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
  have hcc2 : (∏ k ∈ Finset.range (n + 1), (1 + (X : R⟦X⟧) ^ (2 * k + 1) + X ^ (4 * k + 2))).constantCoeff = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have h1 : 2 * k + 1 ≠ 0 := by omega
    have h2 : 4 * k + 2 ≠ 0 := by omega
    simp [map_pow, zero_pow h1, zero_pow h2]
  rw [hfac, ← invOfUnit_mul_invOfUnit hcc1 hcc2]
  have hcancel := mul_invOfUnit_of_eq_one hcc1
  calc (X : R⟦X⟧) ^ (2 * n * (n + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) *
        (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1 *
          PowerSeries.invOfUnit (∏ k ∈ Finset.range (n + 1), (1 + (X : R⟦X⟧) ^ (2 * k + 1) + X ^ (4 * k + 2))) 1)
      = (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
          (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1) *
          PowerSeries.invOfUnit (∏ k ∈ Finset.range (n + 1), (1 + (X : R⟦X⟧) ^ (2 * k + 1) + X ^ (4 * k + 2))) 1 := by
          ring
    _ = _ := by rw [hcancel, mul_one]

@[simp] theorem constantCoeff_f3 : (f3 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, f3, coeff_psSum]
  simp [invOfUnit_one_eq_one]

@[simp] theorem constantCoeff_phi3 : (phi3 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, phi3, coeff_psSum]
  simp [invOfUnit_one_eq_one]

@[simp] theorem constantCoeff_psi3 : (psi3 R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psi3, coeff_psSum]
  simp

@[simp] theorem constantCoeff_chi3 : (chi3 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, chi3, coeff_psSum]
  simp [invOfUnit_one_eq_one]

@[simp] theorem constantCoeff_omega3 : (omega3 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, omega3, coeff_psSum]
  simp

@[simp] theorem constantCoeff_nu3 : (nu3 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, nu3, coeff_psSum]
  simp

@[simp] theorem constantCoeff_rho3 : (rho3 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, rho3, coeff_psSum]
  simp

theorem map_f3 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (f3 R) = f3 S := by
  unfold f3; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : R⟦X⟧) X n ^ 2).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one (a := (-X : R⟦X⟧)) (by simp) n]
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_phi3 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (phi3 R) = phi3 S := by
  unfold phi3; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_psi3 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (psi3 R) = psi3 S := by
  unfold psi3; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_chi3 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (chi3 R) = chi3 S := by
  unfold chi3; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-((X : R⟦X⟧) ^ 3)) (X ^ 3) n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_omega3 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (omega3 R) = omega3 S := by
  unfold omega3; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1) ^ 2).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)]
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_nu3 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (nu3 R) = nu3 S := by
  unfold nu3; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_rho3 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rho3 R) = rho3 S := by
  unfold rho3; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 6) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

end MockThetaOrder3

/-! ### Canonical Fifth-Order Mock Theta Functions
  (`f0_5, phi0_5, psi0_5, F0_5, chi0_5` and `f1_5, phi1_5, psi1_5, F1_5, chi1_5`) -/

section MockThetaOrder5

variable (R : Type*) [CommRing R]

/-- 5th-order mock theta function `f₀(q) = ∑_{n ≥ 0} q^{n²} / (-q; q)_n`. -/
noncomputable def f0_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- 5th-order mock theta function `φ₀(q) = ∑_{n ≥ 0} q^{n²} (-q; q²)_n`. -/
noncomputable def phi0_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n

/-- 5th-order mock theta function `ψ₀(q) = ∑_{n ≥ 0} q^{(n+1)(n+2)/2} (-q; q)_n`. -/
noncomputable def psi0_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) * qPochhammer (-X : R⟦X⟧) X n

/-- 5th-order mock theta function `F₀(q) = ∑_{n ≥ 0} q^{2n²} / (q; q²)_n`. -/
noncomputable def F0_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n * n) * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) n) 1

/-- 5th-order mock theta function `χ₀(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_n`. -/
noncomputable def chi0_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) 1

/-- 5th-order mock theta function `f₁(q) = ∑_{n ≥ 0} q^{n(n+1)} / (-q; q)_n`. -/
noncomputable def f1_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * (n + 1)) * PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- 5th-order mock theta function `φ₁(q) = ∑_{n ≥ 0} q^{(n+1)²} (-q; q²)_n`. -/
noncomputable def phi1_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) * qPochhammer (-X : R⟦X⟧) (X ^ 2) n

/-- 5th-order mock theta function `ψ₁(q) = ∑_{n ≥ 0} q^{n(n+1)/2} (-q; q)_n`. -/
noncomputable def psi1_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n

/-- 5th-order mock theta function `F₁(q) = ∑_{n ≥ 0} q^{2n(n+1)} / (q; q²)_{n+1}`. -/
noncomputable def F1_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- 5th-order mock theta function `χ₁(q) = ∑_{n ≥ 0} q^n / (q^{n+1}; q)_{n+1}`. -/
noncomputable def chi1_5 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ n * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1

@[simp] theorem constantCoeff_f0_5 : (f0_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, f0_5, coeff_psSum]; simp [invOfUnit_one_eq_one]

@[simp] theorem constantCoeff_phi0_5 : (phi0_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, phi0_5, coeff_psSum]; simp

@[simp] theorem constantCoeff_psi0_5 : (psi0_5 R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psi0_5, coeff_psSum]; simp [triNat]

@[simp] theorem constantCoeff_F0_5 : (F0_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, F0_5, coeff_psSum]; simp [invOfUnit_one_eq_one]

@[simp] theorem constantCoeff_chi0_5 : (chi0_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, chi0_5, coeff_psSum]; simp [invOfUnit_one_eq_one]

@[simp] theorem constantCoeff_f1_5 : (f1_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, f1_5, coeff_psSum]; simp [invOfUnit_one_eq_one]

@[simp] theorem constantCoeff_phi1_5 : (phi1_5 R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, phi1_5, coeff_psSum]; simp

@[simp] theorem constantCoeff_psi1_5 : (psi1_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psi1_5, coeff_psSum]; simp [triNat]

@[simp] theorem constantCoeff_F1_5 : (F1_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, F1_5, coeff_psSum]; simp

@[simp] theorem constantCoeff_chi1_5 : (chi1_5 R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, chi1_5, coeff_psSum]; simp

theorem map_f0_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (f0_5 R) = f0_5 S := by
  unfold f0_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : R⟦X⟧) X n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_phi0_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (phi0_5 R) = phi0_5 S := by
  unfold phi0_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  simp [map_qPochhammer]

theorem map_psi0_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (psi0_5 R) = psi0_5 S := by
  unfold psi0_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  simp [map_qPochhammer]

theorem map_F0_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (F0_5 R) = F0_5 S := by
  unfold F0_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X n
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_chi0_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (chi0_5 R) = chi0_5 S := by
  unfold chi0_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [map_pow]) n
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_f1_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (f1_5 R) = f1_5 S := by
  unfold f1_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (-X : R⟦X⟧) X n).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) n
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_phi1_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (phi1_5 R) = phi1_5 S := by
  unfold phi1_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  simp [map_qPochhammer]

theorem map_psi1_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (psi1_5 R) = psi1_5 S := by
  unfold psi1_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  simp [map_qPochhammer]

theorem map_F1_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (F1_5 R) = F1_5 S := by
  unfold F1_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

theorem map_chi1_5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (chi1_5 R) = chi1_5 S := by
  unfold chi1_5; rw [map_psSum]; refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)).constantCoeff = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp [map_pow]) (n + 1)
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

/-- 5th-order Mock Theta Conjecture auxiliary function `Φ(q) = -1 + ∑_{n ≥ 0} q^{5n²} / ((q; q⁵)_{n+1} (q⁴; q⁵)_n)`. -/
noncomputable def Phi5 : R⟦X⟧ :=
  -1 + psSum fun n ↦ (X : R⟦X⟧) ^ (5 * n * n) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 5) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 5) n) 1

/-- 5th-order Mock Theta Conjecture auxiliary function `Ψ(q) = -1 + ∑_{n ≥ 0} q^{5n²} / ((q²; q⁵)_{n+1} (q³; q⁵)_n)`. -/
noncomputable def Psi5 : R⟦X⟧ :=
  -1 + psSum fun n ↦ (X : R⟦X⟧) ^ (5 * n * n) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 5) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 5) n) 1

end MockThetaOrder5

/-! ### Canonical 6th-, 7th-, and 10th-Order Mock Theta Functions (Lost Notebook & Last Letter) -/

section MockThetaOrders6_7_10

variable (R : Type*) [CommRing R]

/-- 6th-order mock theta function `φ₆(q) = ∑_{n ≥ 0} (-1)^n q^{n²} (q; q²)_n / (-q; q)_{2n}`. -/
noncomputable def phi6 : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1

/-- 6th-order mock theta function `ψ₆(q) = ∑_{n ≥ 0} (-1)^n q^{(n+1)²} (q; q²)_n / (-q; q)_{2n+1}`. -/
noncomputable def psi6 : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1

/-- 6th-order mock theta function `ρ₆(q) = ∑_{n ≥ 0} q^{n(n+1)/2} (-q; q)_n / (q; q²)_{n+1}`. -/
noncomputable def rho6 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat n * qPochhammer (-X : R⟦X⟧) X n *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- 6th-order mock theta function `σ₆(q) = ∑_{n ≥ 0} q^{(n+1)(n+2)/2} (-q; q)_n / (q; q²)_{n+1}`. -/
noncomputable def sigma6 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) * qPochhammer (-X : R⟦X⟧) X n *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- 6th-order mock theta function `λ₆(q) = ∑_{n ≥ 0} (-1)^n q^n (q; q²)_n / (-q; q)_n`. -/
noncomputable def lambda6 : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X n) 1

/-- 6th-order mock theta function `γ₆(q) = ∑_{n ≥ 0} q^{n²} (q; q)_n / (q³; q³)_n`. -/
noncomputable def gamma6 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * qPochhammer (X : R⟦X⟧) X n *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 3) n) 1

/-- Twice the 6th-order Cesàro mock theta function `2 μ₆(q) = 1 + ∑_{n ≥ 0} (-1)^n (q; q²)_n (q^{n+1} + q^{2n+1}) / (-q; q)_{n+1}` (q-adically convergent over any `CommRing R`). -/
noncomputable def twoMu6 : R⟦X⟧ :=
  1 + psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n *
    ((X : R⟦X⟧) ^ (n + 1) + X ^ (2 * n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (n + 1)) 1

/-- 7th-order mock theta function `F₀(q) = ∑_{n ≥ 0} q^{n²} / (q^{n+1}; q)_n`. -/
noncomputable def F0_7 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * n) * PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) 1

/-- 7th-order mock theta function `F₁(q) = ∑_{n ≥ 1} q^{n²} / (q^n; q)_n`. -/
noncomputable def F1_7 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1

/-- 7th-order mock theta function `F₂(q) = ∑_{n ≥ 0} q^{n(n+1)} / (q^{n+1}; q)_{n+1}`. -/
noncomputable def F2_7 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ (n * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X (n + 1)) 1

/-- 10th-order mock theta function `φ₁₀(q) = ∑_{n ≥ 0} q^{n(n+1)/2} / (q; q²)_{n+1}`. -/
noncomputable def phi10 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat n *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- 10th-order mock theta function `ψ₁₀(q) = ∑_{n ≥ 0} q^{(n+1)(n+2)/2} / (q; q²)_{n+1}`. -/
noncomputable def psi10 : R⟦X⟧ :=
  psSum fun n ↦ (X : R⟦X⟧) ^ triNat (n + 1) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (n + 1)) 1

/-- 10th-order mock theta function `X₁₀(q) = ∑_{n ≥ 0} (-1)^n q^{n²} / (-q; q)_{2n}`. -/
noncomputable def X10 : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ (n * n) *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n)) 1

/-- 10th-order mock theta function `χ₁₀(q) = ∑_{n ≥ 0} (-1)^n q^{(n+1)²} / (-q; q)_{2n+1}`. -/
noncomputable def chi10 : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * (X : R⟦X⟧) ^ ((n + 1) * (n + 1)) *
    PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) X (2 * n + 1)) 1

end MockThetaOrders6_7_10

end LostNotebook
