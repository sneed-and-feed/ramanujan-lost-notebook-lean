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
# Wave 3A Slice 2: Book pp. 6 & 41 False-Theta and Eulerian Identities

This module formalizes four catalog entries from `catalog/pages/lost_notebook_partial_theta.json`
over any commutative ring `R` (both division-free and unit-inverse forms):

* **`LN_p006_pt_03`** (Book p. 6, `'e.g.'` entry; `a = 1` specialization of Book p. 12 top entry):
  `(q; q)_∞ * ∑_{n≥0} (-q^{n+1}; q)_n / (q; q)_n * q^n = ψ(q³)`, proved in full parametric
  generality via Cauchy's finite `q`-binomial theorem, formal double-sum interchange, and
  Euler's first `q`-exponential identity (`euler_qBinom_zero`).
* **`LN_p006_pt_04`** (Book p. 6, fourth entry from bottom; repeated on Book p. 16):
  `(q; q)_∞ * ∑_{n≥0} (-q; q²)_n / (q; q)_{2n} * q^{n²} = φ(-q⁶)`, proved via a 2-step
  `bailey_lemma_one_param` / `bailey_pair_limit_one_param` chain from `unitBaileyPair`,
  `jacobi_triple_product_pos_pow`, and `euler_odd_distinct`.
* **`LN_p041_pt_01`** (Book p. 41, sixth entry):
  `ψ(q) * ∑_{n≥0} (-1)^n (q; q²)_n / (q⁴; q⁴)_n * q^{n²} = φ(q³)`, proved from the exact same
  `bailey_lemma_one_param` / `bailey_pair_limit_one_param` chain (at `ρ = -1, c = -q²`) followed
  by `negSubst`.
* **`LN_p041_pt_03`** (Book p. 41, eighth entry; repeated on Book p. 3):
  `ψ(q) * ∑_{n≥0} (-1)^n (q; q²)_n / (q²; q²)_n² * q^{n²} = 1`, proved directly from
  `bailey_pair_limit_one_param` on the trivial singleton Bailey pair followed by `negSubst`.
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.Wave3.FalseTheta

open LostNotebook LostNotebook.Core.BilateralTheta

/-! ### Section 1: Shared `negSubst`, `expand`, and Bailey-Limit Infrastructure -/

section BaileyLimitInfra

variable {R : Type*} [CommRing R]

lemma negSubst_psSum (f : ℕ → R⟦X⟧) :
    negSubst R (psSum f) = psSum (fun n ↦ negSubst R (f n)) := by
  ext d
  rw [coeff_negSubst, coeff_psSum, coeff_psSum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_negSubst]

lemma negSubst_qPochhammer (a q : R⟦X⟧) (n : ℕ) :
    negSubst R (qPochhammer a q n) = qPochhammer (negSubst R a) (negSubst R q) n :=
  map_qPochhammer (negSubst R) a q n

lemma negSubst_invOfUnit {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    negSubst R (PowerSeries.invOfUnit u 1) = PowerSeries.invOfUnit (negSubst R u) 1 := by
  have hnu : (negSubst R u).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, hu]
  apply (isUnit_of_constantCoeff_eq_one hnu).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hnu]

lemma negSubst_expand_odd {k : ℕ} (hk : k ≠ 0) (hodd : k % 2 = 1) (f : R⟦X⟧) :
    negSubst R (f.expand k hk) = (negSubst R f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    rw [coeff_negSubst, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, coeff_negSubst,
      pow_mul]
    have hpow : (-1 : R) ^ k = -1 := by
      have hdiv2 := Nat.div_add_mod k 2
      rw [hodd] at hdiv2
      rw [← hdiv2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow]
  · rw [coeff_negSubst, PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv,
      PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv, mul_zero]

lemma neg_one_pow_sq (n : ℕ) : (-1 : R⟦X⟧) ^ (n * n) = (-1 : R⟦X⟧) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
    have h2 : k + k = 2 * k := by ring
    rw [h1, h2, pow_mul (-1 : R⟦X⟧) 2 (2 * k * k), pow_mul (-1 : R⟦X⟧) 2 k,
      neg_one_sq, one_pow, one_pow]
  · have h1 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
    rw [h1, pow_add, pow_add, pow_mul (-1 : R⟦X⟧) 2 (2 * k * k + 2 * k),
      pow_mul (-1 : R⟦X⟧) 2 k, neg_one_sq, one_pow, one_pow]

lemma expand_invOfUnit {k : ℕ} (hk : k ≠ 0) {u : R⟦X⟧} (hu : u.constantCoeff = 1) :
    (PowerSeries.invOfUnit u 1).expand k hk = PowerSeries.invOfUnit (u.expand k hk) 1 := by
  have hku : (u.expand k hk).constantCoeff = 1 := by
    rw [PowerSeries.constantCoeff_expand, hu]
  apply (isUnit_of_constantCoeff_eq_one hku).mul_right_cancel
  rw [← map_mul, invOfUnit_mul_of_eq_one hu, map_one, invOfUnit_mul_of_eq_one hku]

lemma expand_qPochhammer {k : ℕ} (hk : k ≠ 0) (a q : R⟦X⟧) (n : ℕ) :
    (qPochhammer a q n).expand k hk = qPochhammer (a.expand k hk) (q.expand k hk) n := by
  simp [qPochhammer, map_prod]

lemma expand_isBaileyPair {k : ℕ} (hk : k ≠ 0) {a q : R⟦X⟧} (hq : q.constantCoeff = 0)
    {α β : ℕ → R⟦X⟧} (hpair : IsBaileyPair a q α β) :
    IsBaileyPair (a.expand k hk) (q.expand k hk)
      (fun r ↦ (α r).expand k hk) (fun n ↦ (β n).expand k hk) := by
  intro n
  dsimp only
  have h := congrArg (PowerSeries.expand k hk) (hpair n)
  rw [map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcc : (qPochhammer q q (n - r) * qPochhammer (a * q) q (n + r)).constantCoeff = 1 := by
    simp [constantCoeff_qPochhammer_eq_one hq, constantCoeff_qPochhammer_mul_eq_one hq]
  rw [map_mul, expand_invOfUnit hk hcc, map_mul, expand_qPochhammer, expand_qPochhammer, map_mul]

/-- The classical unit Bailey pair expanded to base `X²`, relative to `(1, X²)`. -/
lemma unitBaileyPair_sq (R : Type*) [CommRing R] :
    IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2)
      (fun r ↦ (unitBaileyAlpha R r).expand 2 (by decide)) (unitBaileyBeta R) := by
  have h := expand_isBaileyPair (k := 2) (by decide) PowerSeries.constantCoeff_X (unitBaileyPair R)
  have h1 : (1 : R⟦X⟧).expand 2 (by decide) = 1 := map_one _
  have hX : (X : R⟦X⟧).expand 2 (by decide) = X ^ 2 := PowerSeries.expand_X _ _
  have hβ : (fun n ↦ (unitBaileyBeta R n).expand 2 (by decide)) = unitBaileyBeta R := by
    funext n
    cases n <;> simp [unitBaileyBeta]
  rw [h1, hX, hβ] at h
  exact h

/-- Master specialization of `bailey_pair_limit_one_param` at `(a, q, ρ, c) = (1, X², -X, -X)`:
for ANY Bailey pair `(α, β)` relative to `(1, X²)`,
`(X²; X²)_∞ * ∑_{k≥0} (-X; X²)_k X^{k²} β_k = (-X; X²)_∞ * ∑_{r≥0} X^{r²} α_r`. -/
lemma bailey_limit_negX_sq {α β : ℕ → R⟦X⟧}
    (hpair : IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2) α β) :
    eulerProdPow R 2 *
        psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (X : R⟦X⟧) ^ (k * k) * β k) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 2) *
        psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) * α r) := by
  have hc : (-X : R⟦X⟧).constantCoeff = 0 := by simp
  have hq : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have haq : (1 : R⟦X⟧) * (X : R⟦X⟧) ^ 2 = (-X : R⟦X⟧) * (-X : R⟦X⟧) := by ring
  have hlim := bailey_pair_limit_one_param hc hq haq hpair
  have hexp : ∀ n : ℕ, n + 2 * (n * (n - 1) / 2) = n * n := by
    intro n
    have h2 : 2 ∣ n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have h3 := Nat.mul_div_cancel' h2
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel] at h3 ⊢; nlinarith
  have hL : psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (-(-X : R⟦X⟧)) ^ k *
        ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * β k) =
      psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (X : R⟦X⟧) ^ (k * k) * β k) := by
    refine psSum_congr fun k ↦ ?_
    rw [neg_neg, ← pow_mul, mul_assoc (qPochhammer (-X : R⟦X⟧) (X ^ 2) k), ← pow_add, hexp k]
  have hR : psSum (fun r ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) r * (-(-X : R⟦X⟧)) ^ r *
        ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
        PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) r) 1 * α r) =
      psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) * α r) := by
    refine psSum_congr fun r ↦ ?_
    have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hc (q := (X : R⟦X⟧) ^ 2) r)
    rw [neg_neg, ← pow_mul]
    calc qPochhammer (-X : R⟦X⟧) (X ^ 2) r * X ^ r * X ^ (2 * (r * (r - 1) / 2)) *
          PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) r) 1 * α r
        = (qPochhammer (-X : R⟦X⟧) (X ^ 2) r *
            PowerSeries.invOfUnit (qPochhammer (-X : R⟦X⟧) (X ^ 2) r) 1) *
            (X ^ r * X ^ (2 * (r * (r - 1) / 2))) * α r := by ring
      _ = X ^ (r * r) * α r := by rw [hinv, one_mul, ← pow_add, hexp r]
  rw [one_mul, hL, hR] at hlim
  exact hlim

end BaileyLimitInfra

/-! ### Section 2: Book p. 41 Identities (`LN_p041_pt_03` and `LN_p041_pt_01`) -/

section BookP41

variable (R : Type*) [CommRing R]

/-- The Book p. 41 eighth entry (and p. 3 third entry) Eulerian series for `1 / ψ(q)`:
`∑_{n≥0} (-1)^n (q; q²)_n / (q²; q²)_n² * q^{n²}`. -/
noncomputable def psiInvSeries : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * n) *
    PowerSeries.invOfUnit ((qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) ^ 2) 1

/-- Catalog ID: LN_p041_pt_03
Book p. 41, eighth entry (and Book p. 3, third entry), division-free form over any `CommRing R`:
`ψ(q) * ∑_{n≥0} (-1)^n (q; q²)_n / (q²; q²)_n² * q^{n²} = 1`. -/
theorem LN_p041_pt_03 :
    ramanujanPsi R * psiInvSeries R = 1 := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  let α : ℕ → R⟦X⟧ := fun r ↦ if r = 0 then 1 else 0
  let β : ℕ → R⟦X⟧ := fun n ↦ PowerSeries.invOfUnit ((qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) ^ 2) 1
  have hpair : IsBaileyPair (1 : R⟦X⟧) ((X : R⟦X⟧) ^ 2) α β := by
    intro n
    dsimp only [α, β]
    rw [Finset.sum_eq_single 0]
    · simp only [ite_true, one_mul, Nat.sub_zero, Nat.add_zero, sq]
    · intro r _ hne
      rw [ite_eq_right hne, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  have hlim := bailey_limit_negX_sq hpair
  have hsumα : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) * α r) = 1 := by
    ext d
    rw [coeff_psSum, map_sum, Finset.sum_eq_single 0]
    · simp [α]
    · intro r _ hne; simp [α, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hnot
  rw [hsumα, mul_one] at hlim
  have hneg := congrArg (negSubst R) hlim
  have hneg_e2 : negSubst R (eulerProdPow R 2) = eulerProdPow R 2 := by
    rw [eulerProdPow_eq_expand R (k := 2) (by decide)]
    exact negSubst_expand_two_mul R (k := 1) (by decide) (eulerProd R)
  have hneg_poch : negSubst R (qPochhammerInf (-X : R⟦X⟧) (X ^ 2)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    rw [negSubst_qPochhammerInf, map_neg, negSubst_X, neg_neg, map_pow, negSubst_X, neg_sq]
  have hneg_sum : negSubst R (psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
      (X : R⟦X⟧) ^ (k * k) * β k)) = psiInvSeries R := by
    rw [negSubst_psSum, psiInvSeries]
    refine psSum_congr fun k ↦ ?_
    have hcc : ((qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k) ^ 2).constantCoeff = 1 := by
      simp [constantCoeff_qPochhammer_eq_one hX2 k]
    dsimp only [β]
    rw [map_mul, map_mul, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg, map_pow,
      negSubst_X, neg_sq, map_pow, negSubst_X,
      show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, neg_one_pow_sq,
      negSubst_invOfUnit hcc, map_pow, negSubst_qPochhammer, map_pow, negSubst_X, neg_sq]
    ring
  rw [map_mul, hneg_e2, hneg_sum, hneg_poch] at hneg
  apply (isUnit_eulerProdPow R (k := 2) (by decide)).mul_left_cancel
  calc eulerProdPow R 2 * (ramanujanPsi R * psiInvSeries R)
      = ramanujanPsi R * (eulerProdPow R 2 * psiInvSeries R) := by ring
    _ = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R := by rw [hneg]; ring
    _ = eulerProdPow R 2 * 1 := by rw [ramanujanPsi_mul_qPochhammerInf R, mul_one]

/-- Catalog ID: LN_p041_pt_03
Unit-inverse form of Book p. 41, eighth entry over any `CommRing R`:
`∑_{n≥0} (-1)^n (q; q²)_n / (q²; q²)_n² * q^{n²} = invOfUnit (ψ(q)) 1`. -/
theorem LN_p041_pt_03_invOfUnit :
    psiInvSeries R = PowerSeries.invOfUnit (ramanujanPsi R) 1 := by
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_ramanujanPsi R)).mul_left_cancel
  rw [LN_p041_pt_03 R, mul_invOfUnit_of_eq_one (constantCoeff_ramanujanPsi R)]

/-- The Book p. 41 sixth entry Eulerian series for `φ(q³) / ψ(q)`:
`∑_{n≥0} (-1)^n (q; q²)_n / (q⁴; q⁴)_n * q^{n²}`. -/
noncomputable def phiCubeOverPsiSeries : R⟦X⟧ :=
  psSum fun n ↦ (-1 : R⟦X⟧) ^ n * qPochhammer (X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * n) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) n) 1

/-- Catalog ID: LN_p041_pt_01
Book p. 41, sixth entry, division-free form over any `CommRing R`:
`ψ(q) * ∑_{n≥0} (-1)^n (q; q²)_n / (q⁴; q⁴)_n * q^{n²} = φ(q³)`. -/
theorem LN_p041_pt_01 :
    ramanujanPsi R * phiCubeOverPsiSeries R = (ramanujanPhi R).expand 3 (by decide) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hnX2 : (-((X : R⟦X⟧) ^ 2)).constantCoeff = 0 := by simp
  have h1pair := bailey_lemma_one_param (a := (1 : R⟦X⟧)) (ρ := (-1 : R⟦X⟧))
    (c := -((X : R⟦X⟧) ^ 2)) (q := (X : R⟦X⟧) ^ 2) hnX2 hX2 (by ring) (unitBaileyPair_sq R)
  have hlim := bailey_limit_negX_sq h1pair
  -- Simplify β₁ k = invOfUnit (qPochhammer (X^4) (X^4) k) 1
  have hβ1 : ∀ k : ℕ,
      PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) k) 1 *
        ∑ j ∈ Finset.range (k + 1),
          qPochhammer (-1 : R⟦X⟧) (X ^ 2) j * (-(-((X : R⟦X⟧) ^ 2))) ^ j *
            ((X : R⟦X⟧) ^ 2) ^ (j * (j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
            unitBaileyBeta R j =
      PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1 := by
    intro k
    rw [Finset.sum_eq_single 0]
    · simp only [show 0 * (0 - 1) / 2 = 0 by rfl, qPochhammer_zero, pow_zero, Nat.sub_zero,
        one_mul, unitBaileyBeta, mul_one]
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hnX2 k)
        (constantCoeff_qPochhammer_eq_one hX2 k), mul_comm, qPochhammer_neg_mul]
      congr 2 <;> ring
    · intro j _ hne
      cases j with
      | zero => exact absurd rfl hne
      | succ t => simp [unitBaileyBeta]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
  -- Simplify X^(r^2) * α₁ r
  have hα1 : ∀ r : ℕ,
      (X : R⟦X⟧) ^ (r * r) *
        (qPochhammer (-1 : R⟦X⟧) (X ^ 2) r * (-(-((X : R⟦X⟧) ^ 2))) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1 *
          (unitBaileyAlpha R r).expand 2 (by decide)) =
      if r = 0 then 1 else 2 * (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (3 * (r * r)) := by
    intro r
    cases r with
    | zero =>
      simp [unitBaileyAlpha, invOfUnit_one_eq_one]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m)]
      have hunit : (unitBaileyAlpha R (m + 1)).expand 2 (by decide) =
          (-1 : R⟦X⟧) ^ (m + 1) * ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2) *
            (1 + ((X : R⟦X⟧) ^ 2) ^ (m + 1)) := by
        simp [unitBaileyAlpha, PowerSeries.expand_X]
      have hpoch_cancel : qPochhammer (-1 : R⟦X⟧) (X ^ 2) (m + 1) *
          (1 + X ^ (2 * (m + 1))) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1 = 2 := by
        have hsucc1 : qPochhammer (-1 : R⟦X⟧) (X ^ 2) (m + 1) =
            2 * qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m := by
          rw [qPochhammer_succ']
          norm_num
        have hsucc2 : qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1) =
            qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m * (1 + X ^ (2 * (m + 1))) := by
          rw [qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_succ', ← pow_mul]
        have hinv := mul_invOfUnit_of_eq_one
          (constantCoeff_qPochhammer_eq_one hnX2 (q := (X : R⟦X⟧) ^ 2) (m + 1))
        calc qPochhammer (-1 : R⟦X⟧) (X ^ 2) (m + 1) * (1 + X ^ (2 * (m + 1))) *
              PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1
            = 2 * (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) m * (1 + X ^ (2 * (m + 1)))) *
                PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1 := by
                  rw [hsucc1]; ring
          _ = 2 * (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1) *
                PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1) := by
                  rw [← hsucc2, mul_assoc]
          _ = 2 := by rw [hinv, mul_one]
      have hexp : (m + 1) * (m + 1) + 2 * (m + 1) + 2 * ((m + 1) * m / 2) +
          2 * ((m + 1) * m / 2) = 3 * ((m + 1) * (m + 1)) := by
        have h2 : 2 ∣ (m + 1) * m := by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
        have h3 := Nat.mul_div_cancel' h2
        nlinarith
      rw [hunit, neg_neg, Nat.add_sub_cancel, ← pow_mul, ← pow_mul]
      calc (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            (qPochhammer (-1 : R⟦X⟧) (X ^ 2) (m + 1) * X ^ (2 * (m + 1)) *
              X ^ (2 * ((m + 1) * m / 2)) *
              PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1 *
              ((-1 : R⟦X⟧) ^ (m + 1) * X ^ (2 * ((m + 1) * m / 2)) *
                (1 + X ^ (2 * (m + 1)))))
          = (qPochhammer (-1 : R⟦X⟧) (X ^ 2) (m + 1) * (1 + X ^ (2 * (m + 1))) *
              PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) (m + 1)) 1) *
              (-1 : R⟦X⟧) ^ (m + 1) *
              (X ^ ((m + 1) * (m + 1)) * X ^ (2 * (m + 1)) * X ^ (2 * ((m + 1) * m / 2)) *
                X ^ (2 * ((m + 1) * m / 2))) := by ring
        _ = 2 * (-1 : R⟦X⟧) ^ (m + 1) * X ^ (3 * ((m + 1) * (m + 1))) := by
              rw [hpoch_cancel, ← pow_add, ← pow_add, ← pow_add, hexp]
  have hRHS_phi : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) *
        (qPochhammer (-1 : R⟦X⟧) (X ^ 2) r * (-(-((X : R⟦X⟧) ^ 2))) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) r) 1 *
          (unitBaileyAlpha R r).expand 2 (by decide))) =
      (negSubst R (ramanujanPhi R)).expand 3 (by decide) := by
    rw [psSum_congr hα1]
    ext d
    rw [coeff_psSum, map_sum]
    cases d with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
        coeff_ramanujanPhi]
      simp
    | succ d' =>
      set n := d' + 1
      by_cases h3 : 3 ∣ n
      · obtain ⟨k, hk⟩ := h3
        rw [hk, PowerSeries.coeff_expand_mul, coeff_negSubst, coeff_ramanujanPhi]
        have hk0 : k ≠ 0 := by omega
        rw [ite_eq_right hk0]
        by_cases hsq : IsSquare k
        · obtain ⟨m, rfl⟩ := hsq
          have hm0 : m ≠ 0 := by intro h; apply hk0; simp [h]
          have hm_mem : m ∈ Finset.range (3 * (m * m) + 1) := by
            rw [Finset.mem_range]; nlinarith
          rw [ite_eq_left ⟨m, rfl⟩, Finset.sum_eq_single m]
          · rw [ite_eq_right hm0]
            have hpow : ((-1 : R⟦X⟧) ^ m) = PowerSeries.C ((-1 : R) ^ m) := by simp
            rw [show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, hpow, ← map_mul,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
            have hneg_sq : (-1 : R) ^ (m * m) = (-1 : R) ^ m := by
              rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · rw [show (t + t) * (t + t) = 2 * (2 * t * t) by ring, show t + t = 2 * t by ring,
                  pow_mul (-1 : R) 2 (2 * t * t), pow_mul (-1 : R) 2 t,
                  neg_one_sq, one_pow, one_pow]
              · rw [show (2 * t + 1) * (2 * t + 1) = 2 * (2 * t * t + 2 * t) + 1 by ring,
                  pow_add, pow_add, pow_mul (-1 : R) 2 (2 * t * t + 2 * t),
                  pow_mul (-1 : R) 2 t, neg_one_sq, one_pow, one_pow]
            rw [hneg_sq]; ring
          · intro r _ hne
            by_cases hr0 : r = 0
            · subst hr0
              rw [ite_eq_left rfl, PowerSeries.coeff_one, ite_eq_right (by omega : 3 * (m * m) ≠ 0)]
            · rw [ite_eq_right hr0]
              have hpow : ((-1 : R⟦X⟧) ^ r) = PowerSeries.C ((-1 : R) ^ r) := by simp
              rw [show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, hpow, ← map_mul,
                PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right, mul_zero]
              intro heq
              apply hne
              nlinarith
          · intro hnot; exact absurd hm_mem hnot
        · rw [ite_eq_right hsq, mul_zero]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hr0 : r = 0
          · subst hr0; simp [PowerSeries.coeff_one, show 3 * k ≠ 0 by omega]
          · rw [ite_eq_right hr0]
            have hpow : ((-1 : R⟦X⟧) ^ r) = PowerSeries.C ((-1 : R) ^ r) := by simp
            rw [show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, hpow, ← map_mul,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right, mul_zero]
            intro heq
            exact hsq ⟨r, by omega⟩
      · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr0 : r = 0
        · subst hr0; simp [PowerSeries.coeff_one, show n ≠ 0 by omega]
        · rw [ite_eq_right hr0]
          have hpow : ((-1 : R⟦X⟧) ^ r) = PowerSeries.C ((-1 : R) ^ r) := by simp
          rw [show (2 : R⟦X⟧) = PowerSeries.C 2 from rfl, hpow, ← map_mul,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right, mul_zero]
          intro heq
          exact h3 ⟨r * r, heq⟩
  have hLHS_eq : psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (X : R⟦X⟧) ^ (k * k) *
        (PowerSeries.invOfUnit (qPochhammer (-((X : R⟦X⟧) ^ 2)) (X ^ 2) k) 1 *
          ∑ j ∈ Finset.range (k + 1),
            qPochhammer (-1 : R⟦X⟧) (X ^ 2) j * (-(-((X : R⟦X⟧) ^ 2))) ^ j *
              ((X : R⟦X⟧) ^ 2) ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
              unitBaileyBeta R j)) =
      psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (X : R⟦X⟧) ^ (k * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1) :=
    psSum_congr fun k ↦ by rw [hβ1 k]
  rw [hLHS_eq, hRHS_phi] at hlim
  have hneg := congrArg (negSubst R) hlim
  have hneg_e2 : negSubst R (eulerProdPow R 2) = eulerProdPow R 2 := by
    rw [eulerProdPow_eq_expand R (k := 2) (by decide)]
    exact negSubst_expand_two_mul R (k := 1) (by decide) (eulerProd R)
  have hneg_poch : negSubst R (qPochhammerInf (-X : R⟦X⟧) (X ^ 2)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 2) := by
    rw [negSubst_qPochhammerInf, map_neg, negSubst_X, neg_neg, map_pow, negSubst_X, neg_sq]
  have hneg_phi3 : negSubst R ((negSubst R (ramanujanPhi R)).expand 3 (by decide)) =
      (ramanujanPhi R).expand 3 (by decide) := by
    rw [negSubst_expand_odd (by decide) (by decide), negSubst_negSubst]
  have hneg_sum : negSubst R (psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k *
        (X : R⟦X⟧) ^ (k * k) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 4) k) 1)) =
      phiCubeOverPsiSeries R := by
    rw [negSubst_psSum, phiCubeOverPsiSeries]
    refine psSum_congr fun k ↦ ?_
    have hX4 : ((X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
    have hcc := constantCoeff_qPochhammer_eq_one hX4 (q := (X : R⟦X⟧) ^ 4) k
    have hnX4 : negSubst R ((X : R⟦X⟧) ^ 4) = X ^ 4 := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 4 = ((-X) ^ 2) ^ 2 by ring, neg_sq]; ring
    rw [map_mul, map_mul, negSubst_qPochhammer, map_neg, negSubst_X, neg_neg, map_pow,
      negSubst_X, neg_sq, map_pow, negSubst_X,
      show (-X : R⟦X⟧) = (-1 : R⟦X⟧) * X by ring, mul_pow, neg_one_pow_sq,
      negSubst_invOfUnit hcc, negSubst_qPochhammer, hnX4]
    ring
  rw [map_mul, map_mul, hneg_e2, hneg_sum, hneg_poch, hneg_phi3] at hneg
  apply (isUnit_eulerProdPow R (k := 2) (by decide)).mul_left_cancel
  calc eulerProdPow R 2 * (ramanujanPsi R * phiCubeOverPsiSeries R)
      = ramanujanPsi R * (eulerProdPow R 2 * phiCubeOverPsiSeries R) := by ring
    _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * ramanujanPsi R) *
          (ramanujanPhi R).expand 3 (by decide) := by rw [hneg]; ring
    _ = eulerProdPow R 2 * (ramanujanPhi R).expand 3 (by decide) := by
          rw [ramanujanPsi_mul_qPochhammerInf R]

/-- Catalog ID: LN_p041_pt_01
Unit-inverse form of Book p. 41, sixth entry over any `CommRing R`:
`∑_{n≥0} (-1)^n (q; q²)_n / (q⁴; q⁴)_n * q^{n²} = φ(q³) * invOfUnit (ψ(q)) 1`. -/
theorem LN_p041_pt_01_invOfUnit :
    phiCubeOverPsiSeries R =
      (ramanujanPhi R).expand 3 (by decide) * PowerSeries.invOfUnit (ramanujanPsi R) 1 := by
  apply (isUnit_of_constantCoeff_eq_one (constantCoeff_ramanujanPsi R)).mul_left_cancel
  rw [LN_p041_pt_01 R]
  calc (ramanujanPhi R).expand 3 (by decide)
      = (ramanujanPhi R).expand 3 (by decide) *
          (ramanujanPsi R * PowerSeries.invOfUnit (ramanujanPsi R) 1) := by
            rw [mul_invOfUnit_of_eq_one (constantCoeff_ramanujanPsi R), mul_one]
    _ = ramanujanPsi R *
          ((ramanujanPhi R).expand 3 (by decide) * PowerSeries.invOfUnit (ramanujanPsi R) 1) := by
            ring

end BookP41

/-! ### Section 3: Book p. 6 Fourth Entry (`LN_p006_pt_04`) -/

section BookP06Entry04

variable (R : Type*) [CommRing R]

/-- The Book p. 6 fourth-from-bottom (and Book p. 16) Eulerian series for `φ(-q⁶) / (q; q)_∞`:
`∑_{n≥0} (-q; q²)_n / (q; q)_{2n} * q^{n²}`. -/
noncomputable def phiNegSixOverEulerSeries : R⟦X⟧ :=
  psSum fun n ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) n * (X : R⟦X⟧) ^ (n * n) *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * n)) 1

lemma qPochhammerInf_sq_mul_fTheta_sq_four :
    qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * fTheta ((X : R⟦X⟧) ^ 2) (X ^ 4) =
      (negSubst R (ramanujanPhi R)).expand 6 (by decide) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX6 : ((X : R⟦X⟧) ^ 6).constantCoeff = 0 := by simp
  have hnX6 : (-((X : R⟦X⟧) ^ 6)).constantCoeff = 0 := by simp
  -- Cancel the unit `(-X⁶; X⁶)_∞`
  apply (isUnit_qPochhammerInf (q := (X : R⟦X⟧) ^ 6) hnX6).mul_right_cancel
  -- 3-multisection of `(-X²; X²)_∞`
  have hmulti := qPochhammerInf_multisection (a := -((X : R⟦X⟧) ^ 2)) (q := (X : R⟦X⟧) ^ 2)
    hX2 (m := 3) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one,
    pow_one] at hmulti
  have hpow4 : -((X : R⟦X⟧) ^ 2) * (X ^ 2) = -((X : R⟦X⟧) ^ 4) := by ring
  have hpow6a : -((X : R⟦X⟧) ^ 2) * ((X ^ 2) ^ 2) = -((X : R⟦X⟧) ^ 6) := by ring
  have hpow6b : ((X : R⟦X⟧) ^ 2) ^ 3 = X ^ 6 := by ring
  rw [hpow4, hpow6a, hpow6b] at hmulti
  -- Euler odd-distinct expanded by 2 and by 6
  have heod2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2) = 1 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (euler_odd_distinct R)
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      map_neg, map_pow, PowerSeries.expand_X] at h
    simpa [show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] using h
  have heod6 : qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 12) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6) = 1 := by
    have h := congrArg (PowerSeries.expand 6 (by decide)) (euler_odd_distinct R)
    rw [map_mul, map_one, expand_qPochhammerInf (by decide) (by simp),
      expand_qPochhammerInf (by decide) PowerSeries.constantCoeff_X,
      map_neg, map_pow, PowerSeries.expand_X] at h
    simpa [show ((X : R⟦X⟧) ^ 6) ^ 2 = X ^ 12 by ring] using h
  have hLHS : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * fTheta ((X : R⟦X⟧) ^ 2) (X ^ 4) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6) = eulerProdPow R 6 := by
    unfold fTheta
    have h24 : (X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 4 = X ^ 6 := by ring
    rw [h24]
    calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
          (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) *
            qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
            qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 6)) *
          qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6)
        = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
            (qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 6) *
              qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 6) *
              qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6))) *
            eulerProdPow R 6 := by unfold eulerProdPow; ring
      _ = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) *
            qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 2)) * eulerProdPow R 6 := by rw [← hmulti]
      _ = eulerProdPow R 6 := by rw [heod2, one_mul]
  have hRHS : (negSubst R (ramanujanPhi R)).expand 6 (by decide) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 6) = eulerProdPow R 6 := by
    rw [negSubst_ramanujanPhi_eq_prod R, map_mul, ← eulerProdPow_eq_expand R (by decide),
      expand_qPochhammerInf (by decide) (by simp), map_pow, PowerSeries.expand_X,
      show ((X : R⟦X⟧) ^ 6) ^ 2 = X ^ 12 by ring, mul_assoc, heod6, mul_one]
  rw [hLHS, hRHS]

/-- Catalog ID: LN_p006_pt_04
Book p. 6, fourth entry from bottom (and Book p. 16), division-free form over any `CommRing R`:
`(q; q)_∞ * ∑_{n≥0} (-q; q²)_n / (q; q)_{2n} * q^{n²} = φ(-q⁶)`. -/
theorem LN_p006_pt_04 :
    eulerProd R * phiNegSixOverEulerSeries R =
      (negSubst R (ramanujanPhi R)).expand 6 (by decide) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have h1pair := bailey_lemma_one_param (a := (1 : R⟦X⟧)) (ρ := (X : R⟦X⟧))
    (c := (X : R⟦X⟧)) (q := (X : R⟦X⟧) ^ 2) hX hX2 (by ring) (unitBaileyPair_sq R)
  have hlim := bailey_limit_negX_sq h1pair
  have hβ1 : ∀ k : ℕ,
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k) 1 *
        ∑ j ∈ Finset.range (k + 1),
          qPochhammer (X : R⟦X⟧) (X ^ 2) j * (-X : R⟦X⟧) ^ j *
            ((X : R⟦X⟧) ^ 2) ^ (j * (j - 1) / 2) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
            unitBaileyBeta R j =
      PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (2 * k)) 1 := by
    intro k
    rw [Finset.sum_eq_single 0]
    · simp only [show 0 * (0 - 1) / 2 = 0 by rfl, qPochhammer_zero, pow_zero, Nat.sub_zero,
        one_mul, unitBaileyBeta, mul_one]
      rw [invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hX k)
        (constantCoeff_qPochhammer_eq_one hX2 k), qPochhammer_mul_two, sq]
    · intro j _ hne
      cases j with
      | zero => exact absurd rfl hne
      | succ t => simp [unitBaileyBeta]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
  have hα1 : ∀ r : ℕ,
      (X : R⟦X⟧) ^ (r * r) *
        (qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-X : R⟦X⟧) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
          (unitBaileyAlpha R r).expand 2 (by decide)) =
      if r = 0 then 1
      else (X : R⟦X⟧) ^ (3 * r * r - r) + (X : R⟦X⟧) ^ (3 * r * r + r) := by
    intro r
    cases r with
    | zero => simp [unitBaileyAlpha, invOfUnit_one_eq_one]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m)]
      have hunit : (unitBaileyAlpha R (m + 1)).expand 2 (by decide) =
          (-1 : R⟦X⟧) ^ (m + 1) * ((X : R⟦X⟧) ^ 2) ^ ((m + 1) * m / 2) *
            (1 + ((X : R⟦X⟧) ^ 2) ^ (m + 1)) := by
        simp [unitBaileyAlpha, PowerSeries.expand_X]
      have hinv := mul_invOfUnit_of_eq_one
        (constantCoeff_qPochhammer_eq_one hX (q := (X : R⟦X⟧) ^ 2) (m + 1))
      have hsign : (-X : R⟦X⟧) ^ (m + 1) * (-1 : R⟦X⟧) ^ (m + 1) = (X : R⟦X⟧) ^ (m + 1) := by
        rw [← mul_pow]; ring
      have hexp1 : (m + 1) * (m + 1) + (m + 1) + 2 * ((m + 1) * m / 2) + 2 * ((m + 1) * m / 2) =
          3 * (m + 1) * (m + 1) - (m + 1) := by
        have h2 : 2 ∣ (m + 1) * m := by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
        have h3 := Nat.mul_div_cancel' h2
        have hle : m + 1 ≤ 3 * (m + 1) * (m + 1) := by nlinarith
        zify [hle]
        nlinarith
      have hexp2 : 3 * (m + 1) * (m + 1) - (m + 1) + 2 * (m + 1) =
          3 * (m + 1) * (m + 1) + (m + 1) := by omega
      rw [hunit, Nat.add_sub_cancel, ← pow_mul, ← pow_mul]
      calc (X : R⟦X⟧) ^ ((m + 1) * (m + 1)) *
            (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) * (-X : R⟦X⟧) ^ (m + 1) *
              X ^ (2 * ((m + 1) * m / 2)) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1 *
              ((-1 : R⟦X⟧) ^ (m + 1) * X ^ (2 * ((m + 1) * m / 2)) *
                (1 + X ^ (2 * (m + 1)))))
          = (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) 1) *
              ((-X : R⟦X⟧) ^ (m + 1) * (-1 : R⟦X⟧) ^ (m + 1)) *
              (X ^ ((m + 1) * (m + 1)) * X ^ (2 * ((m + 1) * m / 2)) *
                X ^ (2 * ((m + 1) * m / 2))) *
              (1 + X ^ (2 * (m + 1))) := by ring
        _ = (X ^ ((m + 1) * (m + 1)) * X ^ (m + 1) * X ^ (2 * ((m + 1) * m / 2)) *
              X ^ (2 * ((m + 1) * m / 2))) * (1 + X ^ (2 * (m + 1))) := by
              rw [hinv, one_mul, hsign]; ring
        _ = X ^ (3 * (m + 1) * (m + 1) - (m + 1)) * (1 + X ^ (2 * (m + 1))) := by
              rw [← pow_add, ← pow_add, ← pow_add, hexp1]
        _ = X ^ (3 * (m + 1) * (m + 1) - (m + 1)) + X ^ (3 * (m + 1) * (m + 1) + (m + 1)) := by
              rw [mul_add, mul_one, ← pow_add, hexp2]
  have hRHS_fTheta : psSum (fun r ↦ (X : R⟦X⟧) ^ (r * r) *
        (qPochhammer (X : R⟦X⟧) (X ^ 2) r * (-X : R⟦X⟧) ^ r *
          ((X : R⟦X⟧) ^ 2) ^ (r * (r - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) r) 1 *
          (unitBaileyAlpha R r).expand 2 (by decide))) =
      fTheta ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
    rw [psSum_congr hα1, show fTheta ((X : R⟦X⟧) ^ 2) (X ^ 4) =
      jtpPosPowSeries R 6 2 from by
        simpa using jacobi_triple_product_pos_pow R (k := 6) (r := 2) (by decide) (by decide)]
    unfold jtpPosPowSeries psBilateralSum
    have hpos : ∀ n : ℕ, jtpPowExp 6 2 (n : ℤ) = 3 * n * n + n := by
      intro n
      have hcast := jtpPowExp_cast (k := 6) (r := 2) (by decide) (by decide) (n : ℤ)
      rw [triInt_ofNat] at hcast
      have ht : (2 : ℤ) * (triNat n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast two_mul_triNat n
      have hlin : (jtpPowExp 6 2 (n : ℤ) : ℤ) = 3 * (n : ℤ) * (n : ℤ) + (n : ℤ) := by
        norm_num at hcast; nlinarith
      exact_mod_cast hlin
    have hneg : ∀ n : ℕ, jtpPowExp 6 2 (-(n + 1 : ℤ)) = 3 * (n + 1) * (n + 1) - (n + 1) := by
      intro n
      have hcast := jtpPowExp_cast (k := 6) (r := 2) (by decide) (by decide) (-(n + 1 : ℤ))
      rw [triInt_neg_succ] at hcast
      have ht : (2 : ℤ) * (triNat n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast two_mul_triNat n
      have hlin : (jtpPowExp 6 2 (-(n + 1 : ℤ)) : ℤ) =
          3 * ((n : ℤ) + 1) * ((n : ℤ) + 1) - ((n : ℤ) + 1) := by
        simp only [Nat.cast_ofNat] at hcast; nlinarith
      have hle : n + 1 ≤ 3 * (n + 1) * (n + 1) := by nlinarith
      zify [hle]
      exact hlin
    have hord_l : ∀ r d, d < r →
        ((if r = 0 then (1 : R⟦X⟧)
          else (X : R⟦X⟧) ^ (3 * r * r - r) + (X : R⟦X⟧) ^ (3 * r * r + r))).coeff d = 0 := by
      intro r d hd
      cases r with
      | zero => omega
      | succ m =>
        have hgt : m + 1 ≤ 3 * (m + 1) * (m + 1) - (m + 1) := by
          have : 2 * (m + 1) ≤ 3 * (m + 1) * (m + 1) := by nlinarith
          omega
        rw [ite_eq_right (Nat.succ_ne_zero m), map_add, PowerSeries.coeff_X_pow,
          PowerSeries.coeff_X_pow, ite_eq_right (by omega), ite_eq_right (by nlinarith),
          add_zero]
    have hord_pos : ∀ (n d : ℕ), d < n → ((X : R⟦X⟧) ^ jtpPowExp 6 2 (n : ℤ)).coeff d = 0 := by
      intro n d hd
      rw [hpos n, PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith)]
    rw [psSum_succ hord_l, psSum_succ hord_pos, ite_eq_left rfl, hpos 0,
      show 3 * 0 * 0 + 0 = 0 by rfl, pow_zero, add_assoc, ← psSum_add]
    congr 1
    refine psSum_congr fun m ↦ ?_
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero m), hpos (m + 1), hneg m, add_comm]
  have hLHS_eq : psSum (fun k ↦ qPochhammer (-X : R⟦X⟧) (X ^ 2) k * (X : R⟦X⟧) ^ (k * k) *
        (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) (X ^ 2) k) 1 *
          ∑ j ∈ Finset.range (k + 1),
            qPochhammer (X : R⟦X⟧) (X ^ 2) j * (-X : R⟦X⟧) ^ j *
              ((X : R⟦X⟧) ^ 2) ^ (j * (j - 1) / 2) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) (k - j)) 1 *
              unitBaileyBeta R j)) =
      phiNegSixOverEulerSeries R :=
    psSum_congr fun k ↦ by rw [hβ1 k]
  rw [hLHS_eq, hRHS_fTheta] at hlim
  calc eulerProd R * phiNegSixOverEulerSeries R
      = qPochhammerInf (X : R⟦X⟧) (X ^ 2) * (eulerProdPow R 2 * phiNegSixOverEulerSeries R) := by
          rw [eulerProd_split_even_odd R, mul_assoc]
    _ = (qPochhammerInf (X : R⟦X⟧) (X ^ 2) * qPochhammerInf (-X : R⟦X⟧) (X ^ 2)) *
          fTheta ((X : R⟦X⟧) ^ 2) (X ^ 4) := by rw [hlim]; ring
    _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 4) * fTheta ((X : R⟦X⟧) ^ 2) (X ^ 4) := by
          rw [qPochhammerInf_neg_mul hX2, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring]
    _ = (negSubst R (ramanujanPhi R)).expand 6 (by decide) :=
          qPochhammerInf_sq_mul_fTheta_sq_four R

/-- Catalog ID: LN_p006_pt_04
Partition-generating-function form of Book p. 6, fourth entry from bottom over any `CommRing R`:
`∑_{n≥0} (-q; q²)_n / (q; q)_{2n} * q^{n²} = φ(-q⁶) * partitionGenFun R`. -/
theorem LN_p006_pt_04_partitionGenFun :
    phiNegSixOverEulerSeries R =
      (negSubst R (ramanujanPhi R)).expand 6 (by decide) * partitionGenFun R := by
  apply (isUnit_eulerProd R).mul_left_cancel
  rw [LN_p006_pt_04 R]
  calc (negSubst R (ramanujanPhi R)).expand 6 (by decide)
      = (negSubst R (ramanujanPhi R)).expand 6 (by decide) * (eulerProd R * partitionGenFun R) := by
          rw [eulerProd_mul_partitionGenFun R, mul_one]
    _ = eulerProd R * ((negSubst R (ramanujanPhi R)).expand 6 (by decide) * partitionGenFun R) := by
          ring

end BookP06Entry04

/-! ### Section 4: Book p. 6 `'e.g.'` Entry (`LN_p006_pt_03`, Parametric Proof via Cauchy `q`-Binomial) -/

section BookP06Entry03

variable {R : Type*} [CommRing R]

/-- **Cauchy's Finite `q`-Binomial Theorem** (division-free in `R⟦X⟧` whenever `q(0) = 0`):
`(-z; q)_n / (q; q)_n = ∑_{k=0}^n q^{k(k-1)/2} z^k / ((q; q)_k (q; q)_{n-k})`. -/
theorem qPochhammer_neg_eq_sum_qBinom (z : R⟦X⟧) {q : R⟦X⟧} (hq : q.constantCoeff = 0) (n : ℕ) :
    qPochhammer (-z) q n * PowerSeries.invOfUnit (qPochhammer q q n) 1 =
      ∑ k ∈ Finset.range (n + 1),
        q ^ (k * (k - 1) / 2) * z ^ k *
          PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 := by
  induction n with
  | zero => simp [invOfUnit_one_eq_one]
  | succ n ih =>
    have h1q : (1 - q ^ (n + 1)).constantCoeff = 1 := by
      simp [map_pow, zero_pow (Nat.succ_ne_zero n), hq]
    apply (isUnit_of_constantCoeff_eq_one h1q).mul_left_cancel
    have hLHS : (1 - q ^ (n + 1)) *
        (qPochhammer (-z) q (n + 1) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1) =
        (1 + z * q ^ n) * (qPochhammer (-z) q n * PowerSeries.invOfUnit (qPochhammer q q n) 1) := by
      have hpq : qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
        rw [qPochhammer_succ, ← pow_succ']
      have hinv : (1 - q ^ (n + 1)) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer q q n) 1 := by
        rw [hpq, ← invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hq n) h1q]
        calc (1 - q ^ (n + 1)) * (PowerSeries.invOfUnit (qPochhammer q q n) 1 *
              PowerSeries.invOfUnit (1 - q ^ (n + 1)) 1)
            = PowerSeries.invOfUnit (qPochhammer q q n) 1 *
                ((1 - q ^ (n + 1)) * PowerSeries.invOfUnit (1 - q ^ (n + 1)) 1) := by ring
          _ = PowerSeries.invOfUnit (qPochhammer q q n) 1 := by
                rw [mul_invOfUnit_of_eq_one h1q, mul_one]
      rw [qPochhammer_succ, neg_mul, sub_neg_eq_add]
      calc (1 - q ^ (n + 1)) * (qPochhammer (-z) q n * (1 + z * q ^ n) *
            PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1)
          = (1 + z * q ^ n) * (qPochhammer (-z) q n *
              ((1 - q ^ (n + 1)) * PowerSeries.invOfUnit (qPochhammer q q (n + 1)) 1)) := by ring
        _ = _ := by rw [hinv]
    rw [hLHS, ih, Finset.mul_sum]
    -- Split `(1 - q^{n+1}) * term(n+1, k)` into `k ≤ n` and `1 ≤ k` pieces
    have hsplit : ∀ k ∈ Finset.range (n + 2),
        (1 - q ^ (n + 1)) * (q ^ (k * (k - 1) / 2) * z ^ k *
          PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n + 1 - k)) 1) =
        (if k ≤ n then
            q ^ (k * (k - 1) / 2) * z ^ k *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1
          else 0) +
        (if 1 ≤ k then
            z * q ^ n * (q ^ ((k - 1) * (k - 1 - 1) / 2) * z ^ (k - 1) *
              PowerSeries.invOfUnit (qPochhammer q q (k - 1) * qPochhammer q q (n + 1 - k)) 1)
          else 0) := by
      intro k hk
      have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcc := (by simp [constantCoeff_qPochhammer_eq_one hq] :
        (qPochhammer q q k * qPochhammer q q (n + 1 - k)).constantCoeff = 1)
      apply (isUnit_of_constantCoeff_eq_one hcc).mul_right_cancel
      have hinv := invOfUnit_mul_of_eq_one hcc
      have hL_mul : (1 - q ^ (n + 1)) * (q ^ (k * (k - 1) / 2) * z ^ k *
            PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n + 1 - k)) 1) *
            (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          (1 - q ^ (n + 1)) * q ^ (k * (k - 1) / 2) * z ^ k := by
        calc _ = (1 - q ^ (n + 1)) * q ^ (k * (k - 1) / 2) * z ^ k *
              (PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n + 1 - k)) 1 *
                (qPochhammer q q k * qPochhammer q q (n + 1 - k))) := by ring
          _ = _ := by rw [hinv, mul_one]
      rw [hL_mul, add_mul]
      have hA : (if k ≤ n then
            q ^ (k * (k - 1) / 2) * z ^ k *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1
          else 0) * (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          (1 - q ^ (n + 1 - k)) * q ^ (k * (k - 1) / 2) * z ^ k := by
        by_cases hkn : k ≤ n
        · rw [ite_eq_left hkn]
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub]
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q k * qPochhammer q q (n - k))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          have hpq : qPochhammer q q (n - k + 1) = qPochhammer q q (n - k) * (1 - q ^ (n - k + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          calc q ^ (k * (k - 1) / 2) * z ^ k *
                PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 *
                (qPochhammer q q k * qPochhammer q q (n - k + 1))
              = (1 - q ^ (n - k + 1)) * q ^ (k * (k - 1) / 2) * z ^ k *
                  (PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 *
                    (qPochhammer q q k * qPochhammer q q (n - k))) := by rw [hpq]; ring
            _ = _ := by rw [hinv', mul_one]
        · rw [ite_eq_right hkn, zero_mul]
          have hkeq : k = n + 1 := by omega
          rw [hkeq, Nat.sub_self, pow_zero, sub_self, zero_mul, zero_mul]
      have hB : (if 1 ≤ k then
            z * q ^ n * (q ^ ((k - 1) * (k - 1 - 1) / 2) * z ^ (k - 1) *
              PowerSeries.invOfUnit (qPochhammer q q (k - 1) * qPochhammer q q (n + 1 - k)) 1)
          else 0) * (qPochhammer q q k * qPochhammer q q (n + 1 - k)) =
          q ^ (n + 1 - k) * (1 - q ^ k) * q ^ (k * (k - 1) / 2) * z ^ k := by
        by_cases h1 : 1 ≤ k
        · rw [ite_eq_left h1]
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp only [Nat.add_sub_cancel]
          have hinv' := invOfUnit_mul_of_eq_one
            (u := qPochhammer q q t * qPochhammer q q (n + 1 - (t + 1)))
            (by simp [constantCoeff_qPochhammer_eq_one hq])
          have hpq : qPochhammer q q (t + 1) = qPochhammer q q t * (1 - q ^ (t + 1)) := by
            rw [qPochhammer_succ, ← pow_succ']
          have hexp : n + t * (t - 1) / 2 = (n + 1 - (t + 1)) + (t + 1) * t / 2 := by
            have h2t : 2 ∣ t * (t - 1) := by
              cases t with
              | zero => simp
              | succ s => simpa [mul_comm] using (Nat.even_mul_succ_self s).two_dvd
            have h2t1 : 2 ∣ (t + 1) * t := by
              simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
            have hmul : (t + 1) * t = t * (t - 1) + 2 * t := by
              cases t with
              | zero => simp
              | succ s => simp only [Nat.add_sub_cancel]; ring
            omega
          calc z * q ^ n * (q ^ (t * (t - 1) / 2) * z ^ t *
                PowerSeries.invOfUnit (qPochhammer q q t * qPochhammer q q (n + 1 - (t + 1))) 1) *
                (qPochhammer q q (t + 1) * qPochhammer q q (n + 1 - (t + 1)))
              = (1 - q ^ (t + 1)) * (q ^ n * q ^ (t * (t - 1) / 2)) * (z * z ^ t) *
                  (PowerSeries.invOfUnit (qPochhammer q q t * qPochhammer q q (n + 1 - (t + 1))) 1 *
                    (qPochhammer q q t * qPochhammer q q (n + 1 - (t + 1)))) := by rw [hpq]; ring
            _ = (1 - q ^ (t + 1)) * (q ^ (n + 1 - (t + 1)) * q ^ ((t + 1) * t / 2)) * z ^ (t + 1) := by
                  rw [hinv', mul_one, ← pow_add, hexp, pow_add q (n + 1 - (t + 1)), ← pow_succ']
            _ = _ := by ring
        · rw [ite_eq_right h1, zero_mul]
          have hk0 : k = 0 := by omega
          rw [hk0, pow_zero, sub_self, mul_zero, zero_mul, zero_mul]
      rw [hA, hB]
      have hqadd : q ^ (n + 1 - k) * q ^ k = q ^ (n + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      calc (1 - q ^ (n + 1)) * q ^ (k * (k - 1) / 2) * z ^ k
          = ((1 - q ^ (n + 1 - k)) + q ^ (n + 1 - k) * (1 - q ^ k)) *
              q ^ (k * (k - 1) / 2) * z ^ k := by
                have hfac : (1 - q ^ (n + 1 - k)) + q ^ (n + 1 - k) * (1 - q ^ k) =
                    1 - q ^ (n + 1) := by linear_combination -hqadd
                rw [hfac]
        _ = _ := by ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.range (n + 2),
        (if k ≤ n then
            q ^ (k * (k - 1) / 2) * z ^ k *
              PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1
          else 0) =
        ∑ k ∈ Finset.range (n + 1),
          q ^ (k * (k - 1) / 2) * z ^ k *
            PowerSeries.invOfUnit (qPochhammer q q k * qPochhammer q q (n - k)) 1 := by
      rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hsum2 : ∑ k ∈ Finset.range (n + 2),
        (if 1 ≤ k then
            z * q ^ n * (q ^ ((k - 1) * (k - 1 - 1) / 2) * z ^ (k - 1) *
              PowerSeries.invOfUnit (qPochhammer q q (k - 1) * qPochhammer q q (n + 1 - k)) 1)
          else 0) =
        ∑ j ∈ Finset.range (n + 1),
          z * q ^ n * (q ^ (j * (j - 1) / 2) * z ^ j *
            PowerSeries.invOfUnit (qPochhammer q q j * qPochhammer q q (n - j)) 1) := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Parametric Book p. 12 / p. 6 Eulerian series:
`∑_{n≥0} (-a q^{n+1}; q)_n / (q; q)_n * q^n`. -/
noncomputable def p006Pt03ParamSeries (a : R) : R⟦X⟧ :=
  psSum fun n ↦ qPochhammer (-(PowerSeries.C a * (X : R⟦X⟧) ^ (n + 1))) X n *
    PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * (X : R⟦X⟧) ^ n

/-- Parametric Book p. 12 / p. 6 partial-theta identity over any `CommRing R`:
`(q; q)_∞ * ∑_{n≥0} (-a q^{n+1}; q)_n / (q; q)_n * q^n = ∑_{k≥0} a^k q^{3 k(k+1)/2}`. -/
theorem p006_pt_03_param (a : R) :
    eulerProd R * p006Pt03ParamSeries a =
      psSum fun k ↦ PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) := by
  have hX : (X : R⟦X⟧).constantCoeff = 0 := PowerSeries.constantCoeff_X
  have hterm : ∀ n : ℕ,
      qPochhammer (-(PowerSeries.C a * (X : R⟦X⟧) ^ (n + 1))) X n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * (X : R⟦X⟧) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
              ((X : R⟦X⟧) ^ (k + 1)) ^ (n - k)) := by
    intro n
    rw [qPochhammer_neg_eq_sum_qBinom (PowerSeries.C a * (X : R⟦X⟧) ^ (n + 1)) hX n,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hinv : PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k *
          qPochhammer (X : R⟦X⟧) X (n - k)) 1 =
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 :=
      (invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one hX k)
        (constantCoeff_qPochhammer_eq_one hX (n - k))).symm
    have hexp : k * (k - 1) / 2 + (n + 1) * k + n = 3 * triNat k + (k + 1) * (n - k) := by
      have h2k : 2 ∣ k * (k - 1) := by
        cases k with
        | zero => simp
        | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
      have h3k := Nat.mul_div_cancel' h2k
      have htri := two_mul_triNat k
      have hkn' : n = k + (n - k) := (Nat.add_sub_cancel' hkn).symm
      cases k with
      | zero => simp [triNat]
      | succ t =>
        simp only [Nat.add_sub_cancel] at h3k ⊢
        nlinarith
    rw [hinv, mul_pow, ← map_pow, ← pow_mul, ← pow_mul]
    calc (X : R⟦X⟧) ^ (k * (k - 1) / 2) * (PowerSeries.C (a ^ k) * X ^ ((n + 1) * k)) *
          (PowerSeries.invOfUnit (qPochhammer X X k) 1 *
            PowerSeries.invOfUnit (qPochhammer X X (n - k)) 1) * X ^ n
        = PowerSeries.C (a ^ k) * (X ^ (k * (k - 1) / 2) * X ^ ((n + 1) * k) * X ^ n) *
            PowerSeries.invOfUnit (qPochhammer X X k) 1 *
            PowerSeries.invOfUnit (qPochhammer X X (n - k)) 1 := by ring
      _ = PowerSeries.C (a ^ k) * (X ^ (3 * triNat k) * X ^ ((k + 1) * (n - k))) *
            PowerSeries.invOfUnit (qPochhammer X X k) 1 *
            PowerSeries.invOfUnit (qPochhammer X X (n - k)) 1 := by
              rw [← pow_add, ← pow_add, hexp, pow_add]
      _ = _ := by ring
  have hord_LHS : ∀ n d, d < n →
      (qPochhammer (-(PowerSeries.C a * (X : R⟦X⟧) ^ (n + 1))) X n *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * (X : R⟦X⟧) ^ n).coeff d = 0 :=
    fun n d hd ↦ coeff_mul_pow_eq_zero_of_lt hX hd
  ext d
  have htrunc : (eulerProd R * p006Pt03ParamSeries a).coeff d =
      (eulerProd R * ∑ n ∈ Finset.range (d + 1),
        qPochhammer (-(PowerSeries.C a * (X : R⟦X⟧) ^ (n + 1))) X n *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X n) 1 * (X : R⟦X⟧) ^ n).coeff d :=
    coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun j hj ↦
      coeff_psSum_eq_sum hord_LHS (by omega)
  rw [htrunc, Finset.sum_congr rfl (fun n _ ↦ hterm n)]
  -- Swap sums: `∑_{n≤d} ∑_{k≤n} = ∑_{k≤d} ∑_{m≤d-k}`
  have hswap : (∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1),
        PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
            ((X : R⟦X⟧) ^ (k + 1)) ^ (n - k))) =
      ∑ k ∈ Finset.range (d + 1),
        PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) *
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
          ∑ m ∈ Finset.range (d - k + 1),
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
              ((X : R⟦X⟧) ^ (k + 1)) ^ m := by
    have hpad : ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) *
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
            (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
              ((X : R⟦X⟧) ^ (k + 1)) ^ (n - k)) =
        ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
          if k ≤ n then
            PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) *
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
              (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X (n - k)) 1 *
                ((X : R⟦X⟧) ^ (k + 1)) ^ (n - k))
          else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnle : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ d + 1))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      · intro k _ hnot
        rw [Finset.mem_range, not_lt] at hnot
        rw [ite_eq_right (by omega)]
    rw [hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfil : Finset.filter (fun n ↦ k ≤ n) (Finset.range (d + 1)) = Finset.Ico k (d + 1) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfil, Finset.sum_Ico_eq_sum_range, show d + 1 - k = d - k + 1 by omega]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Nat.add_sub_cancel_left]
  rw [hswap, Finset.mul_sum, map_sum, coeff_psSum, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hshift : eulerProd R = qPochhammer (X : R⟦X⟧) X k * qPochhammerInf ((X : R⟦X⟧) ^ (k + 1)) X := by
    have h := qPochhammerInf_eq_qPochhammer_mul_shift (a := (X : R⟦X⟧)) hX k
    rw [← pow_succ'] at h
    exact h
  have hinv := mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hX (q := (X : R⟦X⟧)) k)
  have hre : eulerProd R * (PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k) *
        PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1 *
        ∑ m ∈ Finset.range (d - k + 1),
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
            ((X : R⟦X⟧) ^ (k + 1)) ^ m) =
      (PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ (k + 1)) X *
          ∑ m ∈ Finset.range (d - k + 1),
            PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
              ((X : R⟦X⟧) ^ (k + 1)) ^ m) := by
    calc _ = (qPochhammer (X : R⟦X⟧) X k * PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X k) 1) *
          (PowerSeries.C (a ^ k) * (X : R⟦X⟧) ^ (3 * triNat k)) *
          (qPochhammerInf ((X : R⟦X⟧) ^ (k + 1)) X *
            ∑ m ∈ Finset.range (d - k + 1),
              PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
                ((X : R⟦X⟧) ^ (k + 1)) ^ m) := by rw [hshift]; ring
      _ = _ := by rw [hinv, one_mul]
  rw [hre]
  have hXk1 : ((X : R⟦X⟧) ^ (k + 1)).constantCoeff = 0 := by simp
  have heul := euler_qBinom_zero hX hXk1
  have hord_m : ∀ m j, j < m →
      (PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
        ((X : R⟦X⟧) ^ (k + 1)) ^ m).coeff j = 0 :=
    fun m j hj ↦ coeff_mul_pow_eq_zero_of_lt hXk1 hj
  -- Notice `3 * triNat k ≥ k`, so in the product with `X^{3 * triNat k}`, only coeffs `j ≤ d - k` of the second factor matter!
  have htri_ge : k ≤ 3 * triNat k := by
    have := two_mul_triNat k; nlinarith
  have hfac_eq : ∀ j ≤ d - 3 * triNat k,
      (qPochhammerInf ((X : R⟦X⟧) ^ (k + 1)) X *
        ∑ m ∈ Finset.range (d - k + 1),
          PowerSeries.invOfUnit (qPochhammer (X : R⟦X⟧) X m) 1 *
            ((X : R⟦X⟧) ^ (k + 1)) ^ m).coeff j = (1 : R⟦X⟧).coeff j := by
    intro j hj
    rw [← heul]
    exact coeff_mul_eq_of_forall_coeff_eq (fun _ _ ↦ rfl) fun s hs ↦
      (coeff_psSum_eq_sum hord_m (by omega)).symm
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hle : 3 * triNat k ≤ d
  · rw [ite_eq_left hle, hfac_eq (d - 3 * triNat k) le_rfl, PowerSeries.coeff_one,
      PowerSeries.coeff_X_pow]
    by_cases heq : d - 3 * triNat k = 0
    · rw [ite_eq_left heq, ite_eq_left (by omega : d = 3 * triNat k)]
    · rw [ite_eq_right heq, ite_eq_right (by omega : d ≠ 3 * triNat k)]
  · rw [ite_eq_right hle, PowerSeries.coeff_X_pow, ite_eq_right (by omega : d ≠ 3 * triNat k),
      mul_zero]

/-- Catalog ID: LN_p006_pt_03
Book p. 6, `'e.g.'` entry (division-free form over any `CommRing R`):
`(q; q)_∞ * (1 + q(1+q²)/(1-q) + q²(1+q³)(1+q⁴)/((1-q)(1-q²)) + ⋯) = ψ(q³)`. -/
theorem LN_p006_pt_03 (R : Type*) [CommRing R] :
    eulerProd R * p006Pt03ParamSeries (1 : R) = (ramanujanPsi R).expand 3 (by decide) := by
  rw [p006_pt_03_param (1 : R)]
  ext d
  rw [coeff_psSum, map_sum]
  by_cases h3 : 3 ∣ d
  · obtain ⟨k, rfl⟩ := h3
    rw [PowerSeries.coeff_expand_mul, coeff_ramanujanPsi]
    by_cases hk : ∃ m : ℕ, triNat m = k
    · obtain ⟨m, rfl⟩ := hk
      have hm_mem : m ∈ Finset.range (3 * triNat m + 1) := by
        rw [Finset.mem_range]
        have := two_mul_triNat m; nlinarith
      rw [ite_eq_left ⟨m, rfl⟩, Finset.sum_eq_single m]
      · simp [PowerSeries.coeff_X_pow]
      · intro r _ hne
        simp only [one_pow, map_one, one_mul, PowerSeries.coeff_X_pow]
        rw [ite_eq_right]
        intro heq
        exact hne (triNat_injective (by omega))
      · intro hnot; exact absurd hm_mem hnot
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [one_pow, map_one, one_mul, PowerSeries.coeff_X_pow]
      rw [ite_eq_right]
      intro heq
      exact hk ⟨r, by omega⟩
  · rw [PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ h3]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [one_pow, map_one, one_mul, PowerSeries.coeff_X_pow]
    rw [ite_eq_right]
    intro heq
    exact h3 ⟨triNat r, heq⟩

/-- Catalog ID: LN_p006_pt_03
Partition-generating-function form of Book p. 6, `'e.g.'` entry over any `CommRing R`:
`∑_{n≥0} (-q^{n+1}; q)_n / (q; q)_n * q^n = ψ(q³) * partitionGenFun R`. -/
theorem LN_p006_pt_03_partitionGenFun (R : Type*) [CommRing R] :
    p006Pt03ParamSeries (1 : R) =
      (ramanujanPsi R).expand 3 (by decide) * partitionGenFun R := by
  apply (isUnit_eulerProd R).mul_left_cancel
  rw [LN_p006_pt_03 R]
  calc (ramanujanPsi R).expand 3 (by decide)
      = (ramanujanPsi R).expand 3 (by decide) * (eulerProd R * partitionGenFun R) := by
          rw [eulerProd_mul_partitionGenFun R, mul_one]
    _ = eulerProd R * ((ramanujanPsi R).expand 3 (by decide) * partitionGenFun R) := by ring

end BookP06Entry03

end LostNotebook.Wave3.FalseTheta
