/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.MockTheta.FifthOrder

/-!
# Ramanujan's General Theta `fTheta`, Positive JTP, and Pure Product Identities

Part 1 of the Andrews–Garvan (1989) Mock Theta Conjectures infrastructure:
Durfee-square identity, positive Jacobi Triple Product, and six pure infinite-product identities.
-/

@[expose] public section

namespace LostNotebook.MockTheta.FifthOrderConjectures

open PowerSeries LostNotebook LostNotebook.MockTheta

/-! ### Part 1: Ramanujan's General Theta `fTheta`, Positive JTP, and Pure Product Identities -/

section ProductAndJTP

variable (R : Type*) [CommRing R]

/-- Ramanujan's general two-variable theta function:
`f(a, b) = (-a; a*b)_∞ * (-b; a*b)_∞ * (a*b; a*b)_∞`. -/
noncomputable def fTheta {R : Type*} [CommRing R] (a b : R⟦X⟧) : R⟦X⟧ :=
  qPochhammerInf (-a) (a * b) * qPochhammerInf (-b) (a * b) * qPochhammerInf (a * b) (a * b)

lemma map_fTheta {S : Type*} [CommRing S] (φ : R →+* S) (a b : R⟦X⟧) :
    PowerSeries.map φ (fTheta a b) = fTheta (PowerSeries.map φ a) (PowerSeries.map φ b) := by
  simp only [fTheta, map_mul, map_neg, map_qPochhammerInf]

lemma expand_fTheta {k : ℕ} (hk : k ≠ 0) {a b : R⟦X⟧} (hab : (a * b).constantCoeff = 0) :
    (fTheta a b).expand k hk = fTheta (a.expand k hk) (b.expand k hk) := by
  simp only [fTheta, map_mul, map_neg, expand_qPochhammerInf hk hab]

lemma constantCoeff_fTheta_eq_one {a b : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    (fTheta a b).constantCoeff = 1 := by
  have hna : (-a).constantCoeff = 0 := by simp [ha]
  have hnb : (-b).constantCoeff = 0 := by simp [hb]
  have hab : (a * b).constantCoeff = 0 := by simp [ha]
  simp only [fTheta, map_mul, constantCoeff_qPochhammerInf_eq_one hna,
    constantCoeff_qPochhammerInf_eq_one hnb, constantCoeff_qPochhammerInf_eq_one hab, mul_one]

lemma isUnit_fTheta {a b : R⟦X⟧}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    IsUnit (fTheta a b) :=
  isUnit_of_constantCoeff_eq_one (constantCoeff_fTheta_eq_one R ha hb)

lemma expand_injective {k : ℕ} (hk : k ≠ 0) {f g : R⟦X⟧}
    (h : f.expand k hk = g.expand k hk) : f = g := by
  ext d
  have hd := congrArg (PowerSeries.coeff (k * d)) h
  simpa [PowerSeries.coeff_expand_mul] using hd

lemma map_Phi5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (Phi5 R) = Phi5 S := by
  unfold Phi5
  rw [map_add, map_neg, map_one, map_psSum]
  congr 1
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer (X : R⟦X⟧) (X ^ 5) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ 4) (X ^ 5) n).constantCoeff = 1 := by
    rw [map_mul, constantCoeff_qPochhammer_eq_one PowerSeries.constantCoeff_X (n + 1),
      constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 4).constantCoeff = 0) n, mul_one]
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

lemma map_Psi5 {S : Type*} [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (Psi5 R) = Psi5 S := by
  unfold Psi5
  rw [map_add, map_neg, map_one, map_psSum]
  congr 1
  refine psSum_congr fun n ↦ ?_
  have hcc : (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 5) (n + 1) *
      qPochhammer ((X : R⟦X⟧) ^ 3) (X ^ 5) n).constantCoeff = 1 := by
    rw [map_mul,
      constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 2).constantCoeff = 0) (n + 1),
      constantCoeff_qPochhammer_eq_one (by simp : ((X : R⟦X⟧) ^ 3).constantCoeff = 0) n, mul_one]
  simp [map_invOfUnit_of_eq_one φ hcc, map_qPochhammer]

/-- Durfee-rectangle identity over any commutative ring `R`:
for any `q` with `q.constantCoeff = 0` and any `m : ℕ`,
`(q; q)_∞ * ∑_{j ≥ 0} q^{j² + j m} / ((q; q)_{j + m} (q; q)_j) = 1`. -/
lemma durfee_sum_mul_qPochhammerInf {q : R⟦X⟧} (hq : q.constantCoeff = 0) (m : ℕ) :
    qPochhammerInf q q *
      psSum (fun j ↦ q ^ (j * j + j * m) *
        PowerSeries.invOfUnit (qPochhammer q q (j + m) * qPochhammer q q j) 1) = 1 := by
  let S : ℕ → R⟦X⟧ := fun r ↦
    psSum fun j ↦ q ^ (j * j + j * r) *
      PowerSeries.invOfUnit (qPochhammer q q (j + r) * qPochhammer q q j) 1
  have hord_S : ∀ r j d, d < j →
      (q ^ (j * j + j * r) *
        PowerSeries.invOfUnit (qPochhammer q q (j + r) * qPochhammer q q j) 1).coeff d = 0 := by
    intro r j d hd
    rw [mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
  -- Step 1: Recurrence `S r - S (r + 1) = -(q ^ (r + 1)) * (S (r + 1) - S (r + 2))`
  have hrec : ∀ r : ℕ, S r - S (r + 1) = -(q ^ (r + 1)) * (S (r + 1) - S (r + 2)) := by
    intro r
    have hsplit : S r =
        psSum (fun j ↦ (1 - q ^ j) * (q ^ (j * j + j * r) *
          PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1)) +
        (1 - q ^ (r + 1)) * S (r + 1) := by
      dsimp only [S]
      rw [← psSum_mul_left (1 - q ^ (r + 1)) (hord_S (r + 1)), ← psSum_add]
      refine psSum_congr fun j ↦ ?_
      have hcc1 : (qPochhammer q q (j + r)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hq _
      have hcc2 : (qPochhammer q q (j + r + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hq _
      have hccj : (qPochhammer q q j).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hq j
      have hcc_prod : (qPochhammer q q (j + r) * qPochhammer q q j).constantCoeff = 1 := by
        rw [map_mul, hcc1, hccj, mul_one]
      have hcc_prod1 : (qPochhammer q q (j + r + 1) * qPochhammer q q j).constantCoeff = 1 := by
        rw [map_mul, hcc2, hccj, mul_one]
      have hrel : (1 - q ^ (j + r + 1)) *
          PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1 =
          PowerSeries.invOfUnit (qPochhammer q q (j + r) * qPochhammer q q j) 1 := by
        apply (isUnit_of_constantCoeff_eq_one hcc_prod).mul_left_cancel
        have hsucc : qPochhammer q q (j + r + 1) * qPochhammer q q j =
            (qPochhammer q q (j + r) * qPochhammer q q j) * (1 - q ^ (j + r + 1)) := by
          rw [qPochhammer_succ, ← pow_succ']; ring
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc_prod1, mul_invOfUnit_of_eq_one hcc_prod]
      have hid : (1 - q ^ j) + (1 - q ^ (r + 1)) * q ^ j = 1 - q ^ (j + r + 1) := by
        rw [show j + r + 1 = (r + 1) + j by omega, pow_add]; ring
      have hexp : q ^ (j * j + j * (r + 1)) = q ^ j * q ^ (j * j + j * r) := by
        rw [← pow_add]; congr 1; ring
      have hjr : j + (r + 1) = j + r + 1 := by omega
      rw [hjr, hexp]
      calc q ^ (j * j + j * r) * PowerSeries.invOfUnit (qPochhammer q q (j + r) * qPochhammer q q j) 1
          = q ^ (j * j + j * r) *
              ((1 - q ^ (j + r + 1)) *
                PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1) := by
                rw [hrel]
        _ = ((1 - q ^ j) + (1 - q ^ (r + 1)) * q ^ j) *
              (q ^ (j * j + j * r) *
                PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1) := by
                rw [hid]; ring
        _ = _ := by ring
    have hpart1 : psSum (fun j ↦ (1 - q ^ j) * (q ^ (j * j + j * r) *
          PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1)) =
        q ^ (r + 1) * S (r + 2) := by
      have hord1 : ∀ j d, d < j →
          ((1 - q ^ j) * (q ^ (j * j + j * r) *
            PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1)).coeff d = 0 := by
        intro j d hd
        rw [show (1 - q ^ j) * (q ^ (j * j + j * r) *
            PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1) =
          ((1 - q ^ j) * PowerSeries.invOfUnit (qPochhammer q q (j + r + 1) * qPochhammer q q j) 1) *
            q ^ (j * j + j * r) by ring]
        exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith)
      rw [psSum_succ hord1, pow_zero, sub_self, zero_mul, zero_add]
      dsimp only [S]
      rw [← psSum_mul_left (q ^ (r + 1)) (hord_S (r + 2))]
      refine psSum_congr fun k ↦ ?_
      have hcc_a : (qPochhammer q q (k + (r + 2))).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hq _
      have hcc_k : (qPochhammer q q k).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hq k
      have hcc_k1 : (qPochhammer q q (k + 1)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hq (k + 1)
      have hcc_p0 : (qPochhammer q q (k + (r + 2)) * qPochhammer q q k).constantCoeff = 1 := by
        rw [map_mul, hcc_a, hcc_k, mul_one]
      have hcc_p1 : (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)).constantCoeff = 1 := by
        rw [map_mul, hcc_a, hcc_k1, mul_one]
      have hcancel : (1 - q ^ (k + 1)) *
          PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)) 1 =
          PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q k) 1 := by
        apply (isUnit_of_constantCoeff_eq_one hcc_p0).mul_left_cancel
        have hsucc : qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1) =
            (qPochhammer q q (k + (r + 2)) * qPochhammer q q k) * (1 - q ^ (k + 1)) := by
          rw [qPochhammer_succ, ← pow_succ']; ring
        rw [← mul_assoc, ← hsucc, mul_invOfUnit_of_eq_one hcc_p1, mul_invOfUnit_of_eq_one hcc_p0]
      have hidx : k + 1 + r + 1 = k + (r + 2) := by omega
      have hexp : (k + 1) * (k + 1) + (k + 1) * r = (r + 1) + (k * k + k * (r + 2)) := by ring
      rw [hidx, hexp, pow_add q (r + 1)]
      calc (1 - q ^ (k + 1)) * (q ^ (r + 1) * q ^ (k * k + k * (r + 2)) *
            PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)) 1)
          = q ^ (r + 1) * q ^ (k * k + k * (r + 2)) *
              ((1 - q ^ (k + 1)) *
                PowerSeries.invOfUnit (qPochhammer q q (k + (r + 2)) * qPochhammer q q (k + 1)) 1) := by ring
        _ = _ := by rw [hcancel]; ring
    rw [hpart1] at hsplit
    linear_combination hsplit
  -- Step 2: `S r = S (r + 1)` for all `r` by induction on `d`
  have hconst_step : ∀ d r : ℕ, (S r - S (r + 1)).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r
      rw [hrec r, neg_mul, map_neg, neg_eq_zero]
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hq,
          zero_pow (Nat.succ_ne_zero r), zero_mul]
      | succ d' =>
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hsum : p.1 + p.2 = d' + 1 := by simpa using hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hq,
            zero_pow (Nat.succ_ne_zero r), zero_mul]
        · rw [ih p.2 (by omega) (r + 1), mul_zero]
  have hS_eq : ∀ r : ℕ, S r = S 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have h0 : S r - S (r + 1) = 0 := by
        ext d; rw [hconst_step d r, map_zero]
      rw [← ih]; exact (sub_eq_zero.mp h0).symm
  -- Step 3: Evaluate at `M = d + 1`: `S M ≡ 1/(q; q)_M ≡ 1/(q; q)_∞ (mod q^{d+1})`
  change qPochhammerInf q q * S m = 1
  rw [hS_eq m]
  ext d
  rw [← hS_eq (d + 1)]
  have hS_tail : ∀ j ≤ d, (S (d + 1)).coeff j =
      (PowerSeries.invOfUnit (qPochhammer q q (d + 1)) 1).coeff j := by
    intro j hj
    dsimp only [S]
    rw [coeff_psSum_eq_sum (hord_S (d + 1)) (N := d + 1) (by omega), map_sum,
      Finset.sum_eq_single 0]
    · simp [qPochhammer_zero]
    · intro k _ hk0
      rw [mul_comm]
      exact coeff_mul_pow_eq_zero_of_lt hq (by nlinarith [Nat.pos_of_ne_zero hk0])
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hP_eq : ∀ j ≤ d, (qPochhammerInf q q).coeff j = (qPochhammer q q (d + 1)).coeff j :=
    fun j hj ↦ (coeff_qPochhammer_eq_coeff_qPochhammerInf hq (by omega)).symm
  rw [coeff_mul_eq_of_forall_coeff_eq hP_eq hS_tail,
    mul_invOfUnit_of_eq_one (constantCoeff_qPochhammer_eq_one hq (d + 1))]

/-- Positive bilateral Jacobi Triple Product series `∑_{m ∈ ℤ} q^{k m(m+1)/2 - r m}`. -/
noncomputable def jtpPosPowSeries (k r : ℕ) : R⟦X⟧ :=
  psBilateralSum fun m ↦ (X : R⟦X⟧) ^ jtpPowExp k r m

lemma map_jtpPosPowSeries {S : Type*} [CommRing S] (φ : R →+* S) (k r : ℕ) :
    PowerSeries.map φ (jtpPosPowSeries R k r) = jtpPosPowSeries S k r := by
  unfold jtpPosPowSeries psBilateralSum
  rw [map_add, map_psSum, map_psSum]
  congr 1 <;> refine psSum_congr fun _ ↦ by simp

/-- **Positive Jacobi Triple Product** over any commutative ring `R`:
for `0 < r < k`,
`f(q^r, q^{k-r}) = (-q^r; q^k)_∞ (-q^{k-r}; q^k)_∞ (q^k; q^k)_∞ = ∑_{m ∈ ℤ} q^{k m(m+1)/2 - r m}`. -/
theorem jacobi_triple_product_pos_pow {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta ((X : R⟦X⟧) ^ r) ((X : R⟦X⟧) ^ (k - r)) = jtpPosPowSeries R k r := by
  have hk0 : k ≠ 0 := by omega
  have hXk : ((X : R⟦X⟧) ^ k).constantCoeff = 0 := by simp [map_pow, zero_pow hk0]
  have hXr : ((X : R⟦X⟧) ^ r).constantCoeff = 0 := by simp [map_pow, zero_pow (by omega : r ≠ 0)]
  have hXkr : ((X : R⟦X⟧) ^ (k - r)).constantCoeff = 0 := by
    simp [map_pow, zero_pow (by omega : k - r ≠ 0)]
  have hmulX : (X : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (k - r) = (X : R⟦X⟧) ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hrk)]
  have hf_eq : fTheta ((X : R⟦X⟧) ^ r) ((X : R⟦X⟧) ^ (k - r)) =
      qPochhammerInf (X ^ k) (X ^ k) *
        (qPochhammerInf (-((X : R⟦X⟧) ^ r)) (X ^ k) *
          qPochhammerInf (-((X : R⟦X⟧) ^ (k - r))) (X ^ k)) := by
    unfold fTheta; rw [hmulX]; ring
  rw [hf_eq]
  -- Expand both `(-X^r; X^k)_∞` and `(-X^{k-r}; X^k)_∞` by `euler_qBinom_alt`
  have hE1 : qPochhammerInf (-((X : R⟦X⟧) ^ r)) (X ^ k) =
      psSum fun j ↦ (X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 := by
    rw [← euler_qBinom_alt hXk (by simp [hXr])]
    refine psSum_congr fun j ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ j * (-((X : R⟦X⟧) ^ r)) ^ j = ((X : R⟦X⟧) ^ r) ^ j := by
      rw [show -((X : R⟦X⟧) ^ r) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ r by ring, mul_pow,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    calc (-1 : R⟦X⟧) ^ j * ((X : R⟦X⟧) ^ k) ^ (j * (j - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 *
          (-((X : R⟦X⟧) ^ r)) ^ j
        = (((X : R⟦X⟧) ^ k) ^ (j * (j - 1) / 2) *
            ((-1 : R⟦X⟧) ^ j * (-((X : R⟦X⟧) ^ r)) ^ j)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 := by ring
      _ = _ := by rw [hsign, ← pow_mul, ← pow_mul, ← pow_add]
  have hE2 : qPochhammerInf (-((X : R⟦X⟧) ^ (k - r))) (X ^ k) =
      psSum fun n ↦ (X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n) *
        PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1 := by
    rw [← euler_qBinom_alt hXk (by simp [hXkr])]
    refine psSum_congr fun n ↦ ?_
    have hsign : (-1 : R⟦X⟧) ^ n * (-((X : R⟦X⟧) ^ (k - r))) ^ n = ((X : R⟦X⟧) ^ (k - r)) ^ n := by
      rw [show -((X : R⟦X⟧) ^ (k - r)) = (-1 : R⟦X⟧) * (X : R⟦X⟧) ^ (k - r) by ring, mul_pow,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    calc (-1 : R⟦X⟧) ^ n * ((X : R⟦X⟧) ^ k) ^ (n * (n - 1) / 2) *
          PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1 *
          (-((X : R⟦X⟧) ^ (k - r))) ^ n
        = (((X : R⟦X⟧) ^ k) ^ (n * (n - 1) / 2) *
            ((-1 : R⟦X⟧) ^ n * (-((X : R⟦X⟧) ^ (k - r))) ^ n)) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1 := by ring
      _ = _ := by rw [hsign, ← pow_mul, ← pow_mul, ← pow_add]
  -- Helper for `2 * (a*(a-1)/2) = a*(a-1)`
  have h2div : ∀ a : ℕ, 2 * (a * (a - 1) / 2) = a * (a - 1) := by
    intro a; cases a with
    | zero => rfl
    | succ t =>
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd)
  -- Product of the two `psSum`s split by `n ≥ j` (`m = n - j ≥ 0`) and `j > n` (`m = j - n - 1 ≥ 0`)
  let A : ℕ → R⟦X⟧ := fun j ↦ (X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1
  let B : ℕ → R⟦X⟧ := fun n ↦ (X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n) *
    PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1
  have hordA : ∀ j d, d < j → (A j).coeff d = 0 := fun j d hd ↦
    coeff_X_pow_mul_eq_zero_of_lt _ (by
      have h1 : j ≤ r * j := Nat.le_mul_of_pos_left j hr0
      omega)
  have hordB : ∀ n d, d < n → (B n).coeff d = 0 := fun n d hd ↦
    coeff_X_pow_mul_eq_zero_of_lt _ (by
      have h1 : n ≤ (k - r) * n := Nat.le_mul_of_pos_left n (by omega)
      omega)
  -- Split `A * B` along diagonals `n - j = m` (`m ≥ 0`) and `j - n = m + 1` (`m ≥ 0`)
  have hprod_split : psSum A * psSum B =
      psSum (fun m ↦ psSum fun j ↦ A j * B (j + m)) +
      psSum (fun m ↦ psSum fun n ↦ A (n + m + 1) * B n) := by
    ext d
    have hLHS : (psSum A * psSum B).coeff d =
        ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1), (A j * B n).coeff d := by
      have htr : (psSum A * psSum B).coeff d =
          ((∑ j ∈ Finset.range (d + 1), A j) * (∑ n ∈ Finset.range (d + 1), B n)).coeff d :=
        coeff_mul_eq_of_forall_coeff_eq
          (fun t ht ↦ coeff_psSum_eq_sum hordA (by omega))
          (fun t ht ↦ coeff_psSum_eq_sum hordB (by omega))
      rw [htr, Finset.sum_mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_sum]
    have hzero_ge : ∀ j n : ℕ, d < j ∨ d < n → (A j * B n).coeff d = 0 := by
      intro j n h
      rcases h with hj | hn
      · rw [mul_comm]; exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordA j t (by omega)
      · exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordB n t (by omega)
    have hR1 : (psSum fun m ↦ psSum fun j ↦ A j * B (j + m)).coeff d =
        ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
          if j ≤ n then (A j * B n).coeff d else 0 := by
      rw [coeff_psSum, map_sum]
      have hinner : ∀ m ∈ Finset.range (d + 1),
          (psSum fun j ↦ A j * B (j + m)).coeff d =
          ∑ j ∈ Finset.range (d + 1), (A j * B (j + m)).coeff d := by
        intro m _; rw [coeff_psSum, map_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : ∑ m ∈ Finset.range (d + 1), (A j * B (j + m)).coeff d =
          ∑ m ∈ Finset.range (d + 1 - j), (A j * B (j + m)).coeff d := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        exact hzero_ge j (j + m) (Or.inr (by omega))
      rw [hsub, ← Finset.sum_Ico_eq_sum_range (fun n ↦ (A j * B n).coeff d) j (d + 1),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    have hR2 : (psSum fun m ↦ psSum fun n ↦ A (n + m + 1) * B n).coeff d =
        ∑ j ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
          if n < j then (A j * B n).coeff d else 0 := by
      rw [coeff_psSum, map_sum]
      have hinner : ∀ m ∈ Finset.range (d + 1),
          (psSum fun n ↦ A (n + m + 1) * B n).coeff d =
          ∑ n ∈ Finset.range (d + 1), (A (n + m + 1) * B n).coeff d := by
        intro m _; rw [coeff_psSum, map_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnle : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hsub : ∑ m ∈ Finset.range (d + 1), (A (n + m + 1) * B n).coeff d =
          ∑ m ∈ Finset.range (d + 1 - (n + 1)), (A ((n + 1) + m) * B n).coeff d := by
        have hcongr : ∑ m ∈ Finset.range (d + 1 - (n + 1)), (A ((n + 1) + m) * B n).coeff d =
            ∑ m ∈ Finset.range (d + 1 - (n + 1)), (A (n + m + 1) * B n).coeff d :=
          Finset.sum_congr rfl fun m _ ↦ by rw [show (n + 1) + m = n + m + 1 by omega]
        rw [hcongr]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        exact hzero_ge (n + m + 1) n (Or.inl (by omega))
      rw [hsub, ← Finset.sum_Ico_eq_sum_range (fun j ↦ (A j * B n).coeff d) (n + 1) (d + 1),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hLHS, map_add, hR1, hR2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hjn : j ≤ n
    · rw [ite_eq_left hjn, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hjn, ite_eq_left (by omega), zero_add]
  have h2triZ : ∀ a : ℕ, (2 : ℤ) * ((a * (a - 1) / 2 : ℕ) : ℤ) = (a : ℤ) * (a : ℤ) - (a : ℤ) := by
    intro a
    have h1 : (2 : ℤ) * ((a * (a - 1) / 2 : ℕ) : ℤ) = (a : ℤ) * ((a - 1 : ℕ) : ℤ) := by
      exact_mod_cast h2div a
    cases a with
    | zero => simp
    | succ t => simp only [Nat.add_sub_cancel] at h1 ⊢; push_cast at h1 ⊢; linarith
  -- Evaluate each diagonal via `durfee_sum_mul_qPochhammerInf`
  have hdiag_pos : ∀ m : ℕ,
      qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k) * psSum (fun j ↦ A j * B (j + m)) =
        (X : R⟦X⟧) ^ jtpPowExp k r (m : ℤ) := by
    intro m
    have hterm : ∀ j : ℕ, A j * B (j + m) =
        (X : R⟦X⟧) ^ jtpPowExp k r (m : ℤ) *
          (((X : R⟦X⟧) ^ k) ^ (j * j + j * m) *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m) *
                qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1) := by
      intro j
      have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m)).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hexp : (k * (j * (j - 1) / 2) + r * j) +
            (k * ((j + m) * ((j + m) - 1) / 2) + (k - r) * (j + m)) =
          jtpPowExp k r (m : ℤ) + k * (j * j + j * m) := by
        have hc := jtpPowExp_cast hr0 hrk (m : ℤ)
        have htri := two_mul_triInt (m : ℤ)
        have h1 := h2triZ j
        have h2 := h2triZ (j + m)
        have hkr : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := by exact_mod_cast Nat.cast_sub (le_of_lt hrk)
        have h2' : 2 * (((j + m) * ((j + m) - 1) / 2 : ℕ) : ℤ) =
            ((j : ℤ) + m) * ((j : ℤ) + m) - ((j : ℤ) + m) := by
          rw [Nat.cast_add] at h2; exact h2
        have hZ2 : 2 * (((k * (j * (j - 1) / 2) + r * j) +
            (k * ((j + m) * ((j + m) - 1) / 2) + (k - r) * (j + m)) : ℕ) : ℤ) =
            2 * ((jtpPowExp k r (m : ℤ) + k * (j * j + j * m) : ℕ) : ℤ) := by
          simp only [Nat.cast_add, Nat.cast_mul, hkr]
          linear_combination (k : ℤ) * h1 + (k : ℤ) * h2' - (k : ℤ) * htri - 2 * hc
        omega
      dsimp only [A, B]
      rw [← invOfUnit_mul_invOfUnit hcc1 hcc2, ← pow_mul]
      calc (X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1 *
            ((X : R⟦X⟧) ^ (k * ((j + m) * (j + m - 1) / 2) + (k - r) * (j + m)) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m)) 1)
          = ((X : R⟦X⟧) ^ (k * (j * (j - 1) / 2) + r * j) *
              (X : R⟦X⟧) ^ (k * ((j + m) * (j + m - 1) / 2) + (k - r) * (j + m))) *
              (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (j + m)) 1 *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) j) 1) := by ring
        _ = _ := by rw [← pow_add, hexp, pow_add]; ring
    rw [psSum_congr hterm, psSum_mul_left ((X : R⟦X⟧) ^ jtpPowExp k r (m : ℤ)) (fun j d hd ↦ by
        rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hXk (by nlinarith)),
      mul_left_comm, durfee_sum_mul_qPochhammerInf R hXk m, mul_one]
  have hdiag_neg : ∀ m : ℕ,
      qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k) * psSum (fun n ↦ A (n + m + 1) * B n) =
        (X : R⟦X⟧) ^ jtpPowExp k r (-(m + 1 : ℤ)) := by
    intro m
    have hterm : ∀ n : ℕ, A (n + m + 1) * B n =
        (X : R⟦X⟧) ^ jtpPowExp k r (-(m + 1 : ℤ)) *
          (((X : R⟦X⟧) ^ k) ^ (n * n + n * (m + 1)) *
            PowerSeries.invOfUnit
              (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1)) *
                qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1) := by
      intro n
      have hcc1 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1))).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hcc2 : (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n).constantCoeff = 1 :=
        constantCoeff_qPochhammer_eq_one hXk _
      have hexp : (k * ((n + m + 1) * ((n + m + 1) - 1) / 2) + r * (n + m + 1)) +
            (k * (n * (n - 1) / 2) + (k - r) * n) =
          jtpPowExp k r (-(m + 1 : ℤ)) + k * (n * n + n * (m + 1)) := by
        have hc := jtpPowExp_cast hr0 hrk (-(m + 1 : ℤ))
        have htri := two_mul_triInt (-(m + 1 : ℤ))
        have h1 := h2triZ (n + m + 1)
        have h2 := h2triZ n
        have hkr : ((k - r : ℕ) : ℤ) = (k : ℤ) - (r : ℤ) := by exact_mod_cast Nat.cast_sub (le_of_lt hrk)
        have h1' : 2 * (((n + m + 1) * ((n + m + 1) - 1) / 2 : ℕ) : ℤ) =
            ((n : ℤ) + m + 1) * ((n : ℤ) + m + 1) - ((n : ℤ) + m + 1) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h1; exact h1
        have hZ2 : 2 * (((k * ((n + m + 1) * ((n + m + 1) - 1) / 2) + r * (n + m + 1)) +
            (k * (n * (n - 1) / 2) + (k - r) * n) : ℕ) : ℤ) =
            2 * ((jtpPowExp k r (-(m + 1 : ℤ)) + k * (n * n + n * (m + 1)) : ℕ) : ℤ) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hkr]
          linear_combination (k : ℤ) * h1' + (k : ℤ) * h2 - (k : ℤ) * htri - 2 * hc
        omega
      dsimp only [A, B]
      rw [show n + m + 1 = n + (m + 1) by omega] at hexp ⊢
      rw [← invOfUnit_mul_invOfUnit hcc1 hcc2, ← pow_mul]
      calc (X : R⟦X⟧) ^ (k * ((n + (m + 1)) * (n + (m + 1) - 1) / 2) + r * (n + (m + 1))) *
            PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1))) 1 *
            ((X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n) *
              PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1)
          = ((X : R⟦X⟧) ^ (k * ((n + (m + 1)) * (n + (m + 1) - 1) / 2) + r * (n + (m + 1))) *
              (X : R⟦X⟧) ^ (k * (n * (n - 1) / 2) + (k - r) * n)) *
              (PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) (n + (m + 1))) 1 *
                PowerSeries.invOfUnit (qPochhammer ((X : R⟦X⟧) ^ k) (X ^ k) n) 1) := by ring
        _ = _ := by rw [← pow_add, hexp, pow_add]; ring
    rw [psSum_congr hterm, psSum_mul_left ((X : R⟦X⟧) ^ jtpPowExp k r (-(m + 1 : ℤ))) (fun n d hd ↦ by
        rw [mul_comm]; exact coeff_mul_pow_eq_zero_of_lt hXk (by nlinarith)),
      mul_left_comm, durfee_sum_mul_qPochhammerInf R hXk (m + 1), mul_one]
  -- Combine both halves
  have hord_pos : ∀ m d, d < m → (psSum fun j ↦ A j * B (j + m)).coeff d = 0 := by
    intro m d hd
    rw [coeff_psSum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordB (j + m) t (by omega)
  have hord_neg : ∀ m d, d < m → (psSum fun n ↦ A (n + m + 1) * B n).coeff d = 0 := by
    intro m d hd
    rw [coeff_psSum, map_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [mul_comm]; exact coeff_mul_eq_zero_of_right_forall_le fun t ht ↦ hordA (n + m + 1) t (by omega)
  rw [hE1, hE2]
  change qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k) * (psSum A * psSum B) = jtpPosPowSeries R k r
  rw [hprod_split, mul_add, ← psSum_mul_left _ hord_pos, ← psSum_mul_left _ hord_neg,
    psSum_congr hdiag_pos, psSum_congr hdiag_neg]
  rfl

/-- `f(-q², -q³) = f(-q) G(q)`. -/
lemma fTheta_neg_two_three :
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) = eulerProd R * rogersG R := by
  have hmul : (-((X : R⟦X⟧) ^ 2)) * (-((X : R⟦X⟧) ^ 3)) = (X : R⟦X⟧) ^ 5 := by
    rw [neg_mul_neg, ← pow_add]
  unfold fTheta
  rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl]
  have h := rogersG_mul_eulerProd R
  unfold rogersHDenom at h
  rw [mul_comm (eulerProd R) (rogersG R), h]
  ring

/-- `f(-q, -q⁴) = f(-q) H(q)`. -/
lemma fTheta_neg_one_four :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) = eulerProd R * rogersH R := by
  have hmul : (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 4)) = (X : R⟦X⟧) ^ 5 := by
    rw [neg_mul_neg, ← pow_succ']
  unfold fTheta
  rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) = eulerProdPow R 5 from rfl]
  have h := rogersH_mul_eulerProd R
  unfold rogersGDenom at h
  rw [mul_comm (eulerProd R) (rogersH R), h]
  ring

/-- Helper: `eulerProdPow R 2` factored into all 10 even residues mod 20. -/
private lemma eulerProdPow_two_split_ten :
    eulerProdPow R 2 =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) *
      qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20) := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hm := qPochhammerInf_multisection (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 2) hX2 (m := 10) (by decide)
  change qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 2) = _
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    ← pow_mul, ← pow_add]

private lemma negSubst_qPochhammerInf_gen (a q : R⟦X⟧) :
    negSubst R (qPochhammerInf a q) = qPochhammerInf (negSubst R a) (negSubst R q) := by
  ext d
  rw [coeff_negSubst, coeff_qPochhammerInf, coeff_qPochhammerInf, ← coeff_negSubst,
    negSubst_qPochhammer]

/-- Helper: `qPochhammerInf a q = qPochhammerInf a (q^2) * qPochhammerInf (a*q) (q^2)`. -/
private lemma split2_pow (a b : ℕ) (hb : b ≠ 0) :
    qPochhammerInf ((X : R⟦X⟧) ^ a) (X ^ b) =
      qPochhammerInf ((X : R⟦X⟧) ^ a) (X ^ (2 * b)) *
      qPochhammerInf ((X : R⟦X⟧) ^ (a + b)) (X ^ (2 * b)) := by
  have hXb : ((X : R⟦X⟧) ^ b).constantCoeff = 0 := by simp [map_pow, zero_pow hb]
  have h := qPochhammerInf_split_even_odd (a := ((X : R⟦X⟧) ^ a)) (q := X ^ b) hXb
  rw [← pow_mul, show b * 2 = 2 * b by ring, ← pow_add] at h
  exact h

/-- Pure product identity (GG): `f(-q²) G(q) G(-q) = f(q⁴, q⁶)`. -/
lemma eulerProdPow_two_mul_rogersG_mul_negSubst :
    eulerProdPow R 2 * rogersG R * negSubst R (rogersG R) =
      fTheta ((X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) := by
  have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hnegX5 : (-((X : R⟦X⟧) ^ 5)).constantCoeff = 0 := by simp
  have hX10 : ((X : R⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have hu : IsUnit (rogersGDenom R * negSubst R (rogersGDenom R)) :=
    (isUnit_rogersGDenom R).mul ((isUnit_negSubst_iff R).mpr (isUnit_rogersGDenom R))
  apply hu.mul_right_cancel
  have hLHS : eulerProdPow R 2 * rogersG R * negSubst R (rogersG R) *
      (rogersGDenom R * negSubst R (rogersGDenom R)) = eulerProdPow R 2 := by
    have h1 := rogersG_mul_denom R
    have h2 : negSubst R (rogersG R) * negSubst R (rogersGDenom R) = 1 := by
      rw [← map_mul, h1, map_one]
    calc eulerProdPow R 2 * rogersG R * negSubst R (rogersG R) *
          (rogersGDenom R * negSubst R (rogersGDenom R))
        = eulerProdPow R 2 * (rogersG R * rogersGDenom R) *
            (negSubst R (rogersG R) * negSubst R (rogersGDenom R)) := by ring
      _ = eulerProdPow R 2 := by rw [h1, h2, mul_one, mul_one]
  rw [hLHS]
  -- Expand `rogersGDenom R` and `negSubst R (rogersGDenom R)` to base `X^10`
  have hG1 : rogersGDenom R =
      qPochhammerInf (X : R⟦X⟧) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 10)) := by
    unfold rogersGDenom
    rw [show qPochhammerInf (X : R⟦X⟧) (X ^ 5) = qPochhammerInf ((X : R⟦X⟧) ^ 1) (X ^ 5) by simp,
      split2_pow R 1 5 (by decide), split2_pow R 4 5 (by decide)]
    simp
  have hGm : negSubst R (rogersGDenom R) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 9)) (X ^ 10)) := by
    unfold rogersGDenom
    rw [map_mul, negSubst_qPochhammerInf_gen, negSubst_qPochhammerInf_gen]
    have h1 : negSubst R (X : R⟦X⟧) = -X := negSubst_X R
    have h4 : negSubst R ((X : R⟦X⟧) ^ 4) = X ^ 4 := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 4 = ((-X) ^ 2) ^ 2 by ring, neg_sq, ← pow_mul]
    have h5 : negSubst R ((X : R⟦X⟧) ^ 5) = -(X ^ 5) := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 5 = ((-X) ^ 2) ^ 2 * (-X) by ring, neg_sq]; ring
    rw [h1, h4, h5, qPochhammerInf_split_even_odd (a := (-X : R⟦X⟧)) hnegX5,
      qPochhammerInf_split_even_odd (a := ((X : R⟦X⟧) ^ 4)) hnegX5]
    have hsq : (-((X : R⟦X⟧) ^ 5)) ^ 2 = X ^ 10 := by rw [neg_sq, ← pow_mul]
    have hm1 : (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 5)) = X ^ 6 := by rw [neg_mul_neg, ← pow_succ']
    have hm4 : (X : R⟦X⟧) ^ 4 * (-((X : R⟦X⟧) ^ 5)) = -(X ^ 9) := by rw [mul_neg, ← pow_add]
    rw [hsq, hm1, hm4]
  have hf46 : fTheta ((X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 10) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [← pow_add]
  have hp1 : qPochhammerInf (X : R⟦X⟧) (X ^ 10) * qPochhammerInf (-X : R⟦X⟧) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 10) hX10
    rw [← pow_mul] at h; exact h
  have hp9 : qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 9)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 9)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hp4 : qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 4)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hp6 : qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 6)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 6)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hs4 := split2_pow R 4 10 (by decide)
  have hs6 := split2_pow R 6 10 (by decide)
  have hs10 := split2_pow R 10 10 (by decide)
  rw [hf46, hGm, hG1, eulerProdPow_two_split_ten R]
  calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)
      = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)) := by ring
    _ = _ := by rw [← hp1, ← hp9, ← hp4, ← hp6, ← hs4, ← hs6, ← hs10]; ring

/-- Pure product identity (HH): `f(-q²) H(q) H(-q) = f(q², q⁸)`. -/
lemma eulerProdPow_two_mul_rogersH_mul_negSubst :
    eulerProdPow R 2 * rogersH R * negSubst R (rogersH R) =
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 8) := by
  have hnegX5 : (-((X : R⟦X⟧) ^ 5)).constantCoeff = 0 := by simp
  have hX10 : ((X : R⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have hu : IsUnit (rogersHDenom R * negSubst R (rogersHDenom R)) :=
    (isUnit_rogersHDenom R).mul ((isUnit_negSubst_iff R).mpr (isUnit_rogersHDenom R))
  apply hu.mul_right_cancel
  have hLHS : eulerProdPow R 2 * rogersH R * negSubst R (rogersH R) *
      (rogersHDenom R * negSubst R (rogersHDenom R)) = eulerProdPow R 2 := by
    have h1 := rogersH_mul_denom R
    have h2 : negSubst R (rogersH R) * negSubst R (rogersHDenom R) = 1 := by
      rw [← map_mul, h1, map_one]
    calc eulerProdPow R 2 * rogersH R * negSubst R (rogersH R) *
          (rogersHDenom R * negSubst R (rogersHDenom R))
        = eulerProdPow R 2 * (rogersH R * rogersHDenom R) *
            (negSubst R (rogersH R) * negSubst R (rogersHDenom R)) := by ring
      _ = eulerProdPow R 2 := by rw [h1, h2, mul_one, mul_one]
  rw [hLHS]
  have hH1 : rogersHDenom R =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 10) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10)) := by
    unfold rogersHDenom
    rw [split2_pow R 2 5 (by decide), split2_pow R 3 5 (by decide)]
  have hHm : negSubst R (rogersHDenom R) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 7)) (X ^ 10) *
      (qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10)) := by
    unfold rogersHDenom
    rw [map_mul, negSubst_qPochhammerInf_gen, negSubst_qPochhammerInf_gen]
    have h2 : negSubst R ((X : R⟦X⟧) ^ 2) = X ^ 2 := by rw [map_pow, negSubst_X, neg_sq]
    have h3 : negSubst R ((X : R⟦X⟧) ^ 3) = -(X ^ 3) := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 3 = (-X) ^ 2 * (-X) by ring, neg_sq]; ring
    have h5 : negSubst R ((X : R⟦X⟧) ^ 5) = -(X ^ 5) := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 5 = ((-X) ^ 2) ^ 2 * (-X) by ring, neg_sq]; ring
    rw [h2, h3, h5, qPochhammerInf_split_even_odd (a := ((X : R⟦X⟧) ^ 2)) hnegX5,
      qPochhammerInf_split_even_odd (a := (-((X : R⟦X⟧) ^ 3))) hnegX5]
    have hsq : (-((X : R⟦X⟧) ^ 5)) ^ 2 = X ^ 10 := by rw [neg_sq, ← pow_mul]
    have hm2 : (X : R⟦X⟧) ^ 2 * (-((X : R⟦X⟧) ^ 5)) = -(X ^ 7) := by rw [mul_neg, ← pow_add]
    have hm3 : (-((X : R⟦X⟧) ^ 3)) * (-((X : R⟦X⟧) ^ 5)) = X ^ 8 := by rw [neg_mul_neg, ← pow_add]
    rw [hsq, hm2, hm3]
  have hf28 : fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 8) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 10) *
      qPochhammerInf (-((X : R⟦X⟧) ^ 8)) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [← pow_add]
  have hp3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 3)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hp7 : qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 7)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 7)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hp2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hp8 : qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 8)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 8)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hs2 := split2_pow R 2 10 (by decide)
  have hs8 := split2_pow R 8 10 (by decide)
  have hs10 := split2_pow R 10 10 (by decide)
  rw [hf28, hHm, hH1, eulerProdPow_two_split_ten R]
  calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)
      = qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)) := by ring
    _ = _ := by rw [← hp3, ← hp7, ← hp2, ← hp8, ← hs2, ← hs8, ← hs10]; ring

/-- Pure product identity: `f(-q, -q⁹) = f(-q²) G(-q) H(q⁴)`. -/
lemma fTheta_neg_one_nine :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) =
      eulerProdPow R 2 * negSubst R (rogersG R) * (rogersH R).expand 4 (by decide) := by
  have hnegX5 : (-((X : R⟦X⟧) ^ 5)).constantCoeff = 0 := by simp
  have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hX10 : ((X : R⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have hu : IsUnit (negSubst R (rogersGDenom R) * (rogersHDenom R).expand 4 (by decide)) :=
    ((isUnit_negSubst_iff R).mpr (isUnit_rogersGDenom R)).mul
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersHDenom R))
  apply hu.mul_right_cancel
  have hRHS : eulerProdPow R 2 * negSubst R (rogersG R) * (rogersH R).expand 4 (by decide) *
      (negSubst R (rogersGDenom R) * (rogersHDenom R).expand 4 (by decide)) = eulerProdPow R 2 := by
    have h1 : negSubst R (rogersG R) * negSubst R (rogersGDenom R) = 1 := by
      rw [← map_mul, rogersG_mul_denom, map_one]
    have h2 : (rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide) = 1 := by
      rw [← map_mul, rogersH_mul_denom, map_one]
    calc eulerProdPow R 2 * negSubst R (rogersG R) * (rogersH R).expand 4 (by decide) *
          (negSubst R (rogersGDenom R) * (rogersHDenom R).expand 4 (by decide))
        = eulerProdPow R 2 * (negSubst R (rogersG R) * negSubst R (rogersGDenom R)) *
            ((rogersH R).expand 4 (by decide) * (rogersHDenom R).expand 4 (by decide)) := by ring
      _ = eulerProdPow R 2 := by rw [h1, h2, mul_one, mul_one]
  rw [hRHS]
  have hf19 : fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [neg_mul_neg, ← pow_succ', neg_neg, neg_neg]
  have hGm : negSubst R (rogersGDenom R) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 9)) (X ^ 10)) := by
    unfold rogersGDenom
    rw [map_mul, negSubst_qPochhammerInf_gen, negSubst_qPochhammerInf_gen]
    have h1 : negSubst R (X : R⟦X⟧) = -X := negSubst_X R
    have h4 : negSubst R ((X : R⟦X⟧) ^ 4) = X ^ 4 := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 4 = ((-X) ^ 2) ^ 2 by ring, neg_sq, ← pow_mul]
    have h5 : negSubst R ((X : R⟦X⟧) ^ 5) = -(X ^ 5) := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 5 = ((-X) ^ 2) ^ 2 * (-X) by ring, neg_sq]; ring
    rw [h1, h4, h5, qPochhammerInf_split_even_odd (a := (-X : R⟦X⟧)) hnegX5,
      qPochhammerInf_split_even_odd (a := ((X : R⟦X⟧) ^ 4)) hnegX5]
    have hsq : (-((X : R⟦X⟧) ^ 5)) ^ 2 = X ^ 10 := by rw [neg_sq, ← pow_mul]
    have hm1 : (-X : R⟦X⟧) * (-((X : R⟦X⟧) ^ 5)) = X ^ 6 := by rw [neg_mul_neg, ← pow_succ']
    have hm4 : (X : R⟦X⟧) ^ 4 * (-((X : R⟦X⟧) ^ 5)) = -(X ^ 9) := by rw [mul_neg, ← pow_add]
    rw [hsq, hm1, hm4]
  have hH4 : (rogersHDenom R).expand 4 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) := by
    unfold rogersHDenom
    rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
      map_pow, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul]
  have hp1 : qPochhammerInf (X : R⟦X⟧) (X ^ 10) * qPochhammerInf (-X : R⟦X⟧) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 10) hX10
    rw [← pow_mul] at h; exact h
  have hp9 : qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 9)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 9)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hs4 := split2_pow R 4 10 (by decide)
  have hs6 := split2_pow R 6 10 (by decide)
  have hs10 := split2_pow R 10 10 (by decide)
  rw [hf19, hGm, hH4, eulerProdPow_two_split_ten R]
  symm
  calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)
      = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)) := by ring
    _ = _ := by rw [← hp1, ← hp9, ← hs4, ← hs6, ← hs10]; ring

/-- Pure product identity: `f(-q³, -q⁷) = f(-q²) H(-q) G(q⁴)`. -/
lemma fTheta_neg_three_seven :
    fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) =
      eulerProdPow R 2 * negSubst R (rogersH R) * (rogersG R).expand 4 (by decide) := by
  have hnegX5 : (-((X : R⟦X⟧) ^ 5)).constantCoeff = 0 := by simp
  have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hX10 : ((X : R⟦X⟧) ^ 10).constantCoeff = 0 := by simp
  have hu : IsUnit (negSubst R (rogersHDenom R) * (rogersGDenom R).expand 4 (by decide)) :=
    ((isUnit_negSubst_iff R).mpr (isUnit_rogersHDenom R)).mul
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersGDenom R))
  apply hu.mul_right_cancel
  have hRHS : eulerProdPow R 2 * negSubst R (rogersH R) * (rogersG R).expand 4 (by decide) *
      (negSubst R (rogersHDenom R) * (rogersGDenom R).expand 4 (by decide)) = eulerProdPow R 2 := by
    have h1 : negSubst R (rogersH R) * negSubst R (rogersHDenom R) = 1 := by
      rw [← map_mul, rogersH_mul_denom, map_one]
    have h2 : (rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide) = 1 := by
      rw [← map_mul, rogersG_mul_denom, map_one]
    calc eulerProdPow R 2 * negSubst R (rogersH R) * (rogersG R).expand 4 (by decide) *
          (negSubst R (rogersHDenom R) * (rogersGDenom R).expand 4 (by decide))
        = eulerProdPow R 2 * (negSubst R (rogersH R) * negSubst R (rogersHDenom R)) *
            ((rogersG R).expand 4 (by decide) * (rogersGDenom R).expand 4 (by decide)) := by ring
      _ = eulerProdPow R 2 := by rw [h1, h2, mul_one, mul_one]
  rw [hRHS]
  have hf37 : fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [neg_mul_neg, ← pow_add, neg_neg, neg_neg]
  have hHm : negSubst R (rogersHDenom R) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 7)) (X ^ 10) *
      (qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10)) := by
    unfold rogersHDenom
    rw [map_mul, negSubst_qPochhammerInf_gen, negSubst_qPochhammerInf_gen]
    have h2 : negSubst R ((X : R⟦X⟧) ^ 2) = X ^ 2 := by rw [map_pow, negSubst_X, neg_sq]
    have h3 : negSubst R ((X : R⟦X⟧) ^ 3) = -(X ^ 3) := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 3 = (-X) ^ 2 * (-X) by ring, neg_sq]; ring
    have h5 : negSubst R ((X : R⟦X⟧) ^ 5) = -(X ^ 5) := by
      rw [map_pow, negSubst_X, show (-X : R⟦X⟧) ^ 5 = ((-X) ^ 2) ^ 2 * (-X) by ring, neg_sq]; ring
    rw [h2, h3, h5, qPochhammerInf_split_even_odd (a := ((X : R⟦X⟧) ^ 2)) hnegX5,
      qPochhammerInf_split_even_odd (a := (-((X : R⟦X⟧) ^ 3))) hnegX5]
    have hsq : (-((X : R⟦X⟧) ^ 5)) ^ 2 = X ^ 10 := by rw [neg_sq, ← pow_mul]
    have hm2 : (X : R⟦X⟧) ^ 2 * (-((X : R⟦X⟧) ^ 5)) = -(X ^ 7) := by rw [mul_neg, ← pow_add]
    have hm3 : (-((X : R⟦X⟧) ^ 3)) * (-((X : R⟦X⟧) ^ 5)) = X ^ 8 := by rw [neg_mul_neg, ← pow_add]
    rw [hsq, hm2, hm3]
  have hG4 : (rogersGDenom R).expand 4 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) := by
    unfold rogersGDenom
    rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
      map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul]
  have hp3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 3)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hp7 : qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 10) * qPochhammerInf (-((X : R⟦X⟧) ^ 7)) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 7)) (q := X ^ 10) hX10
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hs2 := split2_pow R 2 10 (by decide)
  have hs8 := split2_pow R 8 10 (by decide)
  have hs10 := split2_pow R 10 10 (by decide)
  rw [hf37, hHm, hG4, eulerProdPow_two_split_ten R]
  symm
  calc qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)
      = qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 14) (X ^ 20) *
        qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 16) (X ^ 20) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 12) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 18) (X ^ 20)) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 20) * qPochhammerInf ((X : R⟦X⟧) ^ 20) (X ^ 20)) := by ring
    _ = _ := by rw [← hp3, ← hp7, ← hs2, ← hs8, ← hs10]; ring

/-- Pure product identity (prod0):
`ψ(q⁵) H(q²) f(q, q⁴) = f(-q², -q⁸) f(-q, -q⁹) G(q)²`. -/
lemma psi5_mul_H2_mul_f14 :
    (ramanujanPsi R).expand 5 (by decide) * (rogersH R).expand 2 (by decide) *
        fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) *
        fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersG R ^ 2 := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hu : IsUnit (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
      (rogersHDenom R).expand 2 (by decide) * rogersGDenom R ^ 2) :=
    ((isUnit_qPochhammerInf hX5).mul
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersHDenom R))).mul
      ((isUnit_rogersGDenom R).pow 2)
  apply hu.mul_right_cancel
  have hpsi5 : (ramanujanPsi R).expand 5 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
    rw [map_mul, expand_qPochhammerInf (by decide) hX2, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_eulerProdPow R (by decide) (by decide)] at h
    rw [mul_comm]; exact h
  have hH2_cancel : (rogersH R).expand 2 (by decide) * (rogersHDenom R).expand 2 (by decide) = 1 := by
    rw [← map_mul, rogersH_mul_denom, map_one]
  have hG_cancel : rogersG R ^ 2 * rogersGDenom R ^ 2 = 1 := by
    rw [← mul_pow, rogersG_mul_denom, one_pow]
  have hH2 : (rogersHDenom R).expand 2 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) := by
    unfold rogersHDenom
    rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
      map_pow, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul]
  have hf14 : fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) =
      qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) *
      qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
    unfold fTheta; rw [← pow_succ']
  have hf28 : fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [neg_mul_neg, ← pow_add, neg_neg, neg_neg]
  have hf19 : fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) =
      qPochhammerInf (X : R⟦X⟧) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [neg_mul_neg, ← pow_succ', neg_neg, neg_neg]
  have hp1 : qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X : R⟦X⟧) (X ^ 5) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) := by
    have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 5) hX5
    rw [← pow_mul] at h; exact h
  have hp4 : qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) =
      qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 4)) (q := X ^ 5) hX5
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hG1 : rogersGDenom R =
      qPochhammerInf (X : R⟦X⟧) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 9) (X ^ 10)) := by
    unfold rogersGDenom
    rw [show qPochhammerInf (X : R⟦X⟧) (X ^ 5) = qPochhammerInf ((X : R⟦X⟧) ^ 1) (X ^ 5) by simp,
      split2_pow R 1 5 (by decide), split2_pow R 4 5 (by decide)]
    simp
  have hs5 := split2_pow R 5 5 (by decide)
  have hLHS : (ramanujanPsi R).expand 5 (by decide) * (rogersH R).expand 2 (by decide) *
        fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
          (rogersHDenom R).expand 2 (by decide) * rogersGDenom R ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) *
        (fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * rogersGDenom R) * rogersGDenom R := by
    calc (ramanujanPsi R).expand 5 (by decide) * (rogersH R).expand 2 (by decide) *
          fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
            (rogersHDenom R).expand 2 (by decide) * rogersGDenom R ^ 2)
        = ((ramanujanPsi R).expand 5 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10)) *
          ((rogersH R).expand 2 (by decide) * (rogersHDenom R).expand 2 (by decide)) *
          (fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * rogersGDenom R) * rogersGDenom R := by ring
      _ = _ := by rw [hpsi5, hH2_cancel, mul_one]
  have hRHS : fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) *
        fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersG R ^ 2 *
        (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
          (rogersHDenom R).expand 2 (by decide) * rogersGDenom R ^ 2) =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) *
        fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) * (rogersHDenom R).expand 2 (by decide) := by
    calc fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) *
          fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersG R ^ 2 *
          (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
            (rogersHDenom R).expand 2 (by decide) * rogersGDenom R ^ 2)
        = fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) *
          fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) * (rogersHDenom R).expand 2 (by decide) *
          (rogersG R ^ 2 * rogersGDenom R ^ 2) := by ring
      _ = _ := by rw [hG_cancel, mul_one]
  rw [hLHS, hRHS]
  have hmid : fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * rogersGDenom R =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
    rw [hf14, rogersGDenom]
    calc qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
          (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5))
        = (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X : R⟦X⟧) (X ^ 5)) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5)) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by ring
      _ = _ := by rw [hp1, hp4]
  rw [hmid, hs5, hG1, hf28, hf19, hH2]; ring

/-- Pure product identity (prod1):
`ψ(q⁵) G(q²) f(q², q³) = f(-q⁴, -q⁶) f(-q³, -q⁷) H(q)²`. -/
lemma psi5_mul_G2_mul_f23 :
    (ramanujanPsi R).expand 5 (by decide) * (rogersG R).expand 2 (by decide) *
        fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) =
      fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) *
        fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersH R ^ 2 := by
  have hX2 : ((X : R⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
  have hu : IsUnit (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
      (rogersGDenom R).expand 2 (by decide) * rogersHDenom R ^ 2) :=
    ((isUnit_qPochhammerInf hX5).mul
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersGDenom R))).mul
      ((isUnit_rogersHDenom R).pow 2)
  apply hu.mul_right_cancel
  have hpsi5 : (ramanujanPsi R).expand 5 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) =
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    have h := congrArg (PowerSeries.expand 5 (by decide)) (ramanujanPsi_mul_qPochhammerInf R)
    rw [map_mul, expand_qPochhammerInf (by decide) hX2, map_pow, PowerSeries.expand_X, ← pow_mul,
      expand_eulerProdPow R (by decide) (by decide)] at h
    rw [mul_comm]; exact h
  have hG2_cancel : (rogersG R).expand 2 (by decide) * (rogersGDenom R).expand 2 (by decide) = 1 := by
    rw [← map_mul, rogersG_mul_denom, map_one]
  have hH_cancel : rogersH R ^ 2 * rogersHDenom R ^ 2 = 1 := by
    rw [← mul_pow, rogersH_mul_denom, one_pow]
  have hG2 : (rogersGDenom R).expand 2 (by decide) =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) := by
    unfold rogersGDenom
    rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
      map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul]
  have hf23 : fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) =
      qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) *
      qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
    unfold fTheta; rw [← pow_add]
  have hf46 : fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [neg_mul_neg, ← pow_add, neg_neg, neg_neg]
  have hf37 : fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) =
      qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) := by
    unfold fTheta; rw [neg_mul_neg, ← pow_add, neg_neg, neg_neg]
  have hp2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 5) hX5
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hp3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) =
      qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) := by
    have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 3)) (q := X ^ 5) hX5
    rw [← pow_mul, ← pow_mul] at h; exact h
  have hH1 : rogersHDenom R =
      qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 7) (X ^ 10) *
      (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10)) := by
    unfold rogersHDenom
    rw [split2_pow R 2 5 (by decide), split2_pow R 3 5 (by decide)]
  have hs5 := split2_pow R 5 5 (by decide)
  have hLHS : (ramanujanPsi R).expand 5 (by decide) * (rogersG R).expand 2 (by decide) *
        fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) *
        (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
          (rogersGDenom R).expand 2 (by decide) * rogersHDenom R ^ 2) =
      qPochhammerInf ((X : R⟦X⟧) ^ 10) (X ^ 10) *
        (fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * rogersHDenom R) * rogersHDenom R := by
    calc (ramanujanPsi R).expand 5 (by decide) * (rogersG R).expand 2 (by decide) *
          fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
            (rogersGDenom R).expand 2 (by decide) * rogersHDenom R ^ 2)
        = ((ramanujanPsi R).expand 5 (by decide) * qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10)) *
          ((rogersG R).expand 2 (by decide) * (rogersGDenom R).expand 2 (by decide)) *
          (fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * rogersHDenom R) * rogersHDenom R := by ring
      _ = _ := by rw [hpsi5, hG2_cancel, mul_one]
  have hRHS : fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) *
        fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersH R ^ 2 *
        (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
          (rogersGDenom R).expand 2 (by decide) * rogersHDenom R ^ 2) =
      fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) *
        fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) * (rogersGDenom R).expand 2 (by decide) := by
    calc fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) *
          fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersH R ^ 2 *
          (qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) *
            (rogersGDenom R).expand 2 (by decide) * rogersHDenom R ^ 2)
        = fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) *
          fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 10) * (rogersGDenom R).expand 2 (by decide) *
          (rogersH R ^ 2 * rogersHDenom R ^ 2) := by ring
      _ = _ := by rw [hH_cancel, mul_one]
  rw [hLHS, hRHS]
  have hmid : fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * rogersHDenom R =
      qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
      qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
    rw [hf23, rogersHDenom]
    calc qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5))
        = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5)) *
          (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5)) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by ring
      _ = _ := by rw [hp2, hp3]
  rw [hmid, hs5, hH1, hf46, hf37, hG2]; ring

end ProductAndJTP


end LostNotebook.MockTheta.FifthOrderConjectures
