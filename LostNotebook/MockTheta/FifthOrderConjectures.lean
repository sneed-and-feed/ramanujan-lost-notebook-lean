module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.MockTheta.FifthOrder

/-!
# Ramanujan's Ten Mock Theta Conjectures (Lost Notebook pp. 19–20)

This file formalizes Ramanujan's ten 5th-order Mock Theta Conjectures (`LN_p019_mtc_01` through
`LN_p020_mtc_10`) and proves the complete **Andrews–Garvan (1989) Equivalence Theorems** reducing:
- all five **Group 0** conjectures (`MTC01, MTC03, MTC05, MTC07, MTC09`) to the single flagship
  identity `MTC05`: `f₀(q) = φ(-q⁵) G(q) - 2 Φ₅(q²)`;
- all five **Group 1** conjectures (`MTC02, MTC04, MTC06, MTC08, MTC10`) to the single flagship
  identity `MTC06`: `q f₁(q) = q φ(-q⁵) H(q) - 2 Ψ₅(q²)`.

## Main Results

- **Part 1 (`fTheta`, Positive Jacobi Triple Product, and Pure Product Identities)**:
  - `durfee_sum_mul_eulerProd`: `(q; q)_∞ ∑_{j ≥ 0} q^{j² + j m} / ((q; q)_{j+m} (q; q)_j) = 1`.
  - `jacobi_triple_product_pos_pow`: `(-q^r; q^k)_∞ (-q^{k-r}; q^k)_∞ (q^k; q^k)_∞ = ∑_{m ∈ ℤ} q^{k m(m+1)/2 - r m}`
    for all `0 < r < k` over any commutative ring `R`.
  - Six pure infinite-product identities linking `f(a, b)`, `G`, `H`, `f(-q²)`, and `ψ(q⁵)`.
- **Part 2 (2D Theta Parity Bijections and All 8 Andrews–Garvan Theta/RR Identities)**:
  - `fTheta_diff_identity`: `f(-q², -q³) f(q, q⁴) - f(q², q³) f(-q, -q⁴) = 2 q f(-q², -q⁸) f(-q, -q⁹)`.
  - `fTheta_sum_identity`: `f(-q², -q³) f(q, q⁴) + f(q², q³) f(-q, -q⁴) = 2 f(-q⁴, -q⁶) f(-q³, -q⁷)`.
  - All eight Andrews–Garvan theta/Rogers–Ramanujan identities `ag0_a..ag0_d` and `ag1_a..ag1_d`
    proved unconditionally over any commutative ring `R`.
- **Part 3 (Andrews–Garvan 1989 Group-0 and Group-1 Equivalence Theorems)**:
  - Exact formal statements `MTC01 R` through `MTC10 R` matching `catalog/pages/mock_theta.json`.
  - Complete bidirectional equivalence theorems `andrews_garvan_group0_equiv` and
    `andrews_garvan_group1_equiv`, plus ring-transfer theorems showing that `MTC05 ℤ` implies all
    five Group-0 conjectures over every `[CommRing R]`, and `MTC06 ℤ` implies all five Group-1
    conjectures over every `[CommRing R]`.

## Scope Note on Hickerson's (1988) Master Identities (`MTC05`, `MTC06`)

Unconditional proofs of the two master identities `MTC05` (`LN_p019_mtc_05`) and `MTC06`
(`LN_p019_mtc_06`) require Hickerson's (1988) level-3 Appell–Lerch / constant-term reduction
machinery (`g(x, q)` ↔ `m(q/x³, q³, z)` + indefinite binary theta reduction of `f_{a,b,c}`), which
is not yet in `LostNotebook.Core`. All ten MTC statements are therefore recorded as clean `Prop`
definitions (untagged as deferred statements) and their full Andrews–Garvan mutual equivalences are
proved unconditionally with zero `sorry` and zero custom axioms.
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

/-! ### Part 2: 2D Theta Parity Bijections and All 8 Andrews–Garvan Theta/RR Identities -/

section AndrewsGarvanTheta

variable (R : Type*) [CommRing R]

private lemma natAbs_le_jtpPowExp {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m := by
  have h1 := jtpPowExp_cast hr0 hrk m
  have h2 := two_mul_triInt m
  have hkr : (r : ℤ) + 1 ≤ k := by omega
  have hr1 : (1 : ℤ) ≤ r := by omega
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢
    change n ≤ jtpPowExp k r (n : ℤ)
    by_cases hn : n = 0
    · subst hn; exact Nat.zero_le _
    · have hterm1 : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) * k :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have hterm2 : (0 : ℤ) ≤ (n : ℤ) * ((k : ℤ) - r - 1) :=
        mul_nonneg (by omega) (by omega)
      zify; nlinarith
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    have hneg : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := by omega
    rw [hneg] at h1 h2 ⊢
    have hterm1 : (0 : ℤ) ≤ ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * k :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hterm2 : (0 : ℤ) ≤ ((n : ℤ) + 1) * ((r : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    zify; nlinarith

private lemma jtpPowExp_bound {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) (m : ℤ) :
    m.natAbs ≤ jtpPowExp k r m + 1 :=
  Nat.le_succ_of_le (natAbs_le_jtpPowExp hr0 hrk m)

private lemma fTheta_neg_eq_theta1D {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta (-((X : ℤ⟦X⟧) ^ r)) (-((X : ℤ⟦X⟧) ^ (k - r))) =
      theta1D (jtpPowExp k r) sAlt := by
  have hmul : (-((X : ℤ⟦X⟧) ^ r)) * (-((X : ℤ⟦X⟧) ^ (k - r))) = (X : ℤ⟦X⟧) ^ k := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_cancel' (le_of_lt hrk)]
  have hprod : fTheta (-((X : ℤ⟦X⟧) ^ r)) (-((X : ℤ⟦X⟧) ^ (k - r))) = jtpPowSeries ℤ k r := by
    unfold fTheta
    rw [hmul, neg_neg, neg_neg, show qPochhammerInf ((X : ℤ⟦X⟧) ^ k) (X ^ k) = eulerProdPow ℤ k from rfl,
      ← jacobi_triple_product_pow ℤ hr0 hrk]
    ring
  rw [hprod]
  ext d
  simp only [jtpPowSeries, theta1D, PowerSeries.coeff_mk, sAlt]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> rfl

private lemma fTheta_pos_eq_theta1D {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) :
    fTheta ((X : ℤ⟦X⟧) ^ r) ((X : ℤ⟦X⟧) ^ (k - r)) =
      theta1D (jtpPowExp k r) (fun _ ↦ 1) := by
  rw [jacobi_triple_product_pos_pow ℤ hr0 hrk]
  ext d
  unfold jtpPosPowSeries theta1D
  rw [coeff_psBilateralSum_eq_Icc (fun m s hs ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        have hle := natAbs_le_jtpPowExp hr0 hrk m
        omega)]) (N := d + 1) (by omega), map_sum, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  by_cases h : jtpPowExp k r m = d
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

private lemma jtpPowExp_five_two (m : ℤ) : jtpPowExp 5 2 m = qA m := by
  have h1 := jtpPowExp_cast (k := 5) (r := 2) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := two_mul_qA m
  norm_num at h1; zify; nlinarith

private lemma jtpPowExp_five_one (m : ℤ) : jtpPowExp 5 1 m = qB m := by
  have h1 := jtpPowExp_cast (k := 5) (r := 1) (by decide) (by decide) m
  have h2 := two_mul_triInt m
  have h3 := two_mul_qB m
  norm_num at h1; zify; nlinarith

/-- 2D theta parity bijection (difference):
`f(-q², -q³) f(q, q⁴) - f(q², q³) f(-q, -q⁴) = 2 q f(-q², -q⁸) f(-q, -q⁹)`. -/
lemma fTheta_diff_identity :
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) -
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) =
    2 * X * fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 8)) *
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) := by
  suffices hZ : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) * fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) -
      fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) * fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) =
      2 * X * fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 8)) *
        fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X, map_fTheta] using h
  have hA_neg : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) = theta1D qA sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hA_pos : fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) = theta1D qA (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hB_neg : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) = theta1D qB sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have hB_pos : fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) = theta1D qB (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have h28 : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 8)) =
      theta1D (jtpPowExp 10 2) sAlt := fTheta_neg_eq_theta1D (k := 10) (r := 2) (by decide) (by decide)
  have h19 : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) =
      theta1D (jtpPowExp 10 1) sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 10) (r := 1) (by decide) (by decide)
    simpa using h
  rw [hA_neg, hA_pos, hB_neg, hB_pos, h28, h19]
  ext d
  rw [map_sub, coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    show 2 * (X : ℤ⟦X⟧) * theta1D (jtpPowExp 10 2) sAlt * theta1D (jtpPowExp 10 1) sAlt =
      PowerSeries.C 2 * ((X : ℤ⟦X⟧) ^ 1 * (theta1D (jtpPowExp 10 2) sAlt *
        theta1D (jtpPowExp 10 1) sAlt)) by
      rw [pow_one, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl]; ring,
    PowerSeries.coeff_C_mul,
    coeff_X_pow_mul_theta1D_mul_eq_finsum (jtpPowExp_bound (by decide) (by decide))
      (jtpPowExp_bound (by decide) (by decide))]
  have hfin1 := theta2D_support_finite bound_qA bound_qB (fun p ↦ sAlt p.1 * 1) 0 d
  have hfin2 := theta2D_support_finite bound_qA bound_qB (fun p ↦ 1 * sAlt p.2) 0 d
  simp only [add_zero] at hfin1 hfin2
  rw [← finsum_sub_distrib hfin1 hfin2]
  have hsub_eq : (∑ᶠ p : ℤ × ℤ,
      ((if qA p.1 + qB p.2 = d then sAlt p.1 * 1 else 0) -
        (if qA p.1 + qB p.2 = d then 1 * sAlt p.2 else 0))) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 ≠ 0 then
        (if qA p.1 + qB p.2 = d then 2 * sAlt p.1 else 0) else 0 := by
    congr 1; ext ⟨m, n⟩
    by_cases hpar : (m + n) % 2 = 0
    · rw [ite_eq_right (not_not.mpr hpar)]
      have heq : sAlt m = sAlt n := sAlt_eq_of_mod_two (by omega)
      split_ifs <;> linarith
    · rw [ite_eq_left hpar]
      have hneg : sAlt m = -sAlt n := sAlt_eq_neg_of_mod_two (by omega)
      split_ifs <;> linarith
  have hRHS_eq : 2 * ∑ᶠ p : ℤ × ℤ, (if jtpPowExp 10 2 p.1 + jtpPowExp 10 1 p.2 + 1 = d then
      sAlt p.1 * sAlt p.2 else 0) =
      ∑ᶠ p : ℤ × ℤ, if jtpPowExp 10 2 p.1 + jtpPowExp 10 1 p.2 + 1 = d then
        2 * (sAlt p.1 * sAlt p.2) else 0 := by
    rw [mul_finsum]
    congr 1; ext p; split_ifs <;> ring
  rw [hsub_eq, hRHS_eq]
  symm
  refine finsum_eq_finsum_pred
    (f := fun q : ℤ × ℤ ↦ (-q.1 + q.2, -q.1 - q.2 - 1))
    (g := fun p : ℤ × ℤ ↦ (-(p.1 + p.2 + 1) / 2, (p.1 - p.2 - 1) / 2))
    (R := fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 ≠ 0) ?_ ?_ ?_ _ _ ?_
  · intro ⟨k, j⟩; dsimp only; omega
  · intro ⟨k, j⟩; ext <;> dsimp only <;> omega
  · intro ⟨m, n⟩ hR; ext <;> dsimp only at hR ⊢ <;> omega
  · intro ⟨k, j⟩
    dsimp only
    have h1 := two_mul_qA (-k + j)
    have h2 := two_mul_qB (-k - j - 1)
    have h3 := jtpPowExp_cast (k := 10) (r := 2) (by decide) (by decide) k
    have h4 := jtpPowExp_cast (k := 10) (r := 1) (by decide) (by decide) j
    have h5 := two_mul_triInt k
    have h6 := two_mul_triInt j
    have hexp : qA (-k + j) + qB (-k - j - 1) = jtpPowExp 10 2 k + jtpPowExp 10 1 j + 1 := by
      norm_num at h3 h4; zify; nlinarith
    have hsgn : sAlt (-k + j) = sAlt k * sAlt j := by
      rw [← sAlt_neg k, sAlt_add]
    rw [hexp, hsgn]

/-- 2D theta parity bijection (sum):
`f(-q², -q³) f(q, q⁴) + f(q², q³) f(-q, -q⁴) = 2 f(-q⁴, -q⁶) f(-q³, -q⁷)`. -/
lemma fTheta_sum_identity :
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) +
      fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) =
    2 * fTheta (-((X : R⟦X⟧) ^ 4)) (-((X : R⟦X⟧) ^ 6)) *
      fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) := by
  suffices hZ : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) * fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) +
      fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) * fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) =
      2 * fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-((X : ℤ⟦X⟧) ^ 6)) *
        fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X, map_fTheta] using h
  have hA_neg : fTheta (-((X : ℤ⟦X⟧) ^ 2)) (-((X : ℤ⟦X⟧) ^ 3)) = theta1D qA sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hA_pos : fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) = theta1D qA (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 2) (by decide) (by decide)
    simpa [funext jtpPowExp_five_two] using h
  have hB_neg : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 4)) = theta1D qB sAlt := by
    have h := fTheta_neg_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have hB_pos : fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) = theta1D qB (fun _ ↦ 1) := by
    have h := fTheta_pos_eq_theta1D (k := 5) (r := 1) (by decide) (by decide)
    simpa [funext jtpPowExp_five_one] using h
  have h46 : fTheta (-((X : ℤ⟦X⟧) ^ 4)) (-((X : ℤ⟦X⟧) ^ 6)) =
      theta1D (jtpPowExp 10 4) sAlt := fTheta_neg_eq_theta1D (k := 10) (r := 4) (by decide) (by decide)
  have h37 : fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) =
      theta1D (jtpPowExp 10 3) sAlt := fTheta_neg_eq_theta1D (k := 10) (r := 3) (by decide) (by decide)
  rw [hA_neg, hA_pos, hB_neg, hB_pos, h46, h37]
  ext d
  rw [map_add, coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    coeff_theta1D_mul_eq_finsum bound_qA bound_qB,
    show 2 * theta1D (jtpPowExp 10 4) sAlt * theta1D (jtpPowExp 10 3) sAlt =
      PowerSeries.C 2 * (theta1D (jtpPowExp 10 4) sAlt * theta1D (jtpPowExp 10 3) sAlt) by
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl]; ring,
    PowerSeries.coeff_C_mul,
    coeff_theta1D_mul_eq_finsum (jtpPowExp_bound (by decide) (by decide))
      (jtpPowExp_bound (by decide) (by decide))]
  have hfin1 := theta2D_support_finite bound_qA bound_qB (fun p ↦ sAlt p.1 * 1) 0 d
  have hfin2 := theta2D_support_finite bound_qA bound_qB (fun p ↦ 1 * sAlt p.2) 0 d
  simp only [add_zero] at hfin1 hfin2
  rw [← finsum_add_distrib hfin1 hfin2]
  have hadd_eq : (∑ᶠ p : ℤ × ℤ,
      ((if qA p.1 + qB p.2 = d then sAlt p.1 * 1 else 0) +
        (if qA p.1 + qB p.2 = d then 1 * sAlt p.2 else 0))) =
      ∑ᶠ p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
        (if qA p.1 + qB p.2 = d then 2 * sAlt p.1 else 0) else 0 := by
    congr 1; ext ⟨m, n⟩
    by_cases hpar : (m + n) % 2 = 0
    · rw [ite_eq_left hpar]
      have heq : sAlt m = sAlt n := sAlt_eq_of_mod_two (by omega)
      split_ifs <;> linarith
    · rw [ite_eq_right hpar]
      have hneg : sAlt m = -sAlt n := sAlt_eq_neg_of_mod_two (by omega)
      split_ifs <;> linarith
  have hRHS_eq : 2 * ∑ᶠ p : ℤ × ℤ, (if jtpPowExp 10 4 p.1 + jtpPowExp 10 3 p.2 = d then
      sAlt p.1 * sAlt p.2 else 0) =
      ∑ᶠ p : ℤ × ℤ, if jtpPowExp 10 4 p.1 + jtpPowExp 10 3 p.2 = d then
        2 * (sAlt p.1 * sAlt p.2) else 0 := by
    rw [mul_finsum]
    congr 1; ext p; split_ifs <;> ring
  rw [hadd_eq, hRHS_eq]
  symm
  refine finsum_eq_finsum_pred
    (f := fun q : ℤ × ℤ ↦ (q.2 - q.1, q.2 + q.1))
    (g := fun p : ℤ × ℤ ↦ ((p.2 - p.1) / 2, (p.1 + p.2) / 2))
    (R := fun p : ℤ × ℤ ↦ (p.1 + p.2) % 2 = 0) ?_ ?_ ?_ _ _ ?_
  · intro ⟨j, k⟩; dsimp only; omega
  · intro ⟨j, k⟩; ext <;> dsimp only <;> omega
  · intro ⟨m, n⟩ hR; ext <;> dsimp only at hR ⊢ <;> omega
  · intro ⟨j, k⟩
    dsimp only
    have h1 := two_mul_qA (k - j)
    have h2 := two_mul_qB (k + j)
    have h3 := jtpPowExp_cast (k := 10) (r := 4) (by decide) (by decide) j
    have h4 := jtpPowExp_cast (k := 10) (r := 3) (by decide) (by decide) k
    have h5 := two_mul_triInt j
    have h6 := two_mul_triInt k
    have hexp : qA (k - j) + qB (k + j) = jtpPowExp 10 4 j + jtpPowExp 10 3 k := by
      norm_num at h3 h4; zify; nlinarith
    have hsgn : sAlt (k - j) = sAlt j * sAlt k := by
      rw [mul_comm, sAlt_sub]
    rw [hexp, hsgn]

/-- Helper: `f(-q²) (G(-q) G(q⁴) + q H(-q) H(q⁴)) = φ(-q⁵)`. -/
private lemma neg_id04_cleared :
    eulerProdPow R 2 * (negSubst R (rogersG R) * (rogersG R).expand 4 (by decide) +
      X * (negSubst R (rogersH R) * (rogersH R).expand 4 (by decide))) =
    (negSubst R (ramanujanPhi R)).expand 5 (by decide) := by
  have h := congrArg (negSubst R) (LN_p236_id04_cleared R)
  have hodd5 : negSubst R ((ramanujanPhi R).expand 5 (by decide)) =
      (negSubst R (ramanujanPhi R)).expand 5 (by decide) :=
    negSubst_expand_odd R (by decide) ⟨2, rfl⟩ (ramanujanPhi R)
  rw [map_mul, map_sub, map_mul, map_mul, map_mul, negSubst_X,
    eulerProdPow_eq_expand R (by decide), negSubst_expand_even R (by decide) ⟨1, rfl⟩,
    ← eulerProdPow_eq_expand R (by decide),
    negSubst_expand_even R (by decide) ⟨2, rfl⟩,
    negSubst_expand_even R (by decide) ⟨2, rfl⟩, hodd5] at h
  linear_combination h

/-- Helper: `f(-q²) (G(q) G(q⁴) + q H(q) H(q⁴)) = φ(q)`. -/
private lemma id02_cleared :
    eulerProdPow R 2 * (rogersG R * (rogersG R).expand 4 (by decide) +
      X * (rogersH R * (rogersH R).expand 4 (by decide))) = ramanujanPhi R := by
  rw [LN_p236_id02 R, LN_p236_id03_cleared R]

/-- Helper: `f(-q²) (G(-q) G(q⁴) - q H(-q) H(q⁴)) = φ(-q)`. -/
private lemma neg_id02_cleared :
    eulerProdPow R 2 * (negSubst R (rogersG R) * (rogersG R).expand 4 (by decide) -
      X * (negSubst R (rogersH R) * (rogersH R).expand 4 (by decide))) =
    negSubst R (ramanujanPhi R) := by
  have h := congrArg (negSubst R) (id02_cleared R)
  rw [map_mul, map_add, map_mul, map_mul, map_mul, negSubst_X,
    eulerProdPow_eq_expand R (by decide), negSubst_expand_even R (by decide) ⟨1, rfl⟩,
    ← eulerProdPow_eq_expand R (by decide),
    negSubst_expand_even R (by decide) ⟨2, rfl⟩,
    negSubst_expand_even R (by decide) ⟨2, rfl⟩] at h
  linear_combination h

/-- Helper: `f(-q²) (G(q) H(-q) + G(-q) H(q)) = 2 ψ(q²)`. -/
private lemma gh_sum_eq_two_psi2 :
    eulerProdPow R 2 * (rogersG R * negSubst R (rogersH R) + negSubst R (rogersG R) * rogersH R) =
      2 * (ramanujanPsi R).expand 2 (by decide) := by
  have h1 := LN_p237_id01_cleared R
  have h2 : (negSubst R (ramanujanChi R)).expand 2 (by decide) ^ 2 *
      (ramanujanPsi R).expand 2 (by decide) = eulerProdPow R 2 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) (negSubst_ramanujanChi_sq_mul_ramanujanPsi R)
    rw [map_mul, map_pow, ← eulerProdPow_eq_expand R (by decide : (2 : ℕ) ≠ 0)] at h
    exact h
  have hu : IsUnit ((negSubst R (ramanujanChi R)).expand 2 (by decide) ^ 2) :=
    ((isUnit_expand_iff R (by decide)).mpr ((isUnit_negSubst_iff R).mpr (isUnit_ramanujanChi R))).pow 2
  apply hu.mul_left_cancel
  linear_combination eulerProdPow R 2 * h1 - 2 * h2

/-- Andrews–Garvan Group-0 theta identity (a):
`φ(-q⁵) G(q) - 2 q² ψ(q¹⁰) H(q⁴) = φ(q) G(-q)`. -/
theorem ag0_a :
    (negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersG R -
      2 * X ^ 2 * (ramanujanPsi R).expand 10 (by decide) * (rogersH R).expand 4 (by decide) =
    ramanujanPhi R * negSubst R (rogersG R) := by
  have h1 := neg_id04_cleared R
  have h2 := id02_cleared R
  have h3 := LN_p237_id03_cleared R
  linear_combination -rogersG R * h1 + negSubst R (rogersG R) * h2 +
    X * (rogersH R).expand 4 (by decide) * h3

/-- Andrews–Garvan Group-0 theta identity (b):
`f(-q, -q⁹) H(q) + q ψ(q¹⁰) H(q⁴) = ψ(q²) H(q⁴)`. -/
theorem ag0_b :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersH R +
      X * (ramanujanPsi R).expand 10 (by decide) * (rogersH R).expand 4 (by decide) =
    (ramanujanPsi R).expand 2 (by decide) * (rogersH R).expand 4 (by decide) := by
  suffices hZ : fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) * rogersH ℤ +
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide) =
      (ramanujanPsi ℤ).expand 2 (by decide) * (rogersH ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_add, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand, map_fTheta,
      map_rogersH, map_ramanujanPsi] using h
  have h2 : 2 * (fTheta (-X : ℤ⟦X⟧) (-((X : ℤ⟦X⟧) ^ 9)) * rogersH ℤ +
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide)) =
      2 * ((ramanujanPsi ℤ).expand 2 (by decide) * (rogersH ℤ).expand 4 (by decide)) := by
    have hsum := gh_sum_eq_two_psi2 ℤ
    have hdiff := LN_p237_id03_cleared ℤ
    have hf19 := fTheta_neg_one_nine ℤ
    linear_combination 2 * rogersH ℤ * hf19 - (rogersH ℤ).expand 4 (by decide) * hdiff +
      (rogersH ℤ).expand 4 (by decide) * hsum
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Andrews–Garvan Group-0 theta identity (c):
`2 f(q⁴, q⁶) G(q⁴) = (φ(-q⁵) + φ(-q)) G(q)`. -/
theorem ag0_c :
    2 * fTheta ((X : R⟦X⟧) ^ 4) ((X : R⟦X⟧) ^ 6) * (rogersG R).expand 4 (by decide) =
    ((negSubst R (ramanujanPhi R)).expand 5 (by decide) + negSubst R (ramanujanPhi R)) *
      rogersG R := by
  have h1 := neg_id04_cleared R
  have h2 := neg_id02_cleared R
  have hGG := eulerProdPow_two_mul_rogersG_mul_negSubst R
  linear_combination -2 * (rogersG R).expand 4 (by decide) * hGG + rogersG R * h1 + rogersG R * h2

/-- Andrews–Garvan Group-0 theta identity (d):
`f(q², q³) G(q²) + 2 q ψ(q⁵) H(q²) = f(-q², -q³) G(q)²`. -/
theorem ag0_d :
    fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * (rogersG R).expand 2 (by decide) +
      2 * X * (ramanujanPsi R).expand 5 (by decide) * (rogersH R).expand 2 (by decide) =
    fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * rogersG R ^ 2 := by
  have hu : IsUnit (fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4)) :=
    isUnit_fTheta R PowerSeries.constantCoeff_X (by simp)
  apply hu.mul_right_cancel
  have hG2_f14 : (rogersG R).expand 2 (by decide) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) =
      fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * rogersG R ^ 2 := by
    have huG : IsUnit ((rogersGDenom R).expand 2 (by decide) * rogersGDenom R ^ 2) :=
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersGDenom R)).mul
        ((isUnit_rogersGDenom R).pow 2)
    apply huG.mul_right_cancel
    have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
    have hG2_cancel : (rogersG R).expand 2 (by decide) * (rogersGDenom R).expand 2 (by decide) = 1 := by
      rw [← map_mul, rogersG_mul_denom, map_one]
    have hG_cancel : rogersG R ^ 2 * rogersGDenom R ^ 2 = 1 := by
      rw [← mul_pow, rogersG_mul_denom, one_pow]
    have hG2 : (rogersGDenom R).expand 2 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) := by
      unfold rogersGDenom
      rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
        map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul]
    have hp1 : qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X : R⟦X⟧) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := (X : R⟦X⟧)) (q := X ^ 5) hX5
      rw [← pow_mul] at h; exact h
    have hp4 : qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 4)) (q := X ^ 5) hX5
      rw [← pow_mul, ← pow_mul] at h; exact h
    have hf14 : fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) =
        qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [← pow_succ']
    have hf14n : fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) =
        qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [neg_mul_neg, ← pow_succ', neg_neg, neg_neg]
    calc (rogersG R).expand 2 (by decide) * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) *
          ((rogersGDenom R).expand 2 (by decide) * rogersGDenom R ^ 2)
        = ((rogersG R).expand 2 (by decide) * (rogersGDenom R).expand 2 (by decide)) *
          (fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * rogersGDenom R) * rogersGDenom R := by ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 8) (X ^ 10) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) * rogersGDenom R := by
            rw [hG2_cancel, one_mul, hf14, rogersGDenom]
            calc qPochhammerInf (-X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5)) *
                  (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5))
                = (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf (-X : R⟦X⟧) (X ^ 5)) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 4)) (X ^ 5)) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5)) := by ring
              _ = _ := by rw [hp1, hp4]
      _ = fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * (rogersGDenom R).expand 2 (by decide) *
          (rogersG R ^ 2 * rogersGDenom R ^ 2) := by
            rw [hG_cancel, mul_one, hf14n, hG2, rogersGDenom]; ring
      _ = _ := by ring
  have hdiff := fTheta_diff_identity R
  have hprod0 := psi5_mul_H2_mul_f14 R
  linear_combination fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * hG2_f14 +
    2 * X * hprod0 - rogersG R ^ 2 * hdiff

/-- Andrews–Garvan Group-1 theta identity (a):
`φ(-q⁵) H(q) + 2 q ψ(q¹⁰) G(q⁴) = φ(q) H(-q)`. -/
theorem ag1_a :
    (negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersH R +
      2 * X * (ramanujanPsi R).expand 10 (by decide) * (rogersG R).expand 4 (by decide) =
    ramanujanPhi R * negSubst R (rogersH R) := by
  have h1 := neg_id04_cleared R
  have h2 := id02_cleared R
  have h3 := LN_p237_id03_cleared R
  linear_combination -rogersH R * h1 + negSubst R (rogersH R) * h2 -
    (rogersG R).expand 4 (by decide) * h3

/-- Andrews–Garvan Group-1 theta identity (b):
`f(-q³, -q⁷) G(q) - q ψ(q¹⁰) G(q⁴) = ψ(q²) G(q⁴)`. -/
theorem ag1_b :
    fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersG R -
      X * (ramanujanPsi R).expand 10 (by decide) * (rogersG R).expand 4 (by decide) =
    (ramanujanPsi R).expand 2 (by decide) * (rogersG R).expand 4 (by decide) := by
  suffices hZ : fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) * rogersG ℤ -
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide) =
      (ramanujanPsi ℤ).expand 2 (by decide) * (rogersG ℤ).expand 4 (by decide) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa [map_sub, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand, map_fTheta,
      map_rogersG, map_ramanujanPsi] using h
  have h2 : 2 * (fTheta (-((X : ℤ⟦X⟧) ^ 3)) (-((X : ℤ⟦X⟧) ^ 7)) * rogersG ℤ -
      X * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide)) =
      2 * ((ramanujanPsi ℤ).expand 2 (by decide) * (rogersG ℤ).expand 4 (by decide)) := by
    have hsum := gh_sum_eq_two_psi2 ℤ
    have hdiff := LN_p237_id03_cleared ℤ
    have hf37 := fTheta_neg_three_seven ℤ
    linear_combination 2 * rogersG ℤ * hf37 + (rogersG ℤ).expand 4 (by decide) * hdiff +
      (rogersG ℤ).expand 4 (by decide) * hsum
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Andrews–Garvan Group-1 theta identity (c):
`(φ(-q⁵) - φ(-q)) H(q) = 2 q f(q², q⁸) H(q⁴)`. -/
theorem ag1_c :
    ((negSubst R (ramanujanPhi R)).expand 5 (by decide) - negSubst R (ramanujanPhi R)) *
      rogersH R =
    2 * X * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 8) * (rogersH R).expand 4 (by decide) := by
  have h1 := neg_id04_cleared R
  have h2 := neg_id02_cleared R
  have hHH := eulerProdPow_two_mul_rogersH_mul_negSubst R
  linear_combination 2 * X * (rogersH R).expand 4 (by decide) * hHH - rogersH R * h1 + rogersH R * h2

/-- Andrews–Garvan Group-1 theta identity (d):
`f(-q, -q⁴) H(q)² + f(q, q⁴) H(q²) = 2 ψ(q⁵) G(q²)`. -/
theorem ag1_d :
    fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * rogersH R ^ 2 +
      fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * (rogersH R).expand 2 (by decide) =
    2 * (ramanujanPsi R).expand 5 (by decide) * (rogersG R).expand 2 (by decide) := by
  have hu : IsUnit (fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3)) :=
    isUnit_fTheta R (by simp) (by simp)
  apply hu.mul_right_cancel
  have hH2_f23 : (rogersH R).expand 2 (by decide) * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) =
      fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * rogersH R ^ 2 := by
    have huH : IsUnit ((rogersHDenom R).expand 2 (by decide) * rogersHDenom R ^ 2) :=
      ((isUnit_expand_iff R (by decide)).mpr (isUnit_rogersHDenom R)).mul
        ((isUnit_rogersHDenom R).pow 2)
    apply huH.mul_right_cancel
    have hX5 : ((X : R⟦X⟧) ^ 5).constantCoeff = 0 := by simp
    have hH2_cancel : (rogersH R).expand 2 (by decide) * (rogersHDenom R).expand 2 (by decide) = 1 := by
      rw [← map_mul, rogersH_mul_denom, map_one]
    have hH_cancel : rogersH R ^ 2 * rogersHDenom R ^ 2 = 1 := by
      rw [← mul_pow, rogersH_mul_denom, one_pow]
    have hH2 : (rogersHDenom R).expand 2 (by decide) =
        qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) := by
      unfold rogersHDenom
      rw [map_mul, expand_qPochhammerInf (by decide) hX5, expand_qPochhammerInf (by decide) hX5,
        map_pow, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_mul, ← pow_mul]
    have hp2 : qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 2)) (q := X ^ 5) hX5
      rw [← pow_mul, ← pow_mul] at h; exact h
    have hp3 : qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) =
        qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) := by
      have h := qPochhammerInf_neg_mul (a := ((X : R⟦X⟧) ^ 3)) (q := X ^ 5) hX5
      rw [← pow_mul, ← pow_mul] at h; exact h
    have hf23 : fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) =
        qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [← pow_add]
    have hf23n : fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) =
        qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) *
        qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) := by
      unfold fTheta; rw [neg_mul_neg, ← pow_add, neg_neg, neg_neg]
    calc (rogersH R).expand 2 (by decide) * fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) *
          ((rogersHDenom R).expand 2 (by decide) * rogersHDenom R ^ 2)
        = ((rogersH R).expand 2 (by decide) * (rogersHDenom R).expand 2 (by decide)) *
          (fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * rogersHDenom R) * rogersHDenom R := by ring
      _ = qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 10) * qPochhammerInf ((X : R⟦X⟧) ^ 6) (X ^ 10) *
          qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) * rogersHDenom R := by
            rw [hH2_cancel, one_mul, hf23, rogersHDenom]
            calc qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5)) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5))
                = (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 2)) (X ^ 5)) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5) * qPochhammerInf (-((X : R⟦X⟧) ^ 3)) (X ^ 5)) *
                  qPochhammerInf ((X : R⟦X⟧) ^ 5) (X ^ 5) *
                  (qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5)) := by ring
              _ = _ := by rw [hp2, hp3]
      _ = fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * (rogersHDenom R).expand 2 (by decide) *
          (rogersH R ^ 2 * rogersHDenom R ^ 2) := by
            rw [hH_cancel, mul_one, hf23n, hH2, rogersHDenom]; ring
      _ = _ := by ring
  have hsum := fTheta_sum_identity R
  have hprod1 := psi5_mul_G2_mul_f23 R
  linear_combination fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * hH2_f23 +
    rogersH R ^ 2 * hsum - 2 * hprod1

end AndrewsGarvanTheta

/-! ### Part 3: Statements and Complete Andrews–Garvan (1989) Equivalence Theorems
    for All Ten Mock Theta Conjectures -/

section MockThetaConjectureEquivalences

variable (R : Type*) [CommRing R]

/-- Deferred statement (ref: LN_p019_mtc_01).
Lost Notebook Book p. 19, line 1 (Group 0, Mock Theta Conjecture #1):
`φ₀(-q) = f(q², q³) G(q²) - Φ₅(q)`. -/
def MTC01 : Prop :=
  negSubst R (phi0_5 R) =
    fTheta ((X : R⟦X⟧) ^ 2) ((X : R⟦X⟧) ^ 3) * (rogersG R).expand 2 (by decide) - Phi5 R

/-- Deferred statement (ref: LN_p019_mtc_02).
Lost Notebook Book p. 19, line 2 (Group 1, Mock Theta Conjecture #2):
`-φ₁(-q) = q f(q, q⁴) H(q²) - Ψ₅(q)`. -/
def MTC02 : Prop :=
  -negSubst R (phi1_5 R) =
    X * fTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 4) * (rogersH R).expand 2 (by decide) - Psi5 R

/-- Deferred statement (ref: LN_p019_mtc_03).
Lost Notebook Book p. 19, line 3 (Group 0, Mock Theta Conjecture #3):
`ψ₀(q) = Φ₅(q²) + q f(-q, -q⁹) H(q)`. -/
def MTC03 : Prop :=
  psi0_5 R =
    (Phi5 R).expand 2 (by decide) + X * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 9)) * rogersH R

/-- Deferred statement (ref: LN_p019_mtc_04).
Lost Notebook Book p. 19, line 4 (Group 1, Mock Theta Conjecture #4, division-free):
`q ψ₁(q) = Ψ₅(q²) + q f(-q³, -q⁷) G(q)`. -/
def MTC04 : Prop :=
  X * psi1_5 R =
    (Psi5 R).expand 2 (by decide) +
      X * fTheta (-((X : R⟦X⟧) ^ 3)) (-((X : R⟦X⟧) ^ 7)) * rogersG R

/-- Deferred statement (ref: LN_p019_mtc_05).
Lost Notebook Book p. 19, line 5 (Flagship Group 0, Mock Theta Conjecture #5):
`f₀(q) = φ(-q⁵) G(q) - 2 Φ₅(q²)`. -/
def MTC05 : Prop :=
  f0_5 R = (negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersG R -
    2 * (Phi5 R).expand 2 (by decide)

/-- Deferred statement (ref: LN_p019_mtc_06).
Lost Notebook Book p. 19, line 6 (Flagship Group 1, Mock Theta Conjecture #6, division-free):
`q f₁(q) = q φ(-q⁵) H(q) - 2 Ψ₅(q²)`. -/
def MTC06 : Prop :=
  X * f1_5 R = X * ((negSubst R (ramanujanPhi R)).expand 5 (by decide) * rogersH R) -
    2 * (Psi5 R).expand 2 (by decide)

/-- Deferred statement (ref: LN_p020_mtc_07).
Lost Notebook Book p. 20, bottom 1 (Group 0, Mock Theta Conjecture #7):
`χ₀(q) - 1 = 3 Φ₅(q) + 1 - f(-q², -q³) G(q)²`. -/
def MTC07 : Prop :=
  chi0_5 R - 1 =
    3 * Phi5 R + 1 - fTheta (-((X : R⟦X⟧) ^ 2)) (-((X : R⟦X⟧) ^ 3)) * rogersG R ^ 2

/-- Deferred statement (ref: LN_p020_mtc_08).
Lost Notebook Book p. 20, bottom 2 (Group 1, Mock Theta Conjecture #8):
`q χ₁(q) = 3 Ψ₅(q) + q f(-q, -q⁴) H(q)²`. -/
def MTC08 : Prop :=
  X * chi1_5 R =
    3 * Psi5 R + X * fTheta (-X : R⟦X⟧) (-((X : R⟦X⟧) ^ 4)) * rogersH R ^ 2

/-- Deferred statement (ref: LN_p020_mtc_09).
Lost Notebook Book p. 20, bottom 3 (Group 0, Mock Theta Conjecture #9):
`F₀(q) - 1 = Φ₅(q) - q ψ(q⁵) H(q²)`. -/
def MTC09 : Prop :=
  F0_5 R - 1 =
    Phi5 R - X * (ramanujanPsi R).expand 5 (by decide) * (rogersH R).expand 2 (by decide)

/-- Deferred statement (ref: LN_p020_mtc_10).
Lost Notebook Book p. 20, bottom 4 (Group 1, Mock Theta Conjecture #10):
`q F₁(q) = Ψ₅(q) + q ψ(q⁵) G(q²)`. -/
def MTC10 : Prop :=
  X * F1_5 R =
    Psi5 R + X * (ramanujanPsi R).expand 5 (by decide) * (rogersG R).expand 2 (by decide)

/-! #### Ring-Transfer Lemmas from `ℤ` to Any Commutative Ring `R` -/

lemma mtc01_of_int (h : MTC01 ℤ) : MTC01 R := by
  unfold MTC01 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_phi0_5, map_fTheta, map_rogersG, map_Phi5] using hm

lemma mtc02_of_int (h : MTC02 ℤ) : MTC02 R := by
  unfold MTC02 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_neg, map_mul, map_pow, PowerSeries.map_X, map_expand, map_negSubst,
    map_phi1_5, map_fTheta, map_rogersH, map_Psi5] using hm

lemma mtc03_of_int (h : MTC03 ℤ) : MTC03 R := by
  unfold MTC03 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand,
    map_psi0_5, map_Phi5, map_fTheta, map_rogersH] using hm

lemma mtc04_of_int (h : MTC04 ℤ) : MTC04 R := by
  unfold MTC04 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, map_neg, map_pow, PowerSeries.map_X, map_expand,
    map_psi1_5, map_Psi5, map_fTheta, map_rogersG] using hm

lemma mtc05_of_int (h : MTC05 ℤ) : MTC05 R := by
  unfold MTC05 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_ofNat, map_expand, map_negSubst,
    map_f0_5, map_ramanujanPhi, map_rogersG, map_Phi5] using hm

lemma mtc06_of_int (h : MTC06 ℤ) : MTC06 R := by
  unfold MTC06 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_ofNat, PowerSeries.map_X, map_expand, map_negSubst,
    map_f1_5, map_ramanujanPhi, map_rogersH, map_Psi5] using hm

lemma mtc07_of_int (h : MTC07 ℤ) : MTC07 R := by
  unfold MTC07 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    map_chi0_5, map_Phi5, map_fTheta, map_rogersG] using hm

lemma mtc08_of_int (h : MTC08 ℤ) : MTC08 R := by
  unfold MTC08 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, map_neg, map_pow, map_ofNat, PowerSeries.map_X,
    map_chi1_5, map_Psi5, map_fTheta, map_rogersH] using hm

lemma mtc09_of_int (h : MTC09 ℤ) : MTC09 R := by
  unfold MTC09 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_sub, map_mul, map_one, PowerSeries.map_X, map_expand,
    map_F0_5, map_Phi5, map_ramanujanPsi, map_rogersH] using hm

lemma mtc10_of_int (h : MTC10 ℤ) : MTC10 R := by
  unfold MTC10 at h ⊢
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) h
  simpa [map_add, map_mul, PowerSeries.map_X, map_expand,
    map_F1_5, map_Psi5, map_ramanujanPsi, map_rogersG] using hm

/-! #### Group 0 Andrews–Garvan (1989) Equivalences -/

private lemma expand2_expand2 (f : R⟦X⟧) :
    (f.expand 2 (by decide)).expand 2 (by decide) = f.expand 4 (by decide) :=
  expand_expand_eq R (by decide) (by decide) f

private lemma expand5_expand2 (f : R⟦X⟧) :
    (f.expand 5 (by decide)).expand 2 (by decide) = f.expand 10 (by decide) :=
  expand_expand_eq R (by decide) (by decide) f

/-- Over any commutative ring `R`, `MTC09 R → MTC05 R`. -/
theorem mtc09_imp_mtc05 (h9 : MTC09 R) : MTC05 R := by
  unfold MTC09 at h9
  unfold MTC05
  have h9e := congrArg (PowerSeries.expand 2 (by decide)) h9
  simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h9e
  have hlin := LN_p022_mt5_01 R
  have hag := ag0_a R
  linear_combination hlin - 2 * h9e - hag

/-- Over `ℤ`, `MTC05 ℤ ↔ MTC09 ℤ`. -/
theorem mtc05_iff_mtc09_int : MTC05 ℤ ↔ MTC09 ℤ := by
  refine ⟨fun h5 ↦ ?_, mtc09_imp_mtc05 ℤ⟩
  unfold MTC05 at h5
  unfold MTC09
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
  have h2 : 2 * ((F0_5 ℤ).expand 2 (by decide) - 1) =
      2 * ((Phi5 ℤ).expand 2 (by decide) -
        X ^ 2 * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersH ℤ).expand 4 (by decide)) := by
    have hlin := LN_p022_mt5_01 ℤ
    have hag := ag0_a ℤ
    linear_combination hlin - h5 - hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC03 R ↔ MTC09 R` (no 2-cancellation needed). -/
theorem mtc03_iff_mtc09 : MTC03 R ↔ MTC09 R := by
  constructor
  · intro h3
    unfold MTC03 at h3
    unfold MTC09
    apply expand_injective R (by decide : (2 : ℕ) ≠ 0)
    simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
    have hlin := LN_p131_mt5_05 R
    have hag := ag0_b R
    linear_combination h3 - hlin + X * hag
  · intro h9
    unfold MTC09 at h9
    unfold MTC03
    have h9e := congrArg (PowerSeries.expand 2 (by decide)) h9
    simp only [map_sub, map_mul, map_one, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h9e
    have hlin := LN_p131_mt5_05 R
    have hag := ag0_b R
    linear_combination hlin + h9e - X * hag

/-- Over any commutative ring `R`, `MTC01 R → MTC05 R`. -/
theorem mtc01_imp_mtc05 (h1 : MTC01 R) : MTC05 R := by
  unfold MTC01 at h1
  unfold MTC05
  have h1e := congrArg (PowerSeries.expand 2 (by decide)) h1
  have hab : ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  rw [map_sub, map_mul, expand_fTheta R (by decide : (2 : ℕ) ≠ 0) hab, map_pow, map_pow,
    PowerSeries.expand_X, ← pow_mul, ← pow_mul, expand2_expand2] at h1e
  norm_num only at h1e
  have hlin := LN_p131_mt5_04 R
  have hag := ag0_c R
  linear_combination 2 * h1e - hlin + hag

/-- Over `ℤ`, `MTC05 ℤ ↔ MTC01 ℤ`. -/
theorem mtc05_iff_mtc01_int : MTC05 ℤ ↔ MTC01 ℤ := by
  refine ⟨fun h5 ↦ ?_, mtc01_imp_mtc05 ℤ⟩
  unfold MTC05 at h5
  unfold MTC01
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  have hab : ((X : ℤ⟦X⟧) ^ 2 * (X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
  rw [map_sub, map_mul, expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab, map_pow, map_pow,
    PowerSeries.expand_X, ← pow_mul, ← pow_mul, expand2_expand2]
  norm_num only
  have h2 : 2 * (negSubst ℤ (phi0_5 ℤ)).expand 2 (by decide) =
      2 * (fTheta ((X : ℤ⟦X⟧) ^ 4) ((X : ℤ⟦X⟧) ^ 6) * (rogersG ℤ).expand 4 (by decide) -
        (Phi5 ℤ).expand 2 (by decide)) := by
    have hlin := LN_p131_mt5_04 ℤ
    have hag := ag0_c ℤ
    linear_combination hlin + h5 - hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC01 R ∧ MTC09 R → MTC07 R`. -/
theorem mtc01_and_mtc09_imp_mtc07 (h1 : MTC01 R) (h9 : MTC09 R) : MTC07 R := by
  unfold MTC01 at h1
  unfold MTC09 at h9
  unfold MTC07
  have hlin := LN_p131_mt5_01 R
  have hag := ag0_d R
  linear_combination hlin - h1 + 2 * h9 - hag

/-- Over `ℤ`, `MTC05 ℤ ↔ MTC07 ℤ`. -/
theorem mtc05_iff_mtc07_int : MTC05 ℤ ↔ MTC07 ℤ := by
  constructor
  · intro h5
    exact mtc01_and_mtc09_imp_mtc07 ℤ (mtc05_iff_mtc01_int.mp h5) (mtc05_iff_mtc09_int.mp h5)
  · intro h7
    unfold MTC07 at h7
    unfold MTC05
    have hdiff : negSubst ℤ (phi0_5 ℤ) - 2 * (F0_5 ℤ - 1) =
        fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) * (rogersG ℤ).expand 2 (by decide) -
          3 * Phi5 ℤ + 2 * X * (ramanujanPsi ℤ).expand 5 (by decide) * (rogersH ℤ).expand 2 (by decide) := by
      have hlin := LN_p131_mt5_01 ℤ
      have hag := ag0_d ℤ
      linear_combination hlin - h7 - hag
    have hdiff2 := congrArg (PowerSeries.expand 2 (by decide)) hdiff
    have hab : ((X : ℤ⟦X⟧) ^ 2 * (X : ℤ⟦X⟧) ^ 3).constantCoeff = 0 := by simp
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat,
      expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab,
      map_pow, PowerSeries.expand_X, ← pow_mul, expand5_expand2, expand2_expand2] at hdiff2
    norm_num only at hdiff2
    have h3 : 3 * f0_5 ℤ =
        3 * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersG ℤ -
          2 * (Phi5 ℤ).expand 2 (by decide)) := by
      have hlin1 := LN_p022_mt5_01 ℤ
      have hlin4 := LN_p131_mt5_04 ℤ
      have haga := ag0_a ℤ
      have hagc := ag0_c ℤ
      linear_combination 2 * hlin1 - hlin4 + 2 * hdiff2 - 2 * haga + hagc
    ext d
    have hd := congrArg (PowerSeries.coeff d) h3
    rw [show (3 : ℤ⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    omega

/-- **Andrews–Garvan (1989) Group-0 Equivalence Theorem**:
All five Group-0 Mock Theta Conjectures (`MTC01, MTC03, MTC05, MTC07, MTC09`) are mutually
equivalent over `ℤ`, and `MTC05 ℤ` implies all five over every commutative ring `R`. -/
theorem andrews_garvan_group0_equiv :
    (MTC05 ℤ ↔ MTC01 ℤ) ∧
    (MTC05 ℤ ↔ MTC03 ℤ) ∧
    (MTC05 ℤ ↔ MTC07 ℤ) ∧
    (MTC05 ℤ ↔ MTC09 ℤ) ∧
    (MTC05 ℤ → ∀ (S : Type*) [CommRing S], MTC01 S ∧ MTC03 S ∧ MTC05 S ∧ MTC07 S ∧ MTC09 S) := by
  refine ⟨mtc05_iff_mtc01_int,
    mtc05_iff_mtc09_int.trans (mtc03_iff_mtc09 ℤ).symm,
    mtc05_iff_mtc07_int,
    mtc05_iff_mtc09_int, ?_⟩
  intro h5 S _
  have h1 := mtc05_iff_mtc01_int.mp h5
  have h9 := mtc05_iff_mtc09_int.mp h5
  have h3 := (mtc03_iff_mtc09 ℤ).mpr h9
  have h7 := mtc05_iff_mtc07_int.mp h5
  exact ⟨mtc01_of_int S h1, mtc03_of_int S h3, mtc05_of_int S h5,
    mtc07_of_int S h7, mtc09_of_int S h9⟩

/-! #### Group 1 Andrews–Garvan (1989) Equivalences -/

/-- Over any commutative ring `R`, `MTC10 R → MTC06 R`. -/
theorem mtc10_imp_mtc06 (h10 : MTC10 R) : MTC06 R := by
  unfold MTC10 at h10
  unfold MTC06
  have h10e := congrArg (PowerSeries.expand 2 (by decide)) h10
  simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h10e
  have hlin := LN_p022_mt5_04 R
  have hag := ag1_a R
  linear_combination X * hlin - 2 * h10e - X * hag

/-- Over `ℤ`, `MTC06 ℤ ↔ MTC10 ℤ`. -/
theorem mtc06_iff_mtc10_int : MTC06 ℤ ↔ MTC10 ℤ := by
  refine ⟨fun h6 ↦ ?_, mtc10_imp_mtc06 ℤ⟩
  unfold MTC06 at h6
  unfold MTC10
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
  have h2 : 2 * (X ^ 2 * (F1_5 ℤ).expand 2 (by decide)) =
      2 * ((Psi5 ℤ).expand 2 (by decide) +
        X ^ 2 * (ramanujanPsi ℤ).expand 10 (by decide) * (rogersG ℤ).expand 4 (by decide)) := by
    have hlin := LN_p022_mt5_04 ℤ
    have hag := ag1_a ℤ
    linear_combination X * hlin - h6 - X * hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC04 R ↔ MTC10 R` (no 2-cancellation needed). -/
theorem mtc04_iff_mtc10 : MTC04 R ↔ MTC10 R := by
  constructor
  · intro h4
    unfold MTC04 at h4
    unfold MTC10
    apply expand_injective R (by decide : (2 : ℕ) ≠ 0)
    simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2]
    have hlin := LN_p022_mt5_06 R
    have hag := ag1_b R
    linear_combination h4 - X * hlin + X * hag
  · intro h10
    unfold MTC10 at h10
    unfold MTC04
    have h10e := congrArg (PowerSeries.expand 2 (by decide)) h10
    simp only [map_add, map_mul, PowerSeries.expand_X, expand5_expand2, expand2_expand2] at h10e
    have hlin := LN_p022_mt5_06 R
    have hag := ag1_b R
    linear_combination X * hlin + h10e - X * hag

/-- Over any commutative ring `R`, `MTC02 R → MTC06 R`. -/
theorem mtc02_imp_mtc06 (h2 : MTC02 R) : MTC06 R := by
  unfold MTC02 at h2
  unfold MTC06
  have h2e := congrArg (PowerSeries.expand 2 (by decide)) h2
  have hab : ((X : R⟦X⟧) * (X : R⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  rw [map_neg, map_sub, map_mul, map_mul, expand_fTheta R (by decide : (2 : ℕ) ≠ 0) hab, map_pow,
    PowerSeries.expand_X, ← pow_mul, expand2_expand2] at h2e
  norm_num only at h2e
  have hlin := LN_p022_mt5_05 R
  have hag := ag1_c R
  linear_combination hlin + 2 * h2e - X * hag

/-- Over `ℤ`, `MTC06 ℤ ↔ MTC02 ℤ`. -/
theorem mtc06_iff_mtc02_int : MTC06 ℤ ↔ MTC02 ℤ := by
  refine ⟨fun h6 ↦ ?_, mtc02_imp_mtc06 ℤ⟩
  unfold MTC06 at h6
  unfold MTC02
  apply expand_injective ℤ (by decide : (2 : ℕ) ≠ 0)
  have hab : ((X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
  rw [map_neg, map_sub, map_mul, map_mul, expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab, map_pow,
    PowerSeries.expand_X, ← pow_mul, expand2_expand2]
  norm_num only
  have h2 : 2 * -(negSubst ℤ (phi1_5 ℤ)).expand 2 (by decide) =
      2 * (X ^ 2 * fTheta ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 8) * (rogersH ℤ).expand 4 (by decide) -
        (Psi5 ℤ).expand 2 (by decide)) := by
    have hlin := LN_p022_mt5_05 ℤ
    have hag := ag1_c ℤ
    linear_combination h6 - hlin + X * hag
  ext d
  have hd := congrArg (PowerSeries.coeff d) h2
  rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-- Over any commutative ring `R`, `MTC02 R ∧ MTC10 R → MTC08 R`. -/
theorem mtc02_and_mtc10_imp_mtc08 (h2 : MTC02 R) (h10 : MTC10 R) : MTC08 R := by
  unfold MTC02 at h2
  unfold MTC10 at h10
  unfold MTC08
  have hlin := LN_p025_mt5_01 R
  have hag := ag1_d R
  linear_combination hlin - h2 + 2 * h10 - X * hag

/-- Over `ℤ`, `MTC06 ℤ ↔ MTC08 ℤ`. -/
theorem mtc06_iff_mtc08_int : MTC06 ℤ ↔ MTC08 ℤ := by
  constructor
  · intro h6
    exact mtc02_and_mtc10_imp_mtc08 ℤ (mtc06_iff_mtc02_int.mp h6) (mtc06_iff_mtc10_int.mp h6)
  · intro h8
    unfold MTC08 at h8
    unfold MTC06
    have hdiff : -negSubst ℤ (phi1_5 ℤ) - 2 * (X * F1_5 ℤ) =
        X * fTheta (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 4) * (rogersH ℤ).expand 2 (by decide) -
          3 * Psi5 ℤ - 2 * X * (ramanujanPsi ℤ).expand 5 (by decide) * (rogersG ℤ).expand 2 (by decide) := by
      have hlin := LN_p025_mt5_01 ℤ
      have hag := ag1_d ℤ
      linear_combination hlin - h8 - X * hag
    have hdiff2 := congrArg (PowerSeries.expand 2 (by decide)) hdiff
    have hab : ((X : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ 4).constantCoeff = 0 := by simp
    simp only [map_sub, map_neg, map_mul, map_ofNat,
      expand_fTheta ℤ (by decide : (2 : ℕ) ≠ 0) hab,
      map_pow, PowerSeries.expand_X, ← pow_mul, expand5_expand2, expand2_expand2] at hdiff2
    norm_num only at hdiff2
    have h3 : 3 * (X * f1_5 ℤ) =
        3 * (X * ((negSubst ℤ (ramanujanPhi ℤ)).expand 5 (by decide) * rogersH ℤ) -
          2 * (Psi5 ℤ).expand 2 (by decide)) := by
      have hlin4 := LN_p022_mt5_04 ℤ
      have hlin5 := LN_p022_mt5_05 ℤ
      have haga := ag1_a ℤ
      have hagc := ag1_c ℤ
      linear_combination 2 * X * hlin4 + hlin5 + 2 * hdiff2 - 2 * X * haga - X * hagc
    ext d
    have hd := congrArg (PowerSeries.coeff d) h3
    rw [show (3 : ℤ⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
    omega

/-- **Andrews–Garvan (1989) Group-1 Equivalence Theorem**:
All five Group-1 Mock Theta Conjectures (`MTC02, MTC04, MTC06, MTC08, MTC10`) are mutually
equivalent over `ℤ`, and `MTC06 ℤ` implies all five over every commutative ring `R`. -/
theorem andrews_garvan_group1_equiv :
    (MTC06 ℤ ↔ MTC02 ℤ) ∧
    (MTC06 ℤ ↔ MTC04 ℤ) ∧
    (MTC06 ℤ ↔ MTC08 ℤ) ∧
    (MTC06 ℤ ↔ MTC10 ℤ) ∧
    (MTC06 ℤ → ∀ (S : Type*) [CommRing S], MTC02 S ∧ MTC04 S ∧ MTC06 S ∧ MTC08 S ∧ MTC10 S) := by
  refine ⟨mtc06_iff_mtc02_int,
    mtc06_iff_mtc10_int.trans (mtc04_iff_mtc10 ℤ).symm,
    mtc06_iff_mtc08_int,
    mtc06_iff_mtc10_int, ?_⟩
  intro h6 S _
  have h2 := mtc06_iff_mtc02_int.mp h6
  have h10 := mtc06_iff_mtc10_int.mp h6
  have h4 := (mtc04_iff_mtc10 ℤ).mpr h10
  have h8 := mtc06_iff_mtc08_int.mp h6
  exact ⟨mtc02_of_int S h2, mtc04_of_int S h4, mtc06_of_int S h6,
    mtc08_of_int S h8, mtc10_of_int S h10⟩

end MockThetaConjectureEquivalences

end LostNotebook.MockTheta.FifthOrderConjectures
