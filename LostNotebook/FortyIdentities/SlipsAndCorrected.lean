/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core

/-!
# Formal Disproofs of Manuscript Slips and Corrected Forms in the Forty Identities

This module formally **disproves** all three genuine manuscript slips in Watson's handwritten
copy of Ramanujan's *Forty Identities for the Rogers-Ramanujan Functions* (Book p. 237),
computing the exact first nonzero discrepancy coefficient in `R⟦X⟧` via `PowerSeries.coeff`:

1. **`LN_p237_id08`** (Berndt et al. Entry 3.26, Book p. 237 line 7):
   Watson's copy omits the minus sign `-` between the two fractions on the RHS.
   * With `+`, `LHS - RHS` vanishes at degrees `0, 1, 2` and has exact discrepancy
     `(LHS - RHS).coeff 3 = -4 ≠ 0`.
   * Under juxtaposition (`*`), `LHS - RHS` fails at degree `0` (`1 ≠ 0`).

2. **`LN_p237_id14`** (Berndt et al. Entry 3.30, Book p. 237 line 16):
   Watson's copy contains two independent copying typos: `G(x¹⁹) G(x⁴)` for `G(x¹⁹) H(x⁴)`
   in the numerator and `χ(-x⁴)` for `χ(-x²)` on the RHS.
   * The manuscript form vanishes at degrees `0, 1` and fails at degree `2` with exact
     discrepancy `(LHS - RHS).coeff 2 = -1 ≠ 0`.
   * Fixing only `χ(-x⁴) ↦ χ(-x²)` still vanishes through degree `3` and fails at degree `4`
     with exact discrepancy `+1 ≠ 0`, proving both corrections are independently necessary.

3. **`LN_p237_id18`** (Berndt et al. Entry 3.34 / Bressoud, Book p. 237 lines 20–21):
   Watson's copy writes `H(-x¹⁹)` instead of `H(x¹⁹)` in the second bracket on the LHS.
   Both sides agree identically through `q⁶⁰` (`∀ k < 61, (LHS - RHS).coeff k = 0`), and the
   very first discrepancy occurs at **`q⁶¹`** with exact coefficient
   `(LHS - RHS).coeff 61 = 2 ≠ 0`.
   We prove both the exact structural difference `LHS_slip - LHS_corrected` (which has order 61
   and leading coefficient `2`) and the unconditional disproof `(LHS_slip - RHS).coeff 61 = 2`
   and `∀ k < 61, (LHS_slip - RHS).coeff k = 0` using pure kernel-verified arithmetic
   (zero `native_decide`, zero `sorry`, zero custom axioms).
-/

@[expose] public section

open Finset Function PowerSeries

namespace LostNotebook.FortyIdentities

/-! ### Notation Helpers for Scaled and Negated Functions -/

section Helpers

variable (R : Type*) [CommRing R]

/-- `G(q^k)` as a formal power series in `R⟦X⟧`. -/
noncomputable abbrev rogersGExp (k : ℕ) (hk : k ≠ 0 := by decide) : R⟦X⟧ :=
  (rogersG R).expand k hk

/-- `H(q^k)` as a formal power series in `R⟦X⟧`. -/
noncomputable abbrev rogersHExp (k : ℕ) (hk : k ≠ 0 := by decide) : R⟦X⟧ :=
  (rogersH R).expand k hk

/-- `G(-q^k)` as a formal power series in `R⟦X⟧`. -/
noncomputable abbrev rogersGNegExp (k : ℕ) (hk : k ≠ 0 := by decide) : R⟦X⟧ :=
  (negSubst R (rogersG R)).expand k hk

/-- `H(-q^k)` as a formal power series in `R⟦X⟧`. -/
noncomputable abbrev rogersHNegExp (k : ℕ) (hk : k ≠ 0 := by decide) : R⟦X⟧ :=
  (negSubst R (rogersH R)).expand k hk

/-- `χ(q^k)` as a formal power series in `R⟦X⟧`. -/
noncomputable abbrev chiExp (k : ℕ) (hk : k ≠ 0 := by decide) : R⟦X⟧ :=
  (ramanujanChi R).expand k hk

/-- `χ(-q^k)` as a formal power series in `R⟦X⟧`. -/
noncomputable abbrev chiNegExp (k : ℕ) (hk : k ≠ 0 := by decide) : R⟦X⟧ :=
  (negSubst R (ramanujanChi R)).expand k hk

@[simp]
lemma constantCoeff_negSubst (f : R⟦X⟧) :
    (negSubst R f).constantCoeff = f.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negSubst, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
lemma constantCoeff_rogersGExp {k : ℕ} (hk : k ≠ 0) :
    (rogersGExp R k hk).constantCoeff = 1 := by
  simp [rogersGExp]

@[simp]
lemma constantCoeff_rogersHExp {k : ℕ} (hk : k ≠ 0) :
    (rogersHExp R k hk).constantCoeff = 1 := by
  simp [rogersHExp]

@[simp]
lemma constantCoeff_rogersGNegExp {k : ℕ} (hk : k ≠ 0) :
    (rogersGNegExp R k hk).constantCoeff = 1 := by
  simp [rogersGNegExp]

@[simp]
lemma constantCoeff_rogersHNegExp {k : ℕ} (hk : k ≠ 0) :
    (rogersHNegExp R k hk).constantCoeff = 1 := by
  simp [rogersHNegExp]

@[simp]
lemma constantCoeff_chiExp {k : ℕ} (hk : k ≠ 0) :
    (chiExp R k hk).constantCoeff = 1 := by
  simp [chiExp]

@[simp]
lemma constantCoeff_chiNegExp {k : ℕ} (hk : k ≠ 0) :
    (chiNegExp R k hk).constantCoeff = 1 := by
  simp [chiNegExp]

lemma map_negSubst {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (negSubst R f) = negSubst S (PowerSeries.map φ f) := by
  ext n
  simp [coeff_negSubst]

lemma map_expand {S : Type*} [CommRing S] (φ : R →+* S) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (f.expand k hk) = (PowerSeries.map φ f).expand k hk := by
  ext n
  by_cases hdiv : k ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp [PowerSeries.coeff_expand_mul]
  · simp [PowerSeries.coeff_expand_of_not_dvd k hk _ hdiv]

lemma map_invOfUnit_one {S : Type*} [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hf : f.constantCoeff = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
  have hcm : (PowerSeries.map φ f).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hf, map_one]
  have h1 : PowerSeries.map φ (PowerSeries.invOfUnit f 1) * PowerSeries.map φ f = 1 := by
    rw [← map_mul, PowerSeries.invOfUnit_mul f 1 (by simpa using hf), map_one]
  have h2 : PowerSeries.invOfUnit (PowerSeries.map φ f) 1 * PowerSeries.map φ f = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simpa using hcm)
  have hu : IsUnit (PowerSeries.map φ f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hcm]
    exact isUnit_one
  exact hu.mul_right_cancel (h1.trans h2.symm)

/-- Euler's product equals `jtpPowSeries R 3 1` (pentagonal series via 3-fold multisection). -/
theorem eulerProd_eq_jtpPowSeries_three_one :
    eulerProd R = jtpPowSeries R 3 1 := by
  have h3 := qPochhammerInf_multisection (a := (X : R⟦X⟧)) (q := X)
    PowerSeries.constantCoeff_X (m := 3) (by decide)
  have hjtp := jacobi_triple_product_pow R (k := 3) (r := 1) (by decide) (by decide)
  rw [show 3 - 1 = 2 by decide, pow_one] at hjtp
  rw [show eulerProd R = qPochhammerInf (X : R⟦X⟧) X from rfl, h3]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, mul_one, pow_one]
  have h2 : (X : R⟦X⟧) * X = X ^ 2 := (sq _).symm
  have h3' : (X : R⟦X⟧) * X ^ 2 = X ^ 3 := by rw [← pow_succ']
  rw [h2, h3']
  rw [← hjtp, eulerProdPow]
  ring

end Helpers

/-! ### Kernel-Verified Truncated `ℤ⟦X⟧` Arithmetic (Zero `native_decide`) -/

section TruncatedArithmetic

/-- `MatchesUpTo N f L` asserts that `f.coeff k = L.getD k 0` for all `k ≤ N`. -/
def MatchesUpTo (N : ℕ) (f : ℤ⟦X⟧) (L : List ℤ) : Prop :=
  ∀ k ≤ N, f.coeff k = L.getD k 0

/-- Tail-recursive dot product of two integer lists (stops at the shorter list). -/
def dotAux : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => dotAux as bs (acc + a * b)
  | _, _, acc => acc

/-- Tail-recursive incremental Cauchy product loop. -/
def listMulAux (L₁ : List ℤ) : ℕ → List ℤ → List ℤ → List ℤ → List ℤ
  | 0, _, _, acc => acc.reverse
  | k + 1, L₂, revL2, acc =>
    let b := L₂.headD 0
    let revL2' := b :: revL2
    listMulAux L₁ k L₂.tail revL2' (dotAux L₁ revL2' 0 :: acc)

/-- Fast tail-recursive truncated Cauchy product of two coefficient lists up to degree `N`. -/
def listMul (N : ℕ) (L₁ L₂ : List ℤ) : List ℤ :=
  listMulAux L₁ (N + 1) L₂ [] []

/-- Sparse Cauchy product: `L` multiplied by a list of `(degree, coeff)` pairs, up to degree `N`. -/
def listMulSparse (N : ℕ) (L : List ℤ) (sp : List (ℕ × ℤ)) : List ℤ :=
  (List.range (N + 1)).map fun n ↦
    (sp.map fun p ↦ if p.1 ≤ n then p.2 * L.getD (n - p.1) 0 else 0).sum

/-- Truncated addition of two coefficient lists up to degree `N`. -/
def listAdd (N : ℕ) (L₁ L₂ : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ L₁.getD n 0 + L₂.getD n 0

/-- Truncated subtraction of two coefficient lists up to degree `N`. -/
def listSub (N : ℕ) (L₁ L₂ : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ L₁.getD n 0 - L₂.getD n 0

/-- Truncated alternating sign substitution `q ↦ -q` up to degree `N`. -/
def listNegSubst (N : ℕ) (L : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ if n % 2 = 0 then L.getD n 0 else -L.getD n 0

/-- Truncated expansion `q ↦ q^m` up to degree `N`. -/
def listExpand (N m : ℕ) (L : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ if m ∣ n then L.getD (n / m) 0 else 0

/-- Truncated shift `X^c * f` up to degree `N`. -/
def listShift (N c : ℕ) (L : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ if c ≤ n then L.getD (n - c) 0 else 0

/-- Truncated scalar multiplication up to degree `N`. -/
def listSmul (N : ℕ) (a : ℤ) (L : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ a * L.getD n 0

/-- Truncated list for `1 : ℤ⟦X⟧` up to degree `N`. -/
def listOne (N : ℕ) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ if n = 0 then 1 else 0

/-- Truncated list for a sparse polynomial `∑ (d, c) ∈ sp, c * X^d` up to degree `N`. -/
def listOfSparse (N : ℕ) (sp : List (ℕ × ℤ)) : List ℤ :=
  (List.range (N + 1)).map fun n ↦ (sp.map fun p ↦ if p.1 = n then p.2 else 0).sum

/-- Computable bounded `jtpPowSeries` coefficient list up to degree `N` summing over `m ∈ [-M, M]`. -/
def listJtpPow (k r N M : ℕ) : List ℤ :=
  (List.range (N + 1)).map fun d ↦
    ((List.range (2 * M + 1)).map fun (i : ℕ) ↦
      let m : ℤ := (i : ℤ) - (M : ℤ)
      if jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0).sum

private lemma getD_map_range {N k : ℕ} (hk : k ≤ N) (g : ℕ → ℤ) :
    ((List.range (N + 1)).map g).getD k 0 = g k := by
  have hlt : k < ((List.range (N + 1)).map g).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]

private lemma list_sum_range_eq_finset_sum (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

lemma MatchesUpTo.mono {N M : ℕ} (hMN : M ≤ N) {f : ℤ⟦X⟧} {L : List ℤ}
    (h : MatchesUpTo N f L) : MatchesUpTo M f L :=
  fun k hk ↦ h k (hk.trans hMN)

lemma MatchesUpTo.of_eq {N : ℕ} {f : ℤ⟦X⟧} {L₁ L₂ : List ℤ}
    (h : MatchesUpTo N f L₁) (heq : L₁ = L₂) :
    MatchesUpTo N f L₂ :=
  heq ▸ h

lemma MatchesUpTo.of_take_eq {N : ℕ} {f : ℤ⟦X⟧} {L₁ L₂ : List ℤ}
    (h : MatchesUpTo N f L₁)
    (heq : (List.range (N + 1)).map (fun k ↦ L₁.getD k 0) =
      (List.range (N + 1)).map (fun k ↦ L₂.getD k 0)) :
    MatchesUpTo N f L₂ := by
  intro k hk
  have hk' := congrArg (fun L : List ℤ ↦ L.getD k 0) heq
  rw [getD_map_range hk, getD_map_range hk] at hk'
  exact (h k hk).trans hk'

lemma MatchesUpTo.add {N : ℕ} {f g : ℤ⟦X⟧} {L₁ L₂ : List ℤ}
    (hf : MatchesUpTo N f L₁) (hg : MatchesUpTo N g L₂) :
    MatchesUpTo N (f + g) (listAdd N L₁ L₂) := by
  intro k hk
  rw [map_add, hf k hk, hg k hk, listAdd, getD_map_range hk]

lemma MatchesUpTo.sub {N : ℕ} {f g : ℤ⟦X⟧} {L₁ L₂ : List ℤ}
    (hf : MatchesUpTo N f L₁) (hg : MatchesUpTo N g L₂) :
    MatchesUpTo N (f - g) (listSub N L₁ L₂) := by
  intro k hk
  rw [map_sub, hf k hk, hg k hk, listSub, getD_map_range hk]

lemma MatchesUpTo.smul {N : ℕ} {a : ℤ} {f : ℤ⟦X⟧} {L : List ℤ}
    (hf : MatchesUpTo N f L) :
    MatchesUpTo N (a • f) (listSmul N a L) := by
  intro k hk
  rw [map_smul, zsmul_eq_mul, Int.cast_id, hf k hk, listSmul, getD_map_range hk]

lemma MatchesUpTo.negSubst {N : ℕ} {f : ℤ⟦X⟧} {L : List ℤ}
    (hf : MatchesUpTo N f L) :
    MatchesUpTo N (LostNotebook.negSubst ℤ f) (listNegSubst N L) := by
  intro k hk
  rw [coeff_negSubst, hf k hk, listNegSubst, getD_map_range hk]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    rw [ite_eq_left hmod, show m + m = 2 * m by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hmod, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

lemma MatchesUpTo.expand {N m : ℕ} (hm : m ≠ 0) {f : ℤ⟦X⟧} {L : List ℤ}
    (hf : MatchesUpTo (N / m) f L) :
    MatchesUpTo N (f.expand m hm) (listExpand N m L) := by
  intro k hk
  rw [listExpand, getD_map_range hk]
  by_cases hdiv : m ∣ k
  · obtain ⟨r, rfl⟩ := hdiv
    have hr : r ≤ N / m :=
      (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)).mpr (by rw [mul_comm]; exact hk)
    rw [ite_eq_left ⟨r, rfl⟩, PowerSeries.coeff_expand_mul,
      Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hm), hf r hr]
  · rw [ite_eq_right hdiv, PowerSeries.coeff_expand_of_not_dvd m hm f hdiv]

lemma MatchesUpTo.X_pow_mul {N c : ℕ} {f : ℤ⟦X⟧} {L : List ℤ}
    (hf : MatchesUpTo N f L) :
    MatchesUpTo N (X ^ c * f) (listShift N c L) := by
  intro k hk
  rw [PowerSeries.coeff_X_pow_mul', listShift, getD_map_range hk]
  split_ifs with hck
  · exact hf (k - c) (by omega)
  · rfl

private lemma dotAux_eq (L₁ L₂ : List ℤ) (acc : ℤ) :
    dotAux L₁ L₂ acc = acc + ∑ i ∈ Finset.range L₂.length, L₁.getD i 0 * L₂.getD i 0 := by
  induction L₂ generalizing L₁ acc with
  | nil => simp [dotAux]
  | cons b bs ih =>
    cases L₁ with
    | nil =>
      simp only [dotAux, List.length_cons, Finset.sum_range_succ']
      simp
    | cons a as =>
      rw [dotAux, ih as (acc + a * b), List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

private lemma headD_eq_getD_zero (L : List ℤ) :
    L.headD 0 = L.getD 0 0 := by
  cases L <;> simp

private lemma listMulAux_eq (L₁ : List ℤ) (m : ℕ) (L₂ revL2 acc : List ℤ) :
    listMulAux L₁ m L₂ revL2 acc =
      acc.reverse ++ (List.range m).map fun j ↦
        dotAux L₁ ((List.range (j + 1)).reverse.map (fun t ↦ L₂.getD t 0) ++ revL2) 0 := by
  induction m generalizing L₂ revL2 acc with
  | zero => simp [listMulAux]
  | succ m ih =>
    rw [listMulAux, ih L₂.tail (L₂.headD 0 :: revL2) (dotAux L₁ (L₂.headD 0 :: revL2) 0 :: acc)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    congr 1
    · rw [headD_eq_getD_zero]; simp
    · refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_def]
      congr 1
      rw [List.range_succ_eq_map (n := j + 1), List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append, ← List.map_reverse, List.map_map,
        headD_eq_getD_zero]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      simp

private lemma getD_listMul {N n : ℕ} (hn : n ≤ N) (L₁ L₂ : List ℤ) :
    (listMul N L₁ L₂).getD n 0 =
      ∑ i ∈ Finset.range (n + 1), L₁.getD i 0 * L₂.getD (n - i) 0 := by
  rw [listMul, listMulAux_eq L₁ (N + 1) L₂ [] [], List.reverse_nil,
    List.nil_append, getD_map_range hn, List.append_nil, dotAux_eq, zero_add]
  have hlen : ((List.range (n + 1)).reverse.map fun t ↦ L₂.getD t 0).length = n + 1 := by simp
  rw [hlen]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n + 1 := Finset.mem_range.mp hi
  have hlt : i < ((List.range (n + 1)).reverse.map fun t ↦ L₂.getD t 0).length := by simpa using hi_lt
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_reverse, List.getElem_range]
  simp

lemma MatchesUpTo.mul {N : ℕ} {f g : ℤ⟦X⟧} {L₁ L₂ : List ℤ}
    (hf : MatchesUpTo N f L₁) (hg : MatchesUpTo N g L₂) :
    MatchesUpTo N (f * g) (listMul N L₁ L₂) := by
  intro n hn
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * g.coeff j),
    getD_listMul hn]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (hi_le.trans hn), hg (n - i) (by omega)]

lemma MatchesUpTo.mul_sparse {N : ℕ} {f g : ℤ⟦X⟧} {L : List ℤ} {sp : List (ℕ × ℤ)}
    (hf : MatchesUpTo N f L) (hg : MatchesUpTo N g (listOfSparse N sp)) :
    MatchesUpTo N (f * g) (listMulSparse N L sp) := by
  intro n hn
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * g.coeff j),
    listMulSparse, getD_map_range hn]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      f.coeff i * g.coeff (n - i) =
        (sp.map fun p ↦ if p.1 = n - i then p.2 * L.getD i 0 else 0).sum := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hf i (hi_le.trans hn), hg (n - i) (by omega), listOfSparse, getD_map_range (by omega)]
    clear hi hi_le hf hg
    induction sp with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  clear hterm hf hg
  induction sp with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    by_cases hpn : p.1 ≤ n
    · rw [ite_eq_left hpn, Finset.sum_eq_single (n - p.1)]
      · rw [ite_eq_left (by omega)]
      · intro i hi hne
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ite_eq_right (by omega)]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hpn]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ite_eq_right (by omega)]

private lemma coeff_eq_zero_of_unit_mul_eq_zero {u h : ℤ⟦X⟧} (hu : u.constantCoeff = 1)
    {N : ℕ} (hzero : ∀ k ≤ N, (u * h).coeff k = 0) : ∀ k ≤ N, h.coeff k = 0 := by
  have hinv : PowerSeries.invOfUnit u 1 * u = 1 :=
    PowerSeries.invOfUnit_mul u 1 (by simpa using hu)
  have hh : h = PowerSeries.invOfUnit u 1 * (u * h) := by
    rw [← mul_assoc, hinv, one_mul]
  intro k hk
  rw [hh, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hk2 : kl.2 ≤ N :=
    (HasAntidiagonal.mem_antidiagonal.mp hkl ▸ Nat.le_add_left kl.2 kl.1).trans hk
  rw [hzero kl.2 hk2, mul_zero]

/-- Witness-based verification for `invOfUnit f 1` when `f.constantCoeff = 1`. -/
lemma MatchesUpTo.invOfUnit_of_mul_one {N : ℕ} {f : ℤ⟦X⟧} {Lf Lg : List ℤ}
    (hf1 : f.constantCoeff = 1) (hf : MatchesUpTo N f Lf)
    (hmul : listMul N Lf Lg = listOne N) :
    MatchesUpTo N (PowerSeries.invOfUnit f 1) Lg := by
  let P : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ Lg.getD k 0
  have hP : MatchesUpTo N P Lg := fun k _ ↦ PowerSeries.coeff_mk k _
  have hprod : MatchesUpTo N (f * P) (listMul N Lf Lg) := hf.mul hP
  have hdiff : ∀ k ≤ N, (f * (P - PowerSeries.invOfUnit f 1)).coeff k = 0 := by
    intro k hk
    rw [mul_sub, PowerSeries.mul_invOfUnit f 1 (by simpa using hf1), map_sub, hprod k hk,
      hmul, listOne, getD_map_range hk, PowerSeries.coeff_one]
    split_ifs <;> simp
  have hzero := coeff_eq_zero_of_unit_mul_eq_zero hf1 hdiff
  intro k hk
  have hk0 := hzero k hk
  rw [map_sub, sub_eq_zero] at hk0
  exact hk0.symm.trans (hP k hk)

/-- Witness-based verification for `h` satisfying `h * u = rhs` with `u.constantCoeff = 1`
using sparse multiplication by `u`. -/
lemma MatchesUpTo.of_mul_sparse {N : ℕ} {h u rhs : ℤ⟦X⟧} {Lh Lrhs : List ℤ} {spu : List (ℕ × ℤ)}
    (hu1 : u.constantCoeff = 1)
    (hu : MatchesUpTo N u (listOfSparse N spu))
    (hrhs : MatchesUpTo N rhs Lrhs)
    (heq : h * u = rhs)
    (hcheck : listMulSparse N Lh spu = Lrhs) :
    MatchesUpTo N h Lh := by
  let P : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ Lh.getD k 0
  have hP : MatchesUpTo N P Lh := fun k _ ↦ PowerSeries.coeff_mk k _
  have hPu : MatchesUpTo N (P * u) (listMulSparse N Lh spu) := hP.mul_sparse hu
  have hdiff : ∀ k ≤ N, (u * (P - h)).coeff k = 0 := by
    intro k hk
    rw [mul_sub, mul_comm u P, mul_comm u h, heq, map_sub, hPu k hk, hcheck, hrhs k hk, sub_self]
  have hzero := coeff_eq_zero_of_unit_mul_eq_zero hu1 hdiff
  intro k hk
  have hk0 := hzero k hk
  rw [map_sub, sub_eq_zero] at hk0
  exact hk0.symm.trans (hP k hk)

/-- Exact bounded evaluation of `jtpPowSeries ℤ k r` up to degree `N` using `listJtpPow`. -/
lemma matchesUpTo_jtpPowSeries {k r N M : ℕ} (hr0 : 0 < r) (hrk : r < k)
    (hbound : ∀ m : ℤ, M < m.natAbs → N < jtpPowExp k r m) :
    MatchesUpTo N (jtpPowSeries ℤ k r) (listJtpPow k r N M) := by
  intro d hd
  rw [listJtpPow, getD_map_range hd]
  simp only [jtpPowSeries, PowerSeries.coeff_mk, Int.cast_id]
  set B := max (d + 1) M
  have h1 : (∑ m ∈ Finset.Icc (-(d + 1 : ℤ)) (d + 1 : ℤ),
        if jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0) =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        if jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hnot ↦ ?_
    rw [Finset.mem_Icc] at hnot
    have hgt : d + 1 < m.natAbs := by omega
    have := jtpPowExp_gt_of_natAbs_gt hr0 hrk hgt
    rw [ite_eq_right (by omega)]
  have h2 : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0) =
      ∑ m ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        if jtpPowExp k r m = d then (m.negOnePow : ℤ) else 0 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hnot ↦ ?_
    rw [Finset.mem_Icc] at hnot
    have hgt : M < m.natAbs := by omega
    have := hbound m hgt
    rw [ite_eq_right (by omega)]
  rw [h1, ← h2, list_sum_range_eq_finset_sum]
  let f : ℕ ↪ ℤ := ⟨fun i ↦ (i : ℤ) - (M : ℤ), fun a b h ↦ by dsimp at h; omega⟩
  have hmap : (Finset.range (2 * M + 1)).map f = Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      change -(M : ℤ) ≤ (i : ℤ) - (M : ℤ) ∧ (i : ℤ) - (M : ℤ) ≤ (M : ℤ)
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨(x + M).toNat, by omega, ?_⟩
      change (((x + M).toNat : ℕ) : ℤ) - (M : ℤ) = x
      omega
  rw [← hmap, Finset.sum_map]
  rfl

/-- Helper to bound `jtpPowExp k r m` from below for `M < m.natAbs`. -/
private lemma jtpPowExp_gt_of_sq_bound {k r N M : ℕ} (hr0 : 0 < r) (hrk : r < k)
    (h1 : 2 * N < (M + 1) * (k * (M + 1) + k - 2 * r))
    (h2 : 2 * N < (M + 1) * (k * (M + 1) - k + 2 * r)) :
    ∀ m : ℤ, M < m.natAbs → N < jtpPowExp k r m := by
  intro m hm
  have hcast := jtpPowExp_cast hr0 hrk m
  have h2t := two_mul_triInt m
  have hmul : (2 : ℤ) * (jtpPowExp k r m : ℤ) =
      m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by
    calc (2 : ℤ) * (jtpPowExp k r m : ℤ)
        = (k : ℤ) * ((2 : ℤ) * (triInt m : ℤ)) - 2 * (r : ℤ) * m := by linarith
      _ = (k : ℤ) * (m * (m + 1)) - 2 * (r : ℤ) * m := by rw [h2t]
      _ = m * ((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by ring
  rcases le_or_gt 0 m with h0 | h0
  · have hmge : (M + 1 : ℤ) ≤ m := by omega
    have hfac : ((k * (M + 1) + k - 2 * r : ℕ) : ℤ) ≤ (k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ) := by
      have hle : 2 * r ≤ k * (M + 1) + k := by nlinarith
      push_cast [hle]
      nlinarith
    have h1' : (2 * N : ℤ) < ((M + 1 : ℕ) : ℤ) * ((k * (M + 1) + k - 2 * r : ℕ) : ℤ) := by
      exact_mod_cast h1
    have : (2 * N : ℤ) < (2 : ℤ) * (jtpPowExp k r m : ℤ) := by nlinarith
    omega
  · have hmle : m ≤ -(M + 1 : ℤ) := by omega
    have hpos : (M + 1 : ℤ) ≤ -m := by omega
    have hfac : ((k * (M + 1) - k + 2 * r : ℕ) : ℤ) ≤ -((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ)) := by
      have hle : k ≤ k * (M + 1) := by nlinarith
      push_cast [hle]
      nlinarith
    have h2' : (2 * N : ℤ) < ((M + 1 : ℕ) : ℤ) * ((k * (M + 1) - k + 2 * r : ℕ) : ℤ) := by
      exact_mod_cast h2
    have hmul' : (2 : ℤ) * (jtpPowExp k r m : ℤ) =
        (-m) * (-((k : ℤ) * m + (k : ℤ) - 2 * (r : ℤ))) := by linarith
    have hpos' : ((M + 1 : ℕ) : ℤ) ≤ -m := by push_cast; exact hpos
    have : (2 * N : ℤ) < (2 : ℤ) * (jtpPowExp k r m : ℤ) := by nlinarith
    omega

/-! ### Exact Truncations of `eulerProd`, `rogersG`, `rogersH`, and `ramanujanChi` -/

/-- Sparse expansion of `eulerProd ℤ` up to degree `61` (pentagonal numbers `≤ 61`). -/
def eulerSparse61 : List (ℕ × ℤ) :=
  [(0, 1), (1, -1), (2, -1), (5, 1), (7, 1), (12, -1), (15, -1),
   (22, 1), (26, 1), (35, -1), (40, -1), (51, 1), (57, 1)]

/-- Exact first 62 coefficients (degrees `0..61`) of `rogersG ℤ`. -/
def rogersGList61 : List ℤ :=
  [1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 9, 10, 12, 14, 17, 19, 23, 26,
   31, 35, 41, 46, 54, 61, 70, 79, 91, 102, 117, 131, 149, 167, 189, 211, 239, 266, 299, 333,
   374, 415, 465, 515, 575, 637, 709, 783, 871, 961, 1065, 1174, 1299, 1429, 1579, 1735, 1913,
   2100, 2311, 2533, 2785, 3049]

/-- Exact first 62 coefficients (degrees `0..61`) of `rogersH ℤ`. -/
def rogersHList61 : List ℤ :=
  [1, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 11, 12, 15, 16,
   20, 22, 26, 29, 35, 38, 45, 50, 58, 64, 75, 82, 95, 105, 120, 133, 152, 167, 190, 210,
   237, 261, 295, 324, 364, 401, 448, 493, 551, 604, 673, 739, 820, 899, 997, 1091, 1207, 1321,
   1457, 1593, 1756, 1916]

lemma matchesUpTo_eulerProd_61 :
    MatchesUpTo 61 (eulerProd ℤ) (listOfSparse 61 eulerSparse61) := by
  rw [eulerProd_eq_jtpPowSeries_three_one]
  refine (matchesUpTo_jtpPowSeries (k := 3) (r := 1) (N := 61) (M := 7) (by decide) (by decide)
    (jtpPowExp_gt_of_sq_bound (by decide) (by decide) (by decide) (by decide))).of_eq ?_
  decide

lemma matchesUpTo_rogersG_61 :
    MatchesUpTo 61 (rogersG ℤ) rogersGList61 := by
  have hjtp52 : MatchesUpTo 61 (jtpPowSeries ℤ 5 2) (listJtpPow 5 2 61 5) :=
    matchesUpTo_jtpPowSeries (k := 5) (r := 2) (N := 61) (M := 5) (by decide) (by decide)
      (jtpPowExp_gt_of_sq_bound (by decide) (by decide) (by decide) (by decide))
  refine MatchesUpTo.of_mul_sparse (constantCoeff_eulerProd ℤ) matchesUpTo_eulerProd_61 hjtp52
    (rogersG_mul_eulerProd_eq_theta ℤ) ?_
  decide

lemma matchesUpTo_rogersH_61 :
    MatchesUpTo 61 (rogersH ℤ) rogersHList61 := by
  have hjtp51 : MatchesUpTo 61 (jtpPowSeries ℤ 5 1) (listJtpPow 5 1 61 5) :=
    matchesUpTo_jtpPowSeries (k := 5) (r := 1) (N := 61) (M := 5) (by decide) (by decide)
      (jtpPowExp_gt_of_sq_bound (by decide) (by decide) (by decide) (by decide))
  refine MatchesUpTo.of_mul_sparse (constantCoeff_eulerProd ℤ) matchesUpTo_eulerProd_61 hjtp51
    (rogersH_mul_eulerProd_eq_theta ℤ) ?_
  decide

/-- Exact first 5 coefficients (degrees `0..4`) of `ramanujanChi ℤ = (-X; X²)∞`:
`(1 + X)(1 + X³)(1 + X⁵) ≡ 1 + X + X³ + X⁴ (mod X⁵)`. -/
lemma matchesUpTo_ramanujanChi_4 :
    MatchesUpTo 4 (ramanujanChi ℤ) [1, 1, 0, 1, 1] := by
  intro k hk
  have hq2 : ((X : ℤ⟦X⟧) ^ 2).constantCoeff = 0 := by simp
  have hstab := (coeff_qPochhammer_eq_coeff_qPochhammerInf (a := (-X : ℤ⟦X⟧)) (q := X ^ 2)
    hq2 (n := k) (N := 5) (by omega)).symm
  rw [ramanujanChi, hstab]
  simp only [qPochhammer, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero,
    mul_one, pow_one, neg_mul, sub_neg_eq_add]
  have hpow2 : ((X : ℤ⟦X⟧) ^ 2) ^ 2 = X ^ 4 := by rw [← pow_mul]
  have hpow3 : ((X : ℤ⟦X⟧) ^ 2) ^ 3 = X ^ 6 := by rw [← pow_mul]
  have hpow4 : ((X : ℤ⟦X⟧) ^ 2) ^ 4 = X ^ 8 := by rw [← pow_mul]
  rw [hpow2, hpow3, hpow4]
  have hX3 : (X : ℤ⟦X⟧) * X ^ 2 = X ^ 3 := by rw [← pow_succ']
  have hX5 : (X : ℤ⟦X⟧) * X ^ 4 = X ^ 5 := by rw [← pow_succ']
  have hX7 : (X : ℤ⟦X⟧) * X ^ 6 = X ^ 7 := by rw [← pow_succ']
  have hX9 : (X : ℤ⟦X⟧) * X ^ 8 = X ^ 9 := by rw [← pow_succ']
  rw [hX3, hX5, hX7, hX9]
  have hexp : ((1 + (X : ℤ⟦X⟧)) * (1 + X ^ 3) * (1 + X ^ 5) * (1 + X ^ 7) * (1 + X ^ 9)) =
      1 + X + X ^ 3 + X ^ 4 + X ^ 5 * ((1 + X + X ^ 3 + X ^ 4) +
        X ^ 2 * ((1 + X + X ^ 3 + X ^ 4) * (1 + X ^ 5) +
          X ^ 2 * (1 + X + X ^ 3 + X ^ 4) * (1 + X ^ 5) * (1 + X ^ 7))) := by ring
  rw [hexp, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  interval_cases k <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

end TruncatedArithmetic

/-! ### Disproof 1: Manuscript Slip `LN_p237_id08` (Berndt Entry 3.26) -/

section Slip_LN_p237_id08

variable (R : Type*) [CommRing R]

/-- LHS of `LN_p237_id08` (Book p. 237, line 7; Berndt Entry 3.26):
`G(q¹¹) H(-q) + q² G(-q) H(q¹¹)`. -/
noncomputable def ln_p237_id08_lhs : R⟦X⟧ :=
  rogersGExp R 11 * negSubst R (rogersH R) +
    X ^ 2 * (negSubst R (rogersG R) * rogersHExp R 11)

/-- Manuscript-slip RHS of `LN_p237_id08` with `+` in place of the omitted `-` sign:
`χ(q²) χ(q²²) / (χ(-q²) χ(-q²²)) + 2 q³ / (χ(-q²) χ(-q⁴) χ(-q²²) χ(-q⁴⁴))`. -/
noncomputable def ln_p237_id08_rhs_slip : R⟦X⟧ :=
  chiExp R 2 * chiExp R 22 *
      PowerSeries.invOfUnit (chiNegExp R 2 * chiNegExp R 22) 1 +
    (2 : R⟦X⟧) * (X ^ 3 *
      PowerSeries.invOfUnit
        (chiNegExp R 2 * chiNegExp R 4 * chiNegExp R 22 * chiNegExp R 44) 1)

/-- Corrected RHS of `LN_p237_id08` (restoring the omitted minus sign `-`):
`χ(q²) χ(q²²) / (χ(-q²) χ(-q²²)) - 2 q³ / (χ(-q²) χ(-q⁴) χ(-q²²) χ(-q⁴⁴))`. -/
noncomputable def ln_p237_id08_rhs_corrected : R⟦X⟧ :=
  chiExp R 2 * chiExp R 22 *
      PowerSeries.invOfUnit (chiNegExp R 2 * chiNegExp R 22) 1 -
    (2 : R⟦X⟧) * (X ^ 3 *
      PowerSeries.invOfUnit
        (chiNegExp R 2 * chiNegExp R 4 * chiNegExp R 22 * chiNegExp R 44) 1)

/-- Alternative juxtaposition reading (`*` in place of the omitted `-` sign) of `LN_p237_id08`. -/
noncomputable def ln_p237_id08_rhs_juxtaposed : R⟦X⟧ :=
  (chiExp R 2 * chiExp R 22 *
      PowerSeries.invOfUnit (chiNegExp R 2 * chiNegExp R 22) 1) *
    ((2 : R⟦X⟧) * (X ^ 3 *
      PowerSeries.invOfUnit
        (chiNegExp R 2 * chiNegExp R 4 * chiNegExp R 22 * chiNegExp R 44) 1))

private lemma map_ln_p237_id08_lhs :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id08_lhs ℤ) = ln_p237_id08_lhs R := by
  simp [ln_p237_id08_lhs, rogersGExp, rogersHExp, map_negSubst, map_rogersG, map_rogersH]

private lemma map_ln_p237_id08_rhs_slip :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id08_rhs_slip ℤ) = ln_p237_id08_rhs_slip R := by
  have hc1 : (chiNegExp ℤ 2 * chiNegExp ℤ 22).constantCoeff = 1 := by simp
  have hc2 : (chiNegExp ℤ 2 * chiNegExp ℤ 4 * chiNegExp ℤ 22 * chiNegExp ℤ 44).constantCoeff = 1 := by
    simp
  simp only [ln_p237_id08_rhs_slip, map_add, map_mul, map_ofNat, map_pow, PowerSeries.map_X,
    map_invOfUnit_one _ _ hc1, map_invOfUnit_one _ _ hc2, chiExp, chiNegExp, map_expand,
    map_negSubst, map_ramanujanChi]

private lemma matchesUpTo_ln_p237_id08_diff_3 :
    MatchesUpTo 3 (ln_p237_id08_lhs ℤ - ln_p237_id08_rhs_slip ℤ) [0, 0, 0, -4] := by
  have hG3 : MatchesUpTo 3 (rogersG ℤ) rogersGList61 := matchesUpTo_rogersG_61.mono (by decide)
  have hH3 : MatchesUpTo 3 (rogersH ℤ) rogersHList61 := matchesUpTo_rogersH_61.mono (by decide)
  have hG11 : MatchesUpTo 3 (rogersGExp ℤ 11) (listExpand 3 11 rogersGList61) :=
    (matchesUpTo_rogersG_61.mono (by decide)).expand (by decide)
  have hH11 : MatchesUpTo 3 (rogersHExp ℤ 11) (listExpand 3 11 rogersHList61) :=
    (matchesUpTo_rogersH_61.mono (by decide)).expand (by decide)
  have hLHS : MatchesUpTo 3 (ln_p237_id08_lhs ℤ)
      (listAdd 3
        (listMul 3 (listExpand 3 11 rogersGList61) (listNegSubst 3 rogersHList61))
        (listShift 3 2 (listMul 3 (listNegSubst 3 rogersGList61) (listExpand 3 11 rogersHList61)))) :=
    (hG11.mul hH3.negSubst).add (hG3.negSubst.mul hH11).X_pow_mul
  have hChi4 := matchesUpTo_ramanujanChi_4
  have hChi2 : MatchesUpTo 3 (chiExp ℤ 2) (listExpand 3 2 [1, 1, 0, 1, 1]) :=
    (hChi4.mono (by decide)).expand (by decide)
  have hChi22 : MatchesUpTo 3 (chiExp ℤ 22) (listExpand 3 22 [1, 1, 0, 1, 1]) :=
    (hChi4.mono (by decide)).expand (by decide)
  have hChiNeg4 := hChi4.negSubst
  have hChiNeg2 : MatchesUpTo 3 (chiNegExp ℤ 2) (listExpand 3 2 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hChiNeg4e : MatchesUpTo 3 (chiNegExp ℤ 4) (listExpand 3 4 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hChiNeg22 : MatchesUpTo 3 (chiNegExp ℤ 22) (listExpand 3 22 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hChiNeg44 : MatchesUpTo 3 (chiNegExp ℤ 44) (listExpand 3 44 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hDen1 : MatchesUpTo 3 (chiNegExp ℤ 2 * chiNegExp ℤ 22) [1, 0, -1, 0] := by
    refine (hChiNeg2.mul hChiNeg22).of_eq ?_; decide
  have hInv1 : MatchesUpTo 3 (PowerSeries.invOfUnit (chiNegExp ℤ 2 * chiNegExp ℤ 22) 1)
      [1, 0, 1, 0] :=
    hDen1.invOfUnit_of_mul_one (by simp) (by decide)
  have hDen2 : MatchesUpTo 3 (chiNegExp ℤ 2 * chiNegExp ℤ 4 * chiNegExp ℤ 22 * chiNegExp ℤ 44)
      [1, 0, -1, 0] := by
    refine (((hChiNeg2.mul hChiNeg4e).mul hChiNeg22).mul hChiNeg44).of_eq ?_; decide
  have hInv2 : MatchesUpTo 3
      (PowerSeries.invOfUnit (chiNegExp ℤ 2 * chiNegExp ℤ 4 * chiNegExp ℤ 22 * chiNegExp ℤ 44) 1)
      [1, 0, 1, 0] :=
    hDen2.invOfUnit_of_mul_one (by simp) (by decide)
  have hRHS : MatchesUpTo 3 (ln_p237_id08_rhs_slip ℤ)
      (listAdd 3
        (listMul 3 (listMul 3 (listExpand 3 2 [1, 1, 0, 1, 1]) (listExpand 3 22 [1, 1, 0, 1, 1]))
          [1, 0, 1, 0])
        (listSmul 3 2 (listShift 3 3 [1, 0, 1, 0]))) := by
    have h2term : (2 : ℤ⟦X⟧) * (X ^ 3 *
        PowerSeries.invOfUnit
          (chiNegExp ℤ 2 * chiNegExp ℤ 4 * chiNegExp ℤ 22 * chiNegExp ℤ 44) 1) =
        (2 : ℤ) • (X ^ 3 *
          PowerSeries.invOfUnit
            (chiNegExp ℤ 2 * chiNegExp ℤ 4 * chiNegExp ℤ 22 * chiNegExp ℤ 44) 1) := by
      simp
    rw [ln_p237_id08_rhs_slip, h2term]
    exact ((hChi2.mul hChi22).mul hInv1).add hInv2.X_pow_mul.smul
  refine (hLHS.sub hRHS).of_eq ?_
  decide

/--
Catalog ID: LN_p237_id08
Exact discrepancy coefficients of Watson's manuscript slip on Book p. 237, line 7
(Berndt et al. Entry 3.26): with `+` in place of the omitted minus sign, `LHS - RHS`
vanishes at degrees `0, 1, 2` and has exact discrepancy **`-4`** at `q³`.
-/
theorem ln_p237_id08_slip_discrepancy :
    (ln_p237_id08_lhs R - ln_p237_id08_rhs_slip R).coeff 0 = 0 ∧
    (ln_p237_id08_lhs R - ln_p237_id08_rhs_slip R).coeff 1 = 0 ∧
    (ln_p237_id08_lhs R - ln_p237_id08_rhs_slip R).coeff 2 = 0 ∧
    (ln_p237_id08_lhs R - ln_p237_id08_rhs_slip R).coeff 3 = -4 := by
  have hmap : PowerSeries.map (Int.castRingHom R) (ln_p237_id08_lhs ℤ - ln_p237_id08_rhs_slip ℤ) =
      ln_p237_id08_lhs R - ln_p237_id08_rhs_slip R := by
    rw [map_sub, map_ln_p237_id08_lhs, map_ln_p237_id08_rhs_slip]
  have hZ := matchesUpTo_ln_p237_id08_diff_3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hmap, PowerSeries.coeff_map, hZ 0 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 1 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 2 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 3 (by decide)]; simp

/--
Catalog ID: LN_p237_id08
Formal disproof of Watson's manuscript slip (`+` instead of `-`) over any commutative ring `R`
in which `(4 : R) ≠ 0` (in particular `ℤ`, `ℚ`, `ℝ`, `ℂ`).
-/
theorem ln_p237_id08_slip_disproof (h4 : (4 : R) ≠ 0) :
    ln_p237_id08_lhs R ≠ ln_p237_id08_rhs_slip R := by
  intro heq
  have h3 := (ln_p237_id08_slip_discrepancy R).2.2.2
  rw [heq, sub_self, map_zero] at h3
  exact h4 (neg_eq_zero.mp h3.symm)

/--
Catalog ID: LN_p237_id08
Formal disproof of the juxtaposition (`*`) reading of the omitted operator on Book p. 237, line 7:
the constant term of the LHS is `1` whereas the juxtaposed RHS has constant term `0`.
-/
theorem ln_p237_id08_juxtaposition_disproof [Nontrivial R] :
    ln_p237_id08_lhs R ≠ ln_p237_id08_rhs_juxtaposed R := by
  intro heq
  have h0 := congrArg PowerSeries.constantCoeff heq
  simp [ln_p237_id08_lhs, ln_p237_id08_rhs_juxtaposed] at h0

end Slip_LN_p237_id08

/-! ### Disproof 2: Manuscript Slip `LN_p237_id14` (Berndt Entry 3.30) -/

section Slip_LN_p237_id14

variable (R : Type*) [CommRing R]

/-- Denominator of `LN_p237_id14`: `G(q⁷⁶) H(-q) + q¹⁵ G(-q) H(q⁷⁶)`. -/
noncomputable def ln_p237_id14_denom : R⟦X⟧ :=
  rogersGExp R 76 * negSubst R (rogersH R) +
    X ^ 15 * (negSubst R (rogersG R) * rogersHExp R 76)

@[simp]
lemma constantCoeff_ln_p237_id14_denom : (ln_p237_id14_denom R).constantCoeff = 1 := by
  simp [ln_p237_id14_denom]

/-- Manuscript-slip LHS of `LN_p237_id14` (writing `G(q¹⁹) G(q⁴)` instead of `G(q¹⁹) H(q⁴)`). -/
noncomputable def ln_p237_id14_lhs_slip : R⟦X⟧ :=
  (rogersGExp R 19 * rogersGExp R 4 - X ^ 3 * (rogersGExp R 4 * rogersHExp R 19)) *
    PowerSeries.invOfUnit (ln_p237_id14_denom R) 1

/-- Corrected LHS of `LN_p237_id14` (`G(q¹⁹) H(q⁴)` in the numerator). -/
noncomputable def ln_p237_id14_lhs_corrected : R⟦X⟧ :=
  (rogersGExp R 19 * rogersHExp R 4 - X ^ 3 * (rogersGExp R 4 * rogersHExp R 19)) *
    PowerSeries.invOfUnit (ln_p237_id14_denom R) 1

/-- Manuscript-slip RHS of `LN_p237_id14`: `χ(-q⁴) / χ(-q³⁸)`. -/
noncomputable def ln_p237_id14_rhs_slip : R⟦X⟧ :=
  chiNegExp R 4 * PowerSeries.invOfUnit (chiNegExp R 38) 1

/-- Corrected RHS of `LN_p237_id14`: `χ(-q²) / χ(-q³⁸)`. -/
noncomputable def ln_p237_id14_rhs_corrected : R⟦X⟧ :=
  chiNegExp R 2 * PowerSeries.invOfUnit (chiNegExp R 38) 1

private lemma map_ln_p237_id14_denom :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id14_denom ℤ) = ln_p237_id14_denom R := by
  simp [ln_p237_id14_denom, rogersGExp, rogersHExp, map_negSubst, map_rogersG, map_rogersH]

private lemma map_ln_p237_id14_lhs_slip :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id14_lhs_slip ℤ) = ln_p237_id14_lhs_slip R := by
  simp only [ln_p237_id14_lhs_slip, map_mul, map_sub, map_pow, PowerSeries.map_X,
    map_invOfUnit_one _ _ (constantCoeff_ln_p237_id14_denom ℤ), map_ln_p237_id14_denom,
    rogersGExp, rogersHExp, map_expand, map_rogersG, map_rogersH]

private lemma map_ln_p237_id14_rhs_slip :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id14_rhs_slip ℤ) = ln_p237_id14_rhs_slip R := by
  have hc : (chiNegExp ℤ 38).constantCoeff = 1 := by simp
  simp only [ln_p237_id14_rhs_slip, map_mul, map_invOfUnit_one _ _ hc,
    chiNegExp, map_expand, map_negSubst, map_ramanujanChi]

private lemma map_ln_p237_id14_rhs_corrected :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id14_rhs_corrected ℤ) =
      ln_p237_id14_rhs_corrected R := by
  have hc : (chiNegExp ℤ 38).constantCoeff = 1 := by simp
  simp only [ln_p237_id14_rhs_corrected, map_mul, map_invOfUnit_one _ _ hc,
    chiNegExp, map_expand, map_negSubst, map_ramanujanChi]

private lemma matchesUpTo_ln_p237_id14_lhs_slip_4 :
    MatchesUpTo 4 (ln_p237_id14_lhs_slip ℤ) [1, 0, -1, 0, 1] := by
  have hG4 : MatchesUpTo 4 (rogersG ℤ) rogersGList61 := matchesUpTo_rogersG_61.mono (by decide)
  have hH4 : MatchesUpTo 4 (rogersH ℤ) rogersHList61 := matchesUpTo_rogersH_61.mono (by decide)
  have hG19 : MatchesUpTo 4 (rogersGExp ℤ 19) (listExpand 4 19 rogersGList61) :=
    (matchesUpTo_rogersG_61.mono (by decide)).expand (by decide)
  have hG4e : MatchesUpTo 4 (rogersGExp ℤ 4) (listExpand 4 4 rogersGList61) :=
    (matchesUpTo_rogersG_61.mono (by decide)).expand (by decide)
  have hH19 : MatchesUpTo 4 (rogersHExp ℤ 19) (listExpand 4 19 rogersHList61) :=
    (matchesUpTo_rogersH_61.mono (by decide)).expand (by decide)
  have hG76 : MatchesUpTo 4 (rogersGExp ℤ 76) (listExpand 4 76 rogersGList61) :=
    (matchesUpTo_rogersG_61.mono (by decide)).expand (by decide)
  have hH76 : MatchesUpTo 4 (rogersHExp ℤ 76) (listExpand 4 76 rogersHList61) :=
    (matchesUpTo_rogersH_61.mono (by decide)).expand (by decide)
  have hNum : MatchesUpTo 4
      (rogersGExp ℤ 19 * rogersGExp ℤ 4 - X ^ 3 * (rogersGExp ℤ 4 * rogersHExp ℤ 19))
      [1, 0, 0, -1, 1] := by
    refine ((hG19.mul hG4e).sub (hG4e.mul hH19).X_pow_mul).of_eq ?_; decide
  have hDen : MatchesUpTo 4 (ln_p237_id14_denom ℤ) [1, 0, 1, -1, 1] := by
    refine ((hG76.mul hH4.negSubst).add (hG4.negSubst.mul hH76).X_pow_mul).of_eq ?_; decide
  have hInv : MatchesUpTo 4 (PowerSeries.invOfUnit (ln_p237_id14_denom ℤ) 1) [1, 0, -1, 1, 0] :=
    hDen.invOfUnit_of_mul_one (constantCoeff_ln_p237_id14_denom ℤ) (by decide)
  refine (hNum.mul hInv).of_eq ?_
  decide

private lemma matchesUpTo_ln_p237_id14_rhs_slip_4 :
    MatchesUpTo 4 (ln_p237_id14_rhs_slip ℤ) [1, 0, 0, 0, -1] := by
  have hChiNeg4 := matchesUpTo_ramanujanChi_4.negSubst
  have hC4 : MatchesUpTo 4 (chiNegExp ℤ 4) (listExpand 4 4 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hC38 : MatchesUpTo 4 (chiNegExp ℤ 38) (listExpand 4 38 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hInv38 : MatchesUpTo 4 (PowerSeries.invOfUnit (chiNegExp ℤ 38) 1) [1, 0, 0, 0, 0] :=
    hC38.invOfUnit_of_mul_one (by simp) (by decide)
  refine (hC4.mul hInv38).of_eq ?_
  decide

private lemma matchesUpTo_ln_p237_id14_rhs_corrected_4 :
    MatchesUpTo 4 (ln_p237_id14_rhs_corrected ℤ) [1, 0, -1, 0, 0] := by
  have hChiNeg4 := matchesUpTo_ramanujanChi_4.negSubst
  have hC2 : MatchesUpTo 4 (chiNegExp ℤ 2) (listExpand 4 2 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hC38 : MatchesUpTo 4 (chiNegExp ℤ 38) (listExpand 4 38 (listNegSubst 4 [1, 1, 0, 1, 1])) :=
    (hChiNeg4.mono (by decide)).expand (by decide)
  have hInv38 : MatchesUpTo 4 (PowerSeries.invOfUnit (chiNegExp ℤ 38) 1) [1, 0, 0, 0, 0] :=
    hC38.invOfUnit_of_mul_one (by simp) (by decide)
  refine (hC2.mul hInv38).of_eq ?_
  decide

/--
Catalog ID: LN_p237_id14
Exact discrepancy coefficients of Watson's manuscript slip on Book p. 237, line 16
(Berndt et al. Entry 3.30): `LHS_slip - RHS_slip` vanishes at degrees `0, 1` and fails at
`q²` with exact discrepancy **`-1`** (and `+2` at `q⁴`).
-/
theorem ln_p237_id14_slip_discrepancy :
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_slip R).coeff 0 = 0 ∧
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_slip R).coeff 1 = 0 ∧
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_slip R).coeff 2 = -1 ∧
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_slip R).coeff 4 = 2 := by
  have hmap : PowerSeries.map (Int.castRingHom R)
        (ln_p237_id14_lhs_slip ℤ - ln_p237_id14_rhs_slip ℤ) =
      ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_slip R := by
    rw [map_sub, map_ln_p237_id14_lhs_slip, map_ln_p237_id14_rhs_slip]
  have hZ : MatchesUpTo 4 (ln_p237_id14_lhs_slip ℤ - ln_p237_id14_rhs_slip ℤ) [0, 0, -1, 0, 2] := by
    refine (matchesUpTo_ln_p237_id14_lhs_slip_4.sub matchesUpTo_ln_p237_id14_rhs_slip_4).of_eq ?_
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hmap, PowerSeries.coeff_map, hZ 0 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 1 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 2 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 4 (by decide)]; simp

/--
Catalog ID: LN_p237_id14
Formal disproof of Watson's manuscript slip on Book p. 237, line 16 over any nontrivial
commutative ring `R`.
-/
theorem ln_p237_id14_slip_disproof [Nontrivial R] :
    ln_p237_id14_lhs_slip R ≠ ln_p237_id14_rhs_slip R := by
  intro heq
  have h2 := (ln_p237_id14_slip_discrepancy R).2.2.1
  rw [heq, sub_self, map_zero] at h2
  exact one_ne_zero (neg_eq_zero.mp h2.symm)

/--
Catalog ID: LN_p237_id14
Independence of the two manuscript typos on Book p. 237, line 16: fixing only `χ(-q⁴) ↦ χ(-q²)`
on the RHS while leaving `G(q¹⁹) G(q⁴)` in the numerator still fails at `q⁴` with exact
discrepancy **`+1`**.
-/
theorem ln_p237_id14_partial_fix_discrepancy :
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_corrected R).coeff 0 = 0 ∧
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_corrected R).coeff 1 = 0 ∧
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_corrected R).coeff 2 = 0 ∧
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_corrected R).coeff 3 = 0 ∧
    (ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_corrected R).coeff 4 = 1 := by
  have hmap : PowerSeries.map (Int.castRingHom R)
        (ln_p237_id14_lhs_slip ℤ - ln_p237_id14_rhs_corrected ℤ) =
      ln_p237_id14_lhs_slip R - ln_p237_id14_rhs_corrected R := by
    rw [map_sub, map_ln_p237_id14_lhs_slip, map_ln_p237_id14_rhs_corrected]
  have hZ : MatchesUpTo 4 (ln_p237_id14_lhs_slip ℤ - ln_p237_id14_rhs_corrected ℤ)
      [0, 0, 0, 0, 1] := by
    refine (matchesUpTo_ln_p237_id14_lhs_slip_4.sub
      matchesUpTo_ln_p237_id14_rhs_corrected_4).of_eq ?_
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmap, PowerSeries.coeff_map, hZ 0 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 1 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 2 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 3 (by decide)]; simp
  · rw [← hmap, PowerSeries.coeff_map, hZ 4 (by decide)]; simp

/--
Catalog ID: LN_p237_id14
Formal disproof of the half-corrected version (fixing only `χ(-q⁴) ↦ χ(-q²)`) over any nontrivial
commutative ring `R`.
-/
theorem ln_p237_id14_partial_fix_disproof [Nontrivial R] :
    ln_p237_id14_lhs_slip R ≠ ln_p237_id14_rhs_corrected R := by
  intro heq
  have h4 := (ln_p237_id14_partial_fix_discrepancy R).2.2.2.2
  rw [heq, sub_self, map_zero] at h4
  exact one_ne_zero h4.symm

end Slip_LN_p237_id14

/-! ### Disproof 3: Manuscript Slip `LN_p237_id18` (Berndt Entry 3.34 / Bressoud) -/

section Slip_LN_p237_id18

variable (R : Type*) [CommRing R]

/-- First bracket of `LN_p237_id18`: `G(q) G(-q¹⁹) - q⁴ H(q) H(-q¹⁹)`. -/
noncomputable def ln_p237_id18_factor1 : R⟦X⟧ :=
  rogersG R * rogersGNegExp R 19 - X ^ 4 * (rogersH R * rogersHNegExp R 19)

/-- Manuscript-slip second bracket of `LN_p237_id18`:
`G(-q) G(q¹⁹) - q⁴ H(-q) H(-q¹⁹)` (with the erroneous minus sign in `H(-q¹⁹)`). -/
noncomputable def ln_p237_id18_factor2_slip : R⟦X⟧ :=
  negSubst R (rogersG R) * rogersGExp R 19 - X ^ 4 * (negSubst R (rogersH R) * rogersHNegExp R 19)

/-- Corrected second bracket of `LN_p237_id18` (Bressoud):
`G(-q) G(q¹⁹) - q⁴ H(-q) H(q¹⁹)`. -/
noncomputable def ln_p237_id18_factor2_corrected : R⟦X⟧ :=
  negSubst R (rogersG R) * rogersGExp R 19 - X ^ 4 * (negSubst R (rogersH R) * rogersHExp R 19)

/-- Manuscript-slip LHS of `LN_p237_id18`. -/
noncomputable def ln_p237_id18_lhs_slip : R⟦X⟧ :=
  ln_p237_id18_factor1 R * ln_p237_id18_factor2_slip R

/-- Corrected LHS of `LN_p237_id18`. -/
noncomputable def ln_p237_id18_lhs_corrected : R⟦X⟧ :=
  ln_p237_id18_factor1 R * ln_p237_id18_factor2_corrected R

/-- RHS of `LN_p237_id18`: `G(q²) G(q³⁸) + q⁸ H(q²) H(q³⁸)`. -/
noncomputable def ln_p237_id18_rhs : R⟦X⟧ :=
  rogersGExp R 2 * rogersGExp R 38 + X ^ 8 * (rogersHExp R 2 * rogersHExp R 38)

/-- Structural identity explaining the exact `q⁶¹` discrepancy between the manuscript slip
and Bressoud's corrected form of `LN_p237_id18`. -/
theorem ln_p237_id18_slip_sub_corrected :
    ln_p237_id18_lhs_slip R - ln_p237_id18_lhs_corrected R =
      -(X ^ 4 * (ln_p237_id18_factor1 R * negSubst R (rogersH R) *
        (rogersHNegExp R 19 - rogersHExp R 19))) := by
  simp only [ln_p237_id18_lhs_slip, ln_p237_id18_lhs_corrected, ln_p237_id18_factor2_slip,
    ln_p237_id18_factor2_corrected]
  ring

private lemma map_ln_p237_id18_lhs_slip :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id18_lhs_slip ℤ) = ln_p237_id18_lhs_slip R := by
  simp [ln_p237_id18_lhs_slip, ln_p237_id18_factor1, ln_p237_id18_factor2_slip,
    rogersGExp, rogersGNegExp, rogersHNegExp, map_negSubst, map_rogersG, map_rogersH]

private lemma map_ln_p237_id18_rhs :
    PowerSeries.map (Int.castRingHom R) (ln_p237_id18_rhs ℤ) = ln_p237_id18_rhs R := by
  simp [ln_p237_id18_rhs, rogersGExp, rogersHExp, map_rogersG, map_rogersH]

private def spG19 : List (ℕ × ℤ) := [(0, 1), (19, 1), (38, 1), (57, 1)]
private def spGNeg19 : List (ℕ × ℤ) := [(0, 1), (19, -1), (38, 1), (57, -1)]
private def spHNeg19 : List (ℕ × ℤ) := [(0, 1), (38, 1), (57, -1)]
private def spG38 : List (ℕ × ℤ) := [(0, 1), (38, 1)]
private def spH38 : List (ℕ × ℤ) := [(0, 1)]

private def id18F1List61 : List ℤ :=
  [1, 1, 1, 1, 1, 2, 2, 2, 3, 4, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16,
   19, 22, 25, 28, 32, 36, 41, 46, 51, 58, 65, 72, 81, 91, 100, 112, 125, 138, 154, 170,
   188, 208, 230, 253, 279, 308, 338, 372, 409, 448, 492, 539, 589, 646, 706, 770, 842, 918,
   1000, 1090, 1188, 1292]

private def id18F2SlipList61 : List ℤ :=
  [1, -1, 1, -1, 1, -2, 2, -2, 3, -4, 4, -5, 6, -7, 8, -10, 11, -13, 15, -16,
   19, -22, 25, -28, 32, -36, 41, -46, 51, -58, 65, -72, 81, -91, 100, -112, 125, -138, 154, -170,
   188, -208, 230, -253, 279, -308, 338, -372, 409, -448, 492, -539, 589, -646, 706, -770, 842, -918,
   1000, -1090, 1188, -1290]

private def id18RhsList61 : List ℤ :=
  [1, 0, 1, 0, 1, 0, 1, 0, 3, 0, 2, 0, 4, 0, 4, 0, 5, 0, 6, 0,
   8, 0, 9, 0, 12, 0, 13, 0, 16, 0, 18, 0, 23, 0, 25, 0, 31, 0, 36, 0,
   43, 0, 48, 0, 57, 0, 64, 0, 76, 0, 86, 0, 99, 0, 112, 0, 131, 0, 146, 0,
   169, 0]

private def id18LhsSlipList61 : List ℤ :=
  [1, 0, 1, 0, 1, 0, 1, 0, 3, 0, 2, 0, 4, 0, 4, 0, 5, 0, 6, 0,
   8, 0, 9, 0, 12, 0, 13, 0, 16, 0, 18, 0, 23, 0, 25, 0, 31, 0, 36, 0,
   43, 0, 48, 0, 57, 0, 64, 0, 76, 0, 86, 0, 99, 0, 112, 0, 131, 0, 146, 0,
   169, 2]

private lemma matchesUpTo_ln_p237_id18_diff_61 :
    MatchesUpTo 61 (ln_p237_id18_lhs_slip ℤ - ln_p237_id18_rhs ℤ)
      (listOfSparse 61 [(61, 2)]) := by
  have hG61 := matchesUpTo_rogersG_61
  have hH61 := matchesUpTo_rogersH_61
  have hG19 : MatchesUpTo 61 (rogersGExp ℤ 19) (listOfSparse 61 spG19) := by
    refine ((hG61.mono (by decide)).expand (by decide)).of_eq ?_; decide
  have hGNeg19 : MatchesUpTo 61 (rogersGNegExp ℤ 19) (listOfSparse 61 spGNeg19) := by
    refine (((hG61.mono (by decide)).negSubst).expand (by decide)).of_eq ?_; decide
  have hHNeg19 : MatchesUpTo 61 (rogersHNegExp ℤ 19) (listOfSparse 61 spHNeg19) := by
    refine (((hH61.mono (by decide)).negSubst).expand (by decide)).of_eq ?_; decide
  have hG2 : MatchesUpTo 61 (rogersGExp ℤ 2) (listExpand 61 2 rogersGList61) :=
    (hG61.mono (by decide)).expand (by decide)
  have hH2 : MatchesUpTo 61 (rogersHExp ℤ 2) (listExpand 61 2 rogersHList61) :=
    (hH61.mono (by decide)).expand (by decide)
  have hG38 : MatchesUpTo 61 (rogersGExp ℤ 38) (listOfSparse 61 spG38) := by
    refine ((hG61.mono (by decide)).expand (by decide)).of_eq ?_; decide
  have hH38 : MatchesUpTo 61 (rogersHExp ℤ 38) (listOfSparse 61 spH38) := by
    refine ((hH61.mono (by decide)).expand (by decide)).of_eq ?_; decide
  have hF1 : MatchesUpTo 61 (ln_p237_id18_factor1 ℤ) id18F1List61 := by
    refine ((hG61.mul_sparse hGNeg19).sub (hH61.mul_sparse hHNeg19).X_pow_mul).of_eq ?_; decide
  have hF2 : MatchesUpTo 61 (ln_p237_id18_factor2_slip ℤ) id18F2SlipList61 := by
    refine ((hG61.negSubst.mul_sparse hG19).sub
      (hH61.negSubst.mul_sparse hHNeg19).X_pow_mul).of_eq ?_; decide
  have hLHS : MatchesUpTo 61 (ln_p237_id18_lhs_slip ℤ) id18LhsSlipList61 := by
    refine (hF1.mul hF2).of_eq ?_
    decide +kernel
  have hRHS : MatchesUpTo 61 (ln_p237_id18_rhs ℤ) id18RhsList61 := by
    refine ((hG2.mul_sparse hG38).add (hH2.mul_sparse hH38).X_pow_mul).of_eq ?_; decide
  refine (hLHS.sub hRHS).of_eq ?_
  decide

/--
Catalog ID: LN_p237_id18
Complete degree-`≤ 61` characterization of Watson's subtle manuscript slip on Book p. 237,
lines 20–21 (Berndt et al. Entry 3.34 / Bressoud):
both sides agree identically through `q⁶⁰` (`∀ k < 61, (LHS_slip - RHS).coeff k = 0`),
and the exact first discrepancy occurs at **`q⁶¹`** with coefficient **`+2`**.
-/
theorem ln_p237_id18_slip_discrepancy :
    (∀ k < 61, (ln_p237_id18_lhs_slip R - ln_p237_id18_rhs R).coeff k = 0) ∧
    (ln_p237_id18_lhs_slip R - ln_p237_id18_rhs R).coeff 61 = 2 := by
  have hmap : PowerSeries.map (Int.castRingHom R)
        (ln_p237_id18_lhs_slip ℤ - ln_p237_id18_rhs ℤ) =
      ln_p237_id18_lhs_slip R - ln_p237_id18_rhs R := by
    rw [map_sub, map_ln_p237_id18_lhs_slip, map_ln_p237_id18_rhs]
  have hZ := matchesUpTo_ln_p237_id18_diff_61
  constructor
  · intro k hk
    rw [← hmap, PowerSeries.coeff_map, hZ k (by omega), listOfSparse, getD_map_range (by omega)]
    have hne : (61 : ℕ) ≠ k := by omega
    simp [hne]
  · rw [← hmap, PowerSeries.coeff_map, hZ 61 (by decide), listOfSparse, getD_map_range (by decide)]
    simp

/--
Catalog ID: LN_p237_id18
Formal disproof of Watson's manuscript slip on Book p. 237, lines 20–21 over any commutative
ring `R` with `(2 : R) ≠ 0` (in particular `ℤ`, `ℚ`, `ℝ`, `ℂ`).
-/
theorem ln_p237_id18_slip_disproof (h2 : (2 : R) ≠ 0) :
    ln_p237_id18_lhs_slip R ≠ ln_p237_id18_rhs R := by
  intro heq
  have h61 := (ln_p237_id18_slip_discrepancy R).2
  rw [heq, sub_self, map_zero] at h61
  exact h2 h61.symm

end Slip_LN_p237_id18

end LostNotebook.FortyIdentities
