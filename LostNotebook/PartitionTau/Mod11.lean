/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.PartitionTau.EisensteinIdentities
public import LostNotebook.PartitionTau.Mod5

/-!
# Ramanujan's Differential Equations, Manuscript Slip `(9.8c)`, and `p(11n + 6) ≡ 0 (mod 11)`

This module formalizes Section 9 of Ramanujan's manuscript "Properties of `p(n)` and `τ(n)`"
(Book pp. 147–148):

* `LN_p148_eq9_8a`: `x dP/dx = (P^2 - Q) / 12`
* `LN_p148_eq9_8b`: `x dQ/dx = (P Q - R) / 3`
* `LN_p148_eq9_8c`:
  - **Corrected form**: `x dR/dx = (P R - Q^2) / 2`
  - **Formal disproof of Ramanujan's manuscript slip**: `x dR/dx ≠ (P R - Q) / 2`, with the
    exact discrepancy `-120` at coefficient `1` (matching `cas_discrepancy: "q^1: lhs-rhs=-120"`).
* `LN_p147_eq9_6`: `p(11n + 6) ≡ 0 (mod 11)`, proved directly from Ramanujan's differential
  equations, `Q R ≡ 1 (mod 11)`, `Δ ≡ Q^3 - R^2 (mod 11)`, and the explicit 5-term antiderivative
  `Δ^5 = qDeriv (5 Q^12 + 5 Q^7 + 4 Q^2 + 3 R^3 + 9 R^8)` in `(ZMod 11)⟦X⟧`.
-/

@[expose] public section

open PowerSeries

namespace LostNotebook.PartitionTau

/-! ### Ramanujan's Differential Equations `(9.8a)`, `(9.8b)`, Corrected `(9.8c)` -/

section RamanujanDifferentialEquations

/-- **Ramanujan's First Differential Equation** (MS p. 14, eq. `(9.8a)`), integral form over any
commutative ring `R`: `12 * qDeriv P = P^2 - Q`.

Catalog ID: LN_p148_eq9_8a -/
theorem ramanujan_diff_eq_P_integral (R : Type*) [CommRing R] :
    12 * qDeriv (eisensteinP R) = (eisensteinP R) ^ 2 - eisensteinQ R :=
  twelve_mul_qDeriv_eisensteinP R

/-- **Ramanujan's First Differential Equation** (MS p. 14, eq. `(9.8a)`), field form over any
characteristic-zero field `K`: `x dP/dx = (P^2 - Q) / 12`.

Catalog ID: LN_p148_eq9_8a -/
theorem ramanujan_diff_eq_P (K : Type*) [Field K] [CharZero K] :
    qDeriv (eisensteinP K) = (12 : K)⁻¹ • ((eisensteinP K) ^ 2 - eisensteinQ K) := by
  have h := twelve_mul_qDeriv_eisensteinP K
  rw [← h, ← smul_eq_ofNat_mul 12, smul_smul, inv_mul_cancel₀ (by norm_num : (12 : K) ≠ 0),
    one_smul]

/-- **Ramanujan's Second Differential Equation** (MS p. 14, eq. `(9.8b)`), integral form over any
commutative ring `R`: `3 * qDeriv Q = P * Q - R`.

Catalog ID: LN_p148_eq9_8b -/
theorem ramanujan_diff_eq_Q_integral (R : Type*) [CommRing R] :
    3 * qDeriv (eisensteinQ R) = eisensteinP R * eisensteinQ R - eisensteinR R :=
  three_mul_qDeriv_eisensteinQ R

/-- **Ramanujan's Second Differential Equation** (MS p. 14, eq. `(9.8b)`), field form over any
characteristic-zero field `K`: `x dQ/dx = (P Q - R) / 3`.

Catalog ID: LN_p148_eq9_8b -/
theorem ramanujan_diff_eq_Q (K : Type*) [Field K] [CharZero K] :
    qDeriv (eisensteinQ K) = (3 : K)⁻¹ • (eisensteinP K * eisensteinQ K - eisensteinR K) := by
  have h := three_mul_qDeriv_eisensteinQ K
  rw [← h, ← smul_eq_ofNat_mul 3, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : K) ≠ 0),
    one_smul]

/-- **Ramanujan's Third Differential Equation (Corrected Form)** (MS p. 14, eq. `(9.8c)`),
integral form over any commutative ring `R`: `2 * qDeriv R = P * R - Q^2`.

Catalog ID: LN_p148_eq9_8c -/
theorem ramanujan_diff_eq_R_corrected_integral (R : Type*) [CommRing R] :
    2 * qDeriv (eisensteinR R) = eisensteinP R * eisensteinR R - (eisensteinQ R) ^ 2 :=
  two_mul_qDeriv_eisensteinR R

/-- **Ramanujan's Third Differential Equation (Corrected Form)** (MS p. 14, eq. `(9.8c)`),
field form over any characteristic-zero field `K`: `x dR/dx = (P R - Q^2) / 2`.

Catalog ID: LN_p148_eq9_8c -/
theorem ramanujan_diff_eq_R_corrected (K : Type*) [Field K] [CharZero K] :
    qDeriv (eisensteinR K) = (2 : K)⁻¹ • (eisensteinP K * eisensteinR K - (eisensteinQ K) ^ 2) := by
  have h := two_mul_qDeriv_eisensteinR K
  rw [← h, ← smul_eq_ofNat_mul 2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0),
    one_smul]

end RamanujanDifferentialEquations

/-! ### Formal Disproof of Ramanujan's Manuscript Slip `(9.8c)` -/

section ManuscriptSlip9_8c

/-- Exact coefficient-1 discrepancy for Ramanujan's manuscript slip `LN_p148_eq9_8c`:
Ramanujan wrote `x dR/dx = (P R - Q) / 2` omitting the exponent `2` on `Q`;
at `x^1`, `LHS - RHS = -504 - (-384) = -120`.

Catalog ID: LN_p148_eq9_8c -/
theorem ramanujan_slip_eq9_8c_coeff1_discrepancy :
    (qDeriv (eisensteinR ℚ)).coeff 1 -
      ((2 : ℚ)⁻¹ • (eisensteinP ℚ * eisensteinR ℚ - eisensteinQ ℚ)).coeff 1 = -120 := by
  have hP0 : (eisensteinP ℚ).coeff 0 = 1 := by simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hP1 : (eisensteinP ℚ).coeff 1 = -24 := by
    simp [eisensteinP, ArithmeticFunction.sigma_one]
  have hQ1 : (eisensteinQ ℚ).coeff 1 = 240 := by
    simp [eisensteinQ, ArithmeticFunction.sigma_one]
  have hR0 : (eisensteinR ℚ).coeff 0 = 1 := by simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hR1 : (eisensteinR ℚ).coeff 1 = -504 := by
    simp [eisensteinR, ArithmeticFunction.sigma_one]
  have hPR1 : (eisensteinP ℚ * eisensteinR ℚ).coeff 1 = -528 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [hP0, hP1, hR0, hR1]
    norm_num
  rw [coeff_qDeriv, hR1, PowerSeries.coeff_smul, map_sub, hPR1, hQ1, smul_eq_mul]
  norm_num

/-- **Formal Disproof of Ramanujan's Manuscript Slip** (MS p. 14, eq. `(9.8c)`):
`x dR/dx ≠ (P R - Q) / 2` in `ℚ⟦X⟧`.

Catalog ID: LN_p148_eq9_8c -/
theorem ramanujan_slip_eq9_8c_disproof :
    qDeriv (eisensteinR ℚ) ≠ (2 : ℚ)⁻¹ • (eisensteinP ℚ * eisensteinR ℚ - eisensteinQ ℚ) := by
  intro heq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have hdisc := ramanujan_slip_eq9_8c_coeff1_discrepancy
  rw [h1, sub_self] at hdisc
  norm_num at hdisc

/-- **Formal Disproof of Ramanujan's Manuscript Slip** (integral form, MS p. 14, eq. `(9.8c)`):
`2 * qDeriv R ≠ P * R - Q` in `ℤ⟦X⟧`.

Catalog ID: LN_p148_eq9_8c -/
theorem ramanujan_slip_eq9_8c_integral_disproof :
    2 * qDeriv (eisensteinR ℤ) ≠ eisensteinP ℤ * eisensteinR ℤ - eisensteinQ ℤ := by
  intro heq
  have hQ : 2 * qDeriv (eisensteinR ℚ) = eisensteinP ℚ * eisensteinR ℚ - eisensteinQ ℚ := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) heq
    simpa [map_ofNat, map_qDeriv, map_eisensteinP, map_eisensteinQ, map_eisensteinR] using h
  apply ramanujan_slip_eq9_8c_disproof
  rw [← hQ, ← smul_eq_ofNat_mul 2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0),
    one_smul]

end ManuscriptSlip9_8c

/-! ### Ramanujan's Third Partition Congruence `p(11n + 6) ≡ 0 (mod 11)` -/

section Mod11Congruence

private lemma zmod11_cast_eq_zero (n : ℕ) (h : 11 ∣ n) : ((n : ℕ) : (ZMod 11)⟦X⟧) = 0 := by
  rw [← map_natCast PowerSeries.C, (ZMod.natCast_eq_zero_iff n 11).mpr h, map_zero]

/-- Explicit 5-term antiderivative of `Δ^5` in `(ZMod 11)⟦X⟧`:
`Δ^5 = qDeriv (5 Q^12 + 5 Q^7 + 4 Q^2 + 3 R^3 + 9 R^8)`. -/
theorem tauGenFun_pow_five_eq_qDeriv_mod11 :
    let Q := eisensteinQ (ZMod 11)
    let R := eisensteinR (ZMod 11)
    (tauGenFun (ZMod 11)) ^ 5 =
      qDeriv (5 * Q ^ 12 + 5 * Q ^ 7 + 4 * Q ^ 2 + 3 * R ^ 3 + 9 * R ^ 8) := by
  intro Q R
  set P := eisensteinP (ZMod 11)
  have h11 : (11 : (ZMod 11)⟦X⟧) = 0 := by
    simpa using zmod11_cast_eq_zero 11 (dvd_refl 11)
  -- Step 1: `Q * R = 1` in `(ZMod 11)⟦X⟧` (since `264 = 11 * 24`):
  have hQR : Q * R = 1 := by
    have h := eisensteinQ_mul_eisensteinR_eq (ZMod 11)
    have h264 : (264 : (ZMod 11)⟦X⟧) = 0 := by
      simpa using zmod11_cast_eq_zero 264 (by decide)
    simpa [Q, R, h264] using h
  -- Step 2: `Δ = Q^3 - R^2` in `(ZMod 11)⟦X⟧` (since `1728 = 11 * 157 + 1`):
  have hDelta : tauGenFun (ZMod 11) = Q ^ 3 - R ^ 2 := by
    have h := eisensteinQ_cube_sub_eisensteinR_sq (ZMod 11)
    have h1728 : (1728 : (ZMod 11)⟦X⟧) = 1 := by
      have : (1728 : (ZMod 11)⟦X⟧) - 1 = 157 * 11 := by ring
      linear_combination this + 157 * h11
    rw [h1728, one_mul] at h
    exact h.symm
  -- Step 3: Solve Ramanujan's differential equations `(9.8b)` and `(9.8c)` in `(ZMod 11)⟦X⟧`:
  have hDQ : qDeriv Q = 4 * (P * Q - R) := by
    have h := three_mul_qDeriv_eisensteinQ (ZMod 11)
    linear_combination 4 * h - qDeriv Q * h11
  have hDR : qDeriv R = 6 * (P * R - Q ^ 2) := by
    have h := two_mul_qDeriv_eisensteinR (ZMod 11)
    linear_combination 6 * h - qDeriv R * h11
  -- Step 4: Differentiate `Q * R = 1` to eliminate `P`:
  have hP : P = 5 * Q ^ 3 - 4 * R ^ 2 := by
    have h := congrArg qDeriv hQR
    rw [qDeriv_mul, qDeriv_one, hDQ, hDR] at h
    linear_combination -h + 10 * P * hQR + (P - Q ^ 3) * h11
  have hDQ' : qDeriv Q = 9 * (Q ^ 4 - R) := by
    rw [hDQ, hP]
    linear_combination -16 * R * hQR + (Q ^ 4 - R) * h11
  have hDR' : qDeriv R = 2 * (Q ^ 2 - R ^ 3) := by
    rw [hDR, hP]
    linear_combination 30 * Q ^ 2 * hQR + (2 * Q ^ 2 - 2 * R ^ 3) * h11
  -- Step 5: Compute `qDeriv (5 Q^12 + 5 Q^7 + 4 Q^2 + 3 R^3 + 9 R^8) = (Q^3 - R^2)^5`:
  rw [hDelta, qDeriv_add, qDeriv_add, qDeriv_add, qDeriv_add,
    qDeriv_ofNat_mul 5, qDeriv_ofNat_mul 5, qDeriv_ofNat_mul 4, qDeriv_ofNat_mul 3,
    qDeriv_ofNat_mul 9,
    qDeriv_pow, qDeriv_pow, qDeriv_pow, qDeriv_pow, qDeriv_pow]
  simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, pow_one, hDQ', hDR']
  -- Eliminate all mixed `Q^a * R^b` terms in `(Q^3 - R^2)^5` using `Q * R = 1`:
  have hpow5 : (Q ^ 3 - R ^ 2) ^ 5 =
      Q ^ 15 - 5 * Q ^ 10 + 10 * Q ^ 5 - 10 + 5 * R ^ 5 - R ^ 10 := by
    have h1 : Q ^ 12 * R ^ 2 = Q ^ 10 := by
      calc Q ^ 12 * R ^ 2 = Q ^ 10 * (Q * R) ^ 2 := by ring
        _ = Q ^ 10 := by rw [hQR, one_pow, mul_one]
    have h2 : Q ^ 9 * R ^ 4 = Q ^ 5 := by
      calc Q ^ 9 * R ^ 4 = Q ^ 5 * (Q * R) ^ 4 := by ring
        _ = Q ^ 5 := by rw [hQR, one_pow, mul_one]
    have h3 : Q ^ 6 * R ^ 6 = 1 := by
      calc Q ^ 6 * R ^ 6 = (Q * R) ^ 6 := by ring
        _ = 1 := by rw [hQR, one_pow]
    have h4 : Q ^ 3 * R ^ 8 = R ^ 5 := by
      calc Q ^ 3 * R ^ 8 = (Q * R) ^ 3 * R ^ 5 := by ring
        _ = R ^ 5 := by rw [hQR, one_pow, one_mul]
    linear_combination -5 * h1 + 10 * h2 - 10 * h3 + 5 * h4
  have hQ11R : Q ^ 11 * R = Q ^ 10 := by linear_combination Q ^ 10 * hQR
  have hQ6R : Q ^ 6 * R = Q ^ 5 := by linear_combination Q ^ 5 * hQR
  have hQ2R2 : Q ^ 2 * R ^ 2 = 1 := by
    calc Q ^ 2 * R ^ 2 = (Q * R) ^ 2 := by ring
      _ = 1 := by rw [hQR, one_pow]
  have hQ2R7 : Q ^ 2 * R ^ 7 = R ^ 5 := by
    calc Q ^ 2 * R ^ 7 = (Q * R) ^ 2 * R ^ 5 := by ring
      _ = R ^ 5 := by rw [hQR, one_pow, one_mul]
  rw [hpow5]
  linear_combination
    (-49 * Q ^ 15 + 20 * Q ^ 10 + 23 * Q ^ 5 + 4 - 11 * R ^ 5 + 13 * R ^ 10) * h11 +
    540 * hQ11R + 315 * hQ6R + 72 * hQR - 18 * hQ2R2 - 144 * hQ2R7

/-- Vanishing of `U_11(Δ^5)` in `(ZMod 11)⟦X⟧`. -/
theorem uOp_tauGenFun_pow_five_mod11 :
    uOp 11 ((tauGenFun (ZMod 11)) ^ 5) = 0 := by
  rw [tauGenFun_pow_five_eq_qDeriv_mod11]
  ext n
  rw [coeff_uOp, coeff_qDeriv, map_zero, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

/-- **Ramanujan's Third Partition Congruence** (generating-function form, MS p. 13, eq. `(9.6)`):
`dissect 11 6 (partitionGenFun (ZMod 11)) = 0`.

Catalog ID: LN_p147_eq9_6 -/
theorem dissect_partitionGenFun_mod11 :
    dissect 11 6 (partitionGenFun (ZMod 11)) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h11 : (eulerProd (ZMod 11)) ^ 11 = (eulerProd (ZMod 11)).expand 11 (by decide) := by
    rw [eulerProd_pow_prime_zmod, eulerProdPow_eq_expand _ (by decide)]
  have h121 : (eulerProd (ZMod 11)) ^ 121 = (eulerProdPow (ZMod 11) 11).expand 11 (by decide) := by
    calc (eulerProd (ZMod 11)) ^ 121 = ((eulerProd (ZMod 11)) ^ 11) ^ 11 := by ring
      _ = ((eulerProd (ZMod 11)).expand 11 (by decide)) ^ 11 := by rw [h11]
      _ = ((eulerProd (ZMod 11)) ^ 11).expand 11 (by decide) := by rw [map_pow]
      _ = (eulerProdPow (ZMod 11) 11).expand 11 (by decide) := by rw [eulerProd_pow_prime_zmod]
  have hDelta5 : (tauGenFun (ZMod 11)) ^ 5 =
      (eulerProdPow (ZMod 11) 11).expand 11 (by decide) *
        (X ^ 5 * partitionGenFun (ZMod 11)) := by
    calc (tauGenFun (ZMod 11)) ^ 5
        = X ^ 5 * (eulerProd (ZMod 11)) ^ 120 := by
            rw [tauGenFun, mul_pow, ← pow_mul]
      _ = X ^ 5 * (eulerProd (ZMod 11)) ^ 120 *
            (eulerProd (ZMod 11) * partitionGenFun (ZMod 11)) := by
            rw [eulerProd_mul_partitionGenFun, mul_one]
      _ = (eulerProd (ZMod 11)) ^ 121 * (X ^ 5 * partitionGenFun (ZMod 11)) := by ring
      _ = (eulerProdPow (ZMod 11) 11).expand 11 (by decide) *
            (X ^ 5 * partitionGenFun (ZMod 11)) := by rw [h121]
  have hu : uOp 11 (X ^ 5 * partitionGenFun (ZMod 11)) = 0 := by
    have h0 := uOp_tauGenFun_pow_five_mod11
    rw [hDelta5, uOp_mul_expand (p := 11) (by decide)] at h0
    exact (isUnit_eulerProdPow (ZMod 11) (k := 11) (by decide)).mul_left_cancel (by rwa [mul_zero])
  ext n
  have h := congrArg (PowerSeries.coeff (n + 1)) hu
  rw [coeff_uOp, map_zero, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)] at h
  rw [coeff_dissect, map_zero]
  rwa [show 11 * (n + 1) - 5 = 11 * n + 6 by omega] at h

/-- **Ramanujan's Third Partition Congruence** (arithmetic divisibility form, MS p. 13, eq. `(9.6)`):
`11 ∣ p(11n + 6)` for all `n : ℕ`.

Catalog ID: LN_p147_eq9_6 -/
theorem partitionCount_eleven_mul_add_six_dvd (n : ℕ) :
    11 ∣ partitionCount (11 * n + 6) := by
  have h := congrArg (PowerSeries.coeff n) dissect_partitionGenFun_mod11
  rw [coeff_dissect_partitionGenFun, map_zero] at h
  exact (ZMod.natCast_eq_zero_iff (partitionCount (11 * n + 6)) 11).mp h

end Mod11Congruence

end LostNotebook.PartitionTau
