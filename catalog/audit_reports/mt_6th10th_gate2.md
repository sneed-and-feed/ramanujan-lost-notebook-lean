# Gate 2 Lean 4 Audit Report — **PASS**

- **Timestamp (UTC)**: `2026-12-11T00:47:10Z`
- **Repository**: `C:\Users\x\Documents\antigravity\ramanujan-lost-notebook-lean`
- **Git HEAD**: `4a26f8e`
- **Strict Mode**: `True`

## Summary

| Check | Status | Details |
|---|---|---|
| 1. Forbidden Tokens | PASS | 2 `.lean` files scanned, 0 violations |
| 2. Catalog ID Traceability | PASS | 4 tags checked across 2 Wave files (180/200 catalog entries `CAS_PASS`), 0 violations |
| 3. `#print axioms` Audit | PASS | 369 public theorems across 2 modules, 0 violations |

## Informational: Untagged Public Wave Theorems

- `LostNotebook/MockTheta/SixthOrder.lean:58` — `theorem coeff_omegaDiff`
- `LostNotebook/MockTheta/SixthOrder.lean:62` — `theorem omegaDiff_add`
- `LostNotebook/MockTheta/SixthOrder.lean:66` — `theorem omegaDiff_sub`
- `LostNotebook/MockTheta/SixthOrder.lean:71` — `theorem cubicSign_spec`
- `LostNotebook/MockTheta/SixthOrder.lean:92` — `theorem omegaDiff_spec`
- `LostNotebook/MockTheta/SixthOrder.lean:222` — `theorem gamma6_eq_cyclotomic_sum`
- `LostNotebook/MockTheta/SixthOrder.lean:379` — `theorem ramanujanPsi_dissect_three`
- `LostNotebook/MockTheta/SixthOrder.lean:618` — `theorem ramanujanPsi_cubic_norm`
- `LostNotebook/MockTheta/SixthOrder.lean:792` — `theorem omegaDiff_inv_ramanujanPsi`
- `LostNotebook/MockTheta/SixthOrder.lean:853` — `theorem LN_p013_mt6_05_implies_06`
- `LostNotebook/MockTheta/SixthOrder.lean:1351` — `theorem gamma6_bailey_pair`
- `LostNotebook/MockTheta/SixthOrder.lean:1479` — `theorem eulerProd_mul_gamma6`
- `LostNotebook/MockTheta/SixthOrder.lean:1548` — `theorem legendreLambert3_eq_lambert_psSum`
- `LostNotebook/MockTheta/SixthOrder.lean:1640` — `theorem ramanujanChi_mul_eulerProd_eq_phiNeg_expand_two`
- `LostNotebook/MockTheta/SixthOrder.lean:1814` — `theorem dissect_three_two_ramanujanPsi_mul_psi6`
- `LostNotebook/MockTheta/SixthOrder.lean:1872` — `theorem X_mul_dissect_three_one_ramanujanPsi_mul_psi6`
- `LostNotebook/MockTheta/SixthOrder.lean:2080` — `theorem expand_expand_eq`
- `LostNotebook/MockTheta/SixthOrder.lean:2101` — `theorem LN_p013_mt6_05_iff_hecke_d0`
- `LostNotebook/MockTheta/SixthOrder.lean:2176` — `theorem ramanujanChi_sq_mul_negSubst_ramanujanPhi_mul_psi_expand_two`
- `LostNotebook/MockTheta/SixthOrder.lean:2856` — `theorem fTheta_X_X_sq_eq_bilat`
- `LostNotebook/MockTheta/TenthOrder.lean:41` — `theorem coeff_one_mul`
- `LostNotebook/MockTheta/TenthOrder.lean:46` — `theorem coeff_zero_mul'`
- `LostNotebook/MockTheta/TenthOrder.lean:49` — `theorem Low.mul`
- `LostNotebook/MockTheta/TenthOrder.lean:55` — `theorem Low.add`
- `LostNotebook/MockTheta/TenthOrder.lean:59` — `theorem Low.sub`
- `LostNotebook/MockTheta/TenthOrder.lean:63` — `theorem low_one`
- `LostNotebook/MockTheta/TenthOrder.lean:65` — `theorem low_X_pow`
- `LostNotebook/MockTheta/TenthOrder.lean:69` — `theorem Low.neg`
- `LostNotebook/MockTheta/TenthOrder.lean:72` — `theorem low_invOfUnit`
- `LostNotebook/MockTheta/TenthOrder.lean:86` — `theorem low_expand`
- `LostNotebook/MockTheta/TenthOrder.lean:95` — `theorem low_qPochhammerInf`
- `LostNotebook/MockTheta/TenthOrder.lean:136` — `theorem coeff_zero_X10`
- `LostNotebook/MockTheta/TenthOrder.lean:139` — `theorem low_chi10`
- `LostNotebook/MockTheta/TenthOrder.lean:155` — `theorem low_ramanujanPsi`
- `LostNotebook/MockTheta/TenthOrder.lean:160` — `theorem low_mt10Id3RHS`
- `LostNotebook/MockTheta/TenthOrder.lean:182` — `theorem low_omegaDiff_chi10`
- `LostNotebook/MockTheta/TenthOrder.lean:188` — `theorem low_X10_expand`
- `LostNotebook/MockTheta/TenthOrder.lean:221` — `theorem mt10Id3Corrected_low`
- `LostNotebook/MockTheta/TenthOrder.lean:230` — `theorem mt10Id3SlipLHS_sub_correctedLHS`
- `LostNotebook/MockTheta/TenthOrder.lean:598` — `theorem dissect_four_one_phiNeg_mul_phi10`
- `LostNotebook/MockTheta/TenthOrder.lean:660` — `theorem dissect_four_three_phiNeg_mul_psi10`
- `LostNotebook/MockTheta/TenthOrder.lean:923` — `theorem X_mul_dissect_four_three_phiNeg_mul_phi10`
- `LostNotebook/MockTheta/TenthOrder.lean:1204` — `theorem dissect_four_one_phiNeg_mul_psi10`
- `LostNotebook/MockTheta/TenthOrder.lean:1448` — `theorem dissect_two_one_LN_p009_mt10_05`
- `LostNotebook/MockTheta/TenthOrder.lean:1545` — `theorem dissect_two_one_LN_p009_mt10_06`
- `LostNotebook/MockTheta/TenthOrder.lean:1639` — `theorem X_mul_dissect_three_one_phiNeg_mul_phi10`
- `LostNotebook/MockTheta/TenthOrder.lean:1810` — `theorem dissect_three_two_phiNeg_mul_psi10`
- `LostNotebook/MockTheta/TenthOrder.lean:2015` — `theorem X_mul_dissect_three_two_psi_mul_X10`
- `LostNotebook/MockTheta/TenthOrder.lean:2260` — `theorem dissect_three_one_psi_mul_chi10`

## Check 3 Axioms Summary

Axioms observed across public theorems:

- `Classical.choice`: 368 (allowed)
- `Quot.sound`: 369 (allowed)
- `propext`: 369 (allowed)
