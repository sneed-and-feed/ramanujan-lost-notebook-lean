# Gate 2 Lean 4 Audit Report — **PASS**

- **Timestamp (UTC)**: `2026-12-10T20:01:46Z`
- **Repository**: `C:\Users\x\Documents\antigravity\ramanujan-lost-notebook-lean`
- **Git HEAD**: `uncommitted / N/A`
- **Strict Mode**: `True`

## Summary

| Check | Status | Details |
|---|---|---|
| 1. Forbidden Tokens | PASS | 7 `.lean` files scanned, 0 violations |
| 2. Catalog ID Traceability | PASS | 28 tags checked across 2 Wave files (99/103 catalog entries `CAS_PASS`), 0 violations |
| 3. `#print axioms` Audit | PASS | 264 public theorems across 7 modules, 0 violations |

## Informational: Untagged Public Wave Theorems

- `LostNotebook/FortyIdentities/Basic.lean:37` — `theorem isUnit_ramanujanChi`
- `LostNotebook/FortyIdentities/Basic.lean:42` — `theorem constantCoeff_negSubst`
- `LostNotebook/FortyIdentities/Basic.lean:48` — `theorem isUnit_negSubst_iff`
- `LostNotebook/FortyIdentities/Basic.lean:53` — `theorem isUnit_expand_iff`
- `LostNotebook/FortyIdentities/Basic.lean:59` — `theorem isUnit_ramanujanPhi`
- `LostNotebook/FortyIdentities/Basic.lean:64` — `theorem isUnit_ramanujanPsi`
- `LostNotebook/FortyIdentities/Basic.lean:68` — `theorem expand_expand_eq`
- `LostNotebook/FortyIdentities/Basic.lean:86` — `theorem expand_eulerProdPow`
- `LostNotebook/FortyIdentities/Basic.lean:91` — `theorem negSubst_expand_even`
- `LostNotebook/FortyIdentities/Basic.lean:98` — `theorem negSubst_expand_odd`
- `LostNotebook/FortyIdentities/Basic.lean:113` — `theorem map_negSubst`
- `LostNotebook/FortyIdentities/Basic.lean:118` — `theorem map_expand`
- `LostNotebook/FortyIdentities/Basic.lean:127` — `theorem negSubst_ramanujanChi_mul_eulerProdPow_two`
- `LostNotebook/FortyIdentities/Basic.lean:132` — `theorem ramanujanChi_mul_eulerProd_mul_eulerProdPow_four`
- `LostNotebook/FortyIdentities/Basic.lean:152` — `theorem negSubst_eulerProd_eq`
- `LostNotebook/FortyIdentities/Basic.lean:160` — `theorem eulerProd_mul_negSubst_eulerProd`
- `LostNotebook/FortyIdentities/Basic.lean:170` — `theorem negSubst_ramanujanPhi_mul_eulerProdPow_two`
- `LostNotebook/FortyIdentities/Basic.lean:179` — `theorem negSubst_ramanujanPsi_mul_eulerProdPow_two`
- `LostNotebook/FortyIdentities/Basic.lean:197` — `theorem negSubst_ramanujanPsi_eq_jtpPowSeries`
- `LostNotebook/FortyIdentities/Basic.lean:222` — `theorem ramanujanPsi_mul_negSubst_ramanujanPhi_expand_two`
- `LostNotebook/FortyIdentities/Basic.lean:249` — `theorem negSubst_ramanujanChi_sq_mul_ramanujanPsi`
- `LostNotebook/FortyIdentities/Basic.lean:260` — `theorem eq_mul_inv_of_mul_eq`
- `LostNotebook/FortyIdentities/Basic.lean:278` — `theorem eq_one_of_mul_expand_eq_one`
- `LostNotebook/FortyIdentities/Basic.lean:325` — `theorem eq_zero_of_eq_X_pow_mul_expand`
- `LostNotebook/FortyIdentities/Basic.lean:345` — `theorem eq_zero_of_coupled_expand`
- `LostNotebook/FortyIdentities/Basic.lean:376` — `theorem eq_zero_of_unit_mul_eq_mul_X_pow_mul_expand`
- `LostNotebook/FortyIdentities/Basic.lean:434` — `theorem coeff_theta1D_eq_finsum`
- `LostNotebook/FortyIdentities/Basic.lean:439` — `theorem expand_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:459` — `theorem negSubst_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:491` — `theorem coeff_theta1D_mul_eq_finsum`
- `LostNotebook/FortyIdentities/Basic.lean:547` — `theorem coeff_X_pow_mul_theta1D_mul_eq_finsum`
- `LostNotebook/FortyIdentities/Basic.lean:564` — `theorem finsum_eq_zero_of_involutive`
- `LostNotebook/FortyIdentities/Basic.lean:576` — `theorem finsum_eq_finsum_pred`
- `LostNotebook/FortyIdentities/Basic.lean:599` — `theorem finsum_split_fin`
- `LostNotebook/FortyIdentities/Basic.lean:618` — `theorem finsum_split_pred`
- `LostNotebook/FortyIdentities/Basic.lean:631` — `theorem finsum_pred_eq_finsum_pred`
- `LostNotebook/FortyIdentities/Basic.lean:825` — `theorem rogersG_mul_eulerProd_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:844` — `theorem rogersH_mul_eulerProd_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:863` — `theorem negSubst_rogersG_mul_eulerProd_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:869` — `theorem negSubst_rogersH_mul_eulerProd_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:875` — `theorem eulerProd_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:921` — `theorem ramanujanPhi_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:960` — `theorem negSubst_ramanujanPhi_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:978` — `theorem two_mul_ramanujanPsi_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:1017` — `theorem negSubst_ramanujanPsi_eq_theta1D`
- `LostNotebook/FortyIdentities/Basic.lean:1585` — `theorem ramanujanPsi_mul_negSubst_ramanujanPhi_expand_eight`
- `LostNotebook/FortyIdentities/Basic.lean:1904` — `theorem theta_psi2_phi5_identity`
- `LostNotebook/FortyIdentities/Basic.lean:3056` — `theorem eulerProd_dissect_five`

## Check 3 Axioms Summary

Axioms observed across public theorems:

- `Classical.choice`: 255 (allowed)
- `Quot.sound`: 263 (allowed)
- `propext`: 263 (allowed)
