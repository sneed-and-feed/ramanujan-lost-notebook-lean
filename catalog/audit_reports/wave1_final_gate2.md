# Gate 2 Lean 4 Audit Report — **PASS**

- **Timestamp (UTC)**: `2026-12-10T20:44:49Z`
- **Repository**: `C:\Users\x\Documents\antigravity\ramanujan-lost-notebook-lean`
- **Git HEAD**: `uncommitted / N/A`
- **Strict Mode**: `True`

## Summary

| Check | Status | Details |
|---|---|---|
| 1. Forbidden Tokens | PASS | 17 `.lean` files scanned, 0 violations |
| 2. Catalog ID Traceability | PASS | 109 tags checked across 11 Wave files (99/103 catalog entries `CAS_PASS`), 0 violations |
| 3. `#print axioms` Audit | PASS | 472 public theorems across 17 modules, 0 violations |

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
- `LostNotebook/FortyIdentities/ModularEta.lean:93` — `theorem negSubst_ramanujanPhi_eq_eulerProdPow_mul_chi_sq`
- `LostNotebook/FortyIdentities/ModularEta.lean:99` — `theorem ramanujanPsi_mul_negSubst_chi_sq`
- `LostNotebook/FortyIdentities/ModularEta.lean:109` — `theorem eulerProdPow_two_mul_inv_chiNeg_sq`
- `LostNotebook/FortyIdentities/ModularEta.lean:1092` — `theorem ln_p236_id20_theta_int`
- `LostNotebook/FortyIdentities/ModularEta.lean:4192` — `theorem ln_p236_id23_theta_int`
- `LostNotebook/FortyIdentities/SlipsAndCorrected.lean:143` — `theorem eulerProd_eq_jtpPowSeries_three_one`
- `LostNotebook/FortyIdentities/SlipsAndCorrected.lean:993` — `theorem ln_p237_id18_slip_sub_corrected`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:54` — `theorem constantCoeff_sigmaGen`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:60` — `theorem constantCoeff_eisensteinP`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:65` — `theorem constantCoeff_eisensteinQ`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:70` — `theorem constantCoeff_eisensteinR`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:74` — `theorem smul_eq_natCast_mul`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:78` — `theorem smul_eq_intCast_mul`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:82` — `theorem smul_eq_ofNat_mul`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:87` — `theorem coeff_ofNat_powerSeries`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:94` — `theorem qDeriv_ofNat`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:102` — `theorem qDeriv_ofNat_mul`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:107` — `theorem map_sigmaGen`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:113` — `theorem map_eisensteinP`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:121` — `theorem map_eisensteinQ`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:129` — `theorem map_eisensteinR`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:137` — `theorem map_qDeriv`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:143` — `theorem powerSeries_eq_of_map_intCast_complex`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:151` — `theorem intCast_mul_cancel_powerSeries`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:173` — `theorem qExpansion_E4_eq_eisensteinQ`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:183` — `theorem qExpansion_E6_eq_eisensteinR`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:193` — `theorem qExpansion_E8_eq`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:204` — `theorem qExpansion_E10_eq`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:215` — `theorem qExpansion_691_smul_E12_eq`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:227` — `theorem qExpansion_E14_eq`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:261` — `theorem qExpansion_E2_eq_eisensteinP`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:344` — `theorem qExpansion_normalizedDerivOfComplex`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:619` — `theorem twelve_mul_qDeriv_eisensteinP`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:646` — `theorem three_mul_qDeriv_eisensteinQ`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:678` — `theorem two_mul_qDeriv_eisensteinR`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:794` — `theorem tauGenFun_eq_qDeriv2_sigma7_sub`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:811` — `theorem mul_sigma11_sub_tauGenFun`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:821` — `theorem mul_qDeriv3_sigma5_sub_tauGenFun`
- `LostNotebook/PartitionTau/EisensteinIdentities.lean:1250` — `theorem sigma11_sub_expand2_eq`
- `LostNotebook/PartitionTau/Mod11.lean:157` — `theorem tauGenFun_pow_five_eq_qDeriv_mod11`
- `LostNotebook/PartitionTau/Mod11.lean:234` — `theorem uOp_tauGenFun_pow_five_mod11`
- `LostNotebook/PartitionTau/Mod5.lean:45` — `theorem expand_expand_eq`
- `LostNotebook/PartitionTau/Mod5.lean:63` — `theorem map_expand_eq`
- `LostNotebook/PartitionTau/Mod5.lean:92` — `theorem coeff_scalePS`
- `LostNotebook/PartitionTau/Mod5.lean:97` — `theorem scalePS_X`
- `LostNotebook/PartitionTau/Mod5.lean:104` — `theorem scalePS_C`
- `LostNotebook/PartitionTau/Mod5.lean:108` — `theorem scalePS_expand_of_pow_eq_one`
- `LostNotebook/PartitionTau/Mod5.lean:116` — `theorem scalePS_qPochhammerInf`
- `LostNotebook/PartitionTau/Mod5.lean:135` — `theorem qPochhammer_pow_prime_zmod`
- `LostNotebook/PartitionTau/Mod5.lean:153` — `theorem eulerProd_pow_prime_zmod`
- `LostNotebook/PartitionTau/Mod5.lean:242` — `theorem eulerProd_pow_prime_sq_zmod`
- `LostNotebook/PartitionTau/Mod5.lean:311` — `theorem eulerProd_cyclotomic_prod`
- `LostNotebook/PartitionTau/Mod5.lean:497` — `theorem mul_sum_expand_eq_dissectMat_mulVec`
- `LostNotebook/PartitionTau/Mod5.lean:569` — `theorem mul_adjugate_dissectMat`
- `LostNotebook/PartitionTau/Mod5.lean:592` — `theorem prod_scalePS_eq_det_dissectMat`
- `LostNotebook/PartitionTau/Mod5.lean:759` — `theorem dissect_eulerProd_pow_four_mod5`
- `LostNotebook/PartitionTau/Mod5.lean:880` — `theorem eulerProd_dissect_five`
- `LostNotebook/PartitionTau/Mod5.lean:938` — `theorem eulerProd_dissect_five_prod`
- `LostNotebook/PartitionTau/Mod7.lean:69` — `theorem dissect_eulerProd_pow_six_mod7`
- `LostNotebook/PartitionTau/Mod7.lean:230` — `theorem eulerProd_dissect_seven`
- `LostNotebook/PartitionTau/Mod7.lean:305` — `theorem eulerProd_dissect_seven_relations`
- `LostNotebook/PartitionTau/Mod7.lean:1097` — `theorem dissect_partitionGenFun_mod49_of_mem`
- `LostNotebook/PartitionTau/TauCongruences.lean:141` — `theorem eulerProd_pow_prime_zmod`
- `LostNotebook/PartitionTau/TauCongruences.lean:190` — `theorem eulerProd_pow_25_zmod25`
- `LostNotebook/PartitionTau/TauCongruences.lean:551` — `theorem tauGenFun_zmod5_eq_qDeriv_sigma1`
- `LostNotebook/PartitionTau/TauCongruences.lean:598` — `theorem dissect_5_0_tauGenFun_zmod5`
- `LostNotebook/PartitionTau/TauCongruences.lean:617` — `theorem tauGenFun_zmod25_eq`
- `LostNotebook/PartitionTau/TauCongruences.lean:756` — `theorem tauGenFun_zmod7_eq_qDeriv_sigma3`
- `LostNotebook/PartitionTau/TauCongruences.lean:791` — `theorem dissect_7_0_tauGenFun_zmod7`
- `LostNotebook/PartitionTau/TauCongruences.lean:831` — `theorem ramanujanTau_mod_7_of_qnr`
- `LostNotebook/PartitionTau/TauCongruences.lean:845` — `theorem dissect_7_6_tauGenFun_zmod7`
- `LostNotebook/PartitionTau/TauCongruences.lean:1214` — `theorem dissect_2_1_tau_sub_sigma11_zmod176896`
- `LostNotebook/PartitionTau/TauCongruences.lean:1230` — `theorem dissect_2_1_tau_sub_sigma11_zmod256`

## Check 3 Axioms Summary

Axioms observed across public theorems:

- `Classical.choice`: 458 (allowed)
- `Quot.sound`: 470 (allowed)
- `propext`: 471 (allowed)
