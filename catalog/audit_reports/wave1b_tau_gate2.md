# Gate 2 Lean 4 Audit Report — **PASS**

- **Timestamp (UTC)**: `2026-12-10T19:52:14Z`
- **Repository**: `C:\Users\x\Documents\antigravity\ramanujan-lost-notebook-lean`
- **Git HEAD**: `uncommitted / N/A`
- **Strict Mode**: `True`

## Summary

| Check | Status | Details |
|---|---|---|
| 1. Forbidden Tokens | PASS | 7 `.lean` files scanned, 0 violations |
| 2. Catalog ID Traceability | PASS | 38 tags checked across 2 Wave files (99/103 catalog entries `CAS_PASS`), 0 violations |
| 3. `#print axioms` Audit | PASS | 244 public theorems across 7 modules, 0 violations |

## Informational: Untagged Public Wave Theorems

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

- `Classical.choice`: 244 (allowed)
- `Quot.sound`: 244 (allowed)
- `propext`: 244 (allowed)
