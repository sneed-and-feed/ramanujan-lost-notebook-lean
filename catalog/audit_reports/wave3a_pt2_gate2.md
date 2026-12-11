# Gate 2 Lean 4 Audit Report — **PASS**

- **Timestamp (UTC)**: `2026-12-11T04:35:09Z`
- **Repository**: `C:\Users\x\Documents\antigravity\ramanujan-lost-notebook-lean`
- **Git HEAD**: `0aaf9b8`
- **Strict Mode**: `True`

## Summary

| Check | Status | Details |
|---|---|---|
| 1. Forbidden Tokens | PASS | 2 `.lean` files scanned, 0 violations |
| 2. Catalog ID Traceability | PASS | 24 tags checked across 2 Wave files (266/300 catalog entries `CAS_PASS`), 0 violations |
| 3. `#print axioms` Audit | PASS | 515 public theorems across 2 modules, 0 violations |

## Informational: Untagged Public Wave Theorems

- `LostNotebook/Wave3/FalseTheta.lean:727` — `theorem qPochhammer_neg_eq_sum_qBinom`
- `LostNotebook/Wave3/FalseTheta.lean:893` — `theorem p006_pt_03_param`
- `LostNotebook/Wave3/PartialThetaMod3.lean:62` — `theorem coeff_partialThetaPsi`
- `LostNotebook/Wave3/PartialThetaMod3.lean:66` — `theorem coeff_partialThetaPsi_triNat`
- `LostNotebook/Wave3/PartialThetaMod3.lean:75` — `theorem coeff_partialThetaPsi_of_not_triNat`
- `LostNotebook/Wave3/PartialThetaMod3.lean:80` — `theorem partialThetaPsi_one`
- `LostNotebook/Wave3/PartialThetaMod3.lean:170` — `theorem dissect_two_partialThetaPsi`
- `LostNotebook/Wave3/PartialThetaMod3.lean:476` — `theorem qDiffLHS_eq_qDiffRHS`
- `LostNotebook/Wave3/PartialThetaMod3.lean:522` — `theorem master_mod3_T`

## Check 3 Axioms Summary

Axioms observed across public theorems:

- `Classical.choice`: 506 (allowed)
- `Quot.sound`: 514 (allowed)
- `propext`: 514 (allowed)
