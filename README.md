# Ramanujan's Lost Notebook in Lean 4

Machine-checked formalization of **Wave 1 + Wave 2 + Wave 3A** (plus **Phase C** modular refactoring & **Phase D** full Section 1 triage) of *The Lost Notebook and Other Unpublished Papers* by Srinivasa Ramanujan in **Lean 4.36.0** + **Mathlib4 `v4.36.0`**, backed by a two-gate verification pipeline:

1. **Gate 1 (CAS Gate — `tools/cas_gate.py`)**: Every cataloged identity is transcribed directly from rendered manuscript page crops and checked symbolically as an exact formal Puiseux/Laurent power series (to $O(q^{50})$ or higher, up to $O(q^{105})$ for level 94) plus optional 50-digit `mpmath` numerical cross-checks.
2. **Gate 2 (Lean 4 Kernel & Audit Gate — `lake build` + `tools/audit_lean.py --strict`)**: Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`native_decide`, zero compiler warnings or `Try this: ring_nf` hints, 100% `Catalog ID:` traceability (strictly attached to proved `theorem`/`lemma` declarations) against `catalog/pages/*.json`, and `#print axioms` verification restricting every public theorem strictly to `{propext, Classical.choice, Quot.sound}`.

---

## Toolchain & Setup

- **Lean**: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- **Mathlib4**: pinned to `rev = "v4.36.0"` in `lakefile.toml`
- **Build options**: `pp.unicode.fun = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`, Lean 4.36 `module` system (`public import`, `@[expose] public section`)

### Build & Verification Commands

```bash
# Download prebuilt Mathlib4 v4.36.0 oleans (do not build Mathlib from scratch)
lake exe cache get

# Build the entire library (Core + FortyIdentities + PartitionTau + MockTheta + ContinuedFractions + Wave3)
lake build

# Gate 1: Run CAS verification over all 300 catalog entries (7 catalogs)
python tools/cas_gate.py --all --order 50 --strict

# Gate 2: Run full strict Lean 4 audit (forbidden tokens, catalog traceability, #print axioms)
python tools/audit_lean.py --strict --report-name wave3a_final_gate2
```

---

## Wave 1 + Wave 2 + Wave 3A Verification Summary

| Metric | Result |
|---|---|
| Catalog entries CAS-verified (`catalog/pages/*.json`) | **300 / 300** (`266` `CAS_PASS`, `16` `RAMANUJAN_SLIP` with `16 / 16` corrected forms `CAS_PASS`, `18` `TIER3_ISOLATED`, `0` `OCR_RETRY`) |
| Catalog entries formally proved/disproved in Lean 4 | **209 / 282** formalizable (**209 / 300** total; **321** verified `Catalog ID:` theorem tags) |
| Manuscript slips formally disproved in Lean 4 | **16 / 16** (**100%** of all cataloged slips; **12 / 16** also proved in corrected form in Lean 4) |
| Public theorems audited via `#print axioms` | **1,498** across **89** `.lean` files (strictly `{propext, Classical.choice, Quot.sound}`) |
| Errors / Warnings / `ring_nf` hints / `sorry` / Custom axioms / `native_decide` | **0 / 0 / 0 / 0 / 0 / 0** |

### Per-Area Coverage Breakdown

| Wave & Area | Catalog File | Total | `TIER3_ISOLATED` | Formalizable | Lean Proved / Disproved | Slips Disproved |
|---|---|---:|---:|---:|---:|---:|
| Wave 1A — Forty Identities | `forty_identities.json` | 42 | 0 | 42 | **21 / 42** | 3 / 3 |
| Wave 1B — `p(n)` & `τ(n)` | `partition_tau.json` | 61 | 0 | 61 | **49 / 61** | 1 / 1 |
| Wave 2A — Mock Theta Functions | `mock_theta.json` | 52 | 4 | 48 | **25 / 48** | 3 / 3 |
| Wave 2B — `q`-Continued Fractions | `q_continued_fractions.json` | 45 | 3 | 42 | **42 / 42** | 6 / 6 |
| Wave 3A — Partial & False Theta | `lost_notebook_partial_theta.json` | 30 | 0 | 30 | **27 / 30** | 3 / 3 |
| Wave 3A — `q`-Series & Lambert | `lost_notebook_qseries_lambert.json` | 29 | 0 | 29 | **25 / 29** | 0 / 0 |
| Wave 3A — Modular Equations & Dissections | `lost_notebook_modular_eqs.json` | 41 | 11 | 30 | **20 / 30** | 0 / 0 |
| **Total** | **7 catalog files** | **300** | **18** | **282** | **209 / 282** | **16 / 16** |

---

## Formally Disproved Manuscript Slips (16 / 16)

Every `RAMANUJAN_SLIP` entry across Waves 1, 2, and 3 is formally disproved in Lean 4 via exact coefficient discrepancy proofs (zero `native_decide`):

1. **`LN_p237_id08`** (`FortyIdentities/SlipsAndCorrected.lean`): omitted minus sign between RHS fractions (discrepancy `-4` at $q^3$ + juxtaposition disproof at $q^0$).
2. **`LN_p237_id14`** (`FortyIdentities/SlipsAndCorrected.lean`): copying typos $G(x^{19}) G(x^4)$ and $\chi(-x^4)$ (discrepancy `-1` at $q^2$ + partial-fix disproof at $q^4$).
3. **`LN_p237_id18`** (`FortyIdentities/SlipsAndCorrected.lean`): copying typo $H(-x^{19})$ (vanishes through $q^{60}$, exact discrepancy `+2` at $q^{61}$).
4. **`LN_p148_eq9_8c`** (`PartitionTau/Mod11.lean`): handwritten slip $x\,dR/dx \neq (PR - Q)/2$ (discrepancy `-120` at $q^1$) **+ corrected proof** $x\,dR/dx = (PR - Q^2)/2$.
5. **`LN_p131_mt5_02_slip`** (`MockTheta/FifthOrder/Slips.lean`): Last Letter p. 131 Group 0 sign slip $f_0(q) + 2F_0(q^2) - 2 \neq \phi(-q)G(q)$ (discrepancy `+2` at $q^1$) **+ corrected proof**.
6. **`LN_p131_mt5_03_slip`** (`MockTheta/FifthOrder/Slips.lean`): Last Letter p. 131 Group 0 companion slip $\phi_0(-q^2) + \psi_0(q) \neq \phi(-q)G(q)$ (discrepancy `+2` at $q^1$) **+ corrected proof**.
7. **`LN_p009_mt10_03_slip`** (`MockTheta/TenthOrder/SlipDisproof.lean`): Lost Notebook p. 9 identity (3) sign slip (`+` written for `-` before $\omega$-difference of $\chi_{10}$; discrepancy `-2` at $q^1$).
8. **`LN_p364_eq7a`** (`ContinuedFractions/RogersRamanujanCF/Core.lean`): Book p. 364 eq. (7a) denominator slip ($f(-x)$ for $f(-x^5)$) **+ corrected proof**.
9. **`LN_p050_dissect2_u1`** (`ContinuedFractions/RogersRamanujanCF/Dissections.lean`): Book p. 50 2-dissection $u$-series slip **+ corrected proof**.
10. **`LN_p050_dissect2_v1`** (`ContinuedFractions/RogersRamanujanCF/Dissections.lean`): Book p. 50 2-dissection $v$-series slip **+ corrected proof**.
11. **`LN_p057_rec_slip`** (`ContinuedFractions/RogersRamanujanCF/Finite.lean`): Book p. 57 finite CF recurrence slip **+ corrected proof**.
12. **`LN_p366_eq15b1`** (`ContinuedFractions/CubicCF/Modular.lean`): Book p. 366 cubic CF eq. (15b1) denominator slip ($\psi(q^3)$ for $\psi(q^9)$; discrepancy `+1` at $q^2$) **+ corrected proof**.
13. **`LN_p366_eq15c1`** (`ContinuedFractions/CubicCF/Modular.lean`): Book p. 366 cubic CF eq. (15c1) denominator slip ($\phi(-q^3)$ for $\phi(-q^9)$; discrepancy `+2` at $q^3$) **+ corrected proof**.
14. **`LN_p038_pt_dissect_slip`** (`Wave3/PartialThetaMod3.lean`): Book p. 38 partial theta 3-dissection parameter-cubing slip ($\psi(x^9)$ written for $\psi_{a^3}(x^9)$; exact $[x^3]$ discrepancy $a^4 - a^2$ via `Low3`, giving $-3/16$ at $a = 1/2$) **+ corrected general-$a$ proof**.
15. **`LN_p038_pt_mod3_1_slip`** (`Wave3/PartialThetaMod3.lean`): Book p. 38 mod-3 identity (1) parameter-cubing slip ($\psi(x^9)$ written for $\psi_{a^3}(x^9)$; exact $[x^{10}]$ discrepancy $3(a^2 - a^4)$, giving $+9/32$ at $a = 1/2$) **+ corrected general-$a$ proof**.
16. **`LN_p038_pt_mod3_2_slip`** (`Wave3/PartialThetaMod3.lean`): Book p. 38 mod-3 identity (2) parameter-cubing slip ($\psi(x^9)$ written for $\psi_{a^3}(x^9)$; exact $[x^{10}]$ discrepancy $-3(a^2 - a^4)$, giving $-9/32$ at $a = 1/2$) **+ corrected general-$a$ proof**.

---

## Phase C Refactoring & Phase D Section 1 Triage Highlights

- **Phase C (Modular Architecture & Core Engine Promotion)**:
  - Promoted two reusable algebraic engines into `LostNotebook/Core/` (exported via root `LostNotebook.lean`): `Core/BilateralTheta.lean` (1,384 lines; canonical `fTheta`, positive JTP $0 < r < k$, `theta1D`, coset-splitting, involution cancellation, 2D bilateral parity-bijection engine) and `Core/LowCoeff.lean` (678 lines; exact degree-1/2/3 formal power-series coefficient calculus `Low`, `Low2`, `Low3` over arbitrary `[CommRing R]`).
  - Split `Core/HeckeReduction.lean` (4,359 -> 19-line umbrella) into `Core/HeckeBaileyPairs.lean` + `Core/HeckeSlice.lean`.
  - Split all large Wave 1/2 files (`FortyIdentities/{Basic,ModularEta39,ThetaDissection}`, `MockTheta/{ThirdOrder,FifthOrder,FifthOrderConjectures,SixthOrder,TenthOrder}`, `ContinuedFractions/{RogersRamanujanCF,CubicCF,GeneralizedCF}`) into focused ≤1,550-line submodules behind thin `module` + `public import` umbrellas, clearing every `Try this: ring_nf` hint while preserving 100% of original public APIs and Catalog IDs.
- **Phase D (90-Page Section 1 Triage & 300-Entry CAS Catalog)**:
  - Mapped all 90 pages of Section 1 (Book pp. 1–90 = PDF indices 36–125) in `catalog/wave3_triage_index.json` with 70 enhanced page crops (`work/pages/wave3/`), documenting that Book pp. 58–89 are crank/rank/level-11 partition worksheets & $p(n) \bmod \{2,3,5,7,11\}$ tables (p. 73 duplicates p. 65; p. 90 is Hardy's Sheet 42 note) and cleanly isolating Section 1's genuine analytic Tier 3 boundary.
  - Extended `tools/cas_gate.py` with 6 Wave 3 primitives (`fa_mock`, `fa_prod_inf`, `partial_theta`, `lambert_sum`, `bilat_1psi1`, `partial_prod_diff`) + exact `QSeries.cbrt`, verifying **100 new Wave 3 catalog entries** (`86` `CAS_PASS`, `3` `RAMANUJAN_SLIP`, `11` `TIER3_ISOLATED`, `0` `OCR_RETRY`) alongside all 200 Wave 1+2 entries (**300 / 300** passing at $O(q^{50})$ + 50-digit `mpmath`).

---

## Module Architecture

### 1. Shared Core Library (`LostNotebook/Core/**`, exported via `LostNotebook.lean`)
- **Wave 1 Core (`LostNotebook.Core`)**:
  - `Core/QPochhammer.lean`: Finite `qPochhammer` and formal infinite `qPochhammerInf`, `eulerProd`, `eulerProdPow`, shift/splitting/multisection lemmas, `eulerProd_eq_pentagonalSeries`, and analytic `ℂ` bridge (`qPochhammerInfC`, `eulerFunction_eq_qPochhammerInfC`, `dedekindEta_eq_qParam_mul_qPochhammerInfC`).
  - `Core/RamanujanTheta.lean`: `negSubst`, `ramanujanPhi`, `ramanujanPsi`, `ramanujanChi`, `ramanujanFNeg`, asymmetric and symmetric Jacobi Triple Product (`jacobi_triple_product`, `jacobi_triple_product_symm`), and Jacobi's cube identity (`jacobi_cube_identity`).
  - `Core/RogersRamanujan.lean`: `rogersG`, `rogersH`, `rogersGSum`, `rogersHSum`, generalized JTP specialization `jacobi_triple_product_pow` (for $0 < r < k$), $G(q) H(q) f(-q) = f(-q^5)$, and complete algebraic proofs of both Rogers–Ramanujan identities (`rogersGSum_eq_rogersG`, `rogersHSum_eq_rogersH`) over any commutative ring `R`.
  - `Core/PartitionTau.lean`: `dissect`, `uOp`, `partitionCount`, `partitionGenFun` (linked to `Nat.Partition`), `tauGenFun`, `ramanujanTau`, `qExpansion_discriminant_eq_tauGenFun`, formal Eisenstein series `eisensteinP`/`Q`/`R`, `sigmaGen`, and `qDeriv`.
- **Wave 2 & Phase C Core**:
  - `Core/HeineBailey.lean`: Division-free formal $q$-binomial theorem, Heine's 1st/2nd/3rd transformations, Rogers–Fine identity, $q$-Chu–Vandermonde, $q$-Pfaff–Saalschütz, Bailey's transform, and weak / 1-parameter / 2-parameter Bailey's Lemma over any commutative ring `R`.
  - `Core/AppellLerch.lean`: `psBilateralSum`, Appell–Lerch sums (`appellLerchPos`, `appellLerch`, `appellLerchSymm`), `heckeDoubleSum`, `fine_transform_zero`, `bailey_pair_limit*`, `unitBaileyPair`, and all **31 mock theta function definitions** (orders 3, 5, 6, 7, 10).
  - `Core/HeckeReduction.lean` (thin umbrella -> `HeckeBaileyPairs.lean`, `HeckeSlice.lean`): Formal Bailey inversion (`bailey_inversion_of_constantCoeff_zero`), parameter-shift lemmas, 9 Bailey pairs for 6th/10th-order mock theta functions, 8 Hecke-type double-sum representations (`phi6`, `psi6`, `rho6`, `sigma6`, `phi10`, `psi10`, `X10`, `chi10`), and the Hecke-to-Appell–Lerch master slice theorem `hecke121_slice_eq`.
  - `Core/BilateralTheta.lean`: Canonical `fTheta`, positive JTP (`0 < r < k`), `theta1D`, coset-splitting, sign-reversing involution cancellation, and 2D bilateral parity-bijection engine.
  - `Core/LowCoeff.lean`: Exact degree-1/2/3 formal power-series coefficient calculus (`Low`, `Low2`, `Low3`) over any commutative ring `R` for kernel-verified slip disproofs.
  - `Core/QContinuedFraction.lean`: Formal $q$-continued fraction convergence engine (`cfNum`, `cfDen`, `cf_det`, `cfConv`, `cfLimit`, `tendsto_cfConv_cfLimit`, `cfLimit_step`, `cfLimit_equiv`, `cfLimit_of_recurrence`), `rogersCF`, `cubicCF`, `gollitzGordonCF`, and `rogersCF_eq_rogersH_div_rogersG`.

### 2. Wave 1A: Ramanujan's Forty Identities (`LostNotebook/FortyIdentities/**`, Book pp. 236–237)
**21 / 42** catalog entries formalized (42 / 42 CAS-verified in `catalog/pages/forty_identities.json`):
- `Basic.lean` (umbrella -> `Basic/{ThetaEngine,WatsonIdentities,Level5Norm}.lean`, **8 IDs**): 2D bilateral theta-series engine, 5-dissection of $f(-q)$, and Watson algebraic identities `LN_p236_id01` ($G(x)^{11} H(x) - x^2 G(x) H(x)^{11} = 1 + 11 x (G(x)H(x))^6$), `LN_p236_id02`–`id04`, `LN_p237_id01`–`id04`.
- `ThetaDissection.lean` (umbrella -> `ThetaDissection/{IndexOne,IndexTwoThree}.lean`, **8 IDs**): `LN_p236_id06`–`id09`, `LN_p236_id12`–`id13`, `LN_p237_id05`–`id06` (both `[CommRing R]` cleared-denominator and `[Field K]` inverse forms).
- `SlipsAndCorrected.lean` (**3 manuscript slip disproofs**): `LN_p237_id08`, `LN_p237_id14`, `LN_p237_id18`.
- `ModularEta.lean` (umbrella -> `ModularEta19.lean`, `ModularEta39.lean` -> `ModularEta39/{Lattice,Proof}.lean`, **2 higher-level IDs** over arbitrary `[CommRing R]`): `LN_p236_id20` (level 19) and `LN_p236_id23` (level 39).

### 3. Wave 1B: Properties of `p(n)` and `τ(n)` (`LostNotebook/PartitionTau/**`, Book pp. 133–216)
**49 / 61** catalog entries formalized (61 / 61 CAS-verified in `catalog/pages/partition_tau.json`; all 84 pages indexed in `catalog/section3_index.json`):
- `Mod5.lean` (**5 IDs**): `LN_p135_eq1_5`, `LN_p136_eq1_8` ($5 \mid p(5n+4)$), `LN_p138_eq3_3`, `LN_p139_eq3_7` ($25 \mid p(25n+24)$), and `LN_p140_eq4_7` (Ramanujan's "most beautiful identity" $\sum p(5n+4) x^n = 5 f(-x^5)^5 / f(-x)^6$ over any `CommRing R`).
- `Mod7.lean` (**6 IDs**): `LN_p140_eq5_8` ($7 \mid p(7n+5)$), `LN_p145_eq8_3` ($\sum p(7n+5) x^n = 7 f(-x^7)^3 / f(-x)^4 + 49 x f(-x^7)^7 / f(-x)^8$), and all four mod-49 congruences `LN_p144_eq7_8a`–`7_8d` ($49 \mid p(49n+r)$ for $r \in \{19, 33, 40, 47\}$).
- `Mod11.lean` (**4 IDs**): `LN_p147_eq9_6` ($11 \mid p(11n+6)$), Ramanujan's differential equations `LN_p148_eq9_8a`, `LN_p148_eq9_8b`, corrected `LN_p148_eq9_8c`, plus formal disproof of Ramanujan's handwritten slip $x\,dR/dx \neq (PR - Q)/2$.
- `EisensteinIdentities.lean` (**12 IDs**): `LN_p135_eq1_1`, `LN_p135_eq1_4`, `LN_p138_eq3_2`, `LN_p140_eq5_1`, `LN_p140_eq5_4a`, `LN_p140_eq5_4b`, `LN_p143_eq7_1b`, `LN_p143_eq7_1c`, `LN_p147_eq9_1a`, `LN_p147_eq9_1b`, `LN_p152_eq12_psi8`, `LN_p153_eq13_1`, plus $E_2\text{--}E_{14} / \Delta$ $q$-expansion bridges and the $\Gamma_0(2)$ Sturm-bound theorem.
- `TauCongruences.lean` (**24 IDs**): `LN_p135_eq1_5`, `LN_p135_eq1_6`, `LN_p136_eq2_1`, `LN_p138_eq3_3`, `LN_p138_eq3_5`, `LN_p139_eq4_2`, `LN_p141_eq6_2`, `LN_p150_eq10_5`, `LN_p152_eq12_1a`, `LN_p152_eq12_1b`, `LN_p153_eq12_3a`, `LN_p153_eq12_3b`, `LN_p153_eq12_4d`, `LN_p153_eq12_5c`, `LN_p153_eq12_6c`, `LN_p153_eq12_7` ($\tau(n) \equiv \sigma_{11}(n) \pmod{691}$), `LN_p162_eq17_1` (mod 23), `LN_p169_insA_mod2`, `LN_p170_insA_mod5`, `LN_p170_insA_mod7a`, `LN_p170_insA_mod7b`, `LN_p173_insG_mod3`, `LN_p176_insJ_mod256`, and `LN_p177_insJ_mod176896` ($\tau(n) \equiv \sigma_{11}(n) \pmod{176896}$ for odd $n$).

### 4. Wave 2A: Mock Theta Functions (`LostNotebook/MockTheta/**`, Last Letter & Lost Notebook)
**25 / 48** formalizable catalog entries formalized (**52 / 52** cataloged in `catalog/pages/mock_theta.json`, `4` `TIER3_ISOLATED`; indexed in `catalog/wave2a_mocktheta_index.json`):
- `ThirdOrder.lean` (umbrella -> `ThirdOrder/{Helpers,Identities,Watson,CubicSextic}.lean`, **8 / 8** `CAS_PASS` IDs): All 8 algebraic 3rd-order mock theta identities (`LN_p130_mt3_01`–`03`, `LN_p031_mt3_01`, `LN_p031_mt3_03`, `LN_p015_mt3_01`, `LN_p017_mt3_02`–`03`) in both `[CommRing R]` cleared and `[Field K]` division forms.
- `FifthOrder.lean` (umbrella -> `FifthOrder/{Helpers,Group0,Group1,Slips}.lean`, **14 / 14** non-MTC IDs): All 12 `CAS_PASS` elementary 5th-order identities (`LN_p130_mt5_chi0_alt`, `LN_p131_mt5_01`, `LN_p131_mt5_04`–`05`, `LN_p022_mt5_01`, `LN_p022_mt5_03`–`06`, `LN_p025_mt5_01`–`02`, `LN_p021_mt5_01`) + formal disproofs and corrected proofs of both Last Letter p. 131 slips (`LN_p131_mt5_02_slip`, `LN_p131_mt5_03_slip`).
- `FifthOrderConjectures.lean` (umbrella -> `FifthOrderConjectures/{ThetaLemmas,Equivalences}.lean`): Exact formal `Prop` statements `MTC01`–`MTC10` (Book pp. 19–20) and full machine-checked proofs of the Andrews–Garvan equivalence theorems (`andrews_garvan_group0_equiv`, `andrews_garvan_group1_equiv`).
- `SixthOrder.lean` (umbrella -> `SixthOrder/{Statements,Infra,HeckeSlice,Phi6Appell,Psi6Appell}.lean`, **2 / 10** `CAS_PASS` IDs): Appell–Lerch representations `LN_p004_mt6_01` and `LN_p004_mt6_03` proved over any `[CommRing R]` via `hecke121_slice_eq`, plus structural reductions and exact formal statements of the remaining 8 6th-order identities.
- `TenthOrder.lean` (umbrella -> `TenthOrder/{SlipDisproof,Dissections,Dissections3}.lean`, **1 / 6** formalizable IDs): Formal disproof of Ramanujan's p. 9 identity (3) sign slip (`LN_p009_mt10_03_slip`), Hecke double-sum 2-, 3-, and 4-dissection reductions, and exact formal statements of the remaining 10th-order identities.

### 5. Wave 2B: `q`-Continued Fractions (`LostNotebook/ContinuedFractions/**`, Lost Notebook)
**42 / 42** formalizable catalog entries formalized (**45 / 45** cataloged in `catalog/pages/q_continued_fractions.json`, `3` `TIER3_ISOLATED`; indexed in `catalog/wave2b_qcf_index.json`):
- `RogersRamanujanCF.lean` (umbrella -> `RogersRamanujanCF/{Core,Modular,CubicModular,Dissections,Finite}.lean`, **26 / 26** IDs): Rogers–Ramanujan continued fraction product evaluation, modular equations, 2- and 5-dissections, Watson/Andrews–Berndt relations, finite truncations, and formal disproofs + corrected proofs of all 4 slips (`LN_p364_eq7a`, `LN_p050_dissect2_u1`, `LN_p050_dissect2_v1`, `LN_p057_rec_slip`).
- `CubicCF.lean` (umbrella -> `CubicCF/{Product,Modular}.lean`, **9 / 9** IDs): Ramanujan's cubic continued fraction `LN_p366_eq15a`, `LN_p366_mod_neg`, `LN_p366_mod_q2`, `LN_p366_eq15b1`–`15d2`, including formal disproofs + corrected proofs of both slips (`LN_p366_eq15b1`, `LN_p366_eq15c1`).
- `GeneralizedCF.lean` (umbrella -> `GeneralizedCF/{EisensteinP44,GollitzGordon}.lean`, **7 / 7** IDs): Eisenstein CF (`LN_p043_eisenstein`), Göllnitz–Gordon theta & CF identities (`LN_p044_gg_theta`, `LN_p044_qcf_i`/`ii`/`vi`/`viii`), and transformation (`LN_p054_cf_trans`).

### 6. Wave 3A: Section 1 Partial/False Theta, `q`-Series/Lambert & Modular Equations (`LostNotebook/Wave3/**`, Book pp. 1–90)
**72 / 89** formalizable catalog entries formalized (**100 / 100** cataloged across 3 Wave 3 catalogs, `11` `TIER3_ISOLATED`; all 17 Wave 3 files strictly ≤1,394 lines; indexed in `catalog/wave3_triage_index.json`):
- **Partial & False Theta (`lost_notebook_partial_theta.json`, 27 / 30 formalizable — 100% of Tier-1 + 3 / 3 slips)**:
  - `PartialThetaRF.lean` (umbrella -> `PartialThetaRF/{Part1,Part2}.lean`, **9 IDs**): Book pp. 28–29, 36–37 Rogers–Fine & false pentagonal partial theta identities (`LN_p028_pt_sq`, `LN_p028_pt_tri`, `LN_p029_pt_01`, `LN_p029_pt_02`, `LN_p036_pt_rf1`, `LN_p036_pt_rf2`, `LN_p037_pt_01`, `LN_p037_pt_02a`, `LN_p037_pt_02b`) in full generality over arbitrary `[CommRing R]`.
  - `PartialThetaMod3.lean` (**6 IDs**): Book pp. 36–39 mod-3 partial theta identities (`LN_p036_pt_bot`, `LN_p037_pt_bot`, `LN_p039_pt_sum`) + formal `Low3`/degree-10 disproofs and corrected general-$a$ proofs of all 3 Book p. 38 parameter-cubing slips (`LN_p038_pt_dissect_slip`, `LN_p038_pt_mod3_1_slip`, `LN_p038_pt_mod3_2_slip`).
  - `FalseTheta.lean` (**4 IDs**): Book pp. 6 & 41 false theta / Bailey-pair Eulerian identities (`LN_p006_pt_03`, `LN_p006_pt_04`, `LN_p041_pt_01`, `LN_p041_pt_03`).
  - `PartialThetaExtra.lean` (umbrella -> `PartialThetaExtra/{Part1,Part2}.lean`, **8 IDs**): Remaining 8 Tier-1 partial/false theta & Rogers false theta identities (`LN_p003_pt_01`, `LN_p006_pt_01`, `LN_p006_pt_02`, `LN_p006_pt_05`, `LN_p012_pt_01`, `LN_p012_pt_02`, `LN_p012_pt_03`, `LN_p041_pt_02`).
- **`q`-Series & Lambert (`lost_notebook_qseries_lambert.json`, 25 / 29 formalizable)**:
  - `UchimuraLambert.lean` (umbrella -> `UchimuraLambert/{Uchimura,LambertP47}.lean`, **8 IDs**): Book p. 14 Uchimura divisor-generating partial-product chain (`LN_p014_qs_01`–`03`) and Book p. 47 cubic & level-5 Rogers–Ramanujan Lambert identities (`LN_p047_qs_00`–`04`).
  - `ThetaEulerian.lean` (**4 IDs**): Book p. 34 $\phi(\pm q^k)/\phi(-q)$ Eulerian series (`LN_p034_qs_01`–`04`).
  - `SlaterP24.lean` (**6 IDs**) & `SlaterP33.lean` (**4 IDs**): Book pp. 24 & 33 Rogers–Ramanujan–Slater & Bailey identities (`LN_p024_qs_01`, `LN_p024_qs_02a`, `LN_p024_qs_02b`, `LN_p024_qs_03`–`05`, `LN_p033_qs_01`–`04`).
  - `Bilateral1Psi1.lean` (**3 IDs**): Book pp. 8, 26–27 `q`-series identities (`LN_p008_qs_01`, `LN_p026_qs_01`) and **Ramanujan's bilateral ${}_1\psi_1$ summation** (`LN_p027_qs_1psi1`, proved in full generality over arbitrary `[CommRing R]`).
- **Modular Equations & Dissections (`lost_notebook_modular_eqs.json`, 20 / 30 formalizable)**:
  - `Level5Dissections.lean` (**9 IDs**): Book p. 54 cubic dissections (`LN_p054_mod_cub1`–`cub4`) and Book p. 56 level-5 theta factorizations (`LN_p056_mod_01`–`05`).
  - `SchlafliCore.lean` (**11 IDs**): Book p. 55 icosahedral Rogers–Ramanujan identity (`LN_p055_mod_rr_icos`) and 10 Schläfli level-5 $\eta$-quotient modular equations (`LN_p055_mod_b1_n2..5`, `LN_p055_mod_b2_n2`, `LN_p055_mod_b4_n2..4`, `LN_p055_mod_b5_n2..3`).

---

## Deferred & `TIER3_ISOLATED` Entries

### Deferred Algebraic Entries (73 entries — CAS-verified to $O(q^{50})$, Future Phase B / Wave 3B)
- **Wave 1A — Forty Identities (21 entries)**:
  - Level-11 / level-14 quintuple-product / modular identities: `LN_p236_id05`, `LN_p236_id10`–`id11`.
  - Three-factor / Puiseux / radical theta identities: `LN_p236_id14`–`id19`, `LN_p237_id07`.
  - Higher-level modular $\eta$-quotient and coupled $(U, V)$ systems (levels 31, 34, 39 first equality, 44, 46, 54, 66, 94): `LN_p236_id21`–`id22`, `LN_p237_id09`–`id13`, `LN_p237_id15`–`id17`, `LN_p237_id19` (plus Lean proofs of the corrected forms of the 3 disproved p. 237 slips).
- **Wave 1B — Properties of `p(n)` and `τ(n)` (12 entries)**:
  - Level-7 weight-3 $\Gamma_0(7)$ Lambert/modular identities and mod-49 $\tau(n)$ congruence: `LN_p145_eq8_1`, `LN_p145_eq8_2`, `LN_p146_eq8_6`, plus remaining intermediate Section 3 congruences/identities awaiting congruence-subgroup $\Gamma_0(N)$ Sturm-bound infrastructure.
- **Wave 2A — Mock Theta Functions (23 entries — Phase B deep mock theta track)**:
  - 5th-order Mock Theta Conjectures (10 entries, `LN_p019_mtc_01`–`LN_p020_mtc_10`): reduced in Lean to Hickerson's base case via Andrews–Garvan equivalence theorems (`FifthOrderConjectures.lean`); awaiting Hickerson's $g(x, q)$ Appell–Lerch calculus.
  - 6th-order remaining identities (8 entries, `LN_p013_mt6_01`–`06`, `LN_p017_mt6_01`, `LN_p006_mt6_01`): exact `Prop` statements and structural reductions proved; awaiting two-variable Hecke / three-term theta reductions.
  - 10th-order remaining identities (5 `CAS_PASS` entries `LN_p009_mt10_01`–`02`, `LN_p009_mt10_04`–`06` + corrected form of `LN_p009_mt10_03_slip`): exact `Prop` statements and Hecke 2/3/4-dissections proved; awaiting Choi's full two-variable Hecke-to-theta reduction.
- **Wave 3 — Section 1 Remaining Algebraic Entries (17 entries — Wave 3B)**:
  - Partial & False Theta (3 Tier-2 entries): Book p. 2 generalized mock theta $f_a(q)$ relations `LN_p002_pt_fa_pyth`, `LN_p002_pt_fa_sqrt3`, `LN_p002_pt_fa_cubic`.
  - `q`-Series & Lambert (4 Tier-2 entries): Book p. 48 level-5/15 Lambert series (`LN_p048_qs_01`, `LN_p048_qs_02`) and Book p. 53 level-7 Legendre–Lambert identities (`LN_p053_qs_leg1`, `LN_p053_qs_leg2`).
  - Modular Equations & Dissections (10 entries): Book p. 55 degree-7 Schläfli equations (`LN_p055_mod_b1_n7`, `LN_p055_mod_b4_n7`), Book pp. 51 & 53 level-5/7 Eisenstein–eta identities (`LN_p051_mod_R1`, `LN_p051_mod_R5`, `LN_p051_mod_Qcomb`, `LN_p053_mod_Q1`, `LN_p053_mod_Q7`), Book p. 54 Borwein/Ramanujan cubic identity (`LN_p054_mod_lvl3`), and Book p. 48 level-30 cubic identities (`LN_p048_mod_cub1`, `LN_p048_mod_cub2`).

### `TIER3_ISOLATED` Entries (18 analytic / non-formal-power-series claims)
Cleanly isolated in the catalog with documented missing analytic prerequisites (outside the formal power series scope of Waves 1–3):
- **Mock Theta Functions (4 entries)**: `LN_p127_asymp_ABC` (radial-limit asymptotics motivating mock theta functions), `LN_p129_mt3_f_asymp` (3rd-order $f(q)$ radial limit & Rademacher coefficient asymptotic), `LN_p131_mt7_indep` (7th-order linear independence claim), `LN_p009_mt10_07_mordell` (10th-order Mordell integrals).
- **`q`-Continued Fractions (3 entries)**: `LN_p364_eq9` (modular reciprocity), `LN_p366_eval_sqrt10` (explicit radical value at $q = e^{-\pi\sqrt{10}}$), `LN_p210_eval_s5` (explicit radical evaluation at $q = e^{-\pi/\sqrt{5}}$).
- **Section 1 Analytic Boundary (`lost_notebook_modular_eqs.json`, 11 entries)**: CF asymptotics & integrals (`LN_p026_t3_cf_asymp`, `LN_p045_t3_cubic_asymp`, `LN_p045_t3_hyp_asymp`, `LN_p046_t3_rr_int`), singular moduli & zeros (`LN_p047_t3_sing_zeros`), incomplete elliptic integrals (`LN_p051_t3_ellint15`, `LN_p051_t3_intQ`, `LN_p052_t3_ellint5`, `LN_p053_t3_ellint35`), weight-3 CM cusp-form Euler product (`LN_p054_t3_cm_euler`), and Hardy's root bound (`LN_p090_t3_hardy_root`).
