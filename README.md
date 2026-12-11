# Ramanujan's Lost Notebook in Lean 4

Machine-checked formalization of **Wave 1 + Wave 2** of *The Lost Notebook and Other Unpublished Papers* by Srinivasa Ramanujan in **Lean 4.36.0** + **Mathlib4 `v4.36.0`**, backed by a two-gate verification pipeline:

1. **Gate 1 (CAS Gate — `tools/cas_gate.py`)**: Every cataloged identity is transcribed directly from rendered manuscript page crops and checked symbolically as an exact formal Puiseux/Laurent power series (to $O(q^{50})$ or higher, up to $O(q^{105})$ for level 94) plus optional 50-digit `mpmath` numerical cross-checks.
2. **Gate 2 (Lean 4 Kernel & Audit Gate — `lake build` + `tools/audit_lean.py --strict`)**: Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`native_decide`, zero compiler warnings, 100% `Catalog ID:` traceability (strictly attached to proved `theorem`/`lemma` declarations) against `catalog/pages/*.json`, and `#print axioms` verification restricting every public theorem strictly to `{propext, Classical.choice, Quot.sound}`.

---

## Toolchain & Setup

- **Lean**: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- **Mathlib4**: pinned to `rev = "v4.36.0"` in `lakefile.toml`
- **Build options**: `pp.unicode.fun = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`, Lean 4.36 `module` system (`public import`, `@[expose] public section`)

### Build & Verification Commands

```bash
# Download prebuilt Mathlib4 v4.36.0 oleans (do not build Mathlib from scratch)
lake exe cache get

# Build the entire library (Core + FortyIdentities + PartitionTau + MockTheta + ContinuedFractions)
lake build

# Gate 1: Run CAS verification over all 200 catalog entries
python tools/cas_gate.py --all --order 50 --strict

# Gate 2: Run full strict Lean 4 audit (forbidden tokens, catalog traceability, #print axioms)
python tools/audit_lean.py --strict --report-name wave2_final_gate2
```

---

## Wave 1 + Wave 2 Verification Summary

| Metric | Result |
|---|---|
| Catalog entries CAS-verified (`catalog/pages/*.json`) | **200 / 200** (`180` `CAS_PASS`, `13` `RAMANUJAN_SLIP` with `13 / 13` corrected forms `CAS_PASS`, `7` `TIER3_ISOLATED`) |
| Catalog entries formally proved/disproved in Lean 4 | **137 / 193** formalizable (**137 / 200** total; **218** verified `Catalog ID:` theorem tags) |
| Manuscript slips formally disproved in Lean 4 | **13 / 13** (**100%** of all cataloged slips; **9 / 13** also proved in corrected form in Lean 4) |
| Public theorems audited via `#print axioms` | **1,013** across **33** `.lean` files (strictly `{propext, Classical.choice, Quot.sound}`) |
| Errors / Warnings / `sorry` / Custom axioms / `native_decide` | **0 / 0 / 0 / 0 / 0** |

### Per-Area Coverage Breakdown

| Wave & Area | Catalog File | Total | `TIER3_ISOLATED` | Formalizable | Lean Proved / Disproved | Slips Disproved |
|---|---|---:|---:|---:|---:|---:|
| Wave 1A — Forty Identities | `forty_identities.json` | 42 | 0 | 42 | **21 / 42** | 3 / 3 |
| Wave 1B — `p(n)` & `τ(n)` | `partition_tau.json` | 61 | 0 | 61 | **49 / 61** | 1 / 1 |
| Wave 2A — Mock Theta Functions | `mock_theta.json` | 52 | 4 | 48 | **25 / 48** | 3 / 3 |
| Wave 2B — `q`-Continued Fractions | `q_continued_fractions.json` | 45 | 3 | 42 | **42 / 42** | 6 / 6 |
| **Total** | **4 catalog files** | **200** | **7** | **193** | **137 / 193** | **13 / 13** |

---

## Formally Disproved Manuscript Slips (13 / 13)

Every `RAMANUJAN_SLIP` entry across Waves 1 and 2 is formally disproved in Lean 4 via exact coefficient discrepancy proofs:

1. **`LN_p237_id08`** (`FortyIdentities/SlipsAndCorrected.lean`): omitted minus sign between RHS fractions (discrepancy `-4` at $q^3$ + juxtaposition disproof at $q^0$).
2. **`LN_p237_id14`** (`FortyIdentities/SlipsAndCorrected.lean`): copying typos $G(x^{19}) G(x^4)$ and $\chi(-x^4)$ (discrepancy `-1` at $q^2$ + partial-fix disproof at $q^4$).
3. **`LN_p237_id18`** (`FortyIdentities/SlipsAndCorrected.lean`): copying typo $H(-x^{19})$ (vanishes through $q^{60}$, exact discrepancy `+2` at $q^{61}$).
4. **`LN_p148_eq9_8c`** (`PartitionTau/Mod11.lean`): handwritten slip $x\,dR/dx \neq (PR - Q)/2$ (discrepancy `-120` at $q^1$) **+ corrected proof** $x\,dR/dx = (PR - Q^2)/2$.
5. **`LN_p131_mt5_02_slip`** (`MockTheta/FifthOrder.lean`): Last Letter p. 131 Group 0 sign slip $f_0(q) + 2F_0(q^2) - 2 \neq \phi(-q)G(q)$ (discrepancy `+2` at $q^1$) **+ corrected proof**.
6. **`LN_p131_mt5_03_slip`** (`MockTheta/FifthOrder.lean`): Last Letter p. 131 Group 0 companion slip $\phi_0(-q^2) + \psi_0(q) \neq \phi(-q)G(q)$ (discrepancy `+2` at $q^1$) **+ corrected proof**.
7. **`LN_p009_mt10_03_slip`** (`MockTheta/TenthOrder.lean`): Lost Notebook p. 9 identity (3) sign slip (`+` written for `-` before $\omega$-difference of $\chi_{10}$; discrepancy `-2` at $q^1$).
8. **`LN_p364_eq7a`** (`ContinuedFractions/RogersRamanujanCF.lean`): Book p. 364 eq. (7a) denominator slip ($f(-x)$ for $f(-x^5)$) **+ corrected proof**.
9. **`LN_p050_dissect2_u1`** (`ContinuedFractions/RogersRamanujanCF.lean`): Book p. 50 2-dissection $u$-series slip **+ corrected proof**.
10. **`LN_p050_dissect2_v1`** (`ContinuedFractions/RogersRamanujanCF.lean`): Book p. 50 2-dissection $v$-series slip **+ corrected proof**.
11. **`LN_p057_rec_slip`** (`ContinuedFractions/RogersRamanujanCF.lean`): Book p. 57 finite CF recurrence slip **+ corrected proof**.
12. **`LN_p366_eq15b1`** (`ContinuedFractions/CubicCF.lean`): Book p. 366 cubic CF eq. (15b1) denominator slip ($\psi(q^3)$ for $\psi(q^9)$; discrepancy `+1` at $q^2$) **+ corrected proof**.
13. **`LN_p366_eq15c1`** (`ContinuedFractions/CubicCF.lean`): Book p. 366 cubic CF eq. (15c1) denominator slip ($\phi(-q^3)$ for $\phi(-q^9)$; discrepancy `+2` at $q^3$) **+ corrected proof**.

---

## Module Architecture

### 1. Shared Core Library (`LostNotebook/Core/**`, exported via `LostNotebook.lean`)
- **Wave 1 Core (`LostNotebook.Core`)**:
  - `Core/QPochhammer.lean`: Finite `qPochhammer` and formal infinite `qPochhammerInf`, `eulerProd`, `eulerProdPow`, shift/splitting/multisection lemmas, `eulerProd_eq_pentagonalSeries`, and analytic `ℂ` bridge (`qPochhammerInfC`, `eulerFunction_eq_qPochhammerInfC`, `dedekindEta_eq_qParam_mul_qPochhammerInfC`).
  - `Core/RamanujanTheta.lean`: `negSubst`, `ramanujanPhi`, `ramanujanPsi`, `ramanujanChi`, `ramanujanFNeg`, asymmetric and symmetric Jacobi Triple Product (`jacobi_triple_product`, `jacobi_triple_product_symm`), and Jacobi's cube identity (`jacobi_cube_identity`).
  - `Core/RogersRamanujan.lean`: `rogersG`, `rogersH`, `rogersGSum`, `rogersHSum`, generalized JTP specialization `jacobi_triple_product_pow` (for $0 < r < k$), $G(q) H(q) f(-q) = f(-q^5)$, and complete algebraic proofs of both Rogers–Ramanujan identities (`rogersGSum_eq_rogersG`, `rogersHSum_eq_rogersH`) over any commutative ring `R`.
  - `Core/PartitionTau.lean`: `dissect`, `uOp`, `partitionCount`, `partitionGenFun` (linked to `Nat.Partition`), `tauGenFun`, `ramanujanTau`, `qExpansion_discriminant_eq_tauGenFun`, formal Eisenstein series `eisensteinP`/`Q`/`R`, `sigmaGen`, and `qDeriv`.
- **Wave 2 Core**:
  - `Core/HeineBailey.lean`: Division-free formal $q$-binomial theorem, Heine's 1st/2nd/3rd transformations, Rogers–Fine identity, $q$-Chu–Vandermonde, $q$-Pfaff–Saalschütz, Bailey's transform, and weak / 1-parameter / 2-parameter Bailey's Lemma over any commutative ring `R`.
  - `Core/AppellLerch.lean`: `psBilateralSum`, Appell–Lerch sums (`appellLerchPos`, `appellLerch`, `appellLerchSymm`), `heckeDoubleSum`, `fine_transform_zero`, `bailey_pair_limit*`, `unitBaileyPair`, and all **31 mock theta function definitions** (orders 3, 5, 6, 7, 10).
  - `Core/HeckeReduction.lean`: Formal Bailey inversion (`bailey_inversion_of_constantCoeff_zero`), parameter-shift lemmas, 9 Bailey pairs for 6th/10th-order mock theta functions, 8 Hecke-type double-sum representations (`phi6`, `psi6`, `rho6`, `sigma6`, `phi10`, `psi10`, `X10`, `chi10`), and the Hecke-to-Appell–Lerch master slice theorem `hecke121_slice_eq`.
  - `Core/QContinuedFraction.lean`: Formal $q$-continued fraction convergence engine (`cfNum`, `cfDen`, `cf_det`, `cfConv`, `cfLimit`, `tendsto_cfConv_cfLimit`, `cfLimit_step`, `cfLimit_equiv`, `cfLimit_of_recurrence`), `rogersCF`, `cubicCF`, `gollitzGordonCF`, and `rogersCF_eq_rogersH_div_rogersG`.

### 2. Wave 1A: Ramanujan's Forty Identities (`LostNotebook/FortyIdentities/**`, Book pp. 236–237)
**21 / 42** catalog entries formalized (42 / 42 CAS-verified in `catalog/pages/forty_identities.json`):
- `Basic.lean` (**8 IDs**): 2D bilateral theta-series engine, 5-dissection of $f(-q)$, and Watson algebraic identities `LN_p236_id01` ($G(x)^{11} H(x) - x^2 G(x) H(x)^{11} = 1 + 11 x (G(x)H(x))^6$), `LN_p236_id02`–`id04`, `LN_p237_id01`–`id04`.
- `ThetaDissection.lean` (**8 IDs**): `LN_p236_id06`–`id09`, `LN_p236_id12`–`id13`, `LN_p237_id05`–`id06` (both `[CommRing R]` cleared-denominator and `[Field K]` inverse forms).
- `SlipsAndCorrected.lean` (**3 manuscript slip disproofs**): `LN_p237_id08`, `LN_p237_id14`, `LN_p237_id18`.
- `ModularEta.lean` (thin umbrella re-exporting split modules **2 higher-level IDs** over arbitrary `[CommRing R]`):
  - `ModularEta19.lean` (**1 ID**): shared theta bridges, $\mathbb{Z} \times \mathbb{Z}$ lattice-coefficient machinery, and `LN_p236_id20` (level 19, via $u^2 + 19 v^2 = 20(x^2 + 19 y^2)$ lattice bijection).
  - `ModularEta39.lean` (**1 ID**): `LN_p236_id23` (level 39, via 2-adic lattice bijections and sign-reversing involutions on $u^2 + 39 v^2$ and $3 r^2 + 13 s^2$).

### 3. Wave 1B: Properties of `p(n)` and `τ(n)` (`LostNotebook/PartitionTau/**`, Book pp. 133–216)
**49 / 61** catalog entries formalized (61 / 61 CAS-verified in `catalog/pages/partition_tau.json`; all 84 pages indexed in `catalog/section3_index.json`):
- `Mod5.lean` (**5 IDs**): `LN_p135_eq1_5`, `LN_p136_eq1_8` ($5 \mid p(5n+4)$), `LN_p138_eq3_3`, `LN_p139_eq3_7` ($25 \mid p(25n+24)$), and `LN_p140_eq4_7` (Ramanujan's "most beautiful identity" $\sum p(5n+4) x^n = 5 f(-x^5)^5 / f(-x)^6$ over any `CommRing R`).
- `Mod7.lean` (**6 IDs**): `LN_p140_eq5_8` ($7 \mid p(7n+5)$), `LN_p145_eq8_3` ($\sum p(7n+5) x^n = 7 f(-x^7)^3 / f(-x)^4 + 49 x f(-x^7)^7 / f(-x)^8$), and all four mod-49 congruences `LN_p144_eq7_8a`–`7_8d` ($49 \mid p(49n+r)$ for $r \in \{19, 33, 40, 47\}$).
- `Mod11.lean` (**4 IDs**): `LN_p147_eq9_6` ($11 \mid p(11n+6)$), Ramanujan's differential equations `LN_p148_eq9_8a`, `LN_p148_eq9_8b`, corrected `LN_p148_eq9_8c`, plus formal disproof of Ramanujan's handwritten slip $x\,dR/dx \neq (PR - Q)/2$.
- `EisensteinIdentities.lean` (**12 IDs**): `LN_p135_eq1_1`, `LN_p135_eq1_4`, `LN_p138_eq3_2`, `LN_p140_eq5_1`, `LN_p140_eq5_4a`, `LN_p140_eq5_4b`, `LN_p143_eq7_1b`, `LN_p143_eq7_1c`, `LN_p147_eq9_1a`, `LN_p147_eq9_1b`, `LN_p152_eq12_psi8`, `LN_p153_eq13_1`, plus $E_2\text{--}E_{14} / \Delta$ $q$-expansion bridges and the $\Gamma_0(2)$ Sturm-bound theorem.
- `TauCongruences.lean` (**24 IDs**): `LN_p135_eq1_5`, `LN_p135_eq1_6`, `LN_p136_eq2_1`, `LN_p138_eq3_3`, `LN_p138_eq3_5`, `LN_p139_eq4_2`, `LN_p141_eq6_2`, `LN_p150_eq10_5`, `LN_p152_eq12_1a`, `LN_p152_eq12_1b`, `LN_p153_eq12_3a`, `LN_p153_eq12_3b`, `LN_p153_eq12_4d`, `LN_p153_eq12_5c`, `LN_p153_eq12_6c`, `LN_p153_eq12_7` ($\tau(n) \equiv \sigma_{11}(n) \pmod{691}$), `LN_p162_eq17_1` (mod 23), `LN_p169_insA_mod2`, `LN_p170_insA_mod5`, `LN_p170_insA_mod7a`, `LN_p170_insA_mod7b`, `LN_p173_insG_mod3`, `LN_p176_insJ_mod256`, and `LN_p177_insJ_mod176896` ($\tau(n) \equiv \sigma_{11}(n) \pmod{176896}$ for odd $n$).

### 4. Wave 2A: Mock Theta Functions (`LostNotebook/MockTheta/**`, Last Letter & Lost Notebook)
**25 / 48** formalizable catalog entries formalized (**52 / 52** cataloged in `catalog/pages/mock_theta.json`, `4` `TIER3_ISOLATED`; indexed in `catalog/wave2a_mocktheta_index.json`):
- `ThirdOrder.lean` (**8 / 8** `CAS_PASS` IDs): All 8 algebraic 3rd-order mock theta identities (`LN_p130_mt3_01`, `LN_p130_mt3_02`, `LN_p130_mt3_03`, `LN_p031_mt3_01`, `LN_p031_mt3_03`, `LN_p015_mt3_01`, `LN_p017_mt3_02`, `LN_p017_mt3_03`) in both `[CommRing R]` cleared and `[Field K]` division forms.
- `FifthOrder.lean` (**14 / 14** non-MTC IDs): All 12 `CAS_PASS` elementary 5th-order identities (`LN_p130_mt5_chi0_alt`, `LN_p131_mt5_01`, `LN_p131_mt5_04`, `LN_p131_mt5_05`, `LN_p022_mt5_01`, `LN_p022_mt5_03`–`06`, `LN_p025_mt5_01`–`02`, `LN_p021_mt5_01`) + formal disproofs and corrected proofs of both Last Letter p. 131 slips (`LN_p131_mt5_02_slip`, `LN_p131_mt5_03_slip`).
- `FifthOrderConjectures.lean` (structural reductions for all 10 Mock Theta Conjectures): Exact formal `Prop` statements `MTC01`–`MTC10` (Book pp. 19–20) and full machine-checked proofs of the Andrews–Garvan equivalence theorems (`andrews_garvan_group0_equiv`, `andrews_garvan_group1_equiv`).
- `SixthOrder.lean` (**2 / 10** `CAS_PASS` IDs): Appell–Lerch representations `LN_p004_mt6_01` ($f(q, q^2)\phi_6(q)$) and `LN_p004_mt6_03` ($f(q, q^2)\psi_6(q)$) proved over any `[CommRing R]` via `hecke121_slice_eq`, plus structural reductions (`LN_p013_mt6_05_implies_06`, `LN_p013_mt6_05_iff_hecke_d0`, `eulerProd_mul_gamma6`, `gamma6_eq_cyclotomic_sum`, `fTheta_X_X_sq_eq_bilat`) and exact formal statements of the remaining 8 6th-order identities.
- `TenthOrder.lean` (**1 / 6** formalizable IDs): Formal disproof of Ramanujan's p. 9 identity (3) sign slip (`LN_p009_mt10_03_slip`, exact `[q¹]` discrepancy `-2`), Hecke double-sum 2-, 3-, and 4-dissection reductions (`dissect_two_one_LN_p009_mt10_05`, `dissect_two_one_LN_p009_mt10_06`, `X_mul_dissect_three_one_phiNeg_mul_phi10`, `dissect_three_two_phiNeg_mul_psi10`, `X_mul_dissect_three_two_psi_mul_X10`, `dissect_three_one_psi_mul_chi10`), and exact formal statements of the remaining 10th-order identities.

### 5. Wave 2B: `q`-Continued Fractions (`LostNotebook/ContinuedFractions/**`, Lost Notebook)
**42 / 42** formalizable catalog entries formalized (**45 / 45** cataloged in `catalog/pages/q_continued_fractions.json`, `3` `TIER3_ISOLATED`; indexed in `catalog/wave2b_qcf_index.json`):
- `RogersRamanujanCF.lean` (**26 / 26** IDs): Rogers–Ramanujan continued fraction product evaluation, modular equations, 2- and 5-dissections, Watson/Andrews–Berndt relations, finite truncations, and formal disproofs + corrected proofs of all 4 slips (`LN_p364_eq7a`, `LN_p050_dissect2_u1`, `LN_p050_dissect2_v1`, `LN_p057_rec_slip`).
- `CubicCF.lean` (**9 / 9** IDs): Ramanujan's cubic continued fraction `LN_p366_eq15a`, `LN_p366_mod_neg`, `LN_p366_mod_q2`, `LN_p366_eq15b1`–`15d2`, including formal disproofs + corrected proofs of both slips (`LN_p366_eq15b1`, `LN_p366_eq15c1`).
- `GeneralizedCF.lean` (**7 / 7** IDs): Eisenstein CF (`LN_p043_eisenstein`), Göllnitz–Gordon theta & CF identities (`LN_p044_gg_theta`, `LN_p044_qcf_i`/`ii`/`vi`/`viii`), and transformation (`LN_p054_cf_trans`).

---

## Deferred & `TIER3_ISOLATED` Entries

### Deferred Algebraic Entries (56 entries — CAS-verified to $O(q^{50})$, Future Waves)
- **Forty Identities (21 entries)**:
  - Level-11 / level-14 quintuple-product / modular identities: `LN_p236_id05`, `LN_p236_id10`–`id11`.
  - Three-factor / Puiseux / radical theta identities: `LN_p236_id14`–`id19`, `LN_p237_id07`.
  - Higher-level modular $\eta$-quotient and coupled $(U, V)$ systems (levels 31, 34, 39 first equality, 44, 46, 54, 66, 94): `LN_p236_id21`–`id22`, `LN_p237_id09`–`id13`, `LN_p237_id15`–`id17`, `LN_p237_id19` (plus Lean proofs of the corrected forms of the 3 disproved p. 237 slips).
- **Properties of `p(n)` and `τ(n)` (12 entries)**:
  - Level-7 weight-3 $\Gamma_0(7)$ Lambert/modular identities and mod-49 $\tau(n)$ congruence: `LN_p145_eq8_1`, `LN_p145_eq8_2`, `LN_p146_eq8_6`, plus remaining intermediate Section 3 congruences/identities awaiting congruence-subgroup $\Gamma_0(N)$ Sturm-bound infrastructure.
- **Mock Theta Functions (23 entries)**:
  - 5th-order Mock Theta Conjectures (10 entries, `LN_p019_mtc_01`–`LN_p020_mtc_10`): reduced in Lean to Hickerson's base case via Andrews–Garvan equivalence theorems (`FifthOrderConjectures.lean`); awaiting Hickerson's $g(x, q)$ Appell–Lerch calculus.
  - 6th-order remaining identities (8 entries, `LN_p013_mt6_01`–`06`, `LN_p017_mt6_01`, `LN_p006_mt6_01`): exact `Prop` statements and structural reductions proved; awaiting two-variable Hecke / three-term theta reductions.
  - 10th-order remaining identities (5 `CAS_PASS` entries `LN_p009_mt10_01`–`02`, `LN_p009_mt10_04`–`06` + corrected form of `LN_p009_mt10_03_slip`): exact `Prop` statements and Hecke 2/3/4-dissections proved; awaiting Choi's full two-variable Hecke-to-theta reduction.

### `TIER3_ISOLATED` Entries (7 analytic / non-formal-power-series claims)
Cleanly isolated in the catalog with documented missing analytic prerequisites (outside the formal power series scope of Waves 1–2):
- **Mock Theta Functions (4 entries)**: `LN_p127_asymp_ABC` (radial-limit asymptotics motivating mock theta functions), `LN_p129_mt3_f_asymp` (3rd-order $f(q)$ radial limit & Rademacher coefficient asymptotic), `LN_p131_mt7_indep` (7th-order linear independence claim), `LN_p009_mt10_07_mordell` (10th-order Mordell integrals).
- **`q`-Continued Fractions (3 entries)**: `LN_p364_eq9` (modular reciprocity), `LN_p366_eval_sqrt10` (explicit radical value at $q = e^{-\pi\sqrt{10}}$), `LN_p210_eval_s5` (explicit radical evaluation at $q = e^{-\pi/\sqrt{5}}$).
