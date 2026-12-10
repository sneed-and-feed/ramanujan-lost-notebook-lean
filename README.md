# Ramanujan's Lost Notebook in Lean 4

Machine-checked formalization of **Wave 1** of *The Lost Notebook and Other Unpublished Papers* by Srinivasa Ramanujan in **Lean 4.36.0** + **Mathlib4 `v4.36.0`**, backed by a two-gate verification pipeline:

1. **Gate 1 (CAS Gate — `tools/cas_gate.py`)**: Every cataloged identity is transcribed directly from rendered manuscript page crops and checked symbolically as an exact formal Puiseux/Laurent power series (to $O(q^{50})$ or higher, up to $O(q^{105})$ for level 94) plus optional 50-digit `mpmath` numerical cross-checks.
2. **Gate 2 (Lean 4 Kernel & Audit Gate — `lake build` + `tools/audit_lean.py --strict`)**: Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`native_decide`, zero compiler warnings, 100% `Catalog ID:` traceability against `catalog/pages/*.json`, and `#print axioms` verification restricting every public theorem strictly to `{propext, Classical.choice, Quot.sound}`.

---

## Toolchain & Setup

- **Lean**: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- **Mathlib4**: pinned to `rev = "v4.36.0"` in `lakefile.toml`
- **Build options**: `pp.unicode.fun = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`, Lean 4.36 `module` system (`public import`, `@[expose] public section`)

### Build & Verification Commands

```bash
# Download prebuilt Mathlib4 v4.36.0 oleans (do not build Mathlib from scratch)
lake exe cache get

# Build the entire library (Core + FortyIdentities + PartitionTau)
lake build

# Gate 1: Run CAS verification over all 103 catalog entries
python tools/cas_gate.py --all --order 50 --strict

# Gate 2: Run full strict Lean 4 audit (forbidden tokens, catalog traceability, #print axioms)
python tools/audit_lean.py --strict --report-name wave1_final_gate2
```

---

## Wave 1 Verification Summary

| Metric | Result |
|---|---|
| Catalog entries CAS-verified (`catalog/pages/*.json`) | **103 / 103** (`99` `CAS_PASS`, `4` `RAMANUJAN_SLIP` with `4 / 4` corrected forms `CAS_PASS`) |
| Catalog entries formally proved/disproved in Lean 4 | **70 / 103** (`21 / 42` in Forty Identities, `49 / 61` in `p(n)` & `τ(n)`) |
| Manuscript slips formally disproved in Lean 4 | **4 / 4** (`LN_p148_eq9_8c`, `LN_p237_id08`, `LN_p237_id14`, `LN_p237_id18`) |
| Public theorems audited via `#print axioms` | **472** (strictly `{propext, Classical.choice, Quot.sound}`) |
| Errors / Warnings / `sorry` / Custom axioms / `native_decide` | **0 / 0 / 0 / 0 / 0** |

---

## Module Architecture

### 1. Shared Core Library (`LostNotebook/Core/**`, exported via `LostNotebook.Core`)
- `LostNotebook/Core/QPochhammer.lean`: Finite `qPochhammer` and formal infinite `qPochhammerInf`, `eulerProd`, `eulerProdPow`, shift/splitting/multisection lemmas, `eulerProd_eq_pentagonalSeries`, and analytic `ℂ` bridge (`qPochhammerInfC`, `eulerFunction_eq_qPochhammerInfC`, `dedekindEta_eq_qParam_mul_qPochhammerInfC`).
- `LostNotebook/Core/RamanujanTheta.lean`: `negSubst`, `ramanujanPhi`, `ramanujanPsi`, `ramanujanChi`, `ramanujanFNeg`, asymmetric and symmetric Jacobi Triple Product (`jacobi_triple_product`, `jacobi_triple_product_symm`), and Jacobi's cube identity (`jacobi_cube_identity`).
- `LostNotebook/Core/RogersRamanujan.lean`: `rogersG`, `rogersH`, `rogersGSum`, `rogersHSum`, generalized JTP specialization `jacobi_triple_product_pow` (for $0 < r < k$), `G(q) H(q) f(-q) = f(-q^5)`, and complete algebraic proofs of both Rogers-Ramanujan identities (`rogersGSum_eq_rogersG`, `rogersHSum_eq_rogersH`) over any commutative ring `R`.
- `LostNotebook/Core/PartitionTau.lean`: `dissect`, `uOp`, `partitionCount`, `partitionGenFun` (linked to `Nat.Partition`), `tauGenFun`, `ramanujanTau`, `qExpansion_discriminant_eq_tauGenFun`, formal Eisenstein series `eisensteinP`/`Q`/`R`, `sigmaGen`, and `qDeriv`.

### 2. Wave 1A: Ramanujan's Forty Identities (`LostNotebook/FortyIdentities/**`, Book pp. 236–237)
**21 / 42** catalog entries formalized (42 / 42 CAS-verified in `catalog/pages/forty_identities.json`):
- `Basic.lean` (**8 IDs**): 2D bilateral theta-series engine, 5-dissection of `f(-q)`, and Watson algebraic identities `LN_p236_id01` (`G(x)^11 H(x) - x^2 G(x) H(x)^11 = 1 + 11 x (G(x)H(x))^6`), `LN_p236_id02`–`id04`, `LN_p237_id01`–`id04`.
- `ThetaDissection.lean` (**8 IDs**): `LN_p236_id06`–`id09`, `LN_p236_id12`–`id13`, `LN_p237_id05`–`id06` (both `[CommRing R]` cleared-denominator and `[Field K]` inverse forms).
- `SlipsAndCorrected.lean` (**3 manuscript slip disproofs**):
  - `LN_p237_id08`: exact discrepancy `-4` at $q^3$ (omitted minus sign between RHS fractions) + juxtaposition disproof at $q^0$.
  - `LN_p237_id14`: exact discrepancy `-1` at $q^2$ (copying typos `G(x^19) G(x^4)` and `\chi(-x^4)`) + independent partial-fix disproof at $q^4$.
  - `LN_p237_id18`: vanishing through $q^{60}$ with exact discrepancy `+2` at $q^{61}$ (copying typo `H(-x^19)`).
- `ModularEta.lean` (**2 higher-level IDs** over arbitrary `[CommRing R]`):
  - `LN_p236_id20` (level 19, via `u^2 + 19 v^2 = 20(x^2 + 19 y^2)` lattice bijection).
  - `LN_p236_id23` (level 39, via 2-adic lattice bijections and sign-reversing involutions on `u^2 + 39 v^2` and `3 r^2 + 13 s^2`).

### 3. Wave 1B: Properties of `p(n)` and `τ(n)` (`LostNotebook/PartitionTau/**`, Book pp. 133–216)
**49 / 61** catalog entries formalized (61 / 61 CAS-verified in `catalog/pages/partition_tau.json`; all 84 pages indexed in `catalog/section3_index.json`):
- `Mod5.lean` (**5 IDs**): `LN_p135_eq1_5`, `LN_p136_eq1_8` ($5 \mid p(5n+4)$), `LN_p138_eq3_3`, `LN_p139_eq3_7` ($25 \mid p(25n+24)$), and `LN_p140_eq4_7` (Ramanujan's "most beautiful identity" $\sum p(5n+4) x^n = 5 f(-x^5)^5 / f(-x)^6$ over any `CommRing R`).
- `Mod7.lean` (**6 IDs**): `LN_p140_eq5_8` ($7 \mid p(7n+5)$), `LN_p145_eq8_3` ($\sum p(7n+5) x^n = 7 f(-x^7)^3 / f(-x)^4 + 49 x f(-x^7)^7 / f(-x)^8$), and all four mod-49 congruences `LN_p144_eq7_8a`–`7_8d` ($49 \mid p(49n+r)$ for $r \in \{19, 33, 40, 47\}$).
- `Mod11.lean` (**4 IDs**): `LN_p147_eq9_6` ($11 \mid p(11n+6)$), Ramanujan's differential equations `LN_p148_eq9_8a`, `LN_p148_eq9_8b`, corrected `LN_p148_eq9_8c` ($x\,dR/dx = (PR - Q^2)/2$), plus formal **disproof** of Ramanujan's handwritten slip $x\,dR/dx \neq (PR - Q)/2$ (exact discrepancy `-120` at `coeff 1`).
- `EisensteinIdentities.lean` (**12 IDs**): `LN_p135_eq1_1`, `LN_p135_eq1_4`, `LN_p138_eq3_2`, `LN_p140_eq5_1`, `LN_p140_eq5_4a`, `LN_p140_eq5_4b`, `LN_p143_eq7_1b`, `LN_p143_eq7_1c`, `LN_p147_eq9_1a`, `LN_p147_eq9_1b`, `LN_p152_eq12_psi8`, `LN_p153_eq13_1`, plus `E2..E14 / Δ` `q`-expansion bridges and the `Γ₀(2)` Sturm-bound theorem.
- `TauCongruences.lean` (**24 IDs**): `LN_p135_eq1_5`, `LN_p135_eq1_6`, `LN_p136_eq2_1`, `LN_p138_eq3_3`, `LN_p138_eq3_5`, `LN_p139_eq4_2`, `LN_p141_eq6_2`, `LN_p150_eq10_5`, `LN_p152_eq12_1a`, `LN_p152_eq12_1b`, `LN_p153_eq12_3a`, `LN_p153_eq12_3b`, `LN_p153_eq12_4d`, `LN_p153_eq12_5c`, `LN_p153_eq12_6c`, `LN_p153_eq12_7` ($\tau(n) \equiv \sigma_{11}(n) \pmod{691}$), `LN_p162_eq17_1` (mod 23), `LN_p169_insA_mod2`, `LN_p170_insA_mod5`, `LN_p170_insA_mod7a`, `LN_p170_insA_mod7b`, `LN_p173_insG_mod3`, `LN_p176_insJ_mod256`, and `LN_p177_insJ_mod176896` ($\tau(n) \equiv \sigma_{11}(n) \pmod{176896}$ for odd $n$).

---

## Deferred Higher-Level Entries (CAS-Verified, Future Waves)

All deferred entries pass `tools/cas_gate.py --all --order 50 --strict` and are documented with their mathematical prerequisites:

- **Forty Identities (21 entries)**:
  - Level-11 / level-14 quintuple-product / modular identities: `LN_p236_id05`, `LN_p236_id10`–`id11`.
  - Three-factor / Puiseux / radical theta identities: `LN_p236_id14`–`id19`, `LN_p237_id07`.
  - Higher-level modular $\eta$-quotient and coupled $(U, V)$ systems (levels 31, 34, 39 first equality, 44, 46, 54, 66, 94): `LN_p236_id21`–`id22`, `LN_p237_id09`–`id13`, `LN_p237_id15`–`id17`, `LN_p237_id19` (plus Lean proofs of the corrected forms of the 3 disproved p. 237 slips).
- **Properties of `p(n)` and `τ(n)` (12 entries)**:
  - Level-7 weight-3 $\Gamma_0(7)$ Lambert/modular identities and mod-49 $\tau(n)$ congruence: `LN_p145_eq8_1`, `LN_p145_eq8_2`, `LN_p146_eq8_6`, plus remaining intermediate Section 3 congruences/identities awaiting congruence-subgroup $\Gamma_0(N)$ Sturm-bound infrastructure.
