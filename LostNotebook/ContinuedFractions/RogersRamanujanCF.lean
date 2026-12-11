/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Core
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Modular
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.CubicModular
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Dissections
public import LostNotebook.ContinuedFractions.RogersRamanujanCF.Finite

/-!
# Rogers–Ramanujan Continued Fraction Identities from Ramanujan's Lost Notebook

Umbrella module re-exporting all 26 formalizable catalog entries (22 `CAS_PASS` identities +
4 genuine `RAMANUJAN_SLIP` entries with both formal disproofs and corrected theorems) for the
Rogers–Ramanujan continued fraction `rogersCF R`:
* `RogersRamanujanCF.Core`: shared helpers, `rr_cf_core` (`LN_p044_qcf_iii`, `LN_p364_eq7a/7b/8a/6`,
  `LN_p363_eq5`), and `LN_p365_eq14`.
* `RogersRamanujanCF.Modular`: modular equations `LN_p365_eq10a/10b/10c/12/13`, `LN_p056_qcf01`,
  `LN_p053_qcf01`, `LN_p205_qcf01/02`.
* `RogersRamanujanCF.CubicModular`: cubic modular equation `LN_p365_eq11`.
* `RogersRamanujanCF.Dissections`: pentagonal quotients and 2- and 5-dissections (`LN_p050_*`).
* `RogersRamanujanCF.Finite`: finite continued fraction & Schur polynomials (`LN_p057_*`).
-/
