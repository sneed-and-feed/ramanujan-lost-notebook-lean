/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.CubicCF.Product
public import LostNotebook.ContinuedFractions.CubicCF.Modular

/-!
# Ramanujan's Cubic Continued Fraction (Lost Notebook p. 366 & p. 44)

Umbrella module re-exporting all 9 `cubic_cf` catalog entries for `cubicCF R`:
* `CubicCF.Product`: finite `q`-binomial theorem, positive pentagonal theta series,
  `LN_p366_eq15a`, and `LN_p366_mod_neg`.
* `CubicCF.Modular`: 3-dissections and slip disproofs (`LN_p366_eq15b1`, `LN_p366_eq15c1`),
  duplication (`LN_p366_mod_q2`, `LN_p366_eq15d1`), and cubic norm identities
  (`LN_p366_eq15b2`, `LN_p366_eq15c2`, `LN_p366_eq15d2`).
-/
