/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.HeckeBaileyPairs
public import LostNotebook.Core.HeckeSlice

/-!
# Bailey Inversion, 6th/10th-Order Bailey Pairs, and Hecke-Type Double-Sum Reductions

Thin umbrella module re-exporting:
* `LostNotebook.Core.HeckeBaileyPairs`: Bailey inversion, algebraic parameter-shift lemmas,
  all 9 Bailey pairs (6th-order Andrews–Hickerson & 10th-order Choi), and all 8 Hecke-type
  double-sum representations (`phi6, psi6, rho6, sigma6, phi10, psi10, X10, chi10`).
* `LostNotebook.Core.HeckeSlice`: Andrews–Hickerson 1-variable master slice identity
  `hecke121_slice_eq` and its cone-telescoping / odd-involution helpers.
-/
