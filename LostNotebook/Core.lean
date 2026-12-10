/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core.QPochhammer
public import LostNotebook.Core.RamanujanTheta
public import LostNotebook.Core.RogersRamanujan
public import LostNotebook.Core.PartitionTau

/-!
# Shared Core Library for the Ramanujan Lost Notebook Formalization

Re-exports the four foundational modules:
* `LostNotebook.Core.QPochhammer`: finite & formal infinite q-Pochhammer symbols, `eulerProd`,
  Mathlib `PowerSeries.pentagonalSeries` / `eulerFunction` / `ModularForm.eta` bridges.
* `LostNotebook.Core.RamanujanTheta`: `negSubst`, `ramanujanPhi`, `ramanujanPsi`, `ramanujanChi`,
  `ramanujanFNeg`, asymmetric & symmetric Jacobi Triple Product, Jacobi's cube identity.
* `LostNotebook.Core.RogersRamanujan`: `rogersG`, `rogersH`, `rogersGSum`, `rogersHSum`,
  generalized JTP specialization `jacobi_triple_product_pow`, and both Rogers-Ramanujan identities.
* `LostNotebook.Core.PartitionTau`: `dissect`, `uOp`, `partitionGenFun`, `tauGenFun`,
  `ramanujanTau`, `qExpansion_discriminant_eq_tauGenFun`, formal Eisenstein `P, Q, R`, `qDeriv`.
-/
