/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.Core.HeineBailey
public import LostNotebook.Core.AppellLerch
public import LostNotebook.Core.HeckeReduction
public import LostNotebook.Core.BilateralTheta
public import LostNotebook.Core.LowCoeff
public import LostNotebook.Core.QContinuedFraction
public import LostNotebook.FortyIdentities
public import LostNotebook.PartitionTau
public import LostNotebook.MockTheta
public import LostNotebook.ContinuedFractions
public import LostNotebook.Wave3

/-!
# Ramanujan's Lost Notebook in Lean 4

Root umbrella module exporting the shared Core library and Wave 1 + Wave 2 + Wave 3A formalizations:
* `LostNotebook.Core`: q-Pochhammer symbols, Euler's pentagonal theorem & Dedekind eta bridges,
  Jacobi Triple Product & cube identity, Rogers–Ramanujan identities, partition & tau generating
  functions, Eisenstein series `P, Q, R`, `qDeriv`, and `dissect` / `uOp` operators.
* `LostNotebook.Core.HeineBailey`: formal `q`-binomial theorem, Heine transformations,
  Rogers–Fine, `q`-Chu–Vandermonde, `q`-Pfaff–Saalschütz, Bailey's transform & Bailey's lemma.
* `LostNotebook.Core.AppellLerch`: bilateral sums, Appell–Lerch sums, Hecke-type double sums,
  and all 31 mock theta function definitions (orders 3, 5, 6, 7, 10).
* `LostNotebook.Core.HeckeReduction`: Bailey inversion, 9 Bailey pairs for 6th/10th-order mock
  theta functions, 8 Hecke double-sum representations, and `hecke121_slice_eq`.
* `LostNotebook.Core.BilateralTheta`: canonical `fTheta`, positive JTP (`0 < r < k`), `theta1D`,
  coset-splitting, involution cancellation, and 2D bilateral parity-bijection engine.
* `LostNotebook.Core.LowCoeff`: exact low-order coefficient calculus (`Low`, `Low2`, `Low3`)
  over any commutative ring `R` for kernel-verified slip disproofs.
* `LostNotebook.Core.QContinuedFraction`: formal `q`-continued fraction convergence engine,
  `rogersCF`, `cubicCF`, `gollitzGordonCF`, and `rogersCF_eq_rogersH_div_rogersG`.
* `LostNotebook.FortyIdentities`: Ramanujan's Forty Identities for `G(q), H(q)` (Book pp. 236–237).
* `LostNotebook.PartitionTau`: Ramanujan's manuscript on `p(n)` and `τ(n)` (Book pp. 133–216).
* `LostNotebook.MockTheta`: 3rd-, 5th-, 6th-, and 10th-order mock theta functions (Last Letter &
  Lost Notebook).
* `LostNotebook.ContinuedFractions`: Rogers–Ramanujan, cubic, Göllnitz–Gordon, Eisenstein, and
  generalized `q`-continued fractions (Lost Notebook).
* `LostNotebook.Wave3`: Wave 3A Section 1 formalizations — partial/false theta identities (with
  disproofs & corrected proofs of the 3 Book p. 38 slips), Uchimura & level-3/5 Lambert series,
  Book pp. 24/33/34 Rogers–Ramanujan–Slater & Eulerian series, Ramanujan's bilateral `${}_1\psi_1$`,
  Book pp. 54–56 cubic/level-5 theta dissections, and Schläfli level-5 modular equations.
-/
