/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Core
public import LostNotebook.FortyIdentities
public import LostNotebook.PartitionTau

/-!
# Ramanujan's Lost Notebook in Lean 4

Root umbrella module exporting the shared Core library (`LostNotebook.Core`) and Wave 1
formalizations:
* `LostNotebook.Core`: q-Pochhammer symbols, Euler's pentagonal theorem & Dedekind eta bridges,
  Jacobi Triple Product & cube identity, Rogers-Ramanujan identities, partition & tau generating
  functions, Eisenstein series `P, Q, R`, `qDeriv`, and `dissect` / `uOp` operators.
* `LostNotebook.FortyIdentities`: Ramanujan's Forty Identities for `G(q), H(q)` (Book pp. 236–237).
* `LostNotebook.PartitionTau`: Ramanujan's manuscript on `p(n)` and `τ(n)` (Book pp. 133–216).
-/
