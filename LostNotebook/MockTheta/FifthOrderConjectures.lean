/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrderConjectures.ThetaLemmas
public import LostNotebook.MockTheta.FifthOrderConjectures.Equivalences

/-!
# Ramanujan's Ten Mock Theta Conjectures (Lost Notebook pp. 19–20)

Thin umbrella re-exporting Ramanujan's ten 5th-order Mock Theta Conjectures (`MTC01..MTC10`)
and the complete Andrews–Garvan (1989) equivalence theorems:
* `LostNotebook.MockTheta.FifthOrderConjectures.ThetaLemmas`: `fTheta`, positive Jacobi Triple
  Product, and six pure product identities.
* `LostNotebook.MockTheta.FifthOrderConjectures.Equivalences`: 2D theta parity bijections,
  Andrews–Garvan theta/RR identities, `MTC01..MTC10`, and `andrews_garvan_group0_equiv` /
  `andrews_garvan_group1_equiv`.
-/
