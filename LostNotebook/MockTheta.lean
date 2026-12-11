/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.ThirdOrder
public import LostNotebook.MockTheta.FifthOrder
public import LostNotebook.MockTheta.FifthOrderConjectures
public import LostNotebook.MockTheta.SixthOrder
public import LostNotebook.MockTheta.TenthOrder

/-!
# Mock Theta Functions (Last Letter to Hardy & Lost Notebook)

Umbrella module re-exporting the Wave 2A formalization of Ramanujan's mock theta functions:
* `LostNotebook.MockTheta.ThirdOrder`: all 8 algebraic 3rd-order mock theta identities
  (Last Letter p. 130, Lost Notebook pp. 15, 17, 31).
* `LostNotebook.MockTheta.FifthOrder`: all 14 elementary 5th-order mock theta identities
  (Last Letter pp. 130–131, Lost Notebook pp. 21, 22, 25), including formal disproofs and
  corrected proofs of Ramanujan's two Last Letter p. 131 sign slips.
* `LostNotebook.MockTheta.FifthOrderConjectures`: exact formal statements of the 10 Mock Theta
  Conjectures (Lost Notebook pp. 19–20) and the Andrews–Garvan equivalence reductions
  (`andrews_garvan_group0_equiv`, `andrews_garvan_group1_equiv`).
* `LostNotebook.MockTheta.SixthOrder`: 6th-order Appell–Lerch representations (`LN_p004_mt6_01`,
  `LN_p004_mt6_03`), structural reductions (`LN_p013_mt6_05_implies_06`,
  `LN_p013_mt6_05_iff_hecke_d0`, `eulerProd_mul_gamma6`), and exact formal statements of the
  remaining 6th-order identities (Lost Notebook pp. 4, 6/16, 13, 17).
* `LostNotebook.MockTheta.TenthOrder`: formal disproof of Ramanujan's p. 9 identity (3) sign slip
  (`LN_p009_mt10_03_slip`), Hecke double-sum 2-, 3-, and 4-dissections, and exact formal
  statements of the remaining 10th-order identities (Lost Notebook p. 9).
-/
