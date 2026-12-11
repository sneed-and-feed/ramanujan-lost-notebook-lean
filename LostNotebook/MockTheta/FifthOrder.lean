/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.FifthOrder.Helpers
public import LostNotebook.MockTheta.FifthOrder.Group0
public import LostNotebook.MockTheta.FifthOrder.Group1
public import LostNotebook.MockTheta.FifthOrder.Slips

/-!
# Fifth-Order Mock Theta Functions and Last Letter p. 131 Slips

Thin umbrella re-exporting all 14 elementary 5th-order mock theta identities (`CAS_PASS`) from
the *Last Letter to Hardy* (Book pp. 130–131) and *Lost Notebook* (Book pp. 21, 22, 25),
including formal disproofs and corrected proofs of both Last Letter p. 131 sign slips:

* `LostNotebook.MockTheta.FifthOrder.Helpers`: shared helpers, `LN_p130_mt5_chi0_alt`,
  `LN_p025_mt5_02`, `LN_p021_mt5_01`, `LN_p022_mt5_06`, and `LN_p131_mt5_05`.
* `LostNotebook.MockTheta.FifthOrder.Group0`: Slater's four series `S₁..S₄` and pure theta/RR
  dissections.
* `LostNotebook.MockTheta.FifthOrder.Group1`: bilateral Euler swaps and `LN_p022_mt5_01`,
  `LN_p022_mt5_04`, `LN_p131_mt5_04`, `LN_p022_mt5_05`, `LN_p022_mt5_03`.
* `LostNotebook.MockTheta.FifthOrder.Slips`: unified telescoping proof of `LN_p131_mt5_01` and
  `LN_p025_mt5_01`, plus formal disproofs and corrected forms of `LN_p131_mt5_02_slip` and
  `LN_p131_mt5_03_slip`.
-/
