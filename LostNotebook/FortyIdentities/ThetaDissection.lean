/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.ThetaDissection.IndexOne
public import LostNotebook.FortyIdentities.ThetaDissection.IndexTwoThree

/-!
# Theta-Dissection Identities in Ramanujan's Forty Identities (Book pp. 236–237)

Umbrella module re-exporting all eight `theta_dissection` identities:
* `ThetaDissection.IndexOne`: product-clearing helpers and index `K = 1` identities
  (`LN_p236_id08`, `LN_p236_id09`, `LN_p237_id05`, `LN_p237_id06`).
* `ThetaDissection.IndexTwoThree`: index `K = 2` (`LN_p236_id06`, `LN_p236_id12`, `LN_p236_id13`)
  and index `K = 3` (`LN_p236_id07`) identities.
-/
