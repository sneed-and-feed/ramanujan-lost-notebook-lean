/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.Basic
public import LostNotebook.FortyIdentities.ThetaDissection
public import LostNotebook.FortyIdentities.SlipsAndCorrected
public import LostNotebook.FortyIdentities.ModularEta

/-!
# Ramanujan's Forty Identities for the Rogers-Ramanujan Functions (Book pp. 236–237)

Umbrella module re-exporting the Wave 1A formalization of Ramanujan's Forty Identities:
* `LostNotebook.FortyIdentities.Basic`: 2D bilateral theta-series engine, 5-dissection of `f(-q)`,
  and Watson algebraic identities (`LN_p236_id01`–`id04`, `LN_p237_id01`–`id04`).
* `LostNotebook.FortyIdentities.ThetaDissection`: theta-dissection identities (`LN_p236_id06`–`id09`,
  `LN_p236_id12`–`id13`, `LN_p237_id05`–`id06`).
* `LostNotebook.FortyIdentities.SlipsAndCorrected`: formal disproofs of all 3 manuscript copying
  slips on Book p. 237 (`LN_p237_id08`, `LN_p237_id14`, `LN_p237_id18`).
* `LostNotebook.FortyIdentities.ModularEta`: higher-level lattice-bijection identities
  (`LN_p236_id20` at level 19, `LN_p236_id23` at level 39).
-/
