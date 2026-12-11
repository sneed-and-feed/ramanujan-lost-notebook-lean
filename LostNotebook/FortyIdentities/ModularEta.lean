/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.ModularEta19
public import LostNotebook.FortyIdentities.ModularEta39

/-!
# Rogers-Blecksmith-Lambert and Higher-Level Eta-Quotient Identities (Book pp. 236–237)

Umbrella module re-exporting the higher-level lattice-bijection identities from the
rogers_blecksmith_lambert and modular_eta_quotient clusters of Ramanujan's *Forty Identities
for the Rogers-Ramanujan Functions* (Lost Notebook, Book pp. 236–237):

* LostNotebook.FortyIdentities.ModularEta19: shared theta bridges, ℤ × ℤ lattice-coefficient
  machinery, and **LN_p236_id20** (Berndt et al. Entry 3.17, Book p. 236 line 22, level 19).
* LostNotebook.FortyIdentities.ModularEta39: **LN_p236_id23** (Berndt et al. Entry 3.19,
  Book p. 236 lines 24 & 26, level 39).

## Deferred Higher-Level Identities
The remaining higher-level entries in rogers_blecksmith_lambert and modular_eta_quotient
(LN_p236_id21 level 31, LN_p236_id22 level 39 first equality, LN_p237_id09–id10 level 44,
LN_p237_id11–id12 level 34, LN_p237_id13 level 46, LN_p237_id15–id16 level 66,
LN_p237_id17 level 54, LN_p237_id19 level 94, and the corrected forms of the three
manuscript slips LN_p237_id08, LN_p237_id14, LN_p237_id18 whose manuscript statements
are formally disproved in LostNotebook.FortyIdentities.SlipsAndCorrected) are deferred
pending higher-level modular-form / Sturm-bound infrastructure.
-/
