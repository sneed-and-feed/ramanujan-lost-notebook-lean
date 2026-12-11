/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.RogersRamanujanCF
public import LostNotebook.ContinuedFractions.CubicCF
public import LostNotebook.ContinuedFractions.GeneralizedCF

/-!
# Ramanujan's q-Continued Fractions (Lost Notebook)

Umbrella module re-exporting the Wave 2B formalization of all 42 formalizable `q`-continued
fraction identities in `catalog/pages/q_continued_fractions.json`:
* `LostNotebook.ContinuedFractions.RogersRamanujanCF`: 26 entries for the Rogers–Ramanujan
  continued fraction `R(q)` (modular equations, 2- and 5-dissections, Watson/Andrews–Berndt
  relations, finite truncations, and formal disproofs + corrected proofs of 4 manuscript slips).
* `LostNotebook.ContinuedFractions.CubicCF`: all 9 entries for Ramanujan's cubic continued
  fraction `G(q)` (Book p. 366), including formal disproofs + corrected proofs of 2 manuscript
  slips.
* `LostNotebook.ContinuedFractions.GeneralizedCF`: all 7 entries for the Göllnitz–Gordon,
  Eisenstein, and generalized `q`-continued fractions (Book pp. 43, 44, 54).
-/
