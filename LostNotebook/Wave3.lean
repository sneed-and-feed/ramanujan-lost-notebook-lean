/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.PartialThetaRF
public import LostNotebook.Wave3.PartialThetaMod3
public import LostNotebook.Wave3.FalseTheta
public import LostNotebook.Wave3.PartialThetaExtra
public import LostNotebook.Wave3.UchimuraLambert
public import LostNotebook.Wave3.ThetaEulerian
public import LostNotebook.Wave3.SlaterP24
public import LostNotebook.Wave3.SlaterP33
public import LostNotebook.Wave3.Bilateral1Psi1
public import LostNotebook.Wave3.Level5Dissections
public import LostNotebook.Wave3.SchlafliCore

/-!
# Ramanujan's Lost Notebook — Wave 3A (Section 1: Partial/False Theta, q-Series/Lambert, Modular Equations)

Umbrella module re-exporting all 11 Wave 3A modules covering 72 distinct catalog entries across
`catalog/pages/lost_notebook_partial_theta.json`, `catalog/pages/lost_notebook_qseries_lambert.json`,
and `catalog/pages/lost_notebook_modular_eqs.json`:

* `LostNotebook.Wave3.PartialThetaRF`: 9 Rogers–Fine & false pentagonal partial theta identities
  (Book pp. 28–29, 36–37).
* `LostNotebook.Wave3.PartialThetaMod3`: 6 Book pp. 36–39 mod-3 partial theta identities,
  including formal disproofs and corrected general-`a` proofs of all 3 Book p. 38 slips
  (`LN_p038_pt_dissect_slip`, `LN_p038_pt_mod3_1_slip`, `LN_p038_pt_mod3_2_slip`).
* `LostNotebook.Wave3.FalseTheta`: 4 false theta & Bailey-pair Eulerian identities (Book pp. 6, 41).
* `LostNotebook.Wave3.PartialThetaExtra`: 8 remaining Tier-1 partial/false theta & Rogers false
  theta identities (Book pp. 3, 6, 12, 41).
* `LostNotebook.Wave3.UchimuraLambert`: 3 Book p. 14 Uchimura divisor-generating partial-product
  identities and 5 Book p. 47 cubic/level-5 Lambert & Legendre–Lambert identities.
* `LostNotebook.Wave3.ThetaEulerian`: 4 Book p. 34 `φ(±q^k)/φ(-q)` Eulerian series identities.
* `LostNotebook.Wave3.SlaterP24`: 6 Book p. 24 Rogers–Ramanujan–Slater & Bailey identities.
* `LostNotebook.Wave3.SlaterP33`: 4 Book p. 33 Rogers–Ramanujan–Slater & Bailey identities.
* `LostNotebook.Wave3.Bilateral1Psi1`: 3 Book pp. 8, 26–27 identities, including Ramanujan's
  bilateral `${}_1\psi_1$` summation (`LN_p027_qs_1psi1`).
* `LostNotebook.Wave3.Level5Dissections`: 4 Book p. 54 cubic dissections and 5 Book p. 56 level-5
  theta factorizations.
* `LostNotebook.Wave3.SchlafliCore`: Book p. 55 icosahedral Rogers–Ramanujan identity and 10
  Schläfli level-5 modular equations (`n ∈ {2, 3, 4, 5}`).
-/
