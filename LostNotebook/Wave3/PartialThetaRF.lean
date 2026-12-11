/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.PartialThetaRF.Part1
public import LostNotebook.Wave3.PartialThetaRF.Part2

/-!
# Rogers–Fine & False Pentagonal Partial Theta Identities (Wave 3A, Slice 1)

Umbrella module re-exporting all 9 Rogers–Fine and false-pentagonal partial theta identities
from Ramanujan's Lost Notebook (`catalog/pages/lost_notebook_partial_theta.json`, pp. 28, 29,
36, 37) over any commutative ring `R`:

* `LostNotebook.Wave3.PartialThetaRF.Part1`:
  `LN_p028_pt_sq`, `LN_p028_pt_tri`, `LN_p029_pt_01`, `LN_p036_pt_rf1`, `LN_p037_pt_01`,
  `LN_p036_pt_rf2`, `LN_p037_pt_02a`, `LN_p037_pt_02b`.
* `LostNotebook.Wave3.PartialThetaRF.Part2`:
  `LN_p029_pt_02` (via the `q → q²` Bailey base-change engine, Slater pair `B(1)`, and the
  2-parameter Bailey Lemma).
-/
