/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.FortyIdentities.Basic.ThetaEngine
public import LostNotebook.FortyIdentities.Basic.WatsonIdentities
public import LostNotebook.FortyIdentities.Basic.Level5Norm

/-!
# Shared Infrastructure and Watson Algebraic Identities for Ramanujan's Forty Identities

Umbrella module re-exporting:
* `Basic.ThetaEngine`: product/substitution helpers, contraction lemmas, unified `finsum`-based
  2D bilateral theta-series engine, and canonical `theta1D` representations.
* `Basic.WatsonIdentities`: Watson algebraic identities (`LN_p236_id02`–`04`, `LN_p237_id01`–`04`).
* `Basic.Level5Norm`: 5-dissection of `f(-q)` and `LN_p236_id01`.
-/
