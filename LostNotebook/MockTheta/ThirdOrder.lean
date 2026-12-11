/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.MockTheta.ThirdOrder.Helpers
public import LostNotebook.MockTheta.ThirdOrder.Identities
public import LostNotebook.MockTheta.ThirdOrder.Watson
public import LostNotebook.MockTheta.ThirdOrder.CubicSextic

/-!
# Ramanujan's Third-Order Mock Theta Functions (Last Letter pp. 129–130 & Lost Notebook pp. 15, 17, 31)

Thin umbrella re-exporting all 8 algebraic third-order mock theta identities (`CAS_PASS`) from
Ramanujan's Last Letter to Hardy (pp. 129–130) and the Lost Notebook (pp. 15, 17, 31):

* `LostNotebook.MockTheta.ThirdOrder.Helpers`: shared power-series helpers, concrete Eisenstein
  integers `ℤ[ω]`, `heine_limit_euler`, and Watson's universal 1-parameter Bailey pair engine.
* `LostNotebook.MockTheta.ThirdOrder.Identities`: `LN_p130_mt3_01`, `LN_p130_mt3_02`,
  `LN_p031_mt3_01`, and `LN_p031_mt3_03`.
* `LostNotebook.MockTheta.ThirdOrder.Watson`: generalized Fine transformation, Jacobi Lambert
  series for `φ_θ(-q)²` and `ψ_θ(q)²`, and Watson's Appell–Lerch formulas for `f, χ, ω, ρ`.
* `LostNotebook.MockTheta.ThirdOrder.CubicSextic`: `LN_p130_mt3_03`, `LN_p015_mt3_01`,
  `LN_p017_mt3_02`, and `LN_p017_mt3_03`.
-/
