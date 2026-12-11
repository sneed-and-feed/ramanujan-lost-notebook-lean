/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.Wave3.UchimuraLambert.Uchimura
public import LostNotebook.Wave3.UchimuraLambert.LambertP47

/-!
# Uchimura Divisor-Lambert Chain (Book p. 14) and Level-3/5 Lambert Identities (Book p. 47)

Umbrella module re-exporting all 8 catalog identities in Wave 3A Slice 3 over any commutative
ring `R` (with division `Field K` forms where applicable):

* `LostNotebook.Wave3.UchimuraLambert.Uchimura`:
  `LN_p014_qs_01`, `LN_p014_qs_02`, `LN_p014_qs_03` (Book p. 14 `S = (-q; q)_∞` Uchimura chain).
* `LostNotebook.Wave3.UchimuraLambert.LambertP47`:
  `LN_p047_qs_00`, `LN_p047_qs_01`, `LN_p047_qs_02`, `LN_p047_qs_03`, `LN_p047_qs_04`
  (Book p. 47 cubic and level-5 Rogers–Ramanujan Lambert identities via the master
  Kronecker–Lambert theta identity).
-/
