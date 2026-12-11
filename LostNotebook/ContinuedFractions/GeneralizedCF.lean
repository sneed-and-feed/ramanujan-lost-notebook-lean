/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LostNotebook.ContinuedFractions.GeneralizedCF.EisensteinP44
public import LostNotebook.ContinuedFractions.GeneralizedCF.GollitzGordon

/-!
# Generalized q-Continued Fractions from Ramanujan's Lost Notebook (pp. 43, 44, 54)

Umbrella module re-exporting all 7 `generalized_qcf` catalog entries:
* `GeneralizedCF.EisensteinP44`: definitions, Lebesgue's identity, `LN_p043_eisenstein`,
  `LN_p044_qcf_i`, `LN_p044_qcf_ii`, and `LN_p044_qcf_vi`.
* `GeneralizedCF.GollitzGordon`: Göllnitz–Gordon continued fraction and theta identity
  (`LN_p044_qcf_viii`, `LN_p044_gg_theta`), and Book p. 54 Bauer–Muir transformation
  (`LN_p054_cf_trans`).
-/
