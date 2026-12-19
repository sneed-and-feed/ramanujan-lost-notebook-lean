/-
Copyright (c) 2026 Ramanujan Lost Notebook Lean 4 Project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
import LostNotebook.FortyIdentities

/-!
# Ramanujan's Forty Identities for the Rogers–Ramanujan Functions — Verified Solution

Complete machine-checked proofs of all 42 entries from Watson's handwritten copy of Srinivasa
Ramanujan's *Forty Identities for the Rogers–Ramanujan Functions* (*Lost Notebook*, Narosa
Publishing House, 1988, pp. 236–237), matching `Palomar.FortyIdentities.Challenge` verbatim and
discharging every target theorem directly via `LostNotebook.FortyIdentities`.
-/

@[expose] public section

namespace Palomar.FortyIdentities

open PowerSeries
open scoped Classical

universe u

/-- Triangular number `n(n + 1) / 2`. -/
def triNat (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- Finite `q`-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
def qPochhammer {R : Type u} [CommRing R] (a q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (1 - a * q ^ k)

/-- Formal infinite `q`-Pochhammer symbol `(a; q)_∞` defined coefficientwise via stabilization. -/
noncomputable def qPochhammerInf {R : Type u} [CommRing R] (a q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (qPochhammer a q (n + 1)).coeff n

/-- Alternating sign substitution `q ↦ -q` on `R⟦X⟧`. -/
noncomputable def negSubst (R : Type u) [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n * f.coeff n

/-- Euler product `(q; q)_∞ = ∏_{n ≥ 1} (1 - qⁿ)` in `R⟦X⟧`. -/
noncomputable def eulerProd (R : Type u) [CommRing R] : R⟦X⟧ :=
  qPochhammerInf (X : R⟦X⟧) X

/-- Expanded Euler product `(q^k; q^k)_∞ = ∏_{n ≥ 1} (1 - q^{kn})` in `R⟦X⟧`. -/
noncomputable def eulerProdPow (R : Type u) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  qPochhammerInf ((X : R⟦X⟧) ^ k) (X ^ k)

/-- Ramanujan's classical theta function `φ(q) = 1 + 2 ∑_{k ≥ 1} q^{k²}`. -/
noncomputable def ramanujanPhi (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Ramanujan's classical theta function `ψ(q) = ∑_{k ≥ 0} q^{k(k+1)/2}`. -/
noncomputable def ramanujanPsi (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if ∃ k : ℕ, triNat k = n then 1 else 0

/-- Ramanujan's auxiliary theta function `χ(q) = (-q; q²)_∞`. -/
noncomputable def ramanujanChi (R : Type u) [CommRing R] : R⟦X⟧ :=
  qPochhammerInf (-X : R⟦X⟧) (X ^ 2)

/-- Denominator `(q; q⁵)_∞ (q⁴; q⁵)_∞` of the first Rogers–Ramanujan function `G(q)`. -/
noncomputable def rogersGDenom (R : Type u) [CommRing R] : R⟦X⟧ :=
  qPochhammerInf (X : R⟦X⟧) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 4) (X ^ 5)

/-- Denominator `(q²; q⁵)_∞ (q³; q⁵)_∞` of the second Rogers–Ramanujan function `H(q)`. -/
noncomputable def rogersHDenom (R : Type u) [CommRing R] : R⟦X⟧ :=
  qPochhammerInf ((X : R⟦X⟧) ^ 2) (X ^ 5) * qPochhammerInf ((X : R⟦X⟧) ^ 3) (X ^ 5)

/-- First Rogers–Ramanujan function `G(q) = 1 / ((q; q⁵)_∞ (q⁴; q⁵)_∞)`. -/
noncomputable def rogersG (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (rogersGDenom R) 1

/-- Second Rogers–Ramanujan function `H(q) = 1 / ((q²; q⁵)_∞ (q³; q⁵)_∞)`. -/
noncomputable def rogersH (R : Type u) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (rogersHDenom R) 1

/-! ### Book p. 236 (Identities 1–23) -/

/-- Book p. 236, Entry 1: `G(q)¹¹ H(q) - q² G(q) H(q)¹¹ = 1 + 11 q (G(q) H(q))⁶`. -/
theorem p236_id01 (R : Type u) [CommRing R] :
    (rogersG R) ^ 11 * rogersH R - X ^ 2 * rogersG R * (rogersH R) ^ 11 =
      1 + 11 * X * (rogersG R * rogersH R) ^ 6 :=
  LostNotebook.LN_p236_id01 R

/-- Book p. 236, Entry 2: `G(q) G(q⁴) + q H(q) H(q⁴) = χ(q)²`. -/
theorem p236_id02 (R : Type u) [CommRing R] :
    rogersG R * (rogersG R).expand 4 (Nat.succ_ne_zero 3) +
      X * (rogersH R * (rogersH R).expand 4 (Nat.succ_ne_zero 3)) =
    (ramanujanChi R) ^ 2 :=
  LostNotebook.LN_p236_id02 R

/-- Book p. 236, Entry 3 (cleared): `f(-q²) χ(q)² = φ(q)`. -/
theorem p236_id03 (R : Type u) [CommRing R] :
    eulerProdPow R 2 * (ramanujanChi R) ^ 2 = ramanujanPhi R :=
  LostNotebook.LN_p236_id03_cleared R

/-- Book p. 236, Entry 4 (cleared): `f(-q²) (G(q) G(q⁴) - q H(q) H(q⁴)) = φ(q⁵)`. -/
theorem p236_id04 (R : Type u) [CommRing R] :
    eulerProdPow R 2 *
      (rogersG R * (rogersG R).expand 4 (Nat.succ_ne_zero 3) -
        X * (rogersH R * (rogersH R).expand 4 (Nat.succ_ne_zero 3))) =
    (ramanujanPhi R).expand 5 (Nat.succ_ne_zero 4) :=
  LostNotebook.LN_p236_id04_cleared R

/-- Book p. 236, Entry 5: `G(q¹¹) H(q) - q² G(q) H(q¹¹) = 1`. -/
theorem p236_id05 (R : Type u) [CommRing R] :
    (rogersG R).expand 11 (Nat.succ_ne_zero 10) * rogersH R -
      X ^ 2 * (rogersG R * (rogersH R).expand 11 (Nat.succ_ne_zero 10)) = 1 :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id05 R

/-- Book p. 236, Entry 6: `G(q¹⁶) H(q) - q³ G(q) H(q¹⁶) = χ(q²)`. -/
theorem p236_id06 (R : Type u) [CommRing R] :
    (rogersG R).expand 16 (Nat.succ_ne_zero 15) * rogersH R -
      X ^ 3 * (rogersG R * (rogersH R).expand 16 (Nat.succ_ne_zero 15)) =
    (ramanujanChi R).expand 2 (Nat.succ_ne_zero 1) :=
  LostNotebook.LN_p236_id06 R

/-- Book p. 236, Entry 7 (cleared): `f(-q) f(-q⁹) (G(q) G(q⁹) + q² H(q) H(q⁹)) = f(-q³)²`. -/
theorem p236_id07 (R : Type u) [CommRing R] :
    eulerProd R * eulerProdPow R 9 *
      (rogersG R * (rogersG R).expand 9 (Nat.succ_ne_zero 8) +
        X ^ 2 * (rogersH R * (rogersH R).expand 9 (Nat.succ_ne_zero 8))) =
    (eulerProdPow R 3) ^ 2 :=
  LostNotebook.LN_p236_id07_cleared R

/-- Book p. 236, Entry 8 (cleared): `χ(-q) (G(q²) G(q³) + q H(q²) H(q³)) = χ(-q³)`. -/
theorem p236_id08 (R : Type u) [CommRing R] :
    negSubst R (ramanujanChi R) *
      ((rogersG R).expand 2 (Nat.succ_ne_zero 1) * (rogersG R).expand 3 (Nat.succ_ne_zero 2) +
        X * ((rogersH R).expand 2 (Nat.succ_ne_zero 1) *
          (rogersH R).expand 3 (Nat.succ_ne_zero 2))) =
    (negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) :=
  LostNotebook.LN_p236_id08_cleared R

/-- Book p. 236, Entry 9 (cleared): `χ(-q³) (G(q⁶) H(q) - q G(q) H(q⁶)) = χ(-q)`. -/
theorem p236_id09 (R : Type u) [CommRing R] :
    (negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) *
      ((rogersG R).expand 6 (Nat.succ_ne_zero 5) * rogersH R -
        X * (rogersG R * (rogersH R).expand 6 (Nat.succ_ne_zero 5))) =
    negSubst R (ramanujanChi R) :=
  LostNotebook.LN_p236_id09_cleared R

/-- Book p. 236, Entry 10 (cleared): `χ(-q⁷) (G(q⁷) H(q²) - q G(q²) H(q⁷)) = χ(-q)`. -/
theorem p236_id10 (R : Type u) [CommRing R] :
    (negSubst R (ramanujanChi R)).expand 7 (Nat.succ_ne_zero 6) *
      ((rogersG R).expand 7 (Nat.succ_ne_zero 6) * (rogersH R).expand 2 (Nat.succ_ne_zero 1) -
        X * ((rogersG R).expand 2 (Nat.succ_ne_zero 1) *
          (rogersH R).expand 7 (Nat.succ_ne_zero 6))) =
    negSubst R (ramanujanChi R) :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id10_cleared R

/-- Book p. 236, Entry 11 (cleared): `χ(-q) (G(q) G(q¹⁴) + q³ H(q) H(q¹⁴)) = χ(-q⁷)`. -/
theorem p236_id11 (R : Type u) [CommRing R] :
    negSubst R (ramanujanChi R) *
      (rogersG R * (rogersG R).expand 14 (Nat.succ_ne_zero 13) +
        X ^ 3 * (rogersH R * (rogersH R).expand 14 (Nat.succ_ne_zero 13))) =
    (negSubst R (ramanujanChi R)).expand 7 (Nat.succ_ne_zero 6) :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id11_cleared R

/-- Book p. 236, Entry 12 (cleared):
`χ(-q³) χ(-q¹²) (G(q⁸) H(q³) - q G(q³) H(q⁸)) = χ(-q) χ(-q⁴)`. -/
theorem p236_id12 (R : Type u) [CommRing R] :
    (negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) *
        (negSubst R (ramanujanChi R)).expand 12 (Nat.succ_ne_zero 11) *
      ((rogersG R).expand 8 (Nat.succ_ne_zero 7) * (rogersH R).expand 3 (Nat.succ_ne_zero 2) -
        X * ((rogersG R).expand 3 (Nat.succ_ne_zero 2) *
          (rogersH R).expand 8 (Nat.succ_ne_zero 7))) =
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 4 (Nat.succ_ne_zero 3) :=
  LostNotebook.LN_p236_id12_cleared R

/-- Book p. 236, Entry 13 (cleared):
`χ(-q) χ(-q⁴) (G(q) G(q²⁴) + q⁵ H(q) H(q²⁴)) = χ(-q³) χ(-q¹²)`. -/
theorem p236_id13 (R : Type u) [CommRing R] :
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 4 (Nat.succ_ne_zero 3) *
      (rogersG R * (rogersG R).expand 24 (Nat.succ_ne_zero 23) +
        X ^ 5 * (rogersH R * (rogersH R).expand 24 (Nat.succ_ne_zero 23))) =
    (negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) *
      (negSubst R (ramanujanChi R)).expand 12 (Nat.succ_ne_zero 11) :=
  LostNotebook.LN_p236_id13_cleared R

/-- Book p. 236, Entry 14 (cleared):
`χ(-q³) χ(-q¹⁸) (G(q⁹) H(q⁴) - q G(q⁴) H(q⁹)) = χ(-q) χ(-q⁶)`. -/
theorem p236_id14 (R : Type u) [CommRing R] :
    ((negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) *
      (negSubst R (ramanujanChi R)).expand 18 (Nat.succ_ne_zero 17)) *
      ((rogersG R).expand 9 (Nat.succ_ne_zero 8) * (rogersH R).expand 4 (Nat.succ_ne_zero 3) -
        X * ((rogersG R).expand 4 (Nat.succ_ne_zero 3) *
          (rogersH R).expand 9 (Nat.succ_ne_zero 8))) =
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 6 (Nat.succ_ne_zero 5) :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id14_cleared R

/-- Book p. 236, Entry 15 (cleared):
`χ(-q³) χ(-q²) (G(q³⁶) H(q) - q⁷ G(q) H(q³⁶)) = χ(-q⁶) χ(-q⁹)`. -/
theorem p236_id15 (R : Type u) [CommRing R] :
    ((negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) *
      (negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1)) *
      ((rogersG R).expand 36 (Nat.succ_ne_zero 35) * rogersH R -
        X ^ 7 * (rogersG R * (rogersH R).expand 36 (Nat.succ_ne_zero 35))) =
    (negSubst R (ramanujanChi R)).expand 6 (Nat.succ_ne_zero 5) *
      (negSubst R (ramanujanChi R)).expand 9 (Nat.succ_ne_zero 8) :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id15_cleared R

/-- Book p. 236, Entry 16:
`G(q³) G(q⁷) + q² H(q³) H(q⁷) = G(q²¹) H(q) - q⁴ G(q) H(q²¹)`. -/
theorem p236_id16 (R : Type u) [CommRing R] :
    (rogersG R).expand 3 (Nat.succ_ne_zero 2) * (rogersG R).expand 7 (Nat.succ_ne_zero 6) +
      X ^ 2 * ((rogersH R).expand 3 (Nat.succ_ne_zero 2) *
        (rogersH R).expand 7 (Nat.succ_ne_zero 6)) =
    (rogersG R).expand 21 (Nat.succ_ne_zero 20) * rogersH R -
      X ^ 4 * (rogersG R * (rogersH R).expand 21 (Nat.succ_ne_zero 20)) :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id16 R

/-- Book p. 236, Entry 17:
`2 q (G(q⁶) G(q¹⁴) + q⁴ H(q⁶) H(q¹⁴)) = χ(q) χ(-q³) χ(q⁷) χ(-q²¹) - χ(-q) χ(q³) χ(-q⁷) χ(q²¹)`. -/
theorem p236_id17 (R : Type u) [CommRing R] :
    2 * X * ((rogersG R).expand 6 (Nat.succ_ne_zero 5) *
        (rogersG R).expand 14 (Nat.succ_ne_zero 13) +
      X ^ 4 * ((rogersH R).expand 6 (Nat.succ_ne_zero 5) *
        (rogersH R).expand 14 (Nat.succ_ne_zero 13))) =
    ramanujanChi R * (negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) *
      (ramanujanChi R).expand 7 (Nat.succ_ne_zero 6) *
      (negSubst R (ramanujanChi R)).expand 21 (Nat.succ_ne_zero 20) -
    negSubst R (ramanujanChi R) * (ramanujanChi R).expand 3 (Nat.succ_ne_zero 2) *
      (negSubst R (ramanujanChi R)).expand 7 (Nat.succ_ne_zero 6) *
      (ramanujanChi R).expand 21 (Nat.succ_ne_zero 20) :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id17 R

/-- Book p. 236, Entry 18:
`G(q²) G(q¹³) + q³ H(q²) H(q¹³) = G(q²⁶) H(q) - q⁵ G(q) H(q²⁶)`. -/
theorem p236_id18 (R : Type u) [CommRing R] :
    (rogersG R).expand 2 (Nat.succ_ne_zero 1) * (rogersG R).expand 13 (Nat.succ_ne_zero 12) +
      X ^ 3 * ((rogersH R).expand 2 (Nat.succ_ne_zero 1) *
        (rogersH R).expand 13 (Nat.succ_ne_zero 12)) =
    (rogersG R).expand 26 (Nat.succ_ne_zero 25) * rogersH R -
      X ^ 5 * (rogersG R * (rogersH R).expand 26 (Nat.succ_ne_zero 25)) :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id18 R

/-- Book p. 236, Entry 19 (squared cleared form):
`χ(-q) χ(-q¹³) (G(q²) G(q¹³) + q³ H(q²) H(q¹³))² = χ(-q¹³)² - q χ(-q)²`. -/
theorem p236_id19 (R : Type u) [CommRing R] :
    negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 13 (Nat.succ_ne_zero 12) *
      ((rogersG R).expand 2 (Nat.succ_ne_zero 1) * (rogersG R).expand 13 (Nat.succ_ne_zero 12) +
        X ^ 3 * ((rogersH R).expand 2 (Nat.succ_ne_zero 1) *
          (rogersH R).expand 13 (Nat.succ_ne_zero 12))) ^ 2 =
    ((negSubst R (ramanujanChi R)).expand 13 (Nat.succ_ne_zero 12)) ^ 2 -
      X * (negSubst R (ramanujanChi R)) ^ 2 :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id19_cleared R

/-- Book p. 236, Entry 20 (level 19, under `q ↦ q²`, cleared by `4 q`):
`4 q (G(q²) G(q³⁸) + q⁸ H(q²) H(q³⁸)) = (χ(q) χ(q¹⁹))² - (χ(-q) χ(-q¹⁹))² - 4 q⁵ / (χ(-q²) χ(-q³⁸))²`. -/
theorem p236_id20 (R : Type u) [CommRing R] :
    4 * X * ((rogersG R).expand 2 (Nat.succ_ne_zero 1) *
        (rogersG R).expand 38 (Nat.succ_ne_zero 37) +
      X ^ 8 * ((rogersH R).expand 2 (Nat.succ_ne_zero 1) *
        (rogersH R).expand 38 (Nat.succ_ne_zero 37))) =
      (ramanujanChi R * (ramanujanChi R).expand 19 (Nat.succ_ne_zero 18)) ^ 2 -
      (negSubst R (ramanujanChi R) *
        (negSubst R (ramanujanChi R)).expand 19 (Nat.succ_ne_zero 18)) ^ 2 -
      4 * X ^ 5 * PowerSeries.invOfUnit
        (((negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1) *
          (negSubst R (ramanujanChi R)).expand 38 (Nat.succ_ne_zero 37)) ^ 2) 1 :=
  LostNotebook.FortyIdentities.ModularEta.ln_p236_id20 R

/-- Book p. 236, Entry 21 (level 31, cleared):
`2 q (G(q³¹) H(q) - q⁶ G(q) H(q³¹)) χ(-q²) χ(-q⁶²) = (χ(q) χ(q³¹) - χ(-q) χ(-q³¹)) χ(-q²) χ(-q⁶²) + 2 q⁴`. -/
theorem p236_id21 (R : Type u) [CommRing R] :
    2 * X * ((rogersG R).expand 31 (Nat.succ_ne_zero 30) * rogersH R -
        X ^ 6 * (rogersG R * (rogersH R).expand 31 (Nat.succ_ne_zero 30))) *
      ((negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1) *
        (negSubst R (ramanujanChi R)).expand 62 (Nat.succ_ne_zero 61)) =
    (ramanujanChi R * (ramanujanChi R).expand 31 (Nat.succ_ne_zero 30) -
      negSubst R (ramanujanChi R) *
        (negSubst R (ramanujanChi R)).expand 31 (Nat.succ_ne_zero 30)) *
      ((negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1) *
        (negSubst R (ramanujanChi R)).expand 62 (Nat.succ_ne_zero 61)) +
    2 * X ^ 4 :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id21_cleared R

/-- Book p. 236, Entry 22 (level 39):
`(G(q) G(q³⁹) + q⁸ H(q) H(q³⁹)) f(-q) f(-q³⁹) = (G(q¹³) H(q³) - q² G(q³) H(q¹³)) f(-q³) f(-q¹³)`. -/
theorem p236_id22 (R : Type u) [CommRing R] :
    (rogersG R * (rogersG R).expand 39 (Nat.succ_ne_zero 38) +
        X ^ 8 * (rogersH R * (rogersH R).expand 39 (Nat.succ_ne_zero 38))) *
        eulerProd R * eulerProdPow R 39 =
    ((rogersG R).expand 13 (Nat.succ_ne_zero 12) * (rogersH R).expand 3 (Nat.succ_ne_zero 2) -
        X ^ 2 * ((rogersG R).expand 3 (Nat.succ_ne_zero 2) *
          (rogersH R).expand 13 (Nat.succ_ne_zero 12))) *
        eulerProdPow R 3 * eulerProdPow R 13 :=
  LostNotebook.FortyIdentities.SturmP236.LN_p236_id22 R

/-- Book p. 236, Entry 23 (level 39):
`2 q (G(q) G(q³⁹) + q⁸ H(q) H(q³⁹)) f(-q) f(-q³⁹) = φ(-q³) φ(-q¹³) - φ(-q) φ(-q³⁹)`. -/
theorem p236_id23 (R : Type u) [CommRing R] :
    2 * X * ((rogersG R * (rogersG R).expand 39 (Nat.succ_ne_zero 38) +
        X ^ 8 * (rogersH R * (rogersH R).expand 39 (Nat.succ_ne_zero 38))) *
        eulerProd R * eulerProdPow R 39) =
      (negSubst R (ramanujanPhi R)).expand 3 (Nat.succ_ne_zero 2) *
        (negSubst R (ramanujanPhi R)).expand 13 (Nat.succ_ne_zero 12) -
      negSubst R (ramanujanPhi R) *
        (negSubst R (ramanujanPhi R)).expand 39 (Nat.succ_ne_zero 38) :=
  LostNotebook.FortyIdentities.ModularEta.ln_p236_id23 R

/-! ### Book p. 237 (Identities 1–19, including disproofs of the 3 manuscript copying slips) -/

/-- Book p. 237, Entry 1 (cleared): `χ(-q²)² (G(q) H(-q) + G(-q) H(q)) = 2`. -/
theorem p237_id01 (R : Type u) [CommRing R] :
    ((negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1)) ^ 2 *
      (rogersG R * negSubst R (rogersH R) + negSubst R (rogersG R) * rogersH R) = 2 :=
  LostNotebook.LN_p237_id01_cleared R

/-- Book p. 237, Entry 2 (cleared): `2 χ(-q²)² ψ(q²) = 2 f(-q²)`. -/
theorem p237_id02 (R : Type u) [CommRing R] :
    (2 : R⟦X⟧) * ((negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1)) ^ 2 *
      (ramanujanPsi R).expand 2 (Nat.succ_ne_zero 1) = (2 : R⟦X⟧) * eulerProdPow R 2 :=
  LostNotebook.LN_p237_id02_cleared R

/-- Book p. 237, Entry 3 (cleared): `f(-q²) (G(q) H(-q) - G(-q) H(q)) = 2 q ψ(q¹⁰)`. -/
theorem p237_id03 (R : Type u) [CommRing R] :
    eulerProdPow R 2 *
      (rogersG R * negSubst R (rogersH R) - negSubst R (rogersG R) * rogersH R) =
    (2 : R⟦X⟧) * (X * (ramanujanPsi R).expand 10 (Nat.succ_ne_zero 9)) :=
  LostNotebook.LN_p237_id03_cleared R

/-- Book p. 237, Entry 4: `G(-q) G(-q⁴) + q H(-q) H(-q⁴) = χ(q²)`. -/
theorem p237_id04 (R : Type u) [CommRing R] :
    negSubst R (rogersG R) * (negSubst R (rogersG R)).expand 4 (Nat.succ_ne_zero 3) +
      X * (negSubst R (rogersH R) * (negSubst R (rogersH R)).expand 4 (Nat.succ_ne_zero 3)) =
    (ramanujanChi R).expand 2 (Nat.succ_ne_zero 1) :=
  LostNotebook.LN_p237_id04 R

/-- Book p. 237, Entry 5 (cleared):
`χ(q²) χ(q³) (G(-q²) G(-q³) + q H(-q²) H(-q³)) = χ(q) χ(q⁶)`. -/
theorem p237_id05 (R : Type u) [CommRing R] :
    (ramanujanChi R).expand 2 (Nat.succ_ne_zero 1) *
        (ramanujanChi R).expand 3 (Nat.succ_ne_zero 2) *
      ((negSubst R (rogersG R)).expand 2 (Nat.succ_ne_zero 1) *
          (negSubst R (rogersG R)).expand 3 (Nat.succ_ne_zero 2) +
        X * ((negSubst R (rogersH R)).expand 2 (Nat.succ_ne_zero 1) *
          (negSubst R (rogersH R)).expand 3 (Nat.succ_ne_zero 2))) =
    ramanujanChi R * (ramanujanChi R).expand 6 (Nat.succ_ne_zero 5) :=
  LostNotebook.LN_p237_id05_cleared R

/-- Book p. 237, Entry 6 (cleared):
`χ(q) χ(q⁶) (G(-q⁶) H(-q) - q H(-q⁶) G(-q)) = χ(q²) χ(q³)`. -/
theorem p237_id06 (R : Type u) [CommRing R] :
    ramanujanChi R * (ramanujanChi R).expand 6 (Nat.succ_ne_zero 5) *
      ((negSubst R (rogersG R)).expand 6 (Nat.succ_ne_zero 5) * negSubst R (rogersH R) -
        X * ((negSubst R (rogersH R)).expand 6 (Nat.succ_ne_zero 5) *
          negSubst R (rogersG R))) =
    (ramanujanChi R).expand 2 (Nat.succ_ne_zero 1) *
      (ramanujanChi R).expand 3 (Nat.succ_ne_zero 2) :=
  LostNotebook.LN_p237_id06_cleared R

/-- Book p. 237, Entry 7 (cleared):
`(G(-q) G(q⁹) - q² H(-q) H(q⁹)) χ(-q⁶) = χ(-q) χ(q⁹)`. -/
theorem p237_id07 (R : Type u) [CommRing R] :
    (negSubst R (rogersG R) * (rogersG R).expand 9 (Nat.succ_ne_zero 8) -
      X ^ 2 * (negSubst R (rogersH R) * (rogersH R).expand 9 (Nat.succ_ne_zero 8))) *
        (negSubst R (ramanujanChi R)).expand 6 (Nat.succ_ne_zero 5) =
      negSubst R (ramanujanChi R) * (ramanujanChi R).expand 9 (Nat.succ_ne_zero 8) :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id07_cleared R

/-- Formal disproof of Watson's manuscript copying slip on Book p. 237, Entry 8
(omitted `-` sign between the two RHS fractions): under the `+` reading, the two sides are
unequal in `R⟦X⟧` over every commutative ring `R` with `(4 : R) ≠ 0` (the supporting proof
module establishes `coeff 0, 1, 2 = 0` and `coeff 3 = -4` for `LHS - RHS`). -/
theorem p237_id08_manuscript_slip_disproof (R : Type u) [CommRing R] (h4 : (4 : R) ≠ 0) :
    (rogersG R).expand 11 (Nat.succ_ne_zero 10) * negSubst R (rogersH R) +
        X ^ 2 * (negSubst R (rogersG R) * (rogersH R).expand 11 (Nat.succ_ne_zero 10)) ≠
      (ramanujanChi R).expand 2 (Nat.succ_ne_zero 1) *
          (ramanujanChi R).expand 22 (Nat.succ_ne_zero 21) *
          PowerSeries.invOfUnit
            ((negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1) *
              (negSubst R (ramanujanChi R)).expand 22 (Nat.succ_ne_zero 21)) 1 +
        (2 : R⟦X⟧) * (X ^ 3 *
          PowerSeries.invOfUnit
            ((negSubst R (ramanujanChi R)).expand 2 (Nat.succ_ne_zero 1) *
              (negSubst R (ramanujanChi R)).expand 4 (Nat.succ_ne_zero 3) *
              (negSubst R (ramanujanChi R)).expand 22 (Nat.succ_ne_zero 21) *
              (negSubst R (ramanujanChi R)).expand 44 (Nat.succ_ne_zero 43)) 1) :=
  LostNotebook.FortyIdentities.ln_p237_id08_slip_disproof R h4

/-- Book p. 237, Entry 9 (level 44):
`(G(q) G(q⁴⁴) + q⁹ H(q) H(q⁴⁴))² + q (G(q⁴) G(q¹¹) + q³ H(q⁴) H(q¹¹))² = χ(q)³ χ(q¹¹)³`. -/
theorem p237_id09 (R : Type u) [CommRing R] :
    (rogersG R * (rogersG R).expand 44 (Nat.succ_ne_zero 43) +
      X ^ 9 * (rogersH R * (rogersH R).expand 44 (Nat.succ_ne_zero 43))) ^ 2 +
    X * ((rogersG R).expand 4 (Nat.succ_ne_zero 3) * (rogersG R).expand 11 (Nat.succ_ne_zero 10) +
      X ^ 3 * ((rogersH R).expand 4 (Nat.succ_ne_zero 3) *
        (rogersH R).expand 11 (Nat.succ_ne_zero 10))) ^ 2 =
    ramanujanChi R ^ 3 * (ramanujanChi R).expand 11 (Nat.succ_ne_zero 10) ^ 3 :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id09 R

/-- Book p. 237, Entry 10 (level 44):
`(G(q) G(q⁴⁴) + q⁹ H(q) H(q⁴⁴)) (G(q⁴) G(q¹¹) + q³ H(q⁴) H(q¹¹)) + q = χ(q)² χ(q¹¹)²`. -/
theorem p237_id10 (R : Type u) [CommRing R] :
    (rogersG R * (rogersG R).expand 44 (Nat.succ_ne_zero 43) +
      X ^ 9 * (rogersH R * (rogersH R).expand 44 (Nat.succ_ne_zero 43))) *
    ((rogersG R).expand 4 (Nat.succ_ne_zero 3) * (rogersG R).expand 11 (Nat.succ_ne_zero 10) +
      X ^ 3 * ((rogersH R).expand 4 (Nat.succ_ne_zero 3) *
        (rogersH R).expand 11 (Nat.succ_ne_zero 10))) + X =
    ramanujanChi R ^ 2 * (ramanujanChi R).expand 11 (Nat.succ_ne_zero 10) ^ 2 :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id10 R

/-- Book p. 237, Entry 11 (level 34, cleared):
`(G(q¹⁷) H(q²) - q³ G(q²) H(q¹⁷)) χ(-q¹⁷) = (G(q) G(q³⁴) + q⁷ H(q) H(q³⁴)) χ(-q)`. -/
theorem p237_id11 (R : Type u) [CommRing R] :
    ((rogersG R).expand 17 (Nat.succ_ne_zero 16) * (rogersH R).expand 2 (Nat.succ_ne_zero 1) -
      X ^ 3 * ((rogersG R).expand 2 (Nat.succ_ne_zero 1) *
        (rogersH R).expand 17 (Nat.succ_ne_zero 16))) *
        (negSubst R (ramanujanChi R)).expand 17 (Nat.succ_ne_zero 16) =
      (rogersG R * (rogersG R).expand 34 (Nat.succ_ne_zero 33) +
        X ^ 7 * (rogersH R * (rogersH R).expand 34 (Nat.succ_ne_zero 33))) *
          negSubst R (ramanujanChi R) :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id11_cleared R

/-- Book p. 237, Entry 12 (level 34, cleared):
`χ(-q)³ χ(-q¹⁷)³ ((U V)⁴ - q (U V)²) = (χ(-q¹⁷)³ + q² χ(-q)³)²`, where
`U = G(q¹⁷) H(q²) - q³ G(q²) H(q¹⁷)` and `V = G(q) G(q³⁴) + q⁷ H(q) H(q³⁴)`. -/
theorem p237_id12 (R : Type u) [CommRing R] :
    (negSubst R (ramanujanChi R)) ^ 3 *
      ((negSubst R (ramanujanChi R)).expand 17 (Nat.succ_ne_zero 16)) ^ 3 *
      ((((rogersG R).expand 17 (Nat.succ_ne_zero 16) * (rogersH R).expand 2 (Nat.succ_ne_zero 1) -
          X ^ 3 * ((rogersG R).expand 2 (Nat.succ_ne_zero 1) *
            (rogersH R).expand 17 (Nat.succ_ne_zero 16))) *
        (rogersG R * (rogersG R).expand 34 (Nat.succ_ne_zero 33) +
          X ^ 7 * (rogersH R * (rogersH R).expand 34 (Nat.succ_ne_zero 33)))) ^ 4 -
        X * (((rogersG R).expand 17 (Nat.succ_ne_zero 16) *
            (rogersH R).expand 2 (Nat.succ_ne_zero 1) -
          X ^ 3 * ((rogersG R).expand 2 (Nat.succ_ne_zero 1) *
            (rogersH R).expand 17 (Nat.succ_ne_zero 16))) *
        (rogersG R * (rogersG R).expand 34 (Nat.succ_ne_zero 33) +
          X ^ 7 * (rogersH R * (rogersH R).expand 34 (Nat.succ_ne_zero 33)))) ^ 2) =
    (((negSubst R (ramanujanChi R)).expand 17 (Nat.succ_ne_zero 16)) ^ 3 +
      X ^ 2 * (negSubst R (ramanujanChi R)) ^ 3) ^ 2 :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id12_cleared R

/-- Book p. 237, Entry 13 (level 46, cleared):
`(G(q²) G(q²³) + q⁵ H(q²) H(q²³)) (G(q⁴⁶) H(q) - q⁹ G(q) H(q⁴⁶)) C = C² + q C + 2 q²`
where `C = χ(-q) χ(-q²³)`. -/
theorem p237_id13 (R : Type u) [CommRing R] :
    ((rogersG R).expand 2 (Nat.succ_ne_zero 1) * (rogersG R).expand 23 (Nat.succ_ne_zero 22) +
      X ^ 5 * ((rogersH R).expand 2 (Nat.succ_ne_zero 1) *
        (rogersH R).expand 23 (Nat.succ_ne_zero 22))) *
    ((rogersG R).expand 46 (Nat.succ_ne_zero 45) * rogersH R -
      X ^ 9 * (rogersG R * (rogersH R).expand 46 (Nat.succ_ne_zero 45))) *
    (negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 23 (Nat.succ_ne_zero 22)) =
    (negSubst R (ramanujanChi R) *
      (negSubst R (ramanujanChi R)).expand 23 (Nat.succ_ne_zero 22)) ^ 2 +
    X * (negSubst R (ramanujanChi R) *
      (negSubst R (ramanujanChi R)).expand 23 (Nat.succ_ne_zero 22)) +
    2 * X ^ 2 :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id13_cleared R

/-- Formal disproof of Watson's manuscript copying slip on Book p. 237, Entry 14
(`G(q¹⁹) G(q⁴)` in place of `G(q¹⁹) H(q⁴)` and `χ(-q⁴)` in place of `χ(-q²)`): the two sides
are unequal in `R⟦X⟧` over every nontrivial commutative ring `R` (the supporting proof module
establishes `coeff 0, 1 = 0` and `coeff 2 = -1` for `LHS_slip - RHS_slip`). -/
theorem p237_id14_manuscript_slip_disproof (R : Type u) [CommRing R] [Nontrivial R] :
    ((rogersG R).expand 19 (Nat.succ_ne_zero 18) * (rogersG R).expand 4 (Nat.succ_ne_zero 3) -
        X ^ 3 * ((rogersG R).expand 4 (Nat.succ_ne_zero 3) *
          (rogersH R).expand 19 (Nat.succ_ne_zero 18))) *
      PowerSeries.invOfUnit
        ((rogersG R).expand 76 (Nat.succ_ne_zero 75) * negSubst R (rogersH R) +
          X ^ 15 * (negSubst R (rogersG R) * (rogersH R).expand 76 (Nat.succ_ne_zero 75))) 1 ≠
    (negSubst R (ramanujanChi R)).expand 4 (Nat.succ_ne_zero 3) *
      PowerSeries.invOfUnit ((negSubst R (ramanujanChi R)).expand 38 (Nat.succ_ne_zero 37)) 1 :=
  LostNotebook.FortyIdentities.ln_p237_id14_slip_disproof R

/-- Book p. 237, Entry 15 (level 66, cleared):
`(G(q²) G(q³³) + q⁷ H(q²) H(q³³)) χ(-q¹¹) = (G(q⁶⁶) H(q) - q¹³ H(q⁶⁶) G(q)) χ(-q³)`. -/
theorem p237_id15 (R : Type u) [CommRing R] :
    ((rogersG R).expand 2 (Nat.succ_ne_zero 1) * (rogersG R).expand 33 (Nat.succ_ne_zero 32) +
      X ^ 7 * ((rogersH R).expand 2 (Nat.succ_ne_zero 1) *
        (rogersH R).expand 33 (Nat.succ_ne_zero 32))) *
        (negSubst R (ramanujanChi R)).expand 11 (Nat.succ_ne_zero 10) =
      ((rogersG R).expand 66 (Nat.succ_ne_zero 65) * rogersH R -
        X ^ 13 * ((rogersH R).expand 66 (Nat.succ_ne_zero 65) * rogersG R)) *
          (negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id15_cleared R

/-- Book p. 237, Entry 16 (level 66, cleared):
`(G(q³) G(q²²) + q⁵ H(q³) H(q²²)) χ(-q) = (G(q¹¹) H(q⁶) - q G(q⁶) H(q¹¹)) χ(-q³³)`. -/
theorem p237_id16 (R : Type u) [CommRing R] :
    ((rogersG R).expand 3 (Nat.succ_ne_zero 2) * (rogersG R).expand 22 (Nat.succ_ne_zero 21) +
      X ^ 5 * ((rogersH R).expand 3 (Nat.succ_ne_zero 2) *
        (rogersH R).expand 22 (Nat.succ_ne_zero 21))) *
        negSubst R (ramanujanChi R) =
      ((rogersG R).expand 11 (Nat.succ_ne_zero 10) * (rogersH R).expand 6 (Nat.succ_ne_zero 5) -
        X * ((rogersG R).expand 6 (Nat.succ_ne_zero 5) *
          (rogersH R).expand 11 (Nat.succ_ne_zero 10))) *
          (negSubst R (ramanujanChi R)).expand 33 (Nat.succ_ne_zero 32) :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id16_cleared R

/-- Book p. 237, Entry 17 (level 54, cleared):
`(G(q) G(q⁵⁴) + q¹¹ H(q) H(q⁵⁴)) χ(-q) χ(-q⁹) = (G(q²⁷) H(q²) - q⁵ G(q²) H(q²⁷)) χ(-q³) χ(-q²⁷)`. -/
theorem p237_id17 (R : Type u) [CommRing R] :
    (rogersG R * (rogersG R).expand 54 (Nat.succ_ne_zero 53) +
      X ^ 11 * (rogersH R * (rogersH R).expand 54 (Nat.succ_ne_zero 53))) *
        (negSubst R (ramanujanChi R) *
          (negSubst R (ramanujanChi R)).expand 9 (Nat.succ_ne_zero 8)) =
      ((rogersG R).expand 27 (Nat.succ_ne_zero 26) * (rogersH R).expand 2 (Nat.succ_ne_zero 1) -
        X ^ 5 * ((rogersG R).expand 2 (Nat.succ_ne_zero 1) *
          (rogersH R).expand 27 (Nat.succ_ne_zero 26))) *
          ((negSubst R (ramanujanChi R)).expand 3 (Nat.succ_ne_zero 2) *
            (negSubst R (ramanujanChi R)).expand 27 (Nat.succ_ne_zero 26)) :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id17_cleared R

/-- Formal disproof of Watson's manuscript copying slip on Book p. 237, Entry 18
(`H(-q¹⁹)` in place of `H(q¹⁹)` in the second bracket on the LHS): the two sides are unequal
in `R⟦X⟧` over every commutative ring `R` with `(2 : R) ≠ 0` (the supporting proof module
establishes vanishing through `q⁶⁰` and `coeff 61 = 2` for `LHS_slip - RHS`). -/
theorem p237_id18_manuscript_slip_disproof (R : Type u) [CommRing R] (h2 : (2 : R) ≠ 0) :
    (rogersG R * (negSubst R (rogersG R)).expand 19 (Nat.succ_ne_zero 18) -
        X ^ 4 * (rogersH R * (negSubst R (rogersH R)).expand 19 (Nat.succ_ne_zero 18))) *
      (negSubst R (rogersG R) * (rogersG R).expand 19 (Nat.succ_ne_zero 18) -
        X ^ 4 * (negSubst R (rogersH R) *
          (negSubst R (rogersH R)).expand 19 (Nat.succ_ne_zero 18))) ≠
    (rogersG R).expand 2 (Nat.succ_ne_zero 1) * (rogersG R).expand 38 (Nat.succ_ne_zero 37) +
      X ^ 8 * ((rogersH R).expand 2 (Nat.succ_ne_zero 1) *
        (rogersH R).expand 38 (Nat.succ_ne_zero 37)) :=
  LostNotebook.FortyIdentities.ln_p237_id18_slip_disproof R h2

/-- Book p. 237, Entry 19 (level 94, cleared quadratic form):
`(P C - (C² + 2 q² C + 2 q⁴))² = q² C (4 C² + 9 q² C + 8 q⁴)`, where
`P = (G(q) G(q⁹⁴) + q¹⁹ H(q) H(q⁹⁴)) (G(q⁴⁷) H(q²) - q⁹ G(q²) H(q⁴⁷))` and
`C = χ(-q) χ(-q⁴⁷)`. -/
theorem p237_id19 (R : Type u) [CommRing R] :
    let P : R⟦X⟧ :=
      (rogersG R * (rogersG R).expand 94 (Nat.succ_ne_zero 93) +
        X ^ 19 * (rogersH R * (rogersH R).expand 94 (Nat.succ_ne_zero 93))) *
      ((rogersG R).expand 47 (Nat.succ_ne_zero 46) * (rogersH R).expand 2 (Nat.succ_ne_zero 1) -
        X ^ 9 * ((rogersG R).expand 2 (Nat.succ_ne_zero 1) *
          (rogersH R).expand 47 (Nat.succ_ne_zero 46)))
    let C : R⟦X⟧ :=
      negSubst R (ramanujanChi R) * (negSubst R (ramanujanChi R)).expand 47 (Nat.succ_ne_zero 46)
    (P * C - (C ^ 2 + 2 * X ^ 2 * C + 2 * X ^ 4)) ^ 2 =
      X ^ 2 * C * (4 * C ^ 2 + 9 * X ^ 2 * C + 8 * X ^ 4) :=
  LostNotebook.FortyIdentities.SturmP237.LN_p237_id19_cleared R

end Palomar.FortyIdentities
