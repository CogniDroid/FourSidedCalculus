/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus
import FourSided.Definitions
import FourSided.Crossing

/-!
Four-Sided Calculus: First Draft, section 8.11 (a crossing that copies material).

A crossing that takes ⊢ X on side 0 to ⊢ X ⅋ X on side 1 derives the empty sequent,
with or without Mix. First, a cut against two identities on side 3 turns the one formula
X ⅋ X into two formulas X, X on side 1 (`copy_doubles`). Then, with A provable,
G = hA ⅋ hA is provable on side 0; doubling it gives ⊢ G, G on side 1, and G is also
provable on side 3, so two cuts leave nothing. Mix is never used.

Plain Lean, no Mathlib.
-/

namespace FourSided

section CopyCrossing
variable {α : Type} {E : Ext}

/-- A copying crossing, followed by a cut, puts two copies of X side by side on side 1. -/
theorem copy_doubles
    (cross : ∀ X : Fm α, DerivX E [(X, (0 : Side))] →
      DerivX E [(.conn 2 X X, (1 : Side))])
    (X : Fm α) (dX : DerivX E [(X, (0 : Side))]) :
    DerivX E [(X, (1 : Side)), (X, (1 : Side))] := by
  have c : DerivX E [(.conn 2 X X, (1 : Side))] := cross X dX
  have i1 : DerivX E [(X, (1 : Side)), (X, (1 : Side) + 2)] := DerivX.identity X 1
  have i2 : DerivX E [(X, (1 : Side) + 2), (X, (1 : Side))] :=
    DerivX.exch (List.Perm.swap _ _ []) i1
  -- on side 3 the connective 2 is an "and": join the two identities
  have t : DerivX E ((.conn 2 X X, (1 : Side) + 2) ::
      ([(X, (1 : Side))] ++ [(X, (1 : Side))])) :=
    DerivX.andR (by decide) i2 i2
  have e : DerivX E (([] : Seq α) ++ ([(X, (1 : Side))] ++ [(X, (1 : Side))])) :=
    DerivX.cut c t
  simpa using e

/-- A crossing that copies its formula derives the empty sequent, without Mix. -/
theorem empty_of_copying_crossing (p : α)
    (cross : ∀ X : Fm α, DerivX E [(X, (0 : Side))] →
      DerivX E [(.conn 2 X X, (1 : Side))]) :
    DerivX E ([] : Seq α) := by
  -- A = p ⅋ ∼p is derivable on side 0
  let A : Fm α := .conn 2 (.atom p) (.neg (.atom p))
  have dA : DerivX E [(A, (0 : Side))] := DerivX.excludedMiddle p
  -- ⊢ A, A on side 1, that is ⊢ hA, hA on side 0
  have d1 : DerivX E [(A, (1 : Side)), (A, (1 : Side))] := copy_doubles cross A dA
  have d2 : DerivX E [(.half A, (0 : Side)), (A, (1 : Side))] :=
    DerivX.halfI (d1 : DerivX E [(A, (0 : Side) + 1), (A, (1 : Side))])
  have d3 : DerivX E [(A, (1 : Side)), (.half A, (0 : Side))] :=
    DerivX.exch (List.Perm.swap _ _ []) d2
  have d4 : DerivX E [(.half A, (0 : Side)), (.half A, (0 : Side))] :=
    DerivX.halfI (d3 : DerivX E [(A, (0 : Side) + 1), (.half A, (0 : Side))])
  -- G = hA ⅋ hA is derivable on side 0
  let G : Fm α := .conn 2 (.half A) (.half A)
  have dG : DerivX E [(G, (0 : Side))] := DerivX.orR (by decide) d4
  -- doubling G: ⊢ G, G on side 1
  have g1 : DerivX E [(G, (1 : Side)), (G, (1 : Side))] := copy_doubles cross G dG
  -- G on side 3, where it is an "and" of hA and hA, each from A on side 0
  have a3 : DerivX E [(.half A, (1 : Side) + 2)] :=
    DerivX.halfI (dA : DerivX E [(A, ((1 : Side) + 2) + 1)])
  have g3' : DerivX E ((G, (1 : Side) + 2) :: (([] : Seq α) ++ [])) :=
    DerivX.andR (by decide) a3 a3
  have g3 : DerivX E [(G, (1 : Side) + 2)] := by simpa using g3'
  -- two cuts leave nothing
  have e1 : DerivX E ([(G, (1 : Side))] ++ []) := DerivX.cut g1 g3
  have e1' : DerivX E [(G, (1 : Side))] := by simpa using e1
  have e2 : DerivX E (([] : Seq α) ++ []) := DerivX.cut e1' g3
  simpa using e2

end CopyCrossing

end FourSided
