/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus
import FourSided.Definitions
import FourSided.Crossing

/-!
Four-Sided Calculus: First Draft, section 8.11 (a crossing that adds material).

A crossing that takes ⊢ X on side 0 to ⊢ X ⊗ Y on side 1, for any formula Y, derives the
empty sequent. The free choice of Y does what commuting with h did in `Crossing.lean`:
cross once with A provable, then again with Y = h(∼p), and cut the result on side 1
against the same formula on side 3, which is derivable from ⊢ A ⊗ p, ∼p on side 0.

Plain Lean, no Mathlib.
-/

namespace FourSided

section AddCrossing
variable {α : Type} {E : Ext}

/-- ⊢ p, ∼p on side 0. -/
theorem DerivX.atomNeg (p : α) :
    DerivX E [((.atom p : Fm α), (0 : Side)), (.neg (.atom p), (0 : Side))] := by
  have d1 : DerivX E [((.atom p : Fm α), (0 : Side)), (.atom p, (0 : Side) + 2)] :=
    DerivX.identity (.atom p) 0
  have d2 : DerivX E [((.atom p : Fm α), (0 : Side) + 2), (.atom p, (0 : Side))] :=
    DerivX.exch (List.Perm.swap _ _ []) d1
  have d3 : DerivX E [((.neg (.atom p) : Fm α), (0 : Side)), (.atom p, (0 : Side))] :=
    DerivX.negI d2
  exact DerivX.exch (List.Perm.swap _ _ []) d3

/-- A crossing that adds a free formula Y derives the empty sequent. -/
theorem empty_of_adding_crossing (p : α)
    (cross : ∀ X Y : Fm α, DerivX E [(X, (0 : Side))] →
      DerivX E [(.conn 0 X Y, (1 : Side))]) :
    DerivX E ([] : Seq α) := by
  -- A = p ⅋ ∼p is derivable on side 0
  let A : Fm α := .conn 2 (.atom p) (.neg (.atom p))
  have dA : DerivX E [(A, (0 : Side))] := DerivX.excludedMiddle p
  -- B = A ⊗ p and C = ∼p
  let B : Fm α := .conn 0 A (.atom p)
  let C : Fm α := .neg (.atom p)
  -- first crossing: B on side 1, that is h B on side 0
  have c1 : DerivX E [(B, (0 : Side) + 1)] := cross A (.atom p) dA
  have h1 : DerivX E [(.half B, (0 : Side))] := DerivX.halfI c1
  -- second crossing with Y = h C: (h B ⊗ h C) on side 1
  have c2 : DerivX E [(.conn 0 (.half B) (.half C), (1 : Side))] :=
    cross (.half B) (.half C) h1
  -- on side 0, ⊢ B, C: A ⊗ p next to ∼p
  have base : DerivX E [(B, (0 : Side)), (C, (0 : Side))] :=
    DerivX.andR (by decide) dA (DerivX.atomNeg p)
  -- so (h B ⊗ h C) on side 3, where ⊗ is an "or" of h B and h C
  have e1 : DerivX E [(B, (3 : Side) + 1), (C, (3 : Side) + 1)] := base
  have e2 : DerivX E [(.half B, (3 : Side)), (C, (3 : Side) + 1)] := DerivX.halfI e1
  have e3 : DerivX E [(C, (3 : Side) + 1), (.half B, (3 : Side))] :=
    DerivX.exch (List.Perm.swap _ _ []) e2
  have e4 : DerivX E [(.half C, (3 : Side)), (.half B, (3 : Side))] := DerivX.halfI e3
  have e5 : DerivX E [(.half B, (3 : Side)), (.half C, (3 : Side))] :=
    DerivX.exch (List.Perm.swap _ _ []) e4
  have d3 : DerivX E [(.conn 0 (.half B) (.half C), (1 : Side) + 2)] :=
    DerivX.orR (by decide) e5
  -- the cut of side 1 against side 3 leaves nothing
  have e : DerivX E (([] : Seq α) ++ []) := DerivX.cut c2 d3
  simpa using e

end AddCrossing

end FourSided
