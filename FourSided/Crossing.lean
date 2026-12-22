/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus
import FourSided.Definitions

/-!
Four-Sided Calculus: First Draft, section 8.11 ("A mark that stays the same on every side
does not help").

A crossing takes a derivable formula on side 0 to a formula F(X) on side 1. If F commutes
with h and keeps derivable formulas derivable, two crossings and a cut give the empty
sequent. With F the identity this is the unmarked tie.

Plain Lean, no Mathlib.
-/

namespace FourSided

section Crossing
variable {α : Type} {E : Ext}

/-- p ⅋ ∼p is derivable on side 0, in every extension. -/
theorem DerivX.excludedMiddle (p : α) :
    DerivX E [(.conn 2 (.atom p) (.neg (.atom p)), (0 : Side))] := by
  have d1 : DerivX E [((.atom p : Fm α), (0 : Side)), (.atom p, (0 : Side) + 2)] :=
    DerivX.identity (.atom p) 0
  have d2 : DerivX E [((.atom p : Fm α), (0 : Side) + 2), (.atom p, (0 : Side))] :=
    DerivX.exch (List.Perm.swap _ _ []) d1
  have d3 : DerivX E [((.neg (.atom p) : Fm α), (0 : Side)), (.atom p, (0 : Side))] :=
    DerivX.negI d2
  have d4 : DerivX E [((.atom p : Fm α), (0 : Side)), (.neg (.atom p), (0 : Side))] :=
    DerivX.exch (List.Perm.swap _ _ []) d3
  exact DerivX.orR (by decide) d4

/-- Two crossings and a cut give the empty sequent.

`cross`: from ⊢ X on side 0 the calculus derives ⊢ F(X) on side 1.
`comm`: F commutes with h.
`keep`: F keeps formulas derivable on side 0.
`A`: any formula derivable on side 0. -/
theorem empty_of_crossing (F : Fm α → Fm α)
    (cross : ∀ X : Fm α, DerivX E [(X, (0 : Side))] → DerivX E [(F X, (1 : Side))])
    (comm : ∀ X : Fm α, F (.half X) = .half (F X))
    (keep : ∀ X : Fm α, DerivX E [(X, (0 : Side))] → DerivX E [(F X, (0 : Side))])
    (A : Fm α) (dA : DerivX E [(A, (0 : Side))]) :
    DerivX E ([] : Seq α) := by
  -- first crossing: F(A) on side 1, that is h F(A) on side 0
  have c1 : DerivX E [(F A, (1 : Side))] := cross A dA
  have c1' : DerivX E [(F A, (0 : Side) + 1)] := c1
  have h1 : DerivX E [(.half (F A), (0 : Side))] := DerivX.halfI c1'
  -- second crossing: F(h F(A)) on side 1, that is F(F(A)) on side 2
  have c2 : DerivX E [(F (.half (F A)), (1 : Side))] := cross _ h1
  rw [comm] at c2
  have c3 : DerivX E [(F (F A), (1 : Side) + 1)] := DerivX.halfE c2
  have c3' : DerivX E [(F (F A), (0 : Side) + 2)] := c3
  -- F(F(A)) is also derivable on side 0
  have k : DerivX E [(F (F A), (0 : Side))] := keep _ (keep _ dA)
  -- the cut of the two leaves nothing
  have e : DerivX E (([] : Seq α) ++ []) := DerivX.cut k c3'
  simpa using e

/-- The unmarked tie: if every formula derivable on side 0 is derivable on side 1, the
calculus derives the empty sequent. -/
theorem empty_of_unmarked_tie (p : α)
    (cross : ∀ X : Fm α, DerivX E [(X, (0 : Side))] → DerivX E [(X, (1 : Side))]) :
    DerivX E ([] : Seq α) :=
  empty_of_crossing id cross (fun _ => rfl) (fun _ d => d) _ (DerivX.excludedMiddle p)

end Crossing

end FourSided
