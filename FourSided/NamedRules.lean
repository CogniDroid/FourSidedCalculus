/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Definitions

/-!
Four-Sided Calculus: First Draft, sections 8.1, 8.5 and 8.7.

The rules the paper names, written as rules with variables, and checked against what the
paper says of them: linear or not, analytic or not, odd move or not. Each check is
computed by Lean.
-/

namespace FourSided
namespace Rule

/-- The formula variable number `n`. -/
abbrev v (n : Nat) : Fm Nat := .atom n

/-- Negation, read upward on side 0: from ⊢ Γ, A@2 infer ⊢ Γ, ∼A@0. -/
def negRule : Rule := ⟨[⟨[(v 0, 2)], [(0, 0)]⟩], ⟨[(.neg (v 0), 0)], [(0, 0)]⟩⟩
/-- The half-step on side 0: from ⊢ Γ, A@1 infer ⊢ Γ, hA@0. -/
def halfRule : Rule := ⟨[⟨[(v 0, 1)], [(0, 0)]⟩], ⟨[(.half (v 0), 0)], [(0, 0)]⟩⟩
/-- The "and" rule of ⊗ on side 0. -/
def tensorRule : Rule :=
  ⟨[⟨[(v 0, 0)], [(0, 0)]⟩, ⟨[(v 1, 0)], [(1, 0)]⟩], ⟨[(.conn 0 (v 0) (v 1), 0)], [(0, 0), (1, 0)]⟩⟩
/-- The "or" rule of ⅋ on side 0. -/
def parRule : Rule := ⟨[⟨[(v 0, 0), (v 1, 0)], [(0, 0)]⟩], ⟨[(.conn 2 (v 0) (v 1), 0)], [(0, 0)]⟩⟩
/-- Cut on side 0. -/
def cutRule : Rule := ⟨[⟨[(v 0, 0)], [(0, 0)]⟩, ⟨[(v 0, 2)], [(1, 0)]⟩], ⟨[], [(0, 0), (1, 0)]⟩⟩
/-- Mix. -/
def mixRule : Rule := ⟨[⟨[], [(0, 0)]⟩, ⟨[], [(1, 0)]⟩], ⟨[], [(0, 0), (1, 0)]⟩⟩
/-- The identity schema ⊢ A@0, A@j. -/
def identitySchema (j : Side) : Rule := ⟨[], ⟨[(v 0, 0), (v 0, j)], []⟩⟩
/-- The four-side identity schema ⊢ A@0, A@1, A@2, A@3. -/
def fourSideIdentity : Rule := ⟨[], ⟨[(v 0, 0), (v 0, 1), (v 0, 2), (v 0, 3)], []⟩⟩
/-- An axiom ⊢ A@T for every formula A (section 8.6). -/
def axiomForEveryFormula (T : LinkType) : Rule := ⟨[], ⟨T.map fun i => (v 0, i), []⟩⟩
/-- Contraction of A with a copy turned k sides: from ⊢ Γ, A@0, A@k infer ⊢ Γ, A@0. -/
def contractTurned (k : Side) : Rule := ⟨[⟨[(v 0, 0), (v 0, k)], [(0, 0)]⟩], ⟨[(v 0, 0)], [(0, 0)]⟩⟩
/-- Removing ⊗ on side 0: from ⊢ Γ, (A ⊗ B)@0 infer ⊢ Γ, A@0, B@0. -/
def removeTensor : Rule :=
  ⟨[⟨[(.conn 0 (v 0) (v 1), 0)], [(0, 0)]⟩], ⟨[(v 0, 0), (v 1, 0)], [(0, 0)]⟩⟩
/-- Moving one formula one side: from ⊢ Γ, A@0 infer ⊢ Γ, A@1. -/
def moveOne : Rule := ⟨[⟨[(v 0, 0)], [(0, 0)]⟩], ⟨[(v 0, 1)], [(0, 0)]⟩⟩
/-- Moving every formula of the sequent k sides. -/
def turnAll (k : Side) : Rule := ⟨[⟨[], [(0, 0)]⟩], ⟨[], [(0, k)]⟩⟩

/-- Linear, analytic, odd move: the three answers for a rule. -/
def classify (r : Rule) : List Bool := [r.isLinear, r.isAnalytic, r.hasOddMove]

/-- The rules of section 3.2 and Mix: linear, analytic, no odd move (8.1, 8.5). -/
theorem base_rules :
    negRule.classify = [true, true, false] ∧ halfRule.classify = [true, true, false] ∧
    tensorRule.classify = [true, true, false] ∧ parRule.classify = [true, true, false] ∧
    mixRule.classify = [true, true, false] := by decide

/-- Cut: atom-free but neither linear nor analytic (8.1). -/
theorem cut_rule : cutRule.classify = [false, false, false] := by decide

/-- The identity schemas and axioms for every formula: rules with no premise, so not
analytic; not linear; an odd move exactly when two of their sides differ by 1 or 3. -/
theorem schemas :
    (identitySchema 0).classify = [false, false, false] ∧
    (identitySchema 1).classify = [false, false, true] ∧
    (identitySchema 2).classify = [false, false, false] ∧
    (identitySchema 3).classify = [false, false, true] ∧
    fourSideIdentity.classify = [false, false, true] ∧
    (axiomForEveryFormula [0, 0, 1, 3]).classify = [false, false, true] := by decide

/-- Contraction with a turned copy: analytic but not linear; an odd move for 1 or 3 sides. -/
theorem contraction :
    (contractTurned 0).classify = [false, true, false] ∧
    (contractTurned 1).classify = [false, true, true] ∧
    (contractTurned 2).classify = [false, true, false] ∧
    (contractTurned 3).classify = [false, true, true] := by decide

/-- Removing a connective: linear but not analytic (8.1). -/
theorem removal : removeTensor.classify = [true, false, false] := by decide

/-- Moving one formula, or the whole sequent, an odd number of sides is an odd move (8.5). -/
theorem moving :
    moveOne.classify = [true, true, true] ∧ (turnAll 1).classify = [true, true, true] ∧
    (turnAll 2).classify = [true, true, false] ∧ (turnAll 3).classify = [true, true, true] := by
  decide

end Rule

/-- Balanced and unbalanced types (8.1, 8.6, 6.10). -/
theorem balanced_types :
    LinkType.balanced [0, 2] = true ∧ LinkType.balanced [1, 3] = true ∧
    LinkType.balanced [0, 1, 2, 3] = true ∧ LinkType.balanced [0, 1] = false ∧
    LinkType.balanced [0, 0, 1, 3] = false ∧ LinkType.balanced [0, 0, 1, 1] = false := by decide

end FourSided
