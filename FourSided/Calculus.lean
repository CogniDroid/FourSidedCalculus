/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
Four-Sided Calculus: First Draft, section 3.

Formulas, the four sides, and the rules of section 3.2. A sequent is a list of
formulas with their sides; the exchange rule makes the order irrelevant, so a
sequent behaves as the multiset of section 8.1.
-/

namespace FourSided

/-- The four sides 0, 1, 2, 3, counted modulo 4. -/
abbrev Side := Fin 4

/-- The four connectives, numbered as in section 3.3: 0 = ⊗, 1 = ⊙, 2 = ⅋, 3 = ⊙′. -/
abbrev Conn := Fin 4

/-- Formulas (section 3.1): atoms, the sign ∼, the half-step h and the four connectives. -/
inductive Fm (α : Type) where
  | atom : α → Fm α
  | neg : Fm α → Fm α
  | half : Fm α → Fm α
  | conn : Conn → Fm α → Fm α → Fm α
  deriving DecidableEq, Repr

/-- The rule of connective `c` on side `i`: `true` for "and", `false` for "or". -/
def isAnd (c : Conn) (i : Side) : Bool := (c + i).val < 2

/-- The table of section 3.3, row by row: ⊗, ⊙, ⅋, ⊙′ on sides 0, 1, 2, 3. -/
theorem isAnd_table :
    [isAnd 0 0, isAnd 0 1, isAnd 0 2, isAnd 0 3] = [true, true, false, false] ∧
    [isAnd 1 0, isAnd 1 1, isAnd 1 2, isAnd 1 3] = [true, false, false, true] ∧
    [isAnd 2 0, isAnd 2 1, isAnd 2 2, isAnd 2 3] = [false, false, true, true] ∧
    [isAnd 3 0, isAnd 3 1, isAnd 3 2, isAnd 3 3] = [false, true, true, false] := by
  decide

/-- Opposite rules on opposite sides (section 3.3). -/
theorem isAnd_add_two (c i : Fin 4) : isAnd c (i + 2) = !isAnd c i := by
  revert c i; decide

/-- Each row of the table is the previous one moved one side (section 3.3). -/
theorem isAnd_add_one (c i : Fin 4) : isAnd c (i + 1) = isAnd (c + 1) i := by
  revert c i; decide

/-- A sequent: formulas with their sides. -/
abbrev Seq (α : Type) := List (Fm α × Side)

/-- Derivability in the calculus of section 3.2. There is no weakening, no contraction
and no Mix. Negation and the half-step can be read in both directions. -/
inductive Deriv {α : Type} : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → Deriv Γ → Deriv Δ
  | ax (p : α) (i : Side) : Deriv [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      Deriv ((A, i + 2) :: Γ) → Deriv ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      Deriv ((.neg A, i) :: Γ) → Deriv ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      Deriv ((A, i + 1) :: Γ) → Deriv ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      Deriv ((.half A, i) :: Γ) → Deriv ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → Deriv ((A, i) :: Γ) → Deriv ((B, i) :: Δ) →
      Deriv ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → Deriv ((A, i) :: (B, i) :: Γ) → Deriv ((.conn c A B, i) :: Γ)
  | cut {Γ Δ : Seq α} {A : Fm α} {i : Side} :
      Deriv ((A, i) :: Γ) → Deriv ((A, i + 2) :: Δ) → Deriv (Γ ++ Δ)

/-- The identity holds for every formula: ⊢ A@i, A@(i + 2) is derivable, by expanding the
axiom from atoms to compound formulas. So the links of type {0, 2} and {1, 3} are schematic
(section 8.1). -/
theorem Deriv.identity {α : Type} (A : Fm α) (i : Side) : Deriv [(A, i), (A, i + 2)] := by
  induction A generalizing i with
  | atom p => exact Deriv.ax p i
  | neg A ih =>
    have d1 : Deriv [(A, i + 2 + 2), (A, i + 2)] :=
      Deriv.exch (List.Perm.swap _ _ []) (ih (i + 2))
    have d2 : Deriv [(.neg A, i + 2), (A, i + 2)] := Deriv.negI d1
    have d3 : Deriv [(A, i + 2), (.neg A, i + 2)] := Deriv.exch (List.Perm.swap _ _ []) d2
    exact Deriv.negI d3
  | half A ih =>
    have h : i + 1 + 2 = i + 2 + 1 := by revert i; decide
    have d1 : Deriv [(A, i + 2 + 1), (A, i + 1)] := by
      rw [← h]; exact Deriv.exch (List.Perm.swap _ _ []) (ih (i + 1))
    have d2 : Deriv [(.half A, i + 2), (A, i + 1)] := Deriv.halfI d1
    have d3 : Deriv [(A, i + 1), (.half A, i + 2)] := Deriv.exch (List.Perm.swap _ _ []) d2
    exact Deriv.halfI d3
  | conn c A B ihA ihB =>
    cases hc : isAnd c i with
    | true =>
      have hc2 : isAnd c (i + 2) = false := by simp [isAnd_add_two, hc]
      have d1 : Deriv ((.conn c A B, i) :: ([(A, i + 2)] ++ [(B, i + 2)])) :=
        Deriv.andR hc (ihA i) (ihB i)
      have d2 : Deriv ((A, i + 2) :: (B, i + 2) :: [(.conn c A B, i)]) :=
        Deriv.exch (List.perm_append_comm (l₁ := [(.conn c A B, i)])
          (l₂ := [(A, i + 2), (B, i + 2)])) d1
      exact Deriv.exch (List.Perm.swap _ _ []) (Deriv.orR hc2 d2)
    | false =>
      have hc2 : isAnd c (i + 2) = true := by simp [isAnd_add_two, hc]
      have h : i + 2 + 2 = i := (by decide : ∀ j : Fin 4, j + 2 + 2 = j) i
      have eA : Deriv [(A, i + 2), (A, i)] := by
        have e := ihA (i + 2); rw [h] at e; exact e
      have eB : Deriv [(B, i + 2), (B, i)] := by
        have e := ihB (i + 2); rw [h] at e; exact e
      have d1 : Deriv ((.conn c A B, i + 2) :: ([(A, i)] ++ [(B, i)])) := Deriv.andR hc2 eA eB
      have d2 : Deriv ((A, i) :: (B, i) :: [(.conn c A B, i + 2)]) :=
        Deriv.exch (List.perm_append_comm (l₁ := [(.conn c A B, i + 2)])
          (l₂ := [(A, i), (B, i)])) d1
      exact Deriv.orR hc d2

end FourSided
