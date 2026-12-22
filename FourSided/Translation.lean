/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus

/-!
Four-Sided Calculus: First Draft, sections 4.1 and 4.2.

The translation into MLL on twice the atoms, and its first properties:
h done twice is ∼, h turns each connective into the next, a formula two sides on
translates to the dual, and every derivation translates to a derivation in MLL
(the forward half of section 4.2).
-/

namespace FourSided

/-- One-sided MLL formulas over atoms `β`: an atom, its dual, ⊗ and ⅋. -/
inductive MLL (β : Type) where
  | pos : β → MLL β
  | neg : β → MLL β
  | tensor : MLL β → MLL β → MLL β
  | par : MLL β → MLL β → MLL β
  deriving DecidableEq, Repr

namespace MLL

variable {β : Type}

/-- Linear negation. -/
def dual : MLL β → MLL β
  | pos a => neg a
  | neg a => pos a
  | tensor A B => par (dual A) (dual B)
  | par A B => tensor (dual A) (dual B)

@[simp] theorem dual_dual (A : MLL β) : dual (dual A) = A := by
  induction A <;> simp [dual, *]

/-- Derivability in one-sided MLL, with cut. -/
inductive Deriv : List (MLL β) → Prop where
  | exch {Γ Δ : List (MLL β)} : Γ.Perm Δ → Deriv Γ → Deriv Δ
  | ax (a : β) : Deriv [pos a, neg a]
  | tensorR {Γ Δ : List (MLL β)} {A B : MLL β} :
      Deriv (A :: Γ) → Deriv (B :: Δ) → Deriv (MLL.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (MLL β)} {A B : MLL β} :
      Deriv (A :: B :: Γ) → Deriv (MLL.par A B :: Γ)
  | cut {Γ Δ : List (MLL β)} {A : MLL β} :
      Deriv (A :: Γ) → Deriv (dual A :: Δ) → Deriv (Γ ++ Δ)

/-- The identity holds for every formula, not only for atoms. -/
theorem Deriv.id (A : MLL β) : Deriv [A, dual A] := by
  induction A with
  | pos a => exact Deriv.ax a
  | neg a => exact Deriv.exch (List.Perm.swap _ _ []) (Deriv.ax a)
  | tensor A B ihA ihB =>
    -- ⊢ A ⊗ B, A⊥, B⊥, then ⅋ on A⊥ and B⊥
    have h1 : Deriv (tensor A B :: ([dual A] ++ [dual B])) := Deriv.tensorR ihA ihB
    have h2 : Deriv (dual A :: dual B :: [tensor A B]) :=
      Deriv.exch (List.perm_append_comm (l₁ := [tensor A B]) (l₂ := [dual A, dual B])) h1
    exact Deriv.exch (List.Perm.swap _ _ []) (Deriv.parR h2)
  | par A B ihA ihB =>
    -- ⊢ A⊥ ⊗ B⊥, A, B, then ⅋ on A and B
    have hA : Deriv [dual A, A] := Deriv.exch (List.Perm.swap _ _ []) ihA
    have hB : Deriv [dual B, B] := Deriv.exch (List.Perm.swap _ _ []) ihB
    have h1 : Deriv (tensor (dual A) (dual B) :: ([A] ++ [B])) := Deriv.tensorR hA hB
    have h2 : Deriv (A :: B :: [tensor (dual A) (dual B)]) :=
      Deriv.exch (List.perm_append_comm (l₁ := [tensor (dual A) (dual B)]) (l₂ := [A, B])) h1
    exact Deriv.parR h2

end MLL

variable {α : Type}

/-- An atom on side 0, 1, 2 or 3 becomes p, p′, ∼p or ∼p′. The twin p′ is `(p, true)`. -/
def trAtom (p : α) (i : Side) : MLL (α × Bool) :=
  if i.val < 2 then .pos (p, decide (i.val % 2 = 1)) else .neg (p, decide (i.val % 2 = 1))

/-- The translation of section 4.2: `tr A i` translates the formula A placed on side i.
An occurrence under k signs h and m signs ∼ sits on side i + k + 2m, and each
connective becomes ⊗ or ⅋ by its rule on the side where it sits. -/
def tr : Fm α → Side → MLL (α × Bool)
  | .atom p, i => trAtom p i
  | .neg A, i => tr A (i + 2)
  | .half A, i => tr A (i + 1)
  | .conn c A B, i => if isAnd c i then .tensor (tr A i) (tr B i) else .par (tr A i) (tr B i)

/-- h done twice is negation: hhA and ∼A sit the same way on every side (section 3.2). -/
theorem tr_half_half (A : Fm α) (i : Side) : tr (.half (.half A)) i = tr (.neg A) i := by
  have h : i + 1 + 1 = i + 2 := by revert i; decide
  simp only [tr, h]

/-- The ring of section 4.1: moving A • B one side turns its connective into the next,
h(A ⊗ B) = hA ⊙ hB, h(A ⊙ B) = hA ⅋ hB, h(A ⅋ B) = hA ⊙′ hB, h(A ⊙′ B) = hA ⊗ hB. -/
theorem tr_half_conn (c : Conn) (A B : Fm α) (i : Side) :
    tr (.half (.conn c A B)) i = tr (.conn (c + 1) (.half A) (.half B)) i := by
  simp only [tr, isAnd_add_one]

/-- De Morgan (section 4.1): ∼(A • B) and ∼A •″ ∼B, with •″ two steps on, sit the same way. -/
theorem tr_neg_conn (c : Conn) (A B : Fm α) (i : Side) :
    tr (.neg (.conn c A B)) i = tr (.conn (c + 2) (.neg A) (.neg B)) i := by
  have h : ∀ c i : Fin 4, isAnd c (i + 2) = isAnd (c + 2) i := by decide
  simp only [tr, h]

private theorem fin4_cases (i : Side) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

/-- A formula two sides on translates to the dual (section 4.2). This is what makes
cuts go to cuts. -/
theorem tr_add_two (A : Fm α) (i : Side) : tr A (i + 2) = MLL.dual (tr A i) := by
  induction A generalizing i with
  | atom p =>
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl
  | neg A ih => exact ih (i + 2)
  | half A ih =>
    have h : i + 2 + 1 = i + 1 + 2 := by revert i; decide
    show tr A (i + 2 + 1) = MLL.dual (tr A (i + 1))
    rw [h]; exact ih (i + 1)
  | conn c A B ihA ihB =>
    simp only [tr, isAnd_add_two, ihA, ihB]
    cases isAnd c i <;> rfl

/-- The translation of a sequent. -/
def trSeq (Γ : Seq α) : List (MLL (α × Bool)) := Γ.map fun x => tr x.1 x.2

/-- Section 4.2, forward: every derivation in the four-sided calculus translates, rule by
rule, into a derivation in MLL on twice the atoms. Axioms go to axioms, "and" to ⊗,
"or" to ⅋, cuts to cuts, and negation and the half-step change nothing. -/
theorem Deriv.translate {Γ : Seq α} (d : Deriv Γ) : MLL.Deriv (trSeq Γ) := by
  induction d with
  | exch h _ ih => exact MLL.Deriv.exch (h.map _) ih
  | ax p i =>
    show MLL.Deriv [tr (.atom p) i, tr (.atom p) (i + 2)]
    rw [tr_add_two]; exact MLL.Deriv.id _
  | negI _ ih => exact ih
  | negE _ ih => exact ih
  | halfI _ ih => exact ih
  | halfE _ ih => exact ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    show MLL.Deriv (tr (.conn c A B) i :: trSeq (Γ ++ Δ))
    rw [show tr (.conn c A B) i = MLL.tensor (tr A i) (tr B i) by simp [tr, h]]
    simp only [trSeq, List.map_append]
    exact MLL.Deriv.tensorR ih₁ ih₂
  | @orR Γ c A B i h _ ih =>
    show MLL.Deriv (tr (.conn c A B) i :: trSeq Γ)
    rw [show tr (.conn c A B) i = MLL.par (tr A i) (tr B i) by simp [tr, h]]
    exact MLL.Deriv.parR ih
  | @cut Γ Δ A i _ _ ih₁ ih₂ =>
    show MLL.Deriv (trSeq (Γ ++ Δ))
    have h₂ : MLL.Deriv (MLL.dual (tr A i) :: trSeq Δ) := by
      rw [← tr_add_two]; exact ih₂
    simp only [trSeq, List.map_append]
    exact MLL.Deriv.cut ih₁ h₂

end FourSided
