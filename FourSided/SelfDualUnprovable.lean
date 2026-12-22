/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# A formula that is its own negation cannot be proved

*Finite and Infinite: Rules, Games and the Self*, section 15, "No whole is its own perfect
mirror": in a consistent calculus without Mix, a formula that is its own negation has no proof.
Otherwise a proof of it, cut against itself as its own negation, would prove the empty sequent.

Plain multiplicative linear logic has no such formula. So the atoms here come with an involution
`neg` that may have fixed points: a self-dual atom, such as Girard's ヲ, is an atom with
`neg a = a`. The rules are the axiom, exchange of neighbours, ⊗, ⅋ and cut, with no Mix.

The proof uses a weight, not cut-elimination: give an atom weight 1, `A ⊗ B` the weight of
`A` and `B` together less 2, and `A ⅋ B` the weight of `A` and `B` together. Every provable
sequent weighs exactly 2, a formula and its negation weigh 2 together, so a self-dual formula
weighs 1, and a sequent holding only it cannot be provable. The empty sequent weighs 0, so it
is not provable either. Mix would join two sequents of weight 2 into one of weight 4, which is
why the statement needs the calculus without Mix.
-/

namespace SelfDualUnprovable

/-- Formulas over atoms of type `α`. -/
inductive Formula (α : Type) where
  | atom : α → Formula α
  | tensor : Formula α → Formula α → Formula α
  | par : Formula α → Formula α → Formula α

variable {α : Type} (neg : α → α)

/-- Negation: an atom goes to its `neg`; ⊗ and ⅋ change places, with order reversed. -/
def dual : Formula α → Formula α
  | .atom a => .atom (neg a)
  | .tensor A B => .par (dual B) (dual A)
  | .par A B => .tensor (dual B) (dual A)

/-- Provable sequents of multiplicative linear logic without Mix. -/
inductive Deriv : List (Formula α) → Prop where
  | ax (a : α) : Deriv [.atom a, .atom (neg a)]
  | ex {l₁ l₂ : List (Formula α)} {A B : Formula α} :
      Deriv (l₁ ++ A :: B :: l₂) → Deriv (l₁ ++ B :: A :: l₂)
  | tensor {Γ Δ : List (Formula α)} {A B : Formula α} :
      Deriv (A :: Γ) → Deriv (B :: Δ) → Deriv (.tensor A B :: (Γ ++ Δ))
  | par {Γ : List (Formula α)} {A B : Formula α} :
      Deriv (A :: B :: Γ) → Deriv (.par A B :: Γ)
  | cut {Γ Δ : List (Formula α)} {A : Formula α} :
      Deriv (A :: Γ) → Deriv (dual neg A :: Δ) → Deriv (Γ ++ Δ)

/-- The weight of a formula. -/
def w : Formula α → Int
  | .atom _ => 1
  | .tensor A B => w A + w B - 2
  | .par A B => w A + w B

/-- The weight of a sequent. -/
def lw : List (Formula α) → Int
  | [] => 0
  | A :: l => w A + lw l

theorem lw_append (l₁ l₂ : List (Formula α)) : lw (l₁ ++ l₂) = lw l₁ + lw l₂ := by
  induction l₁ with
  | nil => simp [lw]
  | cons A l ih => simp [lw, ih]; omega

/-- A formula and its negation weigh 2 together. -/
theorem w_dual (A : Formula α) : w (dual neg A) = 2 - w A := by
  induction A with
  | atom a => simp [dual, w]
  | tensor A B ihA ihB => simp [dual, w, ihA, ihB]; omega
  | par A B ihA ihB => simp [dual, w, ihA, ihB]; omega

/-- Every provable sequent weighs 2. -/
theorem weight_two {l : List (Formula α)} (d : Deriv neg l) : lw l = 2 := by
  induction d with
  | ax a => simp [lw, w]
  | ex _ ih =>
      rw [lw_append] at ih ⊢; simp [lw] at ih ⊢; omega
  | tensor _ _ ih₁ ih₂ =>
      simp [lw, w, lw_append] at ih₁ ih₂ ⊢; omega
  | par _ ih => simp [lw, w] at ih ⊢; omega
  | cut _ _ ih₁ ih₂ =>
      simp [lw, lw_append, w_dual] at ih₁ ih₂ ⊢; omega

/-- The empty sequent is not provable. -/
theorem empty_not_provable : ¬ Deriv neg ([] : List (Formula α)) := by
  intro d; have := weight_two neg d; simp [lw] at this

/-- A self-dual formula weighs 1. -/
theorem w_selfdual {A : Formula α} (h : dual neg A = A) : w A = 1 := by
  have := w_dual neg A; rw [h] at this; omega

/-- A formula that is its own negation cannot be proved. -/
theorem selfdual_not_provable {A : Formula α} (h : dual neg A = A) : ¬ Deriv neg [A] := by
  intro d; have := weight_two neg d; simp [lw, w_selfdual neg h] at this

/-- The route through cut: a proof of a self-dual formula, cut against itself, proves the empty
sequent. -/
theorem selfdual_cut_empty {A : Formula α} (h : dual neg A = A) (d : Deriv neg [A]) :
    Deriv neg ([] : List (Formula α)) := by
  have d' : Deriv neg [dual neg A] := by rw [h]; exact d
  simpa using Deriv.cut (Γ := []) (Δ := []) d d'

/-- An example: one atom that is its own negation. Its axiom proves it twice over, `⊢ a, a`,
but it alone is never provable. -/
example : Deriv (fun _ : Unit => ()) [.atom (), .atom ()] := Deriv.ax ()
example : ¬ Deriv (fun _ : Unit => ()) [.atom ()] :=
  selfdual_not_provable _ (A := .atom ()) rfl

end SelfDualUnprovable
