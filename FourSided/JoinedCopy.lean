/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus

/-!
Four-Sided Calculus: First Draft, section 8.11 (a crossing that keeps its copies joined).

The calculus of section 3.2 with one more rule: from ⊢ X on side 0 infer ⊢ X ⊗ X on side 1.
Without Mix it never derives the empty sequent: the number
  (atoms) − 2·(connectives that are "and" where they stand)
is 2 modulo 4 for every derivable sequent, and the empty sequent gives 0.
With Mix it derives the empty sequent.

Plain Lean, no Mathlib.
-/

namespace FourSided

namespace Joined
variable {α : Type}

/-- Atom occurrences of a formula. -/
def atoms : Fm α → Nat
  | .atom _ => 1
  | .neg A => atoms A
  | .half A => atoms A
  | .conn _ A B => atoms A + atoms B

/-- Connective occurrences of a formula. -/
def nodes : Fm α → Nat
  | .atom _ => 0
  | .neg A => nodes A
  | .half A => nodes A
  | .conn _ A B => nodes A + nodes B + 1

/-- Connectives of a formula on side `i` that are "and" where they stand. -/
def ands : Fm α → Side → Nat
  | .atom _, _ => 0
  | .neg A, i => ands A (i + 2)
  | .half A, i => ands A (i + 1)
  | .conn c A B, i => (if isAnd c i then 1 else 0) + ands A i + ands B i

theorem atoms_eq (A : Fm α) : atoms A = nodes A + 1 := by
  induction A with
  | atom _ => rfl
  | neg A ih => show atoms A = nodes A + 1; exact ih
  | half A ih => show atoms A = nodes A + 1; exact ih
  | conn c A B iha ihb =>
    show atoms A + atoms B = nodes A + nodes B + 1 + 1
    omega

/-- On opposite sides every connective is "and" exactly once. -/
theorem ands_opp (A : Fm α) : ∀ i : Side, ands A i + ands A (i + 2) = nodes A := by
  induction A with
  | atom _ => intro i; rfl
  | neg A ih =>
    intro i
    show ands A (i + 2) + ands A (i + 2 + 2) = nodes A
    exact ih (i + 2)
  | half A ih =>
    intro i
    show ands A (i + 1) + ands A (i + 2 + 1) = nodes A
    have e : i + 2 + 1 = (i + 1) + 2 := by revert i; decide
    rw [e]
    exact ih (i + 1)
  | conn c A B iha ihb =>
    intro i
    show ((if isAnd c i then 1 else 0) + ands A i + ands B i) +
        ((if isAnd c (i + 2) then 1 else 0) + ands A (i + 2) + ands B (i + 2)) =
        nodes A + nodes B + 1
    rw [isAnd_add_two]
    have ha := iha i
    have hb := ihb i
    cases h : isAnd c i <;> simp <;> omega

/-- The weight of a sequent: atoms minus twice the "and" connectives. -/
def w : Seq α → Int
  | [] => 0
  | (A, i) :: Γ => (atoms A : Int) - 2 * (ands A i : Int) + w Γ

theorem w_append (Γ Δ : Seq α) : w (Γ ++ Δ) = w Γ + w Δ := by
  induction Γ with
  | nil => simp [w]
  | cons x Γ ih =>
    rcases x with ⟨A, i⟩
    show w ((A, i) :: (Γ ++ Δ)) = w ((A, i) :: Γ) + w Δ
    simp only [w, ih]
    omega

theorem w_perm {Γ Δ : Seq α} (h : Γ.Perm Δ) : w Γ = w Δ := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨A, i⟩
    simp only [w, ih]
  | swap x y l =>
    rcases x with ⟨A, i⟩
    rcases y with ⟨B, j⟩
    simp only [w]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The calculus of section 3.2 with the joined copy, and Mix if `m` is true. -/
inductive DerivJ (m : Bool) : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → DerivJ m Γ → DerivJ m Δ
  | ax (p : α) (i : Side) : DerivJ m [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJ m ((A, i + 2) :: Γ) → DerivJ m ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJ m ((.neg A, i) :: Γ) → DerivJ m ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJ m ((A, i + 1) :: Γ) → DerivJ m ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJ m ((.half A, i) :: Γ) → DerivJ m ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → DerivJ m ((A, i) :: Γ) → DerivJ m ((B, i) :: Δ) →
      DerivJ m ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → DerivJ m ((A, i) :: (B, i) :: Γ) →
      DerivJ m ((.conn c A B, i) :: Γ)
  | cut {Γ Δ : Seq α} {A : Fm α} {i : Side} :
      DerivJ m ((A, i) :: Γ) → DerivJ m ((A, i + 2) :: Δ) → DerivJ m (Γ ++ Δ)
  | cross {X : Fm α} :
      DerivJ m [(X, (0 : Side))] → DerivJ m [(.conn 0 X X, (1 : Side))]
  | mix {Γ Δ : Seq α} : m = true → DerivJ m Γ → DerivJ m Δ → DerivJ m (Γ ++ Δ)

/-- Without Mix, every derivable sequent has weight 2 modulo 4. -/
theorem weight_mod {Γ : Seq α} (d : DerivJ false Γ) : w Γ % 4 = 2 := by
  induction d with
  | exch h _ ih => rw [← w_perm h]; exact ih
  | ax p i => simp [w, atoms, ands]
  | negI _ ih => simp only [w, atoms, ands] at ih ⊢; exact ih
  | negE _ ih => simp only [w, atoms, ands] at ih ⊢; exact ih
  | halfI _ ih => simp only [w, atoms, ands] at ih ⊢; exact ih
  | halfE _ ih => simp only [w, atoms, ands] at ih ⊢; exact ih
  | andR h _ _ ih1 ih2 =>
    simp [w, atoms, ands, h, w_append] at ih1 ih2 ⊢
    omega
  | orR h _ ih =>
    simp [w, atoms, ands, h] at ih ⊢
    omega
  | @cut Γ Δ A i _ _ ih1 ih2 =>
    have k1 := ands_opp A i
    have k2 := atoms_eq A
    simp [w, w_append] at ih1 ih2 ⊢
    omega
  | cross _ ih =>
    have h01 : isAnd 0 1 = true := by decide
    simp [w, atoms, ands, h01] at ih ⊢
    omega
  | mix h _ _ _ _ => exact absurd h (by decide)

/-- Without Mix, the joined copy never derives the empty sequent. -/
theorem no_empty : ¬ DerivJ false ([] : Seq α) := by
  intro d
  have h := weight_mod d
  simp [w] at h

/-- With Mix, it does. -/
theorem empty_with_mix (p : α) : DerivJ true ([] : Seq α) := by
  -- A = p ⅋ ∼p on side 0
  let A : Fm α := .conn 2 (.atom p) (.neg (.atom p))
  have a1 : DerivJ true [((.atom p : Fm α), (0 : Side)), (.atom p, (0 : Side) + 2)] :=
    DerivJ.ax p 0
  have a2 : DerivJ true [((.atom p : Fm α), (0 : Side) + 2), (.atom p, (0 : Side))] :=
    DerivJ.exch (List.Perm.swap _ _ []) a1
  have a3 : DerivJ true [((.neg (.atom p) : Fm α), (0 : Side)), (.atom p, (0 : Side))] :=
    DerivJ.negI a2
  have a4 : DerivJ true [((.atom p : Fm α), (0 : Side)), (.neg (.atom p), (0 : Side))] :=
    DerivJ.exch (List.Perm.swap _ _ []) a3
  have dA : DerivJ true [(A, (0 : Side))] := DerivJ.orR (by decide) a4
  -- B = A ⊗ A on side 1, that is hB on side 0
  let B : Fm α := .conn 0 A A
  have c1 : DerivJ true [(B, (0 : Side) + 1)] := DerivJ.cross dA
  have h1 : DerivJ true [(.half B, (0 : Side))] := DerivJ.halfI c1
  have c2 : DerivJ true [(.conn 0 (.half B) (.half B), (1 : Side))] := DerivJ.cross h1
  -- B on side 0, from A twice
  have dB : DerivJ true [(B, (0 : Side))] := DerivJ.andR (Γ := []) (Δ := []) (by decide) dA dA
  -- hB on side 3, twice side by side by Mix, joined by the "or" of ⊗ on side 3
  have b3 : DerivJ true [(.half B, (1 : Side) + 2)] :=
    DerivJ.halfI (dB : DerivJ true [(B, ((1 : Side) + 2) + 1)])
  have bb : DerivJ true [(.half B, (1 : Side) + 2), (.half B, (1 : Side) + 2)] :=
    DerivJ.mix rfl b3 b3
  have d3 : DerivJ true [(.conn 0 (.half B) (.half B), (1 : Side) + 2)] :=
    DerivJ.orR (by decide) bb
  have e : DerivJ true (([] : Seq α) ++ []) := DerivJ.cut c2 d3
  simpa using e

end Joined

end FourSided
