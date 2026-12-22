/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
Four-Sided Calculus: First Draft, section 6.6 ("In interaction-graph terms") and
section 8.10 (balance).

The operators U and D of section 6.6 are wires between half-slots. Every occurrence of an
atom p has two half-slots, written with two half-atoms a and b:
  p@0 = (a, b),  p@1 = (b⊥, a),  p@2 = (a⊥, b⊥),  p@3 = (b, a⊥).
This file checks that this naming is consistent with every link, that the half-step acts
on it as (x, y) ↦ (y⊥, x), and the balance result of section 8.10.

Plain Lean, no Mathlib.
-/

namespace FourSided.HalfSlot

/-- The two half-atoms of an atom. -/
inductive Half where
  | a
  | b
  deriving DecidableEq, Repr

/-- A literal: a half-atom with a sign, `true` for positive, `false` for its dual. -/
abbrev Lit := Half × Bool

/-- The dual of a literal. -/
def Lit.neg (x : Lit) : Lit := (x.1, !x.2)

/-- The half-slot dictionary: the two half-slots of an occurrence on each side. -/
def slots (i : Fin 4) : Lit × Lit :=
  match i.val with
  | 0 => ((.a, true), (.b, true))
  | 1 => ((.b, false), (.a, true))
  | 2 => ((.a, false), (.b, false))
  | _ => ((.b, true), (.a, false))

/-- The half-step on half-slots: swap the halves and negate one. -/
def hstep (s : Lit × Lit) : Lit × Lit := (s.2.neg, s.1)

/-! ## The dictionary is consistent -/

/-- A quarter link from side i to side i + 1 wires slot 2 of side i to slot 1 of side
i + 1, and these are dual half-atoms. -/
theorem quarter_link_dual : ∀ i : Fin 4, (slots (i + 1)).1 = (slots i).2.neg := by
  decide

/-- A plain link between sides i and i + 2 wires slot 1 to slot 1 and slot 2 to slot 2,
and both pairs are dual. -/
theorem plain_link_dual : ∀ i : Fin 4,
    (slots (i + 2)).1 = (slots i).1.neg ∧ (slots (i + 2)).2 = (slots i).2.neg := by
  decide

/-- The half-step moves the occurrence one side. -/
theorem hstep_slots : ∀ i : Fin 4, hstep (slots i) = slots (i + 1) := by
  decide

/-- The half-step twice is negation. -/
theorem hstep_twice (s : Lit × Lit) : hstep (hstep s) = (s.1.neg, s.2.neg) := rfl

/-- The half-step four times is the identity. -/
theorem hstep_four : ∀ s : Lit × Lit, hstep (hstep (hstep (hstep s))) = s
  | ((x, u), (y, v)) => by simp [hstep, Lit.neg]

/-! ## Balance (section 8.10)

Count each half-atom against its dual. If every provable sequent of the ordinary logic
holds each atom as often as its dual, the count is zero for a and for b, and then the
occurrences of p are balanced: as many on side 0 as on side 2, and as many on side 1 as
on side 3. -/

/-- The signed count of the half-atom `h` in one literal: +1, −1 or 0. -/
def charge (h : Half) (x : Lit) : Int :=
  if x.1 = h then (if x.2 then 1 else -1) else 0

/-- The signed count of `h` in an occurrence on side `i`. -/
def sideCharge (h : Half) (i : Fin 4) : Int :=
  charge h (slots i).1 + charge h (slots i).2

/-- The occurrences on side `j` in a list of sides. -/
def cnt (j : Fin 4) : List (Fin 4) → Int
  | [] => 0
  | i :: L => (if i = j then 1 else 0) + cnt j L

/-- The signed count of `h` over all occurrences. -/
def total (h : Half) : List (Fin 4) → Int
  | [] => 0
  | i :: L => sideCharge h i + total h L

/-- Read off the dictionary: a counts +1 on sides 0 and 1 and −1 on sides 2 and 3. -/
theorem sideCharge_a : ∀ i : Fin 4, sideCharge .a i =
    (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)
      - (if i = 2 then 1 else 0) - (if i = 3 then 1 else 0) := by
  decide

/-- Read off the dictionary: b counts +1 on sides 0 and 3 and −1 on sides 1 and 2. -/
theorem sideCharge_b : ∀ i : Fin 4, sideCharge .b i =
    (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)
      - (if i = 2 then 1 else 0) + (if i = 3 then 1 else 0) := by
  decide

theorem total_a (L : List (Fin 4)) :
    total .a L = cnt 0 L + cnt 1 L - cnt 2 L - cnt 3 L := by
  induction L with
  | nil => simp [total, cnt]
  | cons i L ih =>
    simp only [total, cnt, ih]
    rw [sideCharge_a i]
    omega

theorem total_b (L : List (Fin 4)) :
    total .b L = cnt 0 L - cnt 1 L - cnt 2 L + cnt 3 L := by
  induction L with
  | nil => simp [total, cnt]
  | cons i L ih =>
    simp only [total, cnt, ih]
    rw [sideCharge_b i]
    omega

/-- Balance (section 8.10): if both half-atoms are balanced, so is the atom. -/
theorem balance (L : List (Fin 4)) (ha : total .a L = 0) (hb : total .b L = 0) :
    cnt 0 L = cnt 2 L ∧ cnt 1 L = cnt 3 L := by
  rw [total_a] at ha
  rw [total_b] at hb
  omega

/-- In particular no quarter sequent ⊢ p@i, p@(i + 1) is balanced. -/
theorem quarter_unbalanced : ∀ i : Fin 4,
    ¬ (total .a [i, i + 1] = 0 ∧ total .b [i, i + 1] = 0) := by
  decide

end FourSided.HalfSlot
