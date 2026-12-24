/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# The half-step factors into a step of kind and a half-twist

*A Cycle and a Direction: Cyclic Linear Logic with Arrows*, section 7, "The half-step as a step
of kind and a half-twist", and *Self-Duality and Half-Duality*, section 21, "The half-step
factors".

## What this file depends on

Formulas are built from atoms and four connectives, read round a ring of four places:
`⊗`, then the directed tensor `⊗→`, then `⅋`, then the directed par `⅋→`, then back to `⊗`.
Each atom carries a level in `Fin 4` (`X`, `X′`, `X⊥`, `X′⊥` as 0, 1, 2, 3). Negation and
the two readings of the half-step `h` are taken exactly as in the computer searches behind the
documents: negation exchanges `⊗` with `⅋` and `⊗→` with `⅋→`, raises each atom two levels,
and reverses the two parts of the plain connectives only, since the directed ones keep their
direction. Whether these definitions are the right ones for the calculus is a question for the
documents; this file only proves what follows from them.

## Proved here

* `neg_eq_kind_order`, `kind_order_comm`: negation is a kind half (connective two places round
  the ring, atoms two levels up, order kept) followed by an order half (the parts of `⊗` and `⅋`
  reversed), and the two halves commute.
* `step_step`: one step round the ring (connective one place on, atoms one level up, no swap),
  done twice, is the kind half. The kind half has an exact square root.
* `hA_eq`, `hM_eq`: each reading of the half-step is that step followed by a half-twist, on the
  "and" side (`⊗`, `⊗→`) for the reading of *A Cycle and a Direction*, on the "or" side
  (`⅋`, `⅋→`) for its mirror.
* `hM_eq_mirror_hA`: the two readings are one turn-over apart, the turn-over reversing every
  connective.
* `hA_hA`, `hM_hM`, `neg_neg`: each half-step done twice is negation, and negation done twice
  is the identity, so the half-step done four times is the identity.
* `twist_step_not_comm`: the half-twist and the step do not commute.

Not proved here: that these are the only two placings of the half-twist (checked by computer
on 356 formulas), and that the order half has no square root of its own.
-/

namespace HalfStepFactors

/-- The four connectives, in their order round the ring. -/
inductive Conn where
  | t   -- ⊗
  | dt  -- directed tensor
  | p   -- ⅋
  | dp  -- directed par
  deriving DecidableEq, Repr

/-- One place on round the ring. -/
def Conn.next : Conn → Conn
  | .t => .dt | .dt => .p | .p => .dp | .dp => .t

/-- The plain connectives, whose parts negation reverses. -/
def Conn.plain : Conn → Bool
  | .t => true | .p => true | _ => false

/-- The "and" side of the ring. -/
def Conn.andSide : Conn → Bool
  | .t => true | .dt => true | _ => false

/-- The "or" side of the ring. -/
def Conn.orSide : Conn → Bool
  | .p => true | .dp => true | _ => false

/-- Formulas: atoms with a level, and binary connectives. -/
inductive Fm (α : Type) where
  | atom : α → Fin 4 → Fm α
  | node : Conn → Fm α → Fm α → Fm α
  deriving DecidableEq, Repr

variable {α : Type}

/-- Negation, as in the searches. -/
def neg : Fm α → Fm α
  | .atom x l => .atom x (l + 2)
  | .node .t A B => .node .p (neg B) (neg A)
  | .node .p A B => .node .t (neg B) (neg A)
  | .node .dt A B => .node .dp (neg A) (neg B)
  | .node .dp A B => .node .dt (neg A) (neg B)

/-- The kind half: two places round the ring, atoms two levels up, order kept. -/
def kind : Fm α → Fm α
  | .atom x l => .atom x (l + 2)
  | .node c A B => .node c.next.next (kind A) (kind B)

/-- The order half: the parts of the plain connectives reversed. -/
def order : Fm α → Fm α
  | .atom x l => .atom x l
  | .node c A B => if c.plain then .node c (order B) (order A) else .node c (order A) (order B)

/-- One step round the ring: one place on, atoms one level up, no swap. -/
def step : Fm α → Fm α
  | .atom x l => .atom x (l + 1)
  | .node c A B => .node c.next (step A) (step B)

/-- A half-twist on the "and" side: the parts of `⊗` and `⊗→` exchanged. -/
def twAnd : Fm α → Fm α
  | .atom x l => .atom x l
  | .node c A B => if c.andSide then .node c (twAnd B) (twAnd A) else .node c (twAnd A) (twAnd B)

/-- A half-twist on the "or" side: the parts of `⅋` and `⅋→` exchanged. -/
def twOr : Fm α → Fm α
  | .atom x l => .atom x l
  | .node c A B => if c.orSide then .node c (twOr B) (twOr A) else .node c (twOr A) (twOr B)

/-- The turn-over: every connective's parts reversed. -/
def mirror : Fm α → Fm α
  | .atom x l => .atom x l
  | .node c A B => .node c (mirror B) (mirror A)

/-- The half-step as read in *A Cycle and a Direction*, as in the searches. -/
def hA : Fm α → Fm α
  | .atom x l => .atom x (l + 1)
  | .node .t A B => .node .dt (hA B) (hA A)
  | .node .dt A B => .node .p (hA A) (hA B)
  | .node .p A B => .node .dp (hA A) (hA B)
  | .node .dp A B => .node .t (hA B) (hA A)

/-- Its mirror reading, as in the searches. -/
def hM : Fm α → Fm α
  | .atom x l => .atom x (l + 1)
  | .node .t A B => .node .dt (hM A) (hM B)
  | .node .dt A B => .node .p (hM B) (hM A)
  | .node .p A B => .node .dp (hM B) (hM A)
  | .node .dp A B => .node .t (hM A) (hM B)

theorem kind_order_comm (F : Fm α) : kind (order F) = order (kind F) := by
  induction F with
  | atom x l => rfl
  | node c A B ihA ihB => cases c <;> simp [kind, order, Conn.next, Conn.plain, ihA, ihB]

theorem neg_eq_kind_order (F : Fm α) : neg F = kind (order F) := by
  induction F with
  | atom x l => rfl
  | node c A B ihA ihB => cases c <;> simp [neg, kind, order, Conn.next, Conn.plain, ihA, ihB]

theorem step_step (F : Fm α) : step (step F) = kind F := by
  induction F with
  | atom x l => simp only [step, kind]; congr 1; revert l; decide
  | node c A B ihA ihB => simp [step, kind, ihA, ihB]

theorem hA_eq (F : Fm α) : hA F = twAnd (step F) := by
  induction F with
  | atom x l => rfl
  | node c A B ihA ihB => cases c <;> simp [hA, twAnd, step, Conn.next, Conn.andSide, ihA, ihB]

theorem hM_eq (F : Fm α) : hM F = twOr (step F) := by
  induction F with
  | atom x l => rfl
  | node c A B ihA ihB => cases c <;> simp [hM, twOr, step, Conn.next, Conn.orSide, ihA, ihB]

theorem hM_eq_mirror_hA (F : Fm α) : hM F = mirror (hA F) := by
  induction F with
  | atom x l => rfl
  | node c A B ihA ihB => cases c <;> simp [hM, hA, mirror, ihA, ihB]

theorem hA_hA (F : Fm α) : hA (hA F) = neg F := by
  induction F with
  | atom x l => simp only [hA, neg]; congr 1; revert l; decide
  | node c A B ihA ihB => cases c <;> simp [hA, neg, ihA, ihB]

theorem hM_hM (F : Fm α) : hM (hM F) = neg F := by
  induction F with
  | atom x l => simp only [hM, neg]; congr 1; revert l; decide
  | node c A B ihA ihB => cases c <;> simp [hM, neg, ihA, ihB]

theorem neg_neg (F : Fm α) : neg (neg F) = F := by
  induction F with
  | atom x l => simp only [neg]; congr 1; revert l; decide
  | node c A B ihA ihB => cases c <;> simp [neg, ihA, ihB]

/-- The half-step done four times is the identity. -/
theorem hA_four (F : Fm α) : hA (hA (hA (hA F))) = F := by
  rw [hA_hA, hA_hA, neg_neg]

/-- The half-twist and the step do not commute. -/
theorem twist_step_not_comm :
    twAnd (step (Fm.node .dt (.atom 0 0) (.atom 1 0) : Fm Nat))
      ≠ step (twAnd (Fm.node .dt (.atom 0 0) (.atom 1 0))) := by
  decide

end HalfStepFactors
