/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# The order of fusion with copies of stars

*Self-Duality and Half-Duality*, section 21, "Loops".

`FusionOrder` treats fusion without copies. Here stars may be reused, as in Eng's
execution, so a ray position can be met again and again, each time by a fresh copy. What a
run fixes is then a choice of partner for every ray position: a *slot* is a ray position
(star, place in the star), and a possible connection is a pair of slots, which may lie in
the same star (a ray meeting a copy of its own star). There are no variables, hence no
clash of unification.

* `choice_unique`: if no slot has two possible partners, counting slots of its own star
  (no competition, its own copies counting as a side), any two complete choices agree.
* `staged_eq`: under the same condition, choosing in two stages, first within some stars,
  then on what is left, gives the same choice as one run all at once.
* `own_copy_competition`: a slot with one possible partner in a copy of its own star and
  one in another star has two complete choices; choosing first within its own star forces
  the first, so the order decides.
-/

namespace FusionCopies

/-- A ray position: (star, place in the star). -/
abbrev Slot := Nat × Nat

/-- The slots of a constellation, listed. -/
abbrev Slots := List Slot

/-- Possible connections, as a list of pairs; `conn E s t` reads them both ways. -/
def conn (E : List (Slot × Slot)) (s t : Slot) : Prop := (s, t) ∈ E ∨ (t, s) ∈ E

instance (E : List (Slot × Slot)) (s t : Slot) : Decidable (conn E s t) := by
  unfold conn; infer_instance

/-- No competition: no slot of `U` has two different possible partners in `U`. -/
def NoComp (U : Slots) (E : List (Slot × Slot)) : Prop :=
  ∀ s ∈ U, ∀ t ∈ U, ∀ t' ∈ U, conn E s t → conn E s t' → t = t'

/-- A choice of partners on `U`: every chosen partner is a possible one in `U`. -/
def Valid (U : Slots) (E : List (Slot × Slot)) (c : Slot → Option Slot) : Prop :=
  ∀ s ∈ U, ∀ t, c s = some t → t ∈ U ∧ conn E s t

/-- Complete: with copies a partner is always available, so every slot of `U` that has a
possible partner in `U` gets one. -/
def Complete (U : Slots) (E : List (Slot × Slot)) (c : Slot → Option Slot) : Prop :=
  ∀ s ∈ U, (∃ t ∈ U, conn E s t) → c s ≠ none

/-- Without competition, two valid complete choices agree on every slot. -/
theorem choice_unique {U : Slots} {E : List (Slot × Slot)} {c d : Slot → Option Slot}
    (h : NoComp U E) (hc : Valid U E c) (hc' : Complete U E c)
    (hd : Valid U E d) (hd' : Complete U E d) : ∀ s ∈ U, c s = d s := by
  intro s hs
  cases hcs : c s with
  | none =>
    cases hds : d s with
    | none => rfl
    | some t =>
      obtain ⟨htU, hst⟩ := hd s hs t hds
      exact absurd hcs (hc' s hs ⟨t, htU, hst⟩)
  | some t =>
    obtain ⟨htU, hst⟩ := hc s hs t hcs
    cases hds : d s with
    | none => exact absurd hds (hd' s hs ⟨t, htU, hst⟩)
    | some t' =>
      obtain ⟨ht'U, hst'⟩ := hd s hs t' hds
      rw [h s hs t htU t' ht'U hst hst']

/-- Two stages. The first chooses within the slots `U1` (some of the stars) and is complete
there. The second gives a partner, in `U`, to every slot of `U` the first left without one.
Together they agree with any valid complete choice on all of `U`. -/
theorem staged_eq {U U1 : Slots} {E : List (Slot × Slot)} {c c1 c2 : Slot → Option Slot}
    (h : NoComp U E) (hU1 : ∀ s ∈ U1, s ∈ U)
    (hc : Valid U E c) (hc' : Complete U E c)
    (h1 : Valid U1 E c1)
    (h2 : Valid U E c2)
    (h2' : ∀ s ∈ U, c1 s = none → (∃ t ∈ U, conn E s t) → c2 s ≠ none)
    (h1out : ∀ s, s ∉ U1 → c1 s = none) :
    ∀ s ∈ U, c s = (match c1 s with | some t => some t | none => c2 s) := by
  intro s hs
  cases hc1 : c1 s with
  | some t =>
    have hsU1 : s ∈ U1 := by
      apply Classical.byContradiction
      intro hn
      rw [h1out s hn] at hc1
      cases hc1
    obtain ⟨htU1, hst⟩ := h1 s hsU1 t hc1
    cases hcs : c s with
    | none => exact absurd hcs (hc' s hs ⟨t, hU1 t htU1, hst⟩)
    | some t' =>
      obtain ⟨ht'U, hst'⟩ := hc s hs t' hcs
      rw [h s hs t' ht'U t (hU1 t htU1) hst' hst]
  | none =>
    simp only
    cases hcs : c s with
    | none =>
      cases hc2 : c2 s with
      | none => rfl
      | some t =>
        obtain ⟨htU, hst⟩ := h2 s hs t hc2
        exact absurd hcs (hc' s hs ⟨t, htU, hst⟩)
    | some t =>
      obtain ⟨htU, hst⟩ := hc s hs t hcs
      cases hc2 : c2 s with
      | none => exact absurd hc2 (h2' s hs hc1 ⟨t, htU, hst⟩)
      | some t' =>
        obtain ⟨ht'U, hst'⟩ := h2 s hs t' hc2
        rw [h s hs t htU t' ht'U hst hst']

instance (U : Slots) (E : List (Slot × Slot)) : Decidable (NoComp U E) := by
  unfold NoComp; infer_instance

/-! ## Competition with one's own copies -/

/-- Star 0 has two rays: slot (0,0) can meet slot (0,1) of a copy of its own star, and
slot (1,0) of star 1. -/
def U : Slots := [(0, 0), (0, 1), (1, 0)]
def E : List (Slot × Slot) := [((0, 0), (0, 1)), ((0, 0), (1, 0))]

/-- Choice a: (0,0) meets a copy of its own star. -/
def ca : Slot → Option Slot
  | (0, 0) => some (0, 1)
  | (0, 1) => some (0, 0)
  | (1, 0) => some (0, 0)
  | _ => none

/-- Choice b: (0,0) meets star 1. -/
def cb : Slot → Option Slot
  | (0, 0) => some (1, 0)
  | (0, 1) => some (0, 0)
  | (1, 0) => some (0, 0)
  | _ => none

/-- The first stage, within star 0 alone. -/
def U1 : Slots := [(0, 0), (0, 1)]

theorem own_copy_competition :
    ¬ NoComp U E ∧
    (∀ s ∈ U, ∀ t, ca s = some t → t ∈ U ∧ conn E s t) ∧
    (∀ s ∈ U, ∀ t, cb s = some t → t ∈ U ∧ conn E s t) ∧
    (∀ s ∈ U, (∃ t ∈ U, conn E s t) → ca s ≠ none) ∧
    (∀ s ∈ U, (∃ t ∈ U, conn E s t) → cb s ≠ none) ∧
    ca (0, 0) ≠ cb (0, 0) ∧
    -- within star 0 alone, the only possible partner of (0,0) is its own copy's (0,1)
    (∀ t ∈ U1, conn E (0, 0) t → t = (0, 1)) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩ <;>
  · intro s hs
    simp only [U, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp [ca, cb, conn, E, U]

end FusionCopies
