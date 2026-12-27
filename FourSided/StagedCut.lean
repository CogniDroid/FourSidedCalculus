/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.FusionLoops
import FourSided.PieceSymmetry

/-!
# Every second-stage diagram is the cut of a diagram

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`PieceSymmetry` shows that diagrams match their cuts up to the symmetries of the pieces, for
diagrams whose occurrences are numbered by natural numbers. A second-stage diagram glues to a
diagram numbered by pairs (node, occurrence inside the node). This file is the first small step
to the converse, that every second-stage diagram is the cut of some diagram:

* `renumber`: any skeleton whose occurrences carry an injective code into the natural numbers
  is isomorphic to one numbered by natural numbers, along that code.
* `pairCode`, `pairCode_inj`: such a code for pairs, `(u, v) ↦ 2 ^ u * (2 * v + 1)`.
* `renumber_pairs`: so every skeleton numbered by pairs, in particular every glued second-stage
  diagram, is isomorphic to one numbered by natural numbers.

Not done here: that the renumbered gluing of a good second-stage diagram has pieces in the sense
of `PieceSymmetry.Cut.Pieces`, and that its cut is the second-stage diagram again, up to the
symmetries of the pieces.
-/

namespace StagedCut

open PieceSymmetry

attribute [local instance] Classical.propDecidable

/-- Renumbering along an injective code. -/
noncomputable def renum {α : Type} [Nonempty α] (e : α → Nat) (d : Skel α) : Skel Nat where
  occ n := ∃ x, d.occ x ∧ e x = n
  lab n := d.lab (if h : ∃ x, e x = n then Classical.choose h else Classical.choice ‹_›)
  link r := (d.link (if h : ∃ x, e x = r.1 then Classical.choose h else Classical.choice ‹_›,
    r.2)).map (mv e)

/-- The way back from the code. -/
noncomputable def back {α : Type} [Nonempty α] (e : α → Nat) (n : Nat) : α :=
  if h : ∃ x, e x = n then Classical.choose h else Classical.choice ‹_›

theorem back_code {α : Type} [Nonempty α] {e : α → Nat} (he : ∀ x y, e x = e y → x = y)
    (x : α) : back e (e x) = x := by
  have h : ∃ y, e y = e x := ⟨x, rfl⟩
  unfold back
  rw [dite_eq_left h]
  exact he _ _ (Classical.choose_spec h)

/-- **Renumbering.** A skeleton is isomorphic to its renumbering along an injective code. -/
theorem renumber {α : Type} [Nonempty α] {e : α → Nat} (he : ∀ x y, e x = e y → x = y)
    (d : Skel α) : IsIso d (renum e d) e (back e) := by
  have gf := back_code he
  refine ⟨⟨fun x hx => ⟨x, hx, rfl⟩, fun x _ => ?_, fun x _ j => ?_⟩,
    ⟨fun n hn => ?_, fun n _ => rfl, fun n _ j => ?_⟩, fun x _ => gf x, fun n hn => ?_⟩
  · show d.lab (back e (e x)) = d.lab x
    rw [gf]
  · show (d.link (back e (e x), j)).map (mv e) = _
    rw [gf]
  · obtain ⟨x, hx, rfl⟩ := hn
    rw [gf]; exact hx
  · show d.link (back e n, j) = ((d.link (back e n, j)).map (mv e)).map (mv (back e))
    rw [Option.map_map]
    cases d.link (back e n, j) with
    | none => rfl
    | some q =>
      show some q = some (back e (e q.1), q.2)
      rw [gf]
  · obtain ⟨x, _, rfl⟩ := hn
    rw [gf]

/-- A code for pairs. -/
def pairCode (p : Nat × Nat) : Nat := 2 ^ p.1 * (2 * p.2 + 1)

theorem pairCode_inj (p q : Nat × Nat) (h : pairCode p = pairCode q) : p = q := by
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := q
  have e1 : u = u' := FusionLoops.pow_odd_inj h
  subst e1
  have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
  have e2 := Nat.eq_of_mul_eq_mul_left hpos h
  have : v = v' := by omega
  rw [this]

/-- **Every skeleton numbered by pairs is isomorphic to one numbered by natural numbers.** -/
theorem renumber_pairs (d : Skel (Nat × Nat)) :
    Isomorphic d (renum pairCode d) :=
  ⟨_, _, renumber pairCode_inj d⟩

end StagedCut
