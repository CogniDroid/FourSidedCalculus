/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.FusionLoops
import FourSided.PieceSymmetry

/-!
# From diagrams to their skeletons: saturation

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`PieceSymmetry` counts diagrams by their skeletons: occurrences, the star of each, and links. This
file is the first small step from `FusionLoops`' diagrams, which also carry renamings of
variables, to those skeletons.

* `toSkel`: the skeleton of a diagram, its renamings dropped.
* `saturated_iff`: a diagram is saturated (every ray occurrence with a possible partner is
  linked) exactly when its skeleton is, for the ray positions that have a possible partner.
* `satS_of_iso`: isomorphic skeletons are saturated together.

So saturation is a property of the skeleton, and of its isomorphism class. Not done here:
correctness, which depends on the renamings, and connectedness.
-/

namespace SkeletonBridge

open FusionVariables FusionLoops PieceSymmetry

variable {U : UnifV}

/-- The skeleton of a diagram: its renamings dropped. -/
def toSkel (d : Diagram U) : Skel Nat where
  occ v := v ∈ d.occ
  lab := d.lab
  link := d.link

/-- Saturated, for a skeleton: every ray occurrence whose position `P` marks is linked. -/
def SatS {α : Type} (e : Skel α) (P : Nat × Nat → Prop) : Prop :=
  ∀ v j, e.occ v → P (e.lab v, j) → e.link (v, j) ≠ none

/-- A diagram is saturated exactly when its skeleton is, for the positions with a partner. -/
theorem saturated_iff (C : MConstellation U) (d : Diagram U) :
    d.Saturated C ↔ SatS (toSkel d) (fun s => ∃ t, Partner C s t) := by
  constructor
  · intro h v j hv hp
    obtain ⟨t, ht⟩ := hp
    exact h (v, j) ⟨hv, ht.1⟩ ⟨t, ht⟩
  · intro h r hr hp
    exact h r.1 r.2 hr.1 hp

/-- Isomorphic skeletons are saturated together. -/
theorem satS_of_iso {α β : Type} {e : Skel α} {e' : Skel β} {f : α → β} {g : β → α}
    (hI : IsIso e e' f g) {P : Nat × Nat → Prop} (h : SatS e P) : SatS e' P := by
  intro w j hw hp
  have hv := hI.2.1.1 w hw
  have hl : e.lab (g w) = e'.lab w := hI.2.1.2.1 w hw
  have hn := h (g w) j hv (by rw [hl]; exact hp)
  have e1 := hI.1.2.2 (g w) hv j
  rw [hI.2.2.2 w hw] at e1
  rw [e1]
  intro hz
  cases hk : e.link (g w, j) with
  | none => exact hn hk
  | some q => rw [hk] at hz; cases hz

theorem satS_iff_of_iso {α β : Type} {e : Skel α} {e' : Skel β} {f : α → β} {g : β → α}
    (hI : IsIso e e' f g) {P : Nat × Nat → Prop} : SatS e P ↔ SatS e' P :=
  ⟨satS_of_iso hI, satS_of_iso (isIso_symm hI)⟩

end SkeletonBridge
