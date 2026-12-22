/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Which way a link moves proofs round the four sides

*Four-Sided Calculus: First Draft*, section 8.11, "Which way each tie moves proofs round the
ring". A link is one sequent with an atom on two sides `x` and `y`. A cut joins side `s` with side
`s + 2`. So a proof that ends with the atom on side `s` can be cut against the link when `s + 2`
is one of the link's sides, and then it ends on the link's other side; otherwise the link does
not move it. `move x y s` is the side it lands on.

Results: the tie `⊢ p@1, p@2` carries side 0 to 1 and side 3 to 2, and moves nothing from sides
1 and 2; the reverse link `⊢ q@0, q@3` carries side 1 to 0 and side 2 to 3, and moves nothing
from sides 0 and 3. Every link between neighbouring sides moves one proof one step forward round
the ring and the other one step back, so no single link moves both pairs of sides the same way
round. An atom with both links returns to where it began.
-/

namespace TieDirection

/-- Where a proof ending on side `s` lands after a cut against the link on sides `x` and `y`. -/
def move (x y s : Fin 4) : Option (Fin 4) :=
  if s + 2 = x then some y else if s + 2 = y then some x else none

/-- The tie `⊢ p@1, p@2`. -/
theorem tie_moves :
    move 1 2 0 = some 1 ∧ move 1 2 3 = some 2 ∧ move 1 2 1 = none ∧ move 1 2 2 = none := by
  decide

/-- The reverse link `⊢ q@0, q@3`. -/
theorem reverse_moves :
    move 0 3 1 = some 0 ∧ move 0 3 2 = some 3 ∧ move 0 3 0 = none ∧ move 0 3 3 = none := by
  decide

/-- Every link between neighbouring sides `x` and `x + 1` moves the proof from side `x + 2` one
step back, to `x + 1`, and the proof from side `x + 3` one step forward, to `x`. -/
theorem neighbour_link_opposite (x : Fin 4) :
    move x (x + 1) (x + 2) = some (x + 2 + 3) ∧ move x (x + 1) (x + 3) = some (x + 3 + 1) := by
  revert x; decide

/-- No link between neighbouring sides moves two proofs the same way round: of the two proofs it
moves, one goes forward and one goes back. -/
theorem never_same_way (x s t : Fin 4) (hs : move x (x + 1) s = some (s + 1))
    (ht : move x (x + 1) t = some (t + 1)) : s = t := by
  revert x s t; decide

/-- Likewise at most one of the proofs it moves goes back. -/
theorem never_same_way_back (x s t : Fin 4) (hs : move x (x + 1) s = some (s + 3))
    (ht : move x (x + 1) t = some (t + 3)) : s = t := by
  revert x s t; decide

/-- Both links for one atom: a round trip, so the twin becomes another name for the atom. -/
theorem round_trip :
    (move 1 2 0).bind (move 0 3) = some 0 ∧ (move 1 2 3).bind (move 0 3) = some 3 := by
  decide

end TieDirection
