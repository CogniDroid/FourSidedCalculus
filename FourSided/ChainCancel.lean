/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import Mathlib.Tactic

/-!
# Signed weights on quarter links: same-side chains cancel

*Four-Sided Calculus: First Draft*, section 6, "Compared, not composed". A chain of links joined
by cuts: each link moves `d` sides (d = 1, 2, 3) and weighs `c d`; each cut moves two sides.
`S c1 c2 c3 k r` is the total weight of all chains of `k` links whose residue `Σ (d + 2)` is `r`
modulo 4; a chain from side `s` to side `s + Δ` has residue `Δ + 2`, so residue 2 means both
ends on the same side, and residues 3 and 1 mean a neighbour one way or the other.

With `c3 = i * c1` and `i * i = -1`, the same-side chains weigh zero at every length, and a
neighbour chain one way weighs `-i` times one the other way. Both hold in every commutative ring
with such an `i`, and are kept from one length to the next.
-/

namespace ChainCancel

variable {R : Type} [CommRing R]

/-- Total weight of the chains of `k` links with residue `r` (mod 4). -/
def S (c1 c2 c3 : R) : ℕ → Fin 4 → R
  | 0, r => if r = 0 then 1 else 0
  | k + 1, r => c1 * S c1 c2 c3 k (r + 1) + c2 * S c1 c2 c3 k r + c3 * S c1 c2 c3 k (r + 3)

theorem invariant (i c1 c2 : R) (hi : i * i = -1) (k : ℕ) :
    S c1 c2 (i * c1) k 2 = 0 ∧ S c1 c2 (i * c1) k 3 = -i * S c1 c2 (i * c1) k 1 := by
  induction k with
  | zero =>
    have h2 : ((2 : Fin 4) = 0) = False := by decide
    have h3 : ((3 : Fin 4) = 0) = False := by decide
    have h1 : ((1 : Fin 4) = 0) = False := by decide
    simp [S, h1, h2, h3]
  | succ k ih =>
    obtain ⟨ih2, ih3⟩ := ih
    have a : (2 : Fin 4) + 1 = 3 := by decide
    have b : (2 : Fin 4) + 3 = 1 := by decide
    have c : (3 : Fin 4) + 1 = 0 := by decide
    have d : (3 : Fin 4) + 3 = 2 := by decide
    have e : (1 : Fin 4) + 1 = 2 := by decide
    have f : (1 : Fin 4) + 3 = 0 := by decide
    simp only [S, a, b, c, d, e, f]
    constructor
    · rw [ih2, ih3]; ring
    · rw [ih2, ih3]; linear_combination (c1 * S c1 c2 (i * c1) k 0) * hi

/-- Same-side chains weigh zero at every length. -/
theorem same_side_zero (i c1 c2 : R) (hi : i * i = -1) (k : ℕ) :
    S c1 c2 (i * c1) k 2 = 0 := (invariant i c1 c2 hi k).1

/-- A neighbour chain one way weighs `-i` times a neighbour chain the other way. -/
theorem neighbour_phase (i c1 c2 : R) (hi : i * i = -1) (k : ℕ) :
    S c1 c2 (i * c1) k 3 = -i * S c1 c2 (i * c1) k 1 := (invariant i c1 c2 hi k).2

end ChainCancel
