/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.ChainCancel

/-!
# Signed weights on quarter links: closed forms and the special weights

*Four-Sided Calculus: First Draft*, section 6, "Why the ring reading never cancels".
Same chains as in `ChainCancel`: `S c1 c2 c3 k r` is the total weight of the chains of `k`
links with residue `r` (mod 4); residue 0 is a chain across opposite sides, residue 3 a chain
to a neighbouring side, residue 2 a chain from a side to itself.

With `c3 = i * c1` and `i * i = -1`, write `a = c2 + (1 + i) * c1` and `b = c2 - (1 + i) * c1`.
Then, at every length `k`,

* `2 * S k 0 = a ^ k + b ^ k` (chains across),
* `4 * S k 3 = (1 - i) * (a ^ k - b ^ k)` (chains to a neighbour),
* `S k 1 = i * S k 3` and `S k 2 = 0`.

Consequences: if the neighbour and the opposite weights are proportional at the lengths one
and two, then `a * b = 0`, that is `c2 = (1 + i) * c1` or `c2 = -((1 + i) * c1)`: these are
the special weights. Conversely, at those weights the two are proportional at every length
from one on.
-/

namespace ChainWeights

open ChainCancel

variable {R : Type} [CommRing R]

/-- The closed forms of the chain weights, at every length. -/
theorem closed_forms (i c1 c2 : R) (hi : i * i = -1) (k : ℕ) :
    2 * S c1 c2 (i * c1) k 0 = (c2 + (1 + i) * c1) ^ k + (c2 - (1 + i) * c1) ^ k ∧
    4 * S c1 c2 (i * c1) k 3 =
      (1 - i) * ((c2 + (1 + i) * c1) ^ k - (c2 - (1 + i) * c1) ^ k) ∧
    S c1 c2 (i * c1) k 1 = i * S c1 c2 (i * c1) k 3 ∧
    S c1 c2 (i * c1) k 2 = 0 := by
  induction k with
  | zero =>
    have h1 : ((1 : Fin 4) = 0) = False := by decide
    have h2 : ((2 : Fin 4) = 0) = False := by decide
    have h3 : ((3 : Fin 4) = 0) = False := by decide
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S, h1, h2, h3]
    ring
  | succ k ih =>
    obtain ⟨E0, E3, E1, E2⟩ := ih
    have a0 : (0 : Fin 4) + 1 = 1 := by decide
    have a1 : (0 : Fin 4) + 3 = 3 := by decide
    have b0 : (3 : Fin 4) + 1 = 0 := by decide
    have b1 : (3 : Fin 4) + 3 = 2 := by decide
    have d0 : (1 : Fin 4) + 1 = 2 := by decide
    have d1 : (1 : Fin 4) + 3 = 0 := by decide
    have e0 : (2 : Fin 4) + 1 = 3 := by decide
    have e1 : (2 : Fin 4) + 3 = 1 := by decide
    simp only [S, a0, a1, b0, b1, d0, d1, e0, e1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (2 * c1) * E1 + c2 * E0 + (i * c1) * E3 +
        (-(c1 * ((c2 + (1 + i) * c1) ^ k - (c2 - (1 + i) * c1) ^ k))) * hi
    · linear_combination (4 * i * c1) * E2 + (2 * c1) * E0 + c2 * E3 +
        (c1 * ((c2 + (1 + i) * c1) ^ k + (c2 - (1 + i) * c1) ^ k)) * hi
    · linear_combination c2 * E1 + (c1 * (1 - i * i)) * E2
    · linear_combination c2 * E2 + (i * c1) * E1 + (c1 * S c1 c2 (i * c1) k 3) * hi

/-- If the neighbour and the opposite weights are proportional at the lengths one and two,
the weights are special: `c2 = (1 + i) * c1` or `c2 = -((1 + i) * c1)`. -/
theorem special_of_proportional [IsDomain R] (i c1 c2 : R) (hi : i * i = -1)
    (h2 : (2 : R) ≠ 0) (hc : c1 ≠ 0)
    (h : S c1 c2 (i * c1) 1 3 * S c1 c2 (i * c1) 2 0 =
      S c1 c2 (i * c1) 2 3 * S c1 c2 (i * c1) 1 0) :
    c2 = (1 + i) * c1 ∨ c2 = -((1 + i) * c1) := by
  obtain ⟨E01, E31, -, -⟩ := closed_forms i c1 c2 hi 1
  obtain ⟨E02, E32, -, -⟩ := closed_forms i c1 c2 hi 2
  have key : (2 : R) * 2 * 2 * c1 * ((c2 + (1 + i) * c1) * (c2 - (1 + i) * c1)) = 0 := by
    linear_combination (-8 : R) * h +
      (4 * ((c2 + (1 + i) * c1) * (c2 - (1 + i) * c1)) * c1) * hi +
      (2 * S c1 c2 (i * c1) 2 0) * E31 +
      ((1 - i) * ((c2 + (1 + i) * c1) - (c2 - (1 + i) * c1))) * E02 +
      (-2 * S c1 c2 (i * c1) 1 0) * E32 +
      (-((1 - i) * ((c2 + (1 + i) * c1) ^ 2 - (c2 - (1 + i) * c1) ^ 2))) * E01
  have h8 : (2 : R) * 2 * 2 ≠ 0 := mul_ne_zero (mul_ne_zero h2 h2) h2
  rcases mul_eq_zero.1 key with h' | h'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' h8
    · exact absurd h'' hc
  · rcases mul_eq_zero.1 h' with h'' | h''
    · right; linear_combination h''
    · left; linear_combination h''

/-- At `c2 = (1 + i) * c1` the neighbour weight is `(1 - i) / 2` times the opposite one at
every length from one on. -/
theorem proportional_plus (i c1 c2 : R) (hi : i * i = -1) (hs : c2 = (1 + i) * c1) (k : ℕ) :
    4 * S c1 c2 (i * c1) (k + 1) 3 = 2 * (1 - i) * S c1 c2 (i * c1) (k + 1) 0 := by
  obtain ⟨E0, E3, -, -⟩ := closed_forms i c1 c2 hi (k + 1)
  have hb : c2 - (1 + i) * c1 = 0 := by linear_combination hs
  rw [hb, zero_pow (by omega : k + 1 ≠ 0)] at E0 E3
  linear_combination E3 - (1 - i) * E0

/-- At `c2 = -((1 + i) * c1)` the neighbour weight is `-(1 - i) / 2` times the opposite one at
every length from one on. -/
theorem proportional_minus (i c1 c2 : R) (hi : i * i = -1) (hs : c2 = -((1 + i) * c1))
    (k : ℕ) :
    4 * S c1 c2 (i * c1) (k + 1) 3 = -(2 * (1 - i)) * S c1 c2 (i * c1) (k + 1) 0 := by
  obtain ⟨E0, E3, -, -⟩ := closed_forms i c1 c2 hi (k + 1)
  have ha : c2 + (1 + i) * c1 = 0 := by linear_combination hs
  rw [ha, zero_pow (by omega : k + 1 ≠ 0)] at E0 E3
  linear_combination E3 + (1 - i) * E0

end ChainWeights
