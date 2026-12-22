/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Girard's weights cannot tell which half is format

*Four-Sided Calculus: First Draft*, section 8.11, "Girard's weights on the tie".
Girard, "ヲ, clef de voûte logique" (2026), Def. 18: a star whose rays are all alethic weighs
2 minus the number of its rays; a star with at least one normative ray weighs minus the number
of its alethic rays. A star here has `o` rays on odd sides and `e` rays on even sides.
`wOdd` marks the odd sides as format (normative), `wEven` the even sides.

Result: the two markings give a star the same weight exactly when `o = e` or the star has two
rays; so every proof built from links of two rays has the same gain under both markings,
while a star such as one on sides 0, 1 and 2 (`o = 1`, `e = 2`) tells them apart.
-/

namespace GirardWeights

/-- Weight with the odd sides as format. -/
def wOdd (o e : Nat) : Int := if o = 0 then 2 - (e : Int) else -(e : Int)

/-- Weight with the even sides as format. -/
def wEven (o e : Nat) : Int := if e = 0 then 2 - (o : Int) else -(o : Int)

/-- The two markings agree on a star exactly when it has as many odd as even rays,
or two rays in all. -/
theorem agree_iff (o e : Nat) : wOdd o e = wEven o e ↔ (o = e ∨ o + e = 2) := by
  unfold wOdd wEven
  split <;> split <;> omega

/-- A link of two rays (an identity or a tie) weighs the same under both markings. -/
theorem binary_agree (o e : Nat) (h : o + e = 2) : wOdd o e = wEven o e :=
  (agree_iff o e).2 (Or.inr h)

/-- The identity (two rays of one parity) weighs 0, the tie (one ray of each parity) −1,
under both markings. -/
theorem identity_weight : wOdd 0 2 = 0 ∧ wEven 0 2 = 0 ∧ wOdd 2 0 = 0 ∧ wEven 2 0 = 0 := by
  decide
theorem tie_weight : wOdd 1 1 = -1 ∧ wEven 1 1 = -1 := by decide

/-- The gain of a proof: the total weight of its stars. -/
def gainOdd : List (Nat × Nat) → Int
  | [] => 0
  | s :: l => wOdd s.1 s.2 + gainOdd l
def gainEven : List (Nat × Nat) → Int
  | [] => 0
  | s :: l => wEven s.1 s.2 + gainEven l

/-- Every proof built from links of two rays has the same gain under both markings. -/
theorem gain_agree (l : List (Nat × Nat)) (h : ∀ s ∈ l, s.1 + s.2 = 2) :
    gainOdd l = gainEven l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [gainOdd, gainEven]
    rw [binary_agree s.1 s.2 (h s (List.mem_cons_self ..)),
        ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- A star on sides 0, 1 and 2 tells the markings apart. -/
theorem three_rays_differ : wOdd 1 2 = -2 ∧ wEven 1 2 = -1 := by decide

end GirardWeights
