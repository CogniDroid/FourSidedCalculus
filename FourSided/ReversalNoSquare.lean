/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Reversing a cycle has no half among its rearrangements

The first step of the search for a half-step with order (*Self-Duality and Half-Duality*,
work in progress); the reversing negation is that of cyclic linear logic, as in *A Cycle and a
Direction: Cyclic Linear Logic with Arrows*.

## What this file depends on

A cycle of `n` positions is read through the integers modulo `n`. Its rearrangements that keep
neighbours together are the rotations `i ↦ i + a` and the reflections `i ↦ a - i` (the symmetries
of a regular polygon). That every rearrangement keeping the cycle is one of these is taken as known
and not proved here; the file speaks only about these two kinds.

## Proved here

* `no_half_of_reflection`: for `n ≥ 3`, no rotation and no reflection, done twice, gives a
  reflection. Reversing the order of a cycle, which is how negation acts in cyclic linear logic,
  has no half among the rearrangements of the cycle.
* For `n ≤ 2` a reflection is also a rotation, so the statement needs `n ≥ 3`; `two_positions`
  shows the exception.

## Known before

The fact is standard: in the dihedral group of a regular polygon with `n ≥ 3` sides, a
reflection or a rotation done twice is a rotation (see K. Conrad, *Dihedral Groups*,
expository notes). This file gives a machine-checked proof.
-/

namespace ReversalNoSquare

/-- A rearrangement of the cycle: a rotation by `a` or a reflection about `a`. -/
inductive Move where
  | rot (a : Int)
  | refl (a : Int)

def Move.apply : Move → Int → Int
  | .rot a, i => i + a
  | .refl a, i => a - i

/-- Two maps agree on the cycle of `n` positions when they agree modulo `n` at every position. -/
def Same (n : Int) (f g : Int → Int) : Prop := ∀ i, n ∣ (f i - g i)

/-- Done twice, a move is a rotation: by `2a`, or by nothing. -/
theorem twice_is_rotation (m : Move) : ∃ c, ∀ i, m.apply (m.apply i) = i + c := by
  cases m with
  | rot a => exact ⟨2 * a, fun i => by simp [Move.apply]; omega⟩
  | refl a => exact ⟨0, fun i => by simp [Move.apply]; omega⟩

/-- **No half of a reflection.** On a cycle of at least three positions, no rearrangement done
twice is a reflection. -/
theorem no_half_of_reflection (n : Int) (hn : 3 ≤ n) (m : Move) (b : Int) :
    ¬ Same n (fun i => m.apply (m.apply i)) (fun i => b - i) := by
  intro h
  obtain ⟨c, hc⟩ := twice_is_rotation m
  have h0 := h 0
  have h1 := h 1
  simp only [hc] at h0 h1
  -- n divides (c - b) and (2 + c - b), hence n divides 2
  have h2 : n ∣ 2 := by
    have := Int.dvd_sub h1 h0
    have e : (1 + c - (b - 1)) - (0 + c - (b - 0)) = 2 := by omega
    rw [e] at this; exact this
  have := Int.le_of_dvd (by decide) h2
  omega

/-- With two positions, the reflection about `0` is no move at all, so it has halves. -/
theorem two_positions : Same 2 (fun i => (Move.rot 0).apply ((Move.rot 0).apply i)) (fun i => 0 - i) := by
  intro i
  simp [Move.apply]
  exact ⟨i, by omega⟩

end ReversalNoSquare
