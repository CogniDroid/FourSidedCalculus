/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# The order of fusion does not matter without competition

*Self-Duality and Half-Duality*, section 21, "Two on one" and "Loops".

The core of the computed result, in its simplest setting: rays are numbered, a possible
connection is a pair of rays, and fusing uses each ray at most once, so a run fuses along
a matching of the possible connections. There are no variables, hence no clash of
unification, and no copies of stars.

* `max_eq`: if no ray has two possible connections (no competition), every maximal
  matching uses every possible connection, so a run all at once has one outcome.
* `staged_eq`: under the same condition, fusing in two stages, any first stage followed by
  a maximal second stage on what is left, uses exactly the same connections as a run all
  at once.
* `competition_two_outcomes`: with one ray that has two possible connections (case C of
  the text: a middle ray and two partners at one place), there are two different maximal
  matchings, so staging in one order or the other gives different outcomes.
-/

namespace FusionOrder

/-- A possible connection between two numbered rays. -/
abbrev Edge := Nat × Nat

/-- Two connections share a ray. -/
def share (e f : Edge) : Prop := e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

instance (e f : Edge) : Decidable (share e f) := by unfold share; infer_instance

theorem share_symm {e f : Edge} (h : share e f) : share f e := by
  unfold share at *
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- No competition: two possible connections that share a ray are the same connection. -/
def NoComp (E : List Edge) : Prop := ∀ e ∈ E, ∀ f ∈ E, share e f → e = f

/-- A matching of `E`: connections of `E`, no ray used twice. -/
def IsMatching (E M : List Edge) : Prop :=
  (∀ e ∈ M, e ∈ E) ∧ (∀ e ∈ M, ∀ f ∈ M, share e f → e = f)

/-- A maximal matching: every connection left out shares a ray with one that was used. -/
def Maximal (E M : List Edge) : Prop :=
  IsMatching E M ∧ ∀ e ∈ E, e ∉ M → ∃ f ∈ M, share e f

/-- Without competition, a maximal matching uses every possible connection. -/
theorem max_eq {E M : List Edge} (h : NoComp E) (hm : Maximal E M) :
    ∀ e, e ∈ E ↔ e ∈ M := by
  intro e
  constructor
  · intro he
    apply Classical.byContradiction
    intro hn
    obtain ⟨f, hf, hs⟩ := hm.2 e he hn
    have hfe : e = f := h e he f (hm.1.1 f hf) hs
    subst hfe
    exact hn hf
  · intro he
    exact hm.1.1 e he

theorem noComp_sub {E E' : List Edge} (h : NoComp E) (hs : ∀ e ∈ E', e ∈ E) : NoComp E' :=
  fun e he f hf hsh => h e (hs e he) f (hs f hf) hsh

/-- Without competition, two stages use the same connections as one run all at once:
a first stage `M1` (any matching of connections of `E`), then a maximal matching `M2` of
the connections of `E` that touch no ray used in the first stage. -/
theorem staged_eq {E M1 E2 M2 : List Edge} (h : NoComp E)
    (h1 : ∀ e ∈ M1, e ∈ E)
    (hE2 : ∀ e, e ∈ E2 ↔ (e ∈ E ∧ ∀ f ∈ M1, ¬ share e f))
    (hm2 : Maximal E2 M2) :
    ∀ e, e ∈ E ↔ (e ∈ M1 ∨ e ∈ M2) := by
  intro e
  constructor
  · intro he
    by_cases ht : ∃ f ∈ M1, share e f
    · obtain ⟨f, hf, hs⟩ := ht
      have hfe : e = f := h e he f (h1 f hf) hs
      subst hfe
      exact Or.inl hf
    · have he2 : e ∈ E2 := (hE2 e).2 ⟨he, fun f hf hs => ht ⟨f, hf, hs⟩⟩
      have hsub : ∀ x ∈ E2, x ∈ E := fun x hx => ((hE2 x).1 hx).1
      exact Or.inr ((max_eq (noComp_sub h hsub) hm2 e).1 he2)
  · rintro (he | he)
    · exact h1 e he
    · exact ((hE2 e).1 (hm2.1.1 e he)).1

/-- One run all at once and two stages agree, as sets of connections used. -/
theorem joint_eq_staged {E M M1 E2 M2 : List Edge} (h : NoComp E) (hm : Maximal E M)
    (h1 : ∀ e ∈ M1, e ∈ E)
    (hE2 : ∀ e, e ∈ E2 ↔ (e ∈ E ∧ ∀ f ∈ M1, ¬ share e f))
    (hm2 : Maximal E2 M2) :
    ∀ e, e ∈ M ↔ (e ∈ M1 ∨ e ∈ M2) := fun e =>
  (max_eq h hm e).symm.trans (staged_eq h h1 hE2 hm2 e)

instance (E M : List Edge) : Decidable (IsMatching E M) := by unfold IsMatching; infer_instance
instance (E M : List Edge) : Decidable (Maximal E M) := by unfold Maximal; infer_instance
instance (E : List Edge) : Decidable (NoComp E) := by unfold NoComp; infer_instance

/-- Case C: ray 0 is the middle's ray, rays 1 and 2 are the two partners at one place.
The middle ray has two possible connections. -/
def caseC : List Edge := [(0, 1), (0, 2)]

/-- With competition there are two different maximal matchings: whoever comes first wins. -/
theorem competition_two_outcomes :
    ¬ NoComp caseC ∧ Maximal caseC [(0, 1)] ∧ Maximal caseC [(0, 2)] ∧
      ([(0, 1)] : List Edge) ≠ [(0, 2)] := by
  decide

end FusionOrder
