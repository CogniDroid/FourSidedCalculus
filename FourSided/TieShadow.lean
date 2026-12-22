/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.AtomTie
import FourSided.JoinedCopy

/-!
Four-Sided Calculus: First Draft, section 8.11 (the tie on atoms as a shadow).

The one-way tie ⊢ p@1, p@2 of `AtomTie.lean`, tested as a shadow cast from the outer half
onto the inner half:
* it carries over to every formula built from atoms with ⊗ and ⅋ (`tie_pos`, `cross_pos`):
  like a projection, it keeps the shape of what it is cast from;
* it does not carry over through ⊙ (`odot_fails`): the count of `JoinedCopy.lean`
  (atoms − 2·"and" connectives) is exactly 2 for every derivable sequent;
* it does not run back (`reverse_fails`): ⊢ ∼p@2, ∼p@1, which would say that p follows from
  p′, fails in a model where p is false and its twin true. Like a shadow, it does not
  commute with negation.

Plain Lean, no Mathlib.
-/

namespace FourSided

namespace AtomTie
variable {α : Type}

/-! ## The count is exactly 2 -/

theorem w_two {Γ : Seq α} (d : DerivA Γ) : Joined.w Γ = 2 := by
  induction d with
  | exch h _ ih => rw [← Joined.w_perm h]; exact ih
  | ax p i => simp [Joined.w, Joined.atoms, Joined.ands]
  | negI _ ih => simp only [Joined.w, Joined.atoms, Joined.ands] at ih ⊢; exact ih
  | negE _ ih => simp only [Joined.w, Joined.atoms, Joined.ands] at ih ⊢; exact ih
  | halfI _ ih => simp only [Joined.w, Joined.atoms, Joined.ands] at ih ⊢; exact ih
  | halfE _ ih => simp only [Joined.w, Joined.atoms, Joined.ands] at ih ⊢; exact ih
  | andR h _ _ ih1 ih2 =>
    simp [Joined.w, Joined.atoms, Joined.ands, h, Joined.w_append] at ih1 ih2 ⊢
    omega
  | orR h _ ih =>
    simp [Joined.w, Joined.atoms, Joined.ands, h] at ih ⊢
    omega
  | @cut Γ Δ A i _ _ ih1 ih2 =>
    have k1 := Joined.ands_opp A i
    have k2 := Joined.atoms_eq A
    simp [Joined.w, Joined.w_append] at ih1 ih2 ⊢
    omega
  | tie p => simp [Joined.w, Joined.atoms, Joined.ands]

/-! ## The shadow keeps ⊗ and ⅋ -/

/-- Built from atoms with ⊗ and ⅋ only. -/
def posF : Fm α → Bool
  | .atom _ => true
  | .neg _ => false
  | .half _ => false
  | .conn c A B => (c == 0 || c == 2) && posF A && posF B

/-- For such a formula, X on side 0 entails X on side 1. -/
theorem tie_pos (X : Fm α) (h : posF X = true) : DerivA [(X, (2 : Side)), (X, (1 : Side))] := by
  induction X with
  | atom p => exact DerivA.exch (List.Perm.swap _ _ []) (DerivA.tie p)
  | neg A _ => simp [posF] at h
  | half A _ => simp [posF] at h
  | conn c A B iha ihb =>
    have h' : ((c == 0 || c == 2) && posF A && posF B) = true := h
    have hB : posF B = true := ((Bool.and_eq_true _ _).mp h').2
    have h'' := ((Bool.and_eq_true _ _).mp h').1
    have hA : posF A = true := ((Bool.and_eq_true _ _).mp h'').2
    have hc0 : (c == 0 || c == 2) = true := ((Bool.and_eq_true _ _).mp h'').1
    rcases (Bool.or_eq_true _ _).mp hc0 with hc | hc
    · have hc' : c = 0 := eq_of_beq hc
      subst hc'
      have a := iha hA
      have b := ihb hB
      have a' : DerivA [(A, (1 : Side)), (A, (2 : Side))] := DerivA.exch (List.Perm.swap _ _ []) a
      have b' : DerivA [(B, (1 : Side)), (B, (2 : Side))] := DerivA.exch (List.Perm.swap _ _ []) b
      have t : DerivA ((.conn 0 A B, (1 : Side)) :: ([(A, (2 : Side))] ++ [(B, (2 : Side))])) :=
        DerivA.andR (by decide) a' b'
      have t' : DerivA [(A, (2 : Side)), (B, (2 : Side)), (.conn 0 A B, (1 : Side))] :=
        DerivA.exch (List.perm_append_comm (l₁ := [(.conn 0 A B, (1 : Side))])
          (l₂ := [(A, (2 : Side)), (B, (2 : Side))])) t
      exact DerivA.orR (by decide) t'
    · have hc' : c = 2 := eq_of_beq hc
      subst hc'
      have a := iha hA
      have b := ihb hB
      have t : DerivA ((.conn 2 A B, (2 : Side)) :: ([(A, (1 : Side))] ++ [(B, (1 : Side))])) :=
        DerivA.andR (by decide) a b
      have t' : DerivA [(A, (1 : Side)), (B, (1 : Side)), (.conn 2 A B, (2 : Side))] :=
        DerivA.exch (List.perm_append_comm (l₁ := [(.conn 2 A B, (2 : Side))])
          (l₂ := [(A, (1 : Side)), (B, (1 : Side))])) t
      have o : DerivA [(.conn 2 A B, (1 : Side)), (.conn 2 A B, (2 : Side))] :=
        DerivA.orR (by decide) t'
      exact DerivA.exch (List.Perm.swap _ _ []) o

/-- The crossing for such a formula: from ⊢ Γ, X on side 0 infer ⊢ Γ, X on side 1. -/
theorem cross_pos {X : Fm α} (h : posF X = true) {Γ : Seq α} (d : DerivA ((X, (0 : Side)) :: Γ)) :
    DerivA ((X, (1 : Side)) :: Γ) := by
  have t : DerivA [(X, (0 : Side) + 2), (X, (1 : Side))] := tie_pos X h
  have e : DerivA (Γ ++ [(X, (1 : Side))]) := DerivA.cut d t
  exact DerivA.exch (List.perm_append_comm (l₁ := Γ) (l₂ := [(X, (1 : Side))])) e

/-- Through ⊙ it fails: ⊢ (p ⊙ q)@2, (p ⊙ q)@1 has count 4, not 2. -/
theorem odot_fails (p q : α) :
    ¬ DerivA [((.conn 1 (.atom p) (.atom q) : Fm α), (2 : Side)),
      (.conn 1 (.atom p) (.atom q), (1 : Side))] := by
  intro d
  have h := w_two d
  have h12 : isAnd 1 2 = false := by decide
  have h11 : isAnd 1 1 = false := by decide
  simp [Joined.w, Joined.atoms, Joined.ands, h12, h11] at h

/-! ## The shadow does not run back -/

/-- Truth on the four sides: p on side 0, its twin p′ on side 1, their negations on 2 and 3;
a connective is "and" or "or" by its rule on the side where it stands. -/
def ev (v v' : α → Bool) : Fm α → Side → Bool
  | .atom p, i => if i = 0 then v p else if i = 1 then v' p else if i = 2 then !v p else !v' p
  | .neg A, i => ev v v' A (i + 2)
  | .half A, i => ev v v' A (i + 1)
  | .conn c A B, i => if isAnd c i then ev v v' A i && ev v v' B i else ev v v' A i || ev v v' B i

theorem fin4 (i : Side) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

theorem ev_opp (v v' : α → Bool) (A : Fm α) : ∀ i : Side, ev v v' A (i + 2) = !ev v v' A i := by
  induction A with
  | atom p =>
    intro i
    rcases fin4 i with rfl | rfl | rfl | rfl <;> simp [ev]
  | neg A ih =>
    intro i
    show ev v v' A (i + 2 + 2) = !ev v v' A (i + 2)
    exact ih (i + 2)
  | half A ih =>
    intro i
    show ev v v' A (i + 2 + 1) = !ev v v' A (i + 1)
    have e : i + 2 + 1 = i + 1 + 2 := by revert i; decide
    rw [e]
    exact ih (i + 1)
  | conn c A B iha ihb =>
    intro i
    simp only [ev]
    rw [isAnd_add_two, iha i, ihb i]
    cases isAnd c i <;> simp

/-- A sequent holds when one of its formulas is true. -/
def Holds (v v' : α → Bool) (Γ : Seq α) : Prop := ∃ x ∈ Γ, ev v v' x.1 x.2 = true

theorem holds_cons (v v' : α → Bool) (A : Fm α) (i : Side) (Γ : Seq α) :
    Holds v v' ((A, i) :: Γ) ↔ ev v v' A i = true ∨ Holds v v' Γ := by
  simp [Holds]

theorem holds_append (v v' : α → Bool) (Γ Δ : Seq α) :
    Holds v v' (Γ ++ Δ) ↔ Holds v v' Γ ∨ Holds v v' Δ := by
  simp only [Holds, List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, e⟩
    · exact Or.inl ⟨x, hx, e⟩
    · exact Or.inr ⟨x, hx, e⟩
  · rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · exact ⟨x, Or.inl hx, e⟩
    · exact ⟨x, Or.inr hx, e⟩

/-- Every derivable sequent holds, when each atom true outside has its twin true inside. -/
theorem sound (v v' : α → Bool) (hv : ∀ p, v p = true → v' p = true) {Γ : Seq α}
    (d : DerivA Γ) : Holds v v' Γ := by
  induction d with
  | exch h _ ih =>
    obtain ⟨x, hx, e⟩ := ih
    exact ⟨x, h.mem_iff.mp hx, e⟩
  | ax p i =>
    have e := ev_opp v v' (.atom p) i
    cases hc : ev v v' (.atom p) i
    · exact ⟨(.atom p, i + 2), by simp, by rw [e, hc]; rfl⟩
    · exact ⟨(.atom p, i), by simp, hc⟩
  | @negI Γ A i _ ih =>
    rw [holds_cons] at ih ⊢
    exact ih
  | @negE Γ A i _ ih =>
    rw [holds_cons] at ih ⊢
    exact ih
  | @halfI Γ A i _ ih =>
    rw [holds_cons] at ih ⊢
    exact ih
  | @halfE Γ A i _ ih =>
    rw [holds_cons] at ih ⊢
    exact ih
  | @andR Γ Δ c A B i h _ _ ih1 ih2 =>
    rw [holds_cons] at ih1 ih2 ⊢
    rw [holds_append]
    have e : ev v v' (.conn c A B) i = (ev v v' A i && ev v v' B i) := by simp [ev, h]
    rw [e]
    rcases ih1 with h1 | h1
    · rcases ih2 with h2 | h2
      · left; simp [h1, h2]
      · right; right; exact h2
    · right; left; exact h1
  | @orR Γ c A B i h _ ih =>
    rw [holds_cons, holds_cons] at ih
    rw [holds_cons]
    have e : ev v v' (.conn c A B) i = (ev v v' A i || ev v v' B i) := by simp [ev, h]
    rw [e]
    rcases ih with h1 | h1 | h1
    · left; simp [h1]
    · left; simp [h1]
    · right; exact h1
  | @cut Γ Δ A i _ _ ih1 ih2 =>
    rw [holds_cons] at ih1 ih2
    rw [holds_append]
    have e := ev_opp v v' A i
    rcases ih1 with h1 | h1
    · rcases ih2 with h2 | h2
      · rw [e, h1] at h2; simp at h2
      · right; exact h2
    · left; exact h1
  | tie p =>
    cases hp : v p
    · exact ⟨(.atom p, (2 : Side)), by simp, by simp [ev, hp]⟩
    · exact ⟨(.atom p, (1 : Side)), by simp, by simp [ev, hv p hp]⟩

/-- The tie does not run back: ⊢ ∼p@2, ∼p@1, that is "p follows from p′", is not
derivable. -/
theorem reverse_fails (p : α) :
    ¬ DerivA [((.neg (.atom p) : Fm α), (2 : Side)), (.neg (.atom p), (1 : Side))] := by
  intro d
  obtain ⟨x, hx, e⟩ := sound (fun _ => false) (fun _ => true) (by intro _ h; simp at h) d
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [ev] at e

end AtomTie

end FourSided
