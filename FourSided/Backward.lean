/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Definitions
import FourSided.MLLCut

/-!
Four-Sided Calculus: First Draft, section 4.2, backward, and what follows from it.

Take a derivation of the translation in MLL, rewrite it without cuts, and lift it rule by
rule: strip the signs h and ∼ from the front of the formula concerned, then a ⊗ rule
lifts to the "and" rule on that side, a ⅋ rule to the "or" rule, and an axiom to an axiom.
The lifted derivation uses no cut, so the four-sided calculus has cut-elimination.
-/

namespace FourSided

variable {α : Type} [DecidableEq α]

/-- Remove the signs ∼ and h at the front of a formula, moving it to the side where its
main part sits. -/
def strip : Fm α → Side → Fm α × Side
  | .atom p, i => (.atom p, i)
  | .neg A, i => strip A (i + 2)
  | .half A, i => strip A (i + 1)
  | .conn c A B, i => (.conn c A B, i)

omit [DecidableEq α] in
theorem tr_strip (F : Fm α) (i : Side) : tr (strip F i).1 (strip F i).2 = tr F i := by
  induction F generalizing i with
  | atom p => rfl
  | neg A ih => exact ih (i + 2)
  | half A ih => exact ih (i + 1)
  | conn c A B _ _ => rfl

omit [DecidableEq α] in
theorem strip_shape (F : Fm α) (i : Side) :
    (∃ p j, strip F i = (.atom p, j)) ∨ (∃ c A B j, strip F i = (.conn c A B, j)) := by
  induction F generalizing i with
  | atom p => exact Or.inl ⟨p, i, rfl⟩
  | neg A ih => exact ih (i + 2)
  | half A ih => exact ih (i + 1)
  | conn c A B _ _ => exact Or.inr ⟨c, A, B, i, rfl⟩

omit [DecidableEq α] in
/-- Putting the signs back: negation and the half-step, read upward. -/
theorem DerivCF.unstrip {E : Ext} (F : Fm α) (i : Side) {Δ : Seq α} :
    DerivCF E (strip F i :: Δ) → DerivCF E ((F, i) :: Δ) := by
  induction F generalizing i with
  | atom p => exact id
  | neg A ih => intro d; exact DerivCF.negI (ih (i + 2) d)
  | half A ih => intro d; exact DerivCF.halfI (ih (i + 1) d)
  | conn c A B _ _ => exact id

omit [DecidableEq α] in
/-- Find, in a sequent, the formula whose translation is `X`. -/
theorem pick {Γ : Seq α} {X : MLL (α × Bool)} {Θ : List (MLL (α × Bool))}
    (h : (trSeq Γ).Perm (X :: Θ)) :
    ∃ F i Γ', Γ.Perm ((F, i) :: Γ') ∧ tr F i = X ∧ (trSeq Γ').Perm Θ := by
  have hm : X ∈ trSeq Γ := h.mem_iff.mpr (by simp)
  obtain ⟨⟨F, i⟩, hmem, hx⟩ := List.mem_map.mp hm
  obtain ⟨Γ', e⟩ := MLL.perm_cons_of_mem hmem
  refine ⟨F, i, Γ', e, hx, ?_⟩
  have e2 : (trSeq Γ).Perm (tr F i :: trSeq Γ') := by
    have := e.map (fun x => tr x.1 x.2)
    simpa [trSeq] using this
  rw [hx] at e2
  exact (List.perm_cons X).mp (e2.symm.trans h)

/-- Split a sequent along a split of its translation. -/
theorem map_perm_append_split {γ δ : Type} [DecidableEq δ] (f : γ → δ) :
    ∀ (L : List γ) (l1 l2 : List δ), (L.map f).Perm (l1 ++ l2) →
      ∃ La Lb, L.Perm (La ++ Lb) ∧ (La.map f).Perm l1 ∧ (Lb.map f).Perm l2
  | [], l1, l2, h => ⟨[], [], List.Perm.refl _, by perm_count h, by perm_count h⟩
  | y :: L, l1, l2, h => by
    have hm : f y ∈ l1 ++ l2 := h.mem_iff.mp (by simp)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨l1', e1⟩ := MLL.perm_cons_of_mem hm
      have h' : (L.map f).Perm (l1' ++ l2) := by perm_count h e1
      obtain ⟨La, Lb, p, pa, pb⟩ := map_perm_append_split f L l1' l2 h'
      exact ⟨y :: La, Lb, p.cons y, by perm_count pa e1, pb⟩
    · obtain ⟨l2', e2⟩ := MLL.perm_cons_of_mem hm
      have h' : (L.map f).Perm (l1 ++ l2') := by perm_count h e2
      obtain ⟨La, Lb, p, pa, pb⟩ := map_perm_append_split f L l1 l2' h'
      exact ⟨La, y :: Lb, (p.cons y).trans List.perm_middle.symm, pa, by perm_count pb e2⟩

omit [DecidableEq α] in
/-- Where an atom can sit so that it translates to x and its partner to ∼x. -/
theorem trAtom_pair {p q : α} {j k : Side} {x : α × Bool}
    (h1 : trAtom p j = MLL.pos x) (h2 : trAtom q k = MLL.neg x) : q = p ∧ k = j + 2 := by
  have key : ∀ j k : Side, j.val < 2 → ¬ k.val < 2 →
      decide (j.val % 2 = 1) = decide (k.val % 2 = 1) → k = j + 2 := by decide
  unfold trAtom at h1 h2
  by_cases hj : j.val < 2 <;> by_cases hk : k.val < 2 <;>
    simp only [hj, hk, ↓reduceIte] at h1 h2
  all_goals first
    | (cases h1; done)
    | (cases h2; done)
    | (injection h1 with h1; injection h2 with h2; subst h1
       simp only [Prod.mk.injEq] at h2
       exact ⟨h2.1, key j k hj hk h2.2.symm⟩)

omit [DecidableEq α] in
theorem tr_conn_ne_pos (c : Conn) (A B : Fm α) (j : Side) (x : α × Bool) :
    tr (.conn c A B) j ≠ MLL.pos x := by
  simp only [tr]; split <;> intro h <;> cases h

omit [DecidableEq α] in
theorem tr_conn_ne_neg (c : Conn) (A B : Fm α) (j : Side) (x : α × Bool) :
    tr (.conn c A B) j ≠ MLL.neg x := by
  simp only [tr]; split <;> intro h <;> cases h

omit [DecidableEq α] in
theorem trAtom_ne_tensor (p : α) (j : Side) (A B : MLL (α × Bool)) :
    trAtom p j ≠ MLL.tensor A B := by
  unfold trAtom; split <;> intro h <;> cases h

omit [DecidableEq α] in
theorem trAtom_ne_par (p : α) (j : Side) (A B : MLL (α × Bool)) :
    trAtom p j ≠ MLL.par A B := by
  unfold trAtom; split <;> intro h <;> cases h

/-- The lift: a cut-free MLL derivation of a translation gives a cut-free derivation in
the four-sided calculus. -/
theorem lift {Θ : List (MLL (α × Bool))} (d : MLL.CF Θ) :
    ∀ {Γ : Seq α}, (trSeq Γ).Perm Θ → DerivCF Ext.base Γ := by
  induction d with
  | exch hp _ ih => intro Γ h; exact ih (h.trans hp.symm)
  | ax x =>
    intro Γ h
    obtain ⟨F, i, Γ', e, hF, h'⟩ := pick h
    obtain ⟨G, j, Γ'', e', hG, h''⟩ := pick h'
    have hnil : Γ'' = [] := by
      have := List.Perm.nil_eq h''.symm
      simpa [trSeq] using this.symm
    subst hnil
    have hF' := tr_strip F i
    have hG' := tr_strip G j
    rcases strip_shape F i with ⟨p, j1, hs⟩ | ⟨c, A, B, j1, hs⟩
    · rcases strip_shape G j with ⟨q, k1, ht⟩ | ⟨c', A', B', k1, ht⟩
      · rw [hs] at hF'; rw [ht] at hG'
        have h1 : trAtom p j1 = MLL.pos x := hF'.trans hF
        have h2 : trAtom q k1 = MLL.neg x := hG'.trans hG
        obtain ⟨rfl, rfl⟩ := trAtom_pair h1 h2
        have d0 : DerivCF Ext.base [(.atom q, j1), (.atom q, j1 + 2)] := DerivCF.ax q j1
        have d1 : DerivCF Ext.base ((F, i) :: [(.atom q, j1 + 2)]) := by
          apply DerivCF.unstrip; rw [hs]; exact d0
        have d2 : DerivCF Ext.base ((.atom q, j1 + 2) :: [(F, i)]) :=
          DerivCF.exch (List.Perm.swap _ _ []) d1
        have d3 : DerivCF Ext.base ((G, j) :: [(F, i)]) := by
          apply DerivCF.unstrip; rw [ht]; exact d2
        exact DerivCF.exch (by perm_count e e') d3
      · rw [ht] at hG'; exact absurd (hG'.trans hG) (tr_conn_ne_neg _ _ _ _ _)
    · rw [hs] at hF'; exact absurd (hF'.trans hF) (tr_conn_ne_pos _ _ _ _ _)
  | @tensorR Θ1 Θ2 A B d1 d2 ih1 ih2 =>
    intro Γ h
    obtain ⟨F, i, Γ', e, hF, h'⟩ := pick h
    obtain ⟨Γa, Γb, eab, ha, hb⟩ := map_perm_append_split (fun x : Fm α × Side => tr x.1 x.2) Γ' Θ1 Θ2 h'
    have hF' := tr_strip F i
    rcases strip_shape F i with ⟨p, j, hs⟩ | ⟨c, F1, F2, j, hs⟩
    · rw [hs, hF] at hF'; exact absurd hF' (trAtom_ne_tensor _ _ _ _)
    · rw [hs, hF] at hF'
      cases hc : isAnd c j
      · simp [tr, hc] at hF'
      · simp [tr, hc] at hF'
        obtain ⟨hA, hB⟩ := hF'
        have k1 : DerivCF Ext.base ((F1, j) :: Γa) :=
          ih1 (Γ := (F1, j) :: Γa) (by simp only [trSeq, List.map_cons]; rw [hA]; exact ha.cons A)
        have k2 : DerivCF Ext.base ((F2, j) :: Γb) :=
          ih2 (Γ := (F2, j) :: Γb) (by simp only [trSeq, List.map_cons]; rw [hB]; exact hb.cons B)
        have k3 : DerivCF Ext.base ((F, i) :: (Γa ++ Γb)) := by
          apply DerivCF.unstrip; rw [hs]; exact DerivCF.andR hc k1 k2
        exact DerivCF.exch (by perm_count e eab) k3
  | @parR Θ0 A B d ih =>
    intro Γ h
    obtain ⟨F, i, Γ', e, hF, h'⟩ := pick h
    have hF' := tr_strip F i
    rcases strip_shape F i with ⟨p, j, hs⟩ | ⟨c, F1, F2, j, hs⟩
    · rw [hs, hF] at hF'; exact absurd hF' (trAtom_ne_par _ _ _ _)
    · rw [hs, hF] at hF'
      cases hc : isAnd c j
      · simp [tr, hc] at hF'
        obtain ⟨hA, hB⟩ := hF'
        have k1 : DerivCF Ext.base ((F1, j) :: (F2, j) :: Γ') :=
          ih (Γ := (F1, j) :: (F2, j) :: Γ')
            (by simp only [trSeq, List.map_cons]; rw [hA, hB]; exact (h'.cons B).cons A)
        have k2 : DerivCF Ext.base ((F, i) :: Γ') := by
          apply DerivCF.unstrip; rw [hs]; exact DerivCF.orR hc k1
        exact DerivCF.exch e.symm k2
      · simp [tr, hc] at hF'

/-- Section 4.2, backward: if MLL derives the translation, the four-sided calculus derives
the sequent, without cut. -/
theorem of_translate {Γ : Seq α} (h : MLL.Deriv (trSeq Γ)) : DerivCF Ext.base Γ :=
  lift h.cutElim (List.Perm.refl _)

/-- Section 4.2: the translation is faithful. A sequent is derivable exactly when its
translation is derivable in MLL on twice the atoms. -/
theorem translation_faithful {Γ : Seq α} : Deriv Γ ↔ MLL.Deriv (trSeq Γ) :=
  ⟨Deriv.translate, fun h => DerivX.base_iff.mp (of_translate h).toX⟩

/-- Section 4.2, what follows: the four-sided calculus has cut-elimination. -/
theorem base_cutElim : Ext.base.CutElim α := fun _ d =>
  of_translate (DerivX.base_iff.mp d).translate

end FourSided
