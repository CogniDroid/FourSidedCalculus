/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Translation

/-!
Cut-elimination for MLL (Girard, 1987), needed for the backward half of section 4.2 of
Four-Sided Calculus: First Draft.

The proof is the usual one: a cut on A is pushed upward through the derivation that holds
A until A is made by its own rule, and then replaced by cuts on the parts of A. ⅋ can always
be taken apart first (it is invertible), so the only principal case to treat is ⊗ against ⅋.
-/

namespace FourSided
namespace MLL

/-- Cut-free derivability in one-sided MLL: the rules of `Deriv` without cut. -/
inductive CF {β : Type} : List (MLL β) → Prop where
  | exch {Γ Δ : List (MLL β)} : Γ.Perm Δ → CF Γ → CF Δ
  | ax (a : β) : CF [pos a, neg a]
  | tensorR {Γ Δ : List (MLL β)} {A B : MLL β} :
      CF (A :: Γ) → CF (B :: Δ) → CF (MLL.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (MLL β)} {A B : MLL β} :
      CF (A :: B :: Γ) → CF (MLL.par A B :: Γ)

/-! ## Two facts about lists taken up to order -/

theorem perm_cons_of_mem {γ : Type} {x : γ} {l : List γ} (h : x ∈ l) : ∃ l', l.Perm (x :: l') := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t, List.perm_middle⟩

/-- If Y :: Γ₀ and X :: Γ hold the same formulas and X ≠ Y, then X sits in Γ₀. -/
theorem perm_cons_cons_ne {γ : Type} {X Y : γ} {Γ Γ₀ : List γ}
    (h : (Y :: Γ₀).Perm (X :: Γ)) (hne : X ≠ Y) :
    ∃ Γ', Γ₀.Perm (X :: Γ') ∧ Γ.Perm (Y :: Γ') := by
  have hx : X ∈ Γ₀ := by
    have hm : X ∈ Y :: Γ₀ := h.mem_iff.mpr (by simp)
    rcases List.mem_cons.mp hm with h' | h'
    · exact absurd h' hne
    · exact h'
  obtain ⟨Γ', hΓ'⟩ := perm_cons_of_mem hx
  refine ⟨Γ', hΓ', ?_⟩
  have h2 : (X :: Γ).Perm (X :: Y :: Γ') :=
    h.symm.trans ((hΓ'.cons Y).trans (List.Perm.swap X Y Γ'))
  exact (List.perm_cons X).mp h2

/-- Prove that two lists hold the same formulas by counting each formula, using the
listed hypotheses of the same kind. -/
syntax "perm_count" (ppSpace colGt ident)* : tactic
macro_rules
  | `(tactic| perm_count $hs*) => do
    let mut tac ← `(tactic| (simp only [List.count_cons, List.count_append, List.count_nil, List.map_cons, List.map_nil, List.map_append] at *; omega))
    for h in hs.reverse do
      tac ← `(tactic| (have := List.perm_iff_count.mp $h x; $tac))
    `(tactic| (rw [List.perm_iff_count]; intro x; $tac))

variable {β : Type} [DecidableEq β]

/-! ## ⅋ can be taken apart -/

/-- If ⊢ Γ, A ⅋ B has a cut-free derivation, so has ⊢ Γ, A, B. -/
theorem CF.par_inv {Θ : List (MLL β)} (d : CF Θ) :
    ∀ {A B : MLL β} {Γ : List (MLL β)}, Θ.Perm (par A B :: Γ) → CF (A :: B :: Γ) := by
  induction d with
  | exch hp _ ih => intro A B Γ h; exact ih (hp.trans h)
  | ax a =>
    intro A B Γ h
    have hm : par A B ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
    simp at hm
  | @tensorR Γ1 Γ2 C D d1 d2 ih1 ih2 =>
    intro A B Γ h
    obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (by simp)
    have hm : par A B ∈ Γ1 ++ Γ2 := h1.mem_iff.mpr (by simp)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨Γ1', e1⟩ := perm_cons_of_mem hm
      have k := ih1 (A := A) (B := B) (Γ := C :: Γ1') (by perm_count e1)
      have k' : CF (C :: (A :: B :: Γ1')) := CF.exch (by perm_count) k
      exact CF.exch (by perm_count h1 h2 e1) (CF.tensorR k' d2)
    · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
      have k := ih2 (A := A) (B := B) (Γ := D :: Γ2') (by perm_count e2)
      have k' : CF (D :: (A :: B :: Γ2')) := CF.exch (by perm_count) k
      exact CF.exch (by perm_count h1 h2 e2) (CF.tensorR d1 k')
  | @parR Γ0 C D d ih =>
    intro A B Γ h
    by_cases heq : par C D = par A B
    · injection heq with hC hD
      subst hC; subst hD
      have e : Γ0.Perm Γ := (List.perm_cons _).mp h
      exact CF.exch ((e.cons _).cons _) d
    · obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (Ne.symm heq)
      have k := ih (A := A) (B := B) (Γ := C :: D :: Γ') (by perm_count h1)
      have k' : CF (C :: D :: (A :: B :: Γ')) := CF.exch (by perm_count) k
      exact CF.exch (by perm_count h2) (CF.parR k')

/-! ## Pushing a cut upward -/

/-- A cut on a formula X that is not a ⅋, pushed upward through the derivation that holds X.
`hax` and `htensor` treat the cases where X is made by an axiom or by ⊗. -/
theorem CF.commute {X : MLL β} {Δ : List (MLL β)} (hX : ∀ C D, X ≠ par C D)
    (hax : ∀ a Γ, [pos a, neg a].Perm (X :: Γ) → CF (Γ ++ Δ))
    (htensor : ∀ C D Γ1 Γ2, tensor C D = X → CF (C :: Γ1) → CF (D :: Γ2) → CF (Γ1 ++ Γ2 ++ Δ))
    {Θ : List (MLL β)} (d : CF Θ) : ∀ {Γ : List (MLL β)}, Θ.Perm (X :: Γ) → CF (Γ ++ Δ) := by
  induction d with
  | exch hp _ ih => intro Γ h; exact ih (hp.trans h)
  | ax a => intro Γ h; exact hax a Γ h
  | @tensorR Γ1 Γ2 C D d1 d2 ih1 ih2 =>
    intro Γ h
    by_cases heq : tensor C D = X
    · have e : (Γ1 ++ Γ2).Perm Γ := by rw [← heq] at h; exact (List.perm_cons _).mp h
      exact CF.exch (e.append_right Δ) (htensor C D Γ1 Γ2 heq d1 d2)
    · obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (Ne.symm heq)
      have hm : X ∈ Γ1 ++ Γ2 := h1.mem_iff.mpr (by simp)
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨Γ1', e1⟩ := perm_cons_of_mem hm
        have k : CF (C :: (Γ1' ++ Δ)) := ih1 (Γ := C :: Γ1') (by perm_count e1)
        exact CF.exch (by perm_count h1 h2 e1) (CF.tensorR k d2)
      · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
        have k : CF (D :: (Γ2' ++ Δ)) := ih2 (Γ := D :: Γ2') (by perm_count e2)
        exact CF.exch (by perm_count h1 h2 e2) (CF.tensorR d1 k)
  | @parR Γ0 C D d ih =>
    intro Γ h
    obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (fun e => hX C D e)
    have k : CF (C :: D :: (Γ' ++ Δ)) := ih (Γ := C :: D :: Γ') (by perm_count h1)
    exact CF.exch (by perm_count h2) (CF.parR k)

/-! ## The cut cases -/

/-- A cut on an atom. -/
theorem CF.cut_atom (a : β) {Γ Δ : List (MLL β)} (d1 : CF (pos a :: Γ)) (d2 : CF (neg a :: Δ)) :
    CF (Γ ++ Δ) := by
  refine CF.commute (X := pos a) (Δ := Δ) (fun C D h => by cases h) ?_ ?_ d1 (List.Perm.refl _)
  · intro b Γ' h
    have hm : pos a ∈ [pos b, neg b] := h.mem_iff.mpr (by simp)
    have hab : a = b := by simpa using hm
    subst hab
    have e : Γ'.Perm [neg a] := ((List.perm_cons _).mp h).symm
    exact CF.exch (e.symm.append_right Δ) d2
  · intro C D Γ1 Γ2 h; cases h

/-- A cut on A ⊗ B against its dual, given cuts on A and on B. -/
theorem CF.cut_tensor {B C : MLL β}
    (ihB : ∀ Γ Δ : List (MLL β), CF (B :: Γ) → CF (dual B :: Δ) → CF (Γ ++ Δ))
    (ihC : ∀ Γ Δ : List (MLL β), CF (C :: Γ) → CF (dual C :: Δ) → CF (Γ ++ Δ))
    {Γ Δ : List (MLL β)} (d1 : CF (tensor B C :: Γ)) (d2 : CF (par (dual B) (dual C) :: Δ)) :
    CF (Γ ++ Δ) := by
  have d2' : CF (dual B :: dual C :: Δ) := d2.par_inv (List.Perm.refl _)
  refine CF.commute (X := tensor B C) (Δ := Δ) (fun _ _ h => by cases h) ?_ ?_ d1 (List.Perm.refl _)
  · intro a Γ' h
    have hm : tensor B C ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
    simp at hm
  · intro C' D' Γ1 Γ2 heq e1 e2
    injection heq with hB hC
    subst hB; subst hC
    have k1 : CF (Γ1 ++ (dual D' :: Δ)) := ihB _ _ e1 d2'
    have k1' : CF (dual D' :: (Γ1 ++ Δ)) := CF.exch (by perm_count) k1
    have k2 : CF (Γ2 ++ (Γ1 ++ Δ)) := ihC _ _ e2 k1'
    exact CF.exch (by perm_count) k2

/-- A cut on A ⅋ B against its dual, given cuts on A and on B. -/
theorem CF.cut_par {B C : MLL β}
    (ihB : ∀ Γ Δ : List (MLL β), CF (B :: Γ) → CF (dual B :: Δ) → CF (Γ ++ Δ))
    (ihC : ∀ Γ Δ : List (MLL β), CF (C :: Γ) → CF (dual C :: Δ) → CF (Γ ++ Δ))
    {Γ Δ : List (MLL β)} (d1 : CF (par B C :: Γ)) (d2 : CF (tensor (dual B) (dual C) :: Δ)) :
    CF (Γ ++ Δ) := by
  have d1' : CF (B :: C :: Γ) := d1.par_inv (List.Perm.refl _)
  have r : CF (Δ ++ Γ) := by
    refine CF.commute (X := tensor (dual B) (dual C)) (Δ := Γ) (fun _ _ h => by cases h) ?_ ?_ d2
      (List.Perm.refl _)
    · intro a Γ' h
      have hm : tensor (dual B) (dual C) ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
      simp at hm
    · intro C' D' Δ1 Δ2 heq e1 e2
      injection heq with hB hC
      subst hB; subst hC
      have k1 : CF ((C :: Γ) ++ Δ1) := ihB _ _ d1' e1
      have k2 : CF ((Γ ++ Δ1) ++ Δ2) := ihC _ _ k1 e2
      exact CF.exch (by perm_count) k2
  exact CF.exch List.perm_append_comm r

/-- Cut is admissible: it adds nothing to cut-free MLL. -/
theorem CF.cut (A : MLL β) : ∀ Γ Δ : List (MLL β), CF (A :: Γ) → CF (dual A :: Δ) → CF (Γ ++ Δ) := by
  induction A with
  | pos a => intro Γ Δ d1 d2; exact CF.cut_atom a d1 d2
  | neg a => intro Γ Δ d1 d2; exact CF.exch List.perm_append_comm (CF.cut_atom a d2 d1)
  | tensor B C ihB ihC => intro Γ Δ d1 d2; exact CF.cut_tensor ihB ihC d1 d2
  | par B C ihB ihC => intro Γ Δ d1 d2; exact CF.cut_par ihB ihC d1 d2

/-- Cut-elimination for MLL: every derivation can be rewritten without cuts. -/
theorem Deriv.cutElim {Γ : List (MLL β)} (d : Deriv Γ) : CF Γ := by
  induction d with
  | exch h _ ih => exact CF.exch h ih
  | ax a => exact CF.ax a
  | tensorR _ _ ih₁ ih₂ => exact CF.tensorR ih₁ ih₂
  | parR _ ih => exact CF.parR ih
  | @cut Γ Δ A _ _ ih₁ ih₂ => exact CF.cut A Γ Δ ih₁ ih₂

omit [DecidableEq β] in
/-- A cut-free derivation is a derivation. -/
theorem CF.toDeriv {Γ : List (MLL β)} (d : CF Γ) : Deriv Γ := by
  induction d with
  | exch h _ ih => exact Deriv.exch h ih
  | ax a => exact Deriv.ax a
  | tensorR _ _ ih₁ ih₂ => exact Deriv.tensorR ih₁ ih₂
  | parR _ ih => exact Deriv.parR ih

theorem deriv_iff_cf {Γ : List (MLL β)} : Deriv Γ ↔ CF Γ := ⟨Deriv.cutElim, CF.toDeriv⟩

omit [DecidableEq β] in
/-- No cut-free derivation has an empty conclusion. -/
theorem CF.ne_nil {Γ : List (MLL β)} (d : CF Γ) : Γ ≠ [] := by
  induction d with
  | exch h _ ih => intro e; subst e; exact ih (List.Perm.nil_eq h.symm).symm
  | ax a => simp
  | tensorR _ _ _ _ => simp
  | parR _ _ => simp

/-- MLL does not derive the empty sequent. -/
theorem Deriv.not_empty : ¬ Deriv ([] : List (MLL β)) := fun d => d.cutElim.ne_nil rfl

end MLL

/-- Section 4.2, what follows: the four-sided calculus does not derive the empty sequent. -/
theorem Deriv.not_empty {α : Type} [DecidableEq α] : ¬ Deriv ([] : Seq α) := fun d =>
  MLL.Deriv.not_empty d.translate

end FourSided
