/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.MLLCut

/-!
Cut-elimination for MLL with Mix, as section 4.2 of Four-Sided Calculus: First Draft
uses it ("the way back then uses cut-elimination for MLL with Mix"), and renaming of atoms.
The proof is the one of `MLLCut`, with a case for Mix added to each step: a cut moves past
a Mix as past any other rule.
-/

namespace FourSided
namespace MLL

/-- Derivability in one-sided MLL with Mix, with cut. -/
inductive DerivM {β : Type} : List (MLL β) → Prop where
  | exch {Γ Δ : List (MLL β)} : Γ.Perm Δ → DerivM Γ → DerivM Δ
  | ax (a : β) : DerivM [pos a, neg a]
  | tensorR {Γ Δ : List (MLL β)} {A B : MLL β} :
      DerivM (A :: Γ) → DerivM (B :: Δ) → DerivM (MLL.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (MLL β)} {A B : MLL β} :
      DerivM (A :: B :: Γ) → DerivM (MLL.par A B :: Γ)
  | mix {Γ Δ : List (MLL β)} : DerivM Γ → DerivM Δ → DerivM (Γ ++ Δ)
  | cut {Γ Δ : List (MLL β)} {A : MLL β} :
      DerivM (A :: Γ) → DerivM (dual A :: Δ) → DerivM (Γ ++ Δ)

/-- Cut-free derivability in MLL with Mix. -/
inductive CFM {β : Type} : List (MLL β) → Prop where
  | exch {Γ Δ : List (MLL β)} : Γ.Perm Δ → CFM Γ → CFM Δ
  | ax (a : β) : CFM [pos a, neg a]
  | tensorR {Γ Δ : List (MLL β)} {A B : MLL β} :
      CFM (A :: Γ) → CFM (B :: Δ) → CFM (MLL.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (MLL β)} {A B : MLL β} :
      CFM (A :: B :: Γ) → CFM (MLL.par A B :: Γ)
  | mix {Γ Δ : List (MLL β)} : CFM Γ → CFM Δ → CFM (Γ ++ Δ)

variable {β : Type} [DecidableEq β]

theorem CFM.par_inv {Θ : List (MLL β)} (d : CFM Θ) :
    ∀ {A B : MLL β} {Γ : List (MLL β)}, Θ.Perm (par A B :: Γ) → CFM (A :: B :: Γ) := by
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
      have k' : CFM (C :: (A :: B :: Γ1')) := CFM.exch (by perm_count) k
      exact CFM.exch (by perm_count h1 h2 e1) (CFM.tensorR k' d2)
    · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
      have k := ih2 (A := A) (B := B) (Γ := D :: Γ2') (by perm_count e2)
      have k' : CFM (D :: (A :: B :: Γ2')) := CFM.exch (by perm_count) k
      exact CFM.exch (by perm_count h1 h2 e2) (CFM.tensorR d1 k')
  | @parR Γ0 C D d ih =>
    intro A B Γ h
    by_cases heq : par C D = par A B
    · injection heq with hC hD
      subst hC; subst hD
      have e : Γ0.Perm Γ := (List.perm_cons _).mp h
      exact CFM.exch ((e.cons _).cons _) d
    · obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (Ne.symm heq)
      have k := ih (A := A) (B := B) (Γ := C :: D :: Γ') (by perm_count h1)
      have k' : CFM (C :: D :: (A :: B :: Γ')) := CFM.exch (by perm_count) k
      exact CFM.exch (by perm_count h2) (CFM.parR k')
  | @mix Γ1 Γ2 d1 d2 ih1 ih2 =>
    intro A B Γ h
    have hm : par A B ∈ Γ1 ++ Γ2 := h.mem_iff.mpr (by simp)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨Γ1', e1⟩ := perm_cons_of_mem hm
      exact CFM.exch (by perm_count h e1) (CFM.mix (ih1 (A := A) (B := B) e1) d2)
    · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
      exact CFM.exch (by perm_count h e2) (CFM.mix d1 (ih2 (A := A) (B := B) e2))

theorem CFM.commute {X : MLL β} {Δ : List (MLL β)} (hX : ∀ C D, X ≠ par C D)
    (hax : ∀ a Γ, [pos a, neg a].Perm (X :: Γ) → CFM (Γ ++ Δ))
    (htensor : ∀ C D Γ1 Γ2, tensor C D = X → CFM (C :: Γ1) → CFM (D :: Γ2) → CFM (Γ1 ++ Γ2 ++ Δ))
    {Θ : List (MLL β)} (d : CFM Θ) : ∀ {Γ : List (MLL β)}, Θ.Perm (X :: Γ) → CFM (Γ ++ Δ) := by
  induction d with
  | exch hp _ ih => intro Γ h; exact ih (hp.trans h)
  | ax a => intro Γ h; exact hax a Γ h
  | @tensorR Γ1 Γ2 C D d1 d2 ih1 ih2 =>
    intro Γ h
    by_cases heq : tensor C D = X
    · have e : (Γ1 ++ Γ2).Perm Γ := by rw [← heq] at h; exact (List.perm_cons _).mp h
      exact CFM.exch (e.append_right Δ) (htensor C D Γ1 Γ2 heq d1 d2)
    · obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (Ne.symm heq)
      have hm : X ∈ Γ1 ++ Γ2 := h1.mem_iff.mpr (by simp)
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨Γ1', e1⟩ := perm_cons_of_mem hm
        have k : CFM (C :: (Γ1' ++ Δ)) := ih1 (Γ := C :: Γ1') (by perm_count e1)
        exact CFM.exch (by perm_count h1 h2 e1) (CFM.tensorR k d2)
      · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
        have k : CFM (D :: (Γ2' ++ Δ)) := ih2 (Γ := D :: Γ2') (by perm_count e2)
        exact CFM.exch (by perm_count h1 h2 e2) (CFM.tensorR d1 k)
  | @parR Γ0 C D d ih =>
    intro Γ h
    obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (fun e => hX C D e)
    have k : CFM (C :: D :: (Γ' ++ Δ)) := ih (Γ := C :: D :: Γ') (by perm_count h1)
    exact CFM.exch (by perm_count h2) (CFM.parR k)
  | @mix Γ1 Γ2 d1 d2 ih1 ih2 =>
    intro Γ h
    have hm : X ∈ Γ1 ++ Γ2 := h.mem_iff.mpr (by simp)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨Γ1', e1⟩ := perm_cons_of_mem hm
      exact CFM.exch (by perm_count h e1) (CFM.mix (ih1 (Γ := Γ1') e1) d2)
    · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
      exact CFM.exch (by perm_count h e2) (CFM.mix d1 (ih2 (Γ := Γ2') e2))

theorem CFM.cut_atom (a : β) {Γ Δ : List (MLL β)} (d1 : CFM (pos a :: Γ)) (d2 : CFM (neg a :: Δ)) :
    CFM (Γ ++ Δ) := by
  refine CFM.commute (X := pos a) (Δ := Δ) (fun C D h => by cases h) ?_ ?_ d1 (List.Perm.refl _)
  · intro b Γ' h
    have hm : pos a ∈ [pos b, neg b] := h.mem_iff.mpr (by simp)
    have hab : a = b := by simpa using hm
    subst hab
    have e : Γ'.Perm [neg a] := ((List.perm_cons _).mp h).symm
    exact CFM.exch (e.symm.append_right Δ) d2
  · intro C D Γ1 Γ2 h; cases h

theorem CFM.cut_tensor {B C : MLL β}
    (ihB : ∀ Γ Δ : List (MLL β), CFM (B :: Γ) → CFM (dual B :: Δ) → CFM (Γ ++ Δ))
    (ihC : ∀ Γ Δ : List (MLL β), CFM (C :: Γ) → CFM (dual C :: Δ) → CFM (Γ ++ Δ))
    {Γ Δ : List (MLL β)} (d1 : CFM (tensor B C :: Γ)) (d2 : CFM (par (dual B) (dual C) :: Δ)) :
    CFM (Γ ++ Δ) := by
  have d2' : CFM (dual B :: dual C :: Δ) := d2.par_inv (List.Perm.refl _)
  refine CFM.commute (X := tensor B C) (Δ := Δ) (fun _ _ h => by cases h) ?_ ?_ d1 (List.Perm.refl _)
  · intro a Γ' h
    have hm : tensor B C ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
    simp at hm
  · intro C' D' Γ1 Γ2 heq e1 e2
    injection heq with hB hC
    subst hB; subst hC
    have k1 : CFM (Γ1 ++ (dual D' :: Δ)) := ihB _ _ e1 d2'
    have k1' : CFM (dual D' :: (Γ1 ++ Δ)) := CFM.exch (by perm_count) k1
    have k2 : CFM (Γ2 ++ (Γ1 ++ Δ)) := ihC _ _ e2 k1'
    exact CFM.exch (by perm_count) k2

theorem CFM.cut_par {B C : MLL β}
    (ihB : ∀ Γ Δ : List (MLL β), CFM (B :: Γ) → CFM (dual B :: Δ) → CFM (Γ ++ Δ))
    (ihC : ∀ Γ Δ : List (MLL β), CFM (C :: Γ) → CFM (dual C :: Δ) → CFM (Γ ++ Δ))
    {Γ Δ : List (MLL β)} (d1 : CFM (par B C :: Γ)) (d2 : CFM (tensor (dual B) (dual C) :: Δ)) :
    CFM (Γ ++ Δ) := by
  have d1' : CFM (B :: C :: Γ) := d1.par_inv (List.Perm.refl _)
  have r : CFM (Δ ++ Γ) := by
    refine CFM.commute (X := tensor (dual B) (dual C)) (Δ := Γ) (fun _ _ h => by cases h) ?_ ?_ d2
      (List.Perm.refl _)
    · intro a Γ' h
      have hm : tensor (dual B) (dual C) ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
      simp at hm
    · intro C' D' Δ1 Δ2 heq e1 e2
      injection heq with hB hC
      subst hB; subst hC
      have k1 : CFM ((C :: Γ) ++ Δ1) := ihB _ _ d1' e1
      have k2 : CFM ((Γ ++ Δ1) ++ Δ2) := ihC _ _ k1 e2
      exact CFM.exch (by perm_count) k2
  exact CFM.exch List.perm_append_comm r

theorem CFM.cut (A : MLL β) : ∀ Γ Δ : List (MLL β), CFM (A :: Γ) → CFM (dual A :: Δ) → CFM (Γ ++ Δ) := by
  induction A with
  | pos a => intro Γ Δ d1 d2; exact CFM.cut_atom a d1 d2
  | neg a => intro Γ Δ d1 d2; exact CFM.exch List.perm_append_comm (CFM.cut_atom a d2 d1)
  | tensor B C ihB ihC => intro Γ Δ d1 d2; exact CFM.cut_tensor ihB ihC d1 d2
  | par B C ihB ihC => intro Γ Δ d1 d2; exact CFM.cut_par ihB ihC d1 d2

/-- Cut-elimination for MLL with Mix. -/
theorem DerivM.cutElim {Γ : List (MLL β)} (d : DerivM Γ) : CFM Γ := by
  induction d with
  | exch h _ ih => exact CFM.exch h ih
  | ax a => exact CFM.ax a
  | tensorR _ _ ih₁ ih₂ => exact CFM.tensorR ih₁ ih₂
  | parR _ ih => exact CFM.parR ih
  | mix _ _ ih₁ ih₂ => exact CFM.mix ih₁ ih₂
  | @cut Γ Δ A _ _ ih₁ ih₂ => exact CFM.cut A Γ Δ ih₁ ih₂

omit [DecidableEq β] in
theorem CFM.toDerivM {Γ : List (MLL β)} (d : CFM Γ) : DerivM Γ := by
  induction d with
  | exch h _ ih => exact DerivM.exch h ih
  | ax a => exact DerivM.ax a
  | tensorR _ _ ih₁ ih₂ => exact DerivM.tensorR ih₁ ih₂
  | parR _ ih => exact DerivM.parR ih
  | mix _ _ ih₁ ih₂ => exact DerivM.mix ih₁ ih₂

omit [DecidableEq β] in
/-- Every MLL derivation is an MLL derivation with Mix. -/
theorem Deriv.toDerivM {Γ : List (MLL β)} (d : Deriv Γ) : DerivM Γ := by
  induction d with
  | exch h _ ih => exact DerivM.exch h ih
  | ax a => exact DerivM.ax a
  | tensorR _ _ ih₁ ih₂ => exact DerivM.tensorR ih₁ ih₂
  | parR _ ih => exact DerivM.parR ih
  | cut _ _ ih₁ ih₂ => exact DerivM.cut ih₁ ih₂

/-! ## Renaming atoms -/

/-- Rename the atoms of a formula. -/
def rename {γ : Type} (f : β → γ) : MLL β → MLL γ
  | pos a => pos (f a)
  | neg a => neg (f a)
  | tensor A B => tensor (rename f A) (rename f B)
  | par A B => par (rename f A) (rename f B)

omit [DecidableEq β] in
theorem rename_dual {γ : Type} (f : β → γ) (A : MLL β) : rename f (dual A) = dual (rename f A) := by
  induction A <;> simp [rename, dual, *]

omit [DecidableEq β] in
/-- Renaming atoms, even two into one, turns derivations into derivations. -/
theorem DerivM.rename {γ : Type} (f : β → γ) {Γ : List (MLL β)} (d : DerivM Γ) :
    DerivM (Γ.map (MLL.rename f)) := by
  induction d with
  | exch h _ ih => exact DerivM.exch (h.map _) ih
  | ax a => exact DerivM.ax (f a)
  | tensorR _ _ ih₁ ih₂ => simpa [MLL.rename] using DerivM.tensorR ih₁ ih₂
  | parR _ ih => exact DerivM.parR ih
  | mix _ _ ih₁ ih₂ => simpa using DerivM.mix ih₁ ih₂
  | @cut Γ Δ A _ _ ih₁ ih₂ =>
    have h₂ : DerivM (dual (MLL.rename f A) :: Δ.map (MLL.rename f)) := by
      rw [← rename_dual]; exact ih₂
    simpa using DerivM.cut ih₁ h₂

end MLL
end FourSided
