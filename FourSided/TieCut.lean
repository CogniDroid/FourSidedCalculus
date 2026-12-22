/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Definitions
import FourSided.MLLCut
import FourSided.Backward

/-!
Four-Sided Calculus: First Draft, section 8.11 (cut-elimination for the tie on atoms).

The calculus of section 3.2 with the link ⊢ p@1, p@2 for every atom p has cut-elimination.
The proof follows section 4.2: translate into MLL on twice the atoms, where the link becomes
the axiom ⊢ ∼p, p′; eliminate cuts there; lift the cut-free derivation back.

In MLL the extra axioms ⊢ ∼a, b (one for each pair a R b) keep cut-elimination as long as R
is transitive: a cut between two of them gives a third. Here R pairs an outer atom with its
inner twin and never chains, so it is transitive for free.

Plain Lean, no Mathlib.
-/

namespace FourSided

/-- The tie on atoms as an extension of the calculus: the link of type {1, 2}, nothing else. -/
def Ext.tie : Ext := ⟨fun T => T = [1, 2], fun _ => False, false⟩

namespace MLL

/-- MLL with cut and with an axiom ⊢ ∼a, b for every pair a R b. -/
inductive DerivH {β : Type} (R : β → β → Prop) : List (MLL β) → Prop where
  | exch {Γ Δ : List (MLL β)} : Γ.Perm Δ → DerivH R Γ → DerivH R Δ
  | ax (a : β) : DerivH R [pos a, neg a]
  | tensorR {Γ Δ : List (MLL β)} {A B : MLL β} :
      DerivH R (A :: Γ) → DerivH R (B :: Δ) → DerivH R (MLL.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (MLL β)} {A B : MLL β} :
      DerivH R (A :: B :: Γ) → DerivH R (MLL.par A B :: Γ)
  | cut {Γ Δ : List (MLL β)} {A : MLL β} :
      DerivH R (A :: Γ) → DerivH R (dual A :: Δ) → DerivH R (Γ ++ Δ)
  | hyp (a b : β) : R a b → DerivH R [neg a, pos b]

/-- The same without cut. -/
inductive CFH {β : Type} (R : β → β → Prop) : List (MLL β) → Prop where
  | exch {Γ Δ : List (MLL β)} : Γ.Perm Δ → CFH R Γ → CFH R Δ
  | ax (a : β) : CFH R [pos a, neg a]
  | tensorR {Γ Δ : List (MLL β)} {A B : MLL β} :
      CFH R (A :: Γ) → CFH R (B :: Δ) → CFH R (MLL.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (MLL β)} {A B : MLL β} :
      CFH R (A :: B :: Γ) → CFH R (MLL.par A B :: Γ)
  | hyp (a b : β) : R a b → CFH R [neg a, pos b]

variable {β : Type} {R : β → β → Prop}

theorem DerivH.ofDeriv {Γ : List (MLL β)} (d : Deriv Γ) : DerivH R Γ := by
  induction d with
  | exch h _ ih => exact DerivH.exch h ih
  | ax a => exact DerivH.ax a
  | tensorR _ _ ih₁ ih₂ => exact DerivH.tensorR ih₁ ih₂
  | parR _ ih => exact DerivH.parR ih
  | cut _ _ ih₁ ih₂ => exact DerivH.cut ih₁ ih₂

variable [DecidableEq β]

theorem CFH.par_inv {Θ : List (MLL β)} (d : CFH R Θ) :
    ∀ {A B : MLL β} {Γ : List (MLL β)}, Θ.Perm (par A B :: Γ) → CFH R (A :: B :: Γ) := by
  induction d with
  | exch hp _ ih => intro A B Γ h; exact ih (hp.trans h)
  | ax a =>
    intro A B Γ h
    have hm : par A B ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
    simp at hm
  | hyp a b _ =>
    intro A B Γ h
    have hm : par A B ∈ [neg a, pos b] := h.mem_iff.mpr (by simp)
    simp at hm
  | @tensorR Γ1 Γ2 C D d1 d2 ih1 ih2 =>
    intro A B Γ h
    obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (by simp)
    have hm : par A B ∈ Γ1 ++ Γ2 := h1.mem_iff.mpr (by simp)
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨Γ1', e1⟩ := perm_cons_of_mem hm
      have k := ih1 (A := A) (B := B) (Γ := C :: Γ1') (by perm_count e1)
      have k' : CFH R (C :: (A :: B :: Γ1')) := CFH.exch (by perm_count) k
      exact CFH.exch (by perm_count h1 h2 e1) (CFH.tensorR k' d2)
    · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
      have k := ih2 (A := A) (B := B) (Γ := D :: Γ2') (by perm_count e2)
      have k' : CFH R (D :: (A :: B :: Γ2')) := CFH.exch (by perm_count) k
      exact CFH.exch (by perm_count h1 h2 e2) (CFH.tensorR d1 k')
  | @parR Γ0 C D d ih =>
    intro A B Γ h
    by_cases heq : par C D = par A B
    · injection heq with hC hD
      subst hC; subst hD
      have e : Γ0.Perm Γ := (List.perm_cons _).mp h
      exact CFH.exch ((e.cons _).cons _) d
    · obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (Ne.symm heq)
      have k := ih (A := A) (B := B) (Γ := C :: D :: Γ') (by perm_count h1)
      have k' : CFH R (C :: D :: (A :: B :: Γ')) := CFH.exch (by perm_count) k
      exact CFH.exch (by perm_count h2) (CFH.parR k')

theorem CFH.commute {X : MLL β} {Δ : List (MLL β)} (hX : ∀ C D, X ≠ par C D)
    (hax : ∀ a Γ, [pos a, neg a].Perm (X :: Γ) → CFH R (Γ ++ Δ))
    (hhyp : ∀ a b Γ, R a b → [neg a, pos b].Perm (X :: Γ) → CFH R (Γ ++ Δ))
    (htensor : ∀ C D Γ1 Γ2, tensor C D = X → CFH R (C :: Γ1) → CFH R (D :: Γ2) →
      CFH R (Γ1 ++ Γ2 ++ Δ))
    {Θ : List (MLL β)} (d : CFH R Θ) : ∀ {Γ : List (MLL β)}, Θ.Perm (X :: Γ) → CFH R (Γ ++ Δ) := by
  induction d with
  | exch hp _ ih => intro Γ h; exact ih (hp.trans h)
  | ax a => intro Γ h; exact hax a Γ h
  | hyp a b hr => intro Γ h; exact hhyp a b Γ hr h
  | @tensorR Γ1 Γ2 C D d1 d2 ih1 ih2 =>
    intro Γ h
    by_cases heq : tensor C D = X
    · have e : (Γ1 ++ Γ2).Perm Γ := by rw [← heq] at h; exact (List.perm_cons _).mp h
      exact CFH.exch (e.append_right Δ) (htensor C D Γ1 Γ2 heq d1 d2)
    · obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (Ne.symm heq)
      have hm : X ∈ Γ1 ++ Γ2 := h1.mem_iff.mpr (by simp)
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨Γ1', e1⟩ := perm_cons_of_mem hm
        have k : CFH R (C :: (Γ1' ++ Δ)) := ih1 (Γ := C :: Γ1') (by perm_count e1)
        exact CFH.exch (by perm_count h1 h2 e1) (CFH.tensorR k d2)
      · obtain ⟨Γ2', e2⟩ := perm_cons_of_mem hm
        have k : CFH R (D :: (Γ2' ++ Δ)) := ih2 (Γ := D :: Γ2') (by perm_count e2)
        exact CFH.exch (by perm_count h1 h2 e2) (CFH.tensorR d1 k)
  | @parR Γ0 C D d ih =>
    intro Γ h
    obtain ⟨Γ', h1, h2⟩ := perm_cons_cons_ne h (fun e => hX C D e)
    have k : CFH R (C :: D :: (Γ' ++ Δ)) := ih (Γ := C :: D :: Γ') (by perm_count h1)
    exact CFH.exch (by perm_count h2) (CFH.parR k)

/-- A cut on an atom. Two extra axioms meet only through a chain, which `hR` closes. -/
theorem CFH.cut_atom (hR : ∀ c a e, R c a → R a e → R c e) (a : β) {Γ Δ : List (MLL β)}
    (d1 : CFH R (pos a :: Γ)) (d2 : CFH R (neg a :: Δ)) : CFH R (Γ ++ Δ) := by
  refine CFH.commute (X := pos a) (Δ := Δ) (fun C D h => by cases h) ?_ ?_ ?_ d1
    (List.Perm.refl _)
  · intro b Γ' h
    have hm : pos a ∈ [pos b, neg b] := h.mem_iff.mpr (by simp)
    have hab : a = b := by simpa using hm
    subst hab
    have e : Γ'.Perm [neg a] := ((List.perm_cons _).mp h).symm
    exact CFH.exch (e.symm.append_right Δ) d2
  · intro c b Γ' hr h
    have hm : pos a ∈ [neg c, pos b] := h.mem_iff.mpr (by simp)
    have hab : a = b := by simpa using hm
    subst hab
    have h' : [pos a, neg c].Perm (pos a :: Γ') := (List.Perm.swap (pos a) (neg c) []).symm.trans h
    have e : Γ'.Perm [neg c] := ((List.perm_cons _).mp h').symm
    have r : CFH R (Δ ++ [neg c]) := by
      refine CFH.commute (X := neg a) (Δ := [neg c]) (fun C D h => by cases h) ?_ ?_ ?_ d2
        (List.Perm.refl _)
      · intro f Δ' h2
        have hm2 : neg a ∈ [pos f, neg f] := h2.mem_iff.mpr (by simp)
        have hf : a = f := by simpa using hm2
        subst hf
        have h2' : [neg a, pos a].Perm (neg a :: Δ') :=
          (List.Perm.swap (neg a) (pos a) []).symm.trans h2
        have e2 : Δ'.Perm [pos a] := ((List.perm_cons _).mp h2').symm
        exact CFH.exch (by perm_count e2) (CFH.hyp c a hr)
      · intro f g Δ' hr2 h2
        have hm2 : neg a ∈ [neg f, pos g] := h2.mem_iff.mpr (by simp)
        have hf : a = f := by simpa using hm2
        subst hf
        have e2 : Δ'.Perm [pos g] := ((List.perm_cons _).mp h2).symm
        exact CFH.exch (by perm_count e2) (CFH.hyp c g (hR c a g hr hr2))
      · intro C D Δ1 Δ2 h; cases h
    exact CFH.exch (e.symm.append_right Δ) (CFH.exch List.perm_append_comm r)
  · intro C D Γ1 Γ2 h; cases h

theorem CFH.cut_tensor {B C : MLL β}
    (ihB : ∀ Γ Δ : List (MLL β), CFH R (B :: Γ) → CFH R (dual B :: Δ) → CFH R (Γ ++ Δ))
    (ihC : ∀ Γ Δ : List (MLL β), CFH R (C :: Γ) → CFH R (dual C :: Δ) → CFH R (Γ ++ Δ))
    {Γ Δ : List (MLL β)} (d1 : CFH R (tensor B C :: Γ)) (d2 : CFH R (par (dual B) (dual C) :: Δ)) :
    CFH R (Γ ++ Δ) := by
  have d2' : CFH R (dual B :: dual C :: Δ) := d2.par_inv (List.Perm.refl _)
  refine CFH.commute (X := tensor B C) (Δ := Δ) (fun _ _ h => by cases h) ?_ ?_ ?_ d1
    (List.Perm.refl _)
  · intro a Γ' h
    have hm : tensor B C ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
    simp at hm
  · intro a b Γ' _ h
    have hm : tensor B C ∈ [neg a, pos b] := h.mem_iff.mpr (by simp)
    simp at hm
  · intro C' D' Γ1 Γ2 heq e1 e2
    injection heq with hB hC
    subst hB; subst hC
    have k1 : CFH R (Γ1 ++ (dual D' :: Δ)) := ihB _ _ e1 d2'
    have k1' : CFH R (dual D' :: (Γ1 ++ Δ)) := CFH.exch (by perm_count) k1
    have k2 : CFH R (Γ2 ++ (Γ1 ++ Δ)) := ihC _ _ e2 k1'
    exact CFH.exch (by perm_count) k2

theorem CFH.cut_par {B C : MLL β}
    (ihB : ∀ Γ Δ : List (MLL β), CFH R (B :: Γ) → CFH R (dual B :: Δ) → CFH R (Γ ++ Δ))
    (ihC : ∀ Γ Δ : List (MLL β), CFH R (C :: Γ) → CFH R (dual C :: Δ) → CFH R (Γ ++ Δ))
    {Γ Δ : List (MLL β)} (d1 : CFH R (par B C :: Γ)) (d2 : CFH R (tensor (dual B) (dual C) :: Δ)) :
    CFH R (Γ ++ Δ) := by
  have d1' : CFH R (B :: C :: Γ) := d1.par_inv (List.Perm.refl _)
  have r : CFH R (Δ ++ Γ) := by
    refine CFH.commute (X := tensor (dual B) (dual C)) (Δ := Γ) (fun _ _ h => by cases h) ?_ ?_ ?_
      d2 (List.Perm.refl _)
    · intro a Γ' h
      have hm : tensor (dual B) (dual C) ∈ [pos a, neg a] := h.mem_iff.mpr (by simp)
      simp at hm
    · intro a b Γ' _ h
      have hm : tensor (dual B) (dual C) ∈ [neg a, pos b] := h.mem_iff.mpr (by simp)
      simp at hm
    · intro C' D' Δ1 Δ2 heq e1 e2
      injection heq with hB hC
      subst hB; subst hC
      have k1 : CFH R ((C :: Γ) ++ Δ1) := ihB _ _ d1' e1
      have k2 : CFH R ((Γ ++ Δ1) ++ Δ2) := ihC _ _ k1 e2
      exact CFH.exch (by perm_count) k2
  exact CFH.exch List.perm_append_comm r

theorem CFH.cut (hR : ∀ c a e, R c a → R a e → R c e) (A : MLL β) :
    ∀ Γ Δ : List (MLL β), CFH R (A :: Γ) → CFH R (dual A :: Δ) → CFH R (Γ ++ Δ) := by
  induction A with
  | pos a => intro Γ Δ d1 d2; exact CFH.cut_atom hR a d1 d2
  | neg a => intro Γ Δ d1 d2; exact CFH.exch List.perm_append_comm (CFH.cut_atom hR a d2 d1)
  | tensor B C ihB ihC => intro Γ Δ d1 d2; exact CFH.cut_tensor ihB ihC d1 d2
  | par B C ihB ihC => intro Γ Δ d1 d2; exact CFH.cut_par ihB ihC d1 d2

/-- Cut-elimination for MLL with the extra axioms, when R is transitive. -/
theorem DerivH.cutElim (hR : ∀ c a e, R c a → R a e → R c e) {Γ : List (MLL β)}
    (d : DerivH R Γ) : CFH R Γ := by
  induction d with
  | exch h _ ih => exact CFH.exch h ih
  | ax a => exact CFH.ax a
  | tensorR _ _ ih₁ ih₂ => exact CFH.tensorR ih₁ ih₂
  | parR _ ih => exact CFH.parR ih
  | @cut Γ Δ A _ _ ih₁ ih₂ => exact CFH.cut hR A Γ Δ ih₁ ih₂
  | hyp a b h => exact CFH.hyp a b h

end MLL

variable {α : Type} [DecidableEq α]

/-- The pairs of the tie: an outer atom p with its inner twin p′. -/
def Rtie : α × Bool → α × Bool → Prop := fun a b => a.2 = false ∧ b = (a.1, true)

omit [DecidableEq α] in
theorem Rtie_trans : ∀ c a e : α × Bool, Rtie c a → Rtie a e → Rtie c e := by
  intro c a e h1 h2
  rcases h1 with ⟨_, rfl⟩
  obtain ⟨h21, _⟩ := h2
  simp at h21

omit [DecidableEq α] in
/-- Forward: every derivation with the tie translates into MLL with the axioms ⊢ ∼p, p′. -/
theorem tie_translate {Γ : Seq α} (d : DerivX Ext.tie Γ) : MLL.DerivH Rtie (trSeq Γ) := by
  induction d with
  | exch h _ ih => exact MLL.DerivH.exch (h.map _) ih
  | ax p i =>
    show MLL.DerivH Rtie [tr (.atom p) i, tr (.atom p) (i + 2)]
    rw [tr_add_two]
    exact MLL.DerivH.ofDeriv (MLL.Deriv.id _)
  | negI _ ih => exact ih
  | negE _ ih => exact ih
  | halfI _ ih => exact ih
  | halfE _ ih => exact ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    show MLL.DerivH Rtie (tr (.conn c A B) i :: trSeq (Γ ++ Δ))
    rw [show tr (.conn c A B) i = MLL.tensor (tr A i) (tr B i) by simp [tr, h]]
    simp only [trSeq, List.map_append]
    exact MLL.DerivH.tensorR ih₁ ih₂
  | @orR Γ c A B i h _ ih =>
    show MLL.DerivH Rtie (tr (.conn c A B) i :: trSeq Γ)
    rw [show tr (.conn c A B) i = MLL.par (tr A i) (tr B i) by simp [tr, h]]
    exact MLL.DerivH.parR ih
  | @cut Γ Δ A i _ _ ih₁ ih₂ =>
    show MLL.DerivH Rtie (trSeq (Γ ++ Δ))
    have h₂ : MLL.DerivH Rtie (MLL.dual (tr A i) :: trSeq Δ) := by
      rw [← tr_add_two]; exact ih₂
    simp only [trSeq, List.map_append]
    exact MLL.DerivH.cut ih₁ h₂
  | @link T p hT =>
    have hT' : T = [1, 2] := hT
    subst hT'
    show MLL.DerivH Rtie [trAtom p 1, trAtom p 2]
    have e1 : trAtom p (1 : Side) = MLL.pos (p, true) := rfl
    have e2 : trAtom p (2 : Side) = MLL.neg (p, false) := rfl
    rw [e1, e2]
    exact MLL.DerivH.exch (List.Perm.swap _ _ []) (MLL.DerivH.hyp (p, false) (p, true) ⟨rfl, rfl⟩)
  | rule σ ρ hr _ _ => exact (hr : False).elim
  | mix h _ _ _ _ => exact absurd h (by decide)

omit [DecidableEq α] in
theorem trAtom_neg_false {p q : α} {j : Side} (h : trAtom q j = MLL.neg (p, false)) :
    q = p ∧ j = 2 := by
  have key : ∀ j : Side, ¬ j.val < 2 → decide (j.val % 2 = 1) = false → j = 2 := by decide
  unfold trAtom at h
  split at h
  · cases h
  · rename_i hj
    injection h with h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1, key j hj h.2⟩

omit [DecidableEq α] in
theorem trAtom_pos_true {p q : α} {j : Side} (h : trAtom q j = MLL.pos (p, true)) :
    q = p ∧ j = 1 := by
  have key : ∀ j : Side, j.val < 2 → decide (j.val % 2 = 1) = true → j = 1 := by decide
  unfold trAtom at h
  split at h
  · rename_i hj
    injection h with h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1, key j hj h.2⟩
  · cases h

/-- The lift: a cut-free derivation in MLL with the axioms ⊢ ∼p, p′ gives a cut-free
derivation in the four-sided calculus with the tie. -/
theorem tie_lift {Θ : List (MLL (α × Bool))} (d : MLL.CFH Rtie Θ) :
    ∀ {Γ : Seq α}, (trSeq Γ).Perm Θ → DerivCF Ext.tie Γ := by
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
        have d0 : DerivCF Ext.tie [(.atom q, j1), (.atom q, j1 + 2)] := DerivCF.ax q j1
        have d1 : DerivCF Ext.tie ((F, i) :: [(.atom q, j1 + 2)]) := by
          apply DerivCF.unstrip; rw [hs]; exact d0
        have d2 : DerivCF Ext.tie ((.atom q, j1 + 2) :: [(F, i)]) :=
          DerivCF.exch (List.Perm.swap _ _ []) d1
        have d3 : DerivCF Ext.tie ((G, j) :: [(F, i)]) := by
          apply DerivCF.unstrip; rw [ht]; exact d2
        exact DerivCF.exch (by perm_count e e') d3
      · rw [ht] at hG'; exact absurd (hG'.trans hG) (tr_conn_ne_neg _ _ _ _ _)
    · rw [hs] at hF'; exact absurd (hF'.trans hF) (tr_conn_ne_pos _ _ _ _ _)
  | hyp a b hr =>
    intro Γ h
    obtain ⟨p0, f0⟩ := a
    rcases hr with ⟨hf, rfl⟩
    have hf' : f0 = false := hf
    subst hf'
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
        have h1 : trAtom p j1 = MLL.neg (p0, false) := hF'.trans hF
        have h2 : trAtom q k1 = MLL.pos (p0, true) := hG'.trans hG
        obtain ⟨rfl, rfl⟩ := trAtom_neg_false h1
        obtain ⟨rfl, rfl⟩ := trAtom_pos_true h2
        have d0 : DerivCF Ext.tie [((.atom q : Fm α), (1 : Side)), (.atom q, (2 : Side))] :=
          DerivCF.link (T := [1, 2]) q rfl
        have d0' : DerivCF Ext.tie [((.atom q : Fm α), (2 : Side)), (.atom q, (1 : Side))] :=
          DerivCF.exch (List.Perm.swap _ _ []) d0
        have d1 : DerivCF Ext.tie ((F, i) :: [((.atom q : Fm α), (1 : Side))]) := by
          apply DerivCF.unstrip; rw [hs]; exact d0'
        have d2 : DerivCF Ext.tie (((.atom q : Fm α), (1 : Side)) :: [(F, i)]) :=
          DerivCF.exch (List.Perm.swap _ _ []) d1
        have d3 : DerivCF Ext.tie ((G, j) :: [(F, i)]) := by
          apply DerivCF.unstrip; rw [ht]; exact d2
        exact DerivCF.exch (by perm_count e e') d3
      · rw [ht] at hG'; exact absurd (hG'.trans hG) (tr_conn_ne_pos _ _ _ _ _)
    · rw [hs] at hF'; exact absurd (hF'.trans hF) (tr_conn_ne_neg _ _ _ _ _)
  | @tensorR Θ1 Θ2 A B d1 d2 ih1 ih2 =>
    intro Γ h
    obtain ⟨F, i, Γ', e, hF, h'⟩ := pick h
    obtain ⟨Γa, Γb, eab, ha, hb⟩ :=
      map_perm_append_split (fun x : Fm α × Side => tr x.1 x.2) Γ' Θ1 Θ2 h'
    have hF' := tr_strip F i
    rcases strip_shape F i with ⟨p, j, hs⟩ | ⟨c, F1, F2, j, hs⟩
    · rw [hs, hF] at hF'; exact absurd hF' (trAtom_ne_tensor _ _ _ _)
    · rw [hs, hF] at hF'
      cases hc : isAnd c j
      · simp [tr, hc] at hF'
      · simp [tr, hc] at hF'
        obtain ⟨hA, hB⟩ := hF'
        have k1 : DerivCF Ext.tie ((F1, j) :: Γa) :=
          ih1 (Γ := (F1, j) :: Γa) (by simp only [trSeq, List.map_cons]; rw [hA]; exact ha.cons A)
        have k2 : DerivCF Ext.tie ((F2, j) :: Γb) :=
          ih2 (Γ := (F2, j) :: Γb) (by simp only [trSeq, List.map_cons]; rw [hB]; exact hb.cons B)
        have k3 : DerivCF Ext.tie ((F, i) :: (Γa ++ Γb)) := by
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
        have k1 : DerivCF Ext.tie ((F1, j) :: (F2, j) :: Γ') :=
          ih (Γ := (F1, j) :: (F2, j) :: Γ')
            (by simp only [trSeq, List.map_cons]; rw [hA, hB]; exact (h'.cons B).cons A)
        have k2 : DerivCF Ext.tie ((F, i) :: Γ') := by
          apply DerivCF.unstrip; rw [hs]; exact DerivCF.orR hc k1
        exact DerivCF.exch e.symm k2
      · simp [tr, hc] at hF'

/-- The four-sided calculus with the tie ⊢ p@1, p@2 on atoms has cut-elimination. -/
theorem tie_cutElim : Ext.tie.CutElim α := fun _ d =>
  tie_lift (MLL.DerivH.cutElim Rtie_trans (tie_translate d)) (List.Perm.refl _)

end FourSided
