/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Backward
import FourSided.MLLMix
import FourSided.OddMove

/-!
Four-Sided Calculus: First Draft, section 4.2 with Mix, and step 4 of section 8.4 by the
route the paper takes: with Mix, a balanced link is a Mix of ordinary axioms; the calculus
with Mix derives exactly what MLL with Mix derives on twice the atoms; and there a twin
replacement is only a renaming of atoms.
-/

namespace FourSided

variable {α : Type} [DecidableEq α]

/-! ## Section 4.2 with Mix -/

omit [DecidableEq α] in
/-- Forward: with Mix on both sides, every derivation translates. -/
theorem DerivX.translateMix {Γ : Seq α} (d : DerivX Ext.base.withMix Γ) : MLL.DerivM (trSeq Γ) := by
  induction d with
  | exch h _ ih => exact MLL.DerivM.exch (h.map _) ih
  | ax p i =>
    show MLL.DerivM [tr (.atom p) i, tr (.atom p) (i + 2)]
    rw [tr_add_two]; exact (MLL.Deriv.id _).toDerivM
  | negI _ ih => exact ih
  | negE _ ih => exact ih
  | halfI _ ih => exact ih
  | halfE _ ih => exact ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    show MLL.DerivM (tr (.conn c A B) i :: trSeq (Γ ++ Δ))
    rw [show tr (.conn c A B) i = MLL.tensor (tr A i) (tr B i) by simp [tr, h]]
    simp only [trSeq, List.map_append]
    exact MLL.DerivM.tensorR ih₁ ih₂
  | @orR Γ c A B i h _ ih =>
    show MLL.DerivM (tr (.conn c A B) i :: trSeq Γ)
    rw [show tr (.conn c A B) i = MLL.par (tr A i) (tr B i) by simp [tr, h]]
    exact MLL.DerivM.parR ih
  | @cut Γ Δ A i _ _ ih₁ ih₂ =>
    have h₂ : MLL.DerivM (MLL.dual (tr A i) :: trSeq Δ) := by rw [← tr_add_two]; exact ih₂
    show MLL.DerivM (trSeq (Γ ++ Δ))
    simp only [trSeq, List.map_append]
    exact MLL.DerivM.cut ih₁ h₂
  | link p hT => exact (show False from hT).elim
  | rule σ ρ hr _ _ => exact (show False from hr).elim
  | mix _ _ _ ih₁ ih₂ =>
    show MLL.DerivM (trSeq (_ ++ _))
    simp only [trSeq, List.map_append]
    exact MLL.DerivM.mix ih₁ ih₂

/-- Backward: a cut-free MLL derivation with Mix of a translation lifts, without cut. -/
theorem liftMix {Θ : List (MLL (α × Bool))} (d : MLL.CFM Θ) :
    ∀ {Γ : Seq α}, (trSeq Γ).Perm Θ → DerivCF Ext.base.withMix Γ := by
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
        have d0 : DerivCF Ext.base.withMix [(.atom q, j1), (.atom q, j1 + 2)] := DerivCF.ax q j1
        have d1 : DerivCF Ext.base.withMix ((F, i) :: [(.atom q, j1 + 2)]) := by
          apply DerivCF.unstrip; rw [hs]; exact d0
        have d2 : DerivCF Ext.base.withMix ((.atom q, j1 + 2) :: [(F, i)]) :=
          DerivCF.exch (List.Perm.swap _ _ []) d1
        have d3 : DerivCF Ext.base.withMix ((G, j) :: [(F, i)]) := by
          apply DerivCF.unstrip; rw [ht]; exact d2
        exact DerivCF.exch (by perm_count e e') d3
      · rw [ht] at hG'; exact absurd (hG'.trans hG) (tr_conn_ne_neg _ _ _ _ _)
    · rw [hs] at hF'; exact absurd (hF'.trans hF) (tr_conn_ne_pos _ _ _ _ _)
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
        have k1 : DerivCF Ext.base.withMix ((F1, j) :: Γa) :=
          ih1 (Γ := (F1, j) :: Γa) (by simp only [trSeq, List.map_cons]; rw [hA]; exact ha.cons A)
        have k2 : DerivCF Ext.base.withMix ((F2, j) :: Γb) :=
          ih2 (Γ := (F2, j) :: Γb) (by simp only [trSeq, List.map_cons]; rw [hB]; exact hb.cons B)
        have k3 : DerivCF Ext.base.withMix ((F, i) :: (Γa ++ Γb)) := by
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
        have k1 : DerivCF Ext.base.withMix ((F1, j) :: (F2, j) :: Γ') :=
          ih (Γ := (F1, j) :: (F2, j) :: Γ')
            (by simp only [trSeq, List.map_cons]; rw [hA, hB]; exact (h'.cons B).cons A)
        have k2 : DerivCF Ext.base.withMix ((F, i) :: Γ') := by
          apply DerivCF.unstrip; rw [hs]; exact DerivCF.orR hc k1
        exact DerivCF.exch e.symm k2
      · simp [tr, hc] at hF'
  | @mix Θ1 Θ2 d1 d2 ih1 ih2 =>
    intro Γ h
    obtain ⟨Γa, Γb, eab, ha, hb⟩ :=
      map_perm_append_split (fun x : Fm α × Side => tr x.1 x.2) Γ Θ1 Θ2 h
    exact DerivCF.exch eab.symm (DerivCF.mix rfl (ih1 ha) (ih2 hb))

/-- Section 4.2 with Mix: the translation stays faithful when Mix is added on both sides. -/
theorem translation_faithful_mix {Γ : Seq α} :
    DerivX Ext.base.withMix Γ ↔ MLL.DerivM (trSeq Γ) :=
  ⟨DerivX.translateMix, fun h => (liftMix h.cutElim (List.Perm.refl _)).toX⟩

/-- The calculus of section 3.2 with Mix has cut-elimination. -/
theorem baseMix_cutElim : Ext.base.withMix.CutElim α := fun _ d =>
  liftMix d.translateMix.cutElim (List.Perm.refl _)

/-! ## Step 4 of section 8.4, by the route through MLL with Mix -/

omit [DecidableEq α] in
/-- With Mix, a balanced link that is not empty is a Mix of ordinary axioms. -/
theorem balanced_link_mix (a : α) (T : LinkType) (hb : T.balanced = true) (hne : T ≠ []) :
    DerivX Ext.base.withMix (T.inst (.atom a)) := by
  have h := balanced_mix (E := Ext.base.withMix) rfl a a _ T (Nat.le_refl _) hb hne
  have e : T.map (pairAt a a) = T.inst (.atom a) := by
    simp only [LinkType.inst]; apply List.map_congr_left; intro i _; simp [pairAt]
  rw [e] at h; exact h

omit [DecidableEq α] in
/-- So, with Mix, a calculus that adds only balanced links, none empty, derives no more than
the calculus of section 3.2 with Mix. -/
theorem DerivX.toBaseMix {E : Ext} (hrule : ∀ R, ¬ E.rule R)
    (hlink : ∀ T, E.link T → T.balanced = true ∧ T ≠ []) {Γ : Seq α}
    (d : DerivX E.withMix Γ) : DerivX Ext.base.withMix Γ := by
  induction d with
  | exch h _ ih => exact DerivX.exch h ih
  | ax p i => exact DerivX.ax p i
  | negI _ ih => exact DerivX.negI ih
  | negE _ ih => exact DerivX.negE ih
  | halfI _ ih => exact DerivX.halfI ih
  | halfE _ ih => exact DerivX.halfE ih
  | andR h _ _ ih₁ ih₂ => exact DerivX.andR h ih₁ ih₂
  | orR h _ ih => exact DerivX.orR h ih
  | cut _ _ ih₁ ih₂ => exact DerivX.cut ih₁ ih₂
  | link p hT => exact balanced_link_mix p _ (hlink _ hT).1 (hlink _ hT).2
  | rule σ ρ hr _ _ => exact absurd hr (hrule _)
  | mix _ _ _ ih₁ ih₂ => exact DerivX.mix rfl ih₁ ih₂

/-- The renaming that a twin replacement becomes in the translation: p′ to r′. -/
def twinRen (p r : α) (x : α × Bool) : α × Bool := if x = (p, true) then (r, true) else x

/-- In the translation, a twin replacement renames p′ to r′ (section 8.1). -/
theorem tr_twinRepl (p r : α) (A : Fm α) :
    ∀ i : Side, tr (A.twinRepl p r i) i = MLL.rename (twinRen p r) (tr A i) := by
  induction A with
  | atom q =>
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    have v3 : ((3 : Side) : Nat) = 3 := rfl
    by_cases hq : q = p
    · subst hq
      rcases hi with rfl | rfl | rfl | rfl <;> simp [Fm.twinRepl, tr, trAtom, MLL.rename, twinRen, v3]
    · rcases hi with rfl | rfl | rfl | rfl <;> simp [Fm.twinRepl, tr, trAtom, MLL.rename, twinRen, hq, v3]
  | neg A ih => intro i; exact ih (i + 2)
  | half A ih => intro i; exact ih (i + 1)
  | conn c A B ihA ihB =>
    intro i
    simp only [Fm.twinRepl, tr, ihA, ihB]
    cases isAnd c i <;> rfl

theorem trSeq_twinRepl (p r : α) (Γ : Seq α) :
    trSeq (Γ.twinRepl p r) = (trSeq Γ).map (MLL.rename (twinRen p r)) := by
  simp only [trSeq, Seq.twinRepl, List.map_map]
  apply List.map_congr_left
  intro x _
  exact tr_twinRepl p r x.1 x.2

/-- Step 4 of section 8.4, the paper's route: a calculus that adds only balanced links, none
empty, does not link the halves. With Mix it derives what the calculus of section 3.2
derives with Mix; that is what MLL with Mix derives on twice the atoms; and there a twin
replacement only renames p′ to r′, which turns derivations into derivations. -/
theorem no_linking_balanced_links {E : Ext} (hrule : ∀ R, ¬ E.rule R)
    (hlink : ∀ T, E.link T → T.balanced = true ∧ T ≠ []) : ¬ E.LinksHalves α := by
  rintro ⟨Γ, p, r, -, hd, hnd⟩
  have h1 : MLL.DerivM (trSeq Γ) := (DerivX.toBaseMix hrule hlink hd).translateMix
  have h2 : MLL.DerivM (trSeq (Γ.twinRepl p r)) := by
    rw [trSeq_twinRepl]; exact h1.rename _
  have h3 : DerivX Ext.base.withMix (Γ.twinRepl p r) := translation_faithful_mix.mpr h2
  exact hnd (h3.mono ⟨fun _ h => (show False from h).elim, fun _ h => (show False from h).elim,
    fun _ => rfl⟩)

end FourSided
