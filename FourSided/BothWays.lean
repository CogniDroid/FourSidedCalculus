/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.TieCut
import FourSided.TieShadow

/-!
Four-Sided Calculus: First Draft, section 8.11 (shadows falling both ways).

Each atom carries a direction. An atom p with `dir p = true` casts its shadow from the outer
half onto the inner one, by the link ⊢ p@1, p@2 (p entails p′). An atom q with
`dir q = false` casts it the other way, by the link ⊢ q@0, q@3 (q′ entails q). No atom does
both, so no atom gets a synonym. Checked here:
* cut-elimination (`cutElim`): in MLL the links become axioms ⊢ ∼p, p′ and ⊢ ∼q′, q, which
  never chain;
* nothing new on sides 0 and 2 (`conservative`);
* both links pass the sharp test (`sharp_fwd`, `sharp_back`);
* each runs one way only (`fwd_one_way`, `back_one_way`).

Plain Lean, no Mathlib.
-/

namespace FourSided

namespace BothWays
variable {α : Type}

/-- The calculus of section 3.2 with a link for every atom, in the atom's direction. -/
inductive DerivB (dir : α → Bool) : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → DerivB dir Γ → DerivB dir Δ
  | ax (p : α) (i : Side) : DerivB dir [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivB dir ((A, i + 2) :: Γ) → DerivB dir ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivB dir ((.neg A, i) :: Γ) → DerivB dir ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivB dir ((A, i + 1) :: Γ) → DerivB dir ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivB dir ((.half A, i) :: Γ) → DerivB dir ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → DerivB dir ((A, i) :: Γ) → DerivB dir ((B, i) :: Δ) →
      DerivB dir ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → DerivB dir ((A, i) :: (B, i) :: Γ) →
      DerivB dir ((.conn c A B, i) :: Γ)
  | cut {Γ Δ : Seq α} {A : Fm α} {i : Side} :
      DerivB dir ((A, i) :: Γ) → DerivB dir ((A, i + 2) :: Δ) → DerivB dir (Γ ++ Δ)
  | tie (p : α) : dir p = true → DerivB dir [(.atom p, (1 : Side)), (.atom p, (2 : Side))]
  | eit (q : α) : dir q = false → DerivB dir [(.atom q, (0 : Side)), (.atom q, (3 : Side))]

/-- The same without cut. -/
inductive DerivBCF (dir : α → Bool) : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → DerivBCF dir Γ → DerivBCF dir Δ
  | ax (p : α) (i : Side) : DerivBCF dir [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivBCF dir ((A, i + 2) :: Γ) → DerivBCF dir ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivBCF dir ((.neg A, i) :: Γ) → DerivBCF dir ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivBCF dir ((A, i + 1) :: Γ) → DerivBCF dir ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivBCF dir ((.half A, i) :: Γ) → DerivBCF dir ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → DerivBCF dir ((A, i) :: Γ) → DerivBCF dir ((B, i) :: Δ) →
      DerivBCF dir ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → DerivBCF dir ((A, i) :: (B, i) :: Γ) →
      DerivBCF dir ((.conn c A B, i) :: Γ)
  | tie (p : α) : dir p = true → DerivBCF dir [(.atom p, (1 : Side)), (.atom p, (2 : Side))]
  | eit (q : α) : dir q = false → DerivBCF dir [(.atom q, (0 : Side)), (.atom q, (3 : Side))]

/-- In MLL: an outer atom entails its twin, or a twin entails its outer atom, by direction. -/
def RB (dir : α → Bool) : α × Bool → α × Bool → Prop := fun a b =>
  (a.2 = false ∧ b = (a.1, true) ∧ dir a.1 = true) ∨
  (a.2 = true ∧ b = (a.1, false) ∧ dir a.1 = false)

/-- The axioms never chain. -/
theorem RB_trans (dir : α → Bool) : ∀ c a e : α × Bool, RB dir c a → RB dir a e → RB dir c e := by
  intro c a e h1 h2
  rcases h1 with ⟨_, rfl, h13⟩ | ⟨_, rfl, h13⟩ <;>
    rcases h2 with ⟨h21, _, h23⟩ | ⟨h21, _, h23⟩ <;> simp_all

/-! ## Cut-elimination -/

theorem translate {dir : α → Bool} {Γ : Seq α} (d : DerivB dir Γ) :
    MLL.DerivH (RB dir) (trSeq Γ) := by
  induction d with
  | exch h _ ih => exact MLL.DerivH.exch (h.map _) ih
  | ax p i =>
    show MLL.DerivH (RB dir) [tr (.atom p) i, tr (.atom p) (i + 2)]
    rw [tr_add_two]
    exact MLL.DerivH.ofDeriv (MLL.Deriv.id _)
  | negI _ ih => exact ih
  | negE _ ih => exact ih
  | halfI _ ih => exact ih
  | halfE _ ih => exact ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    show MLL.DerivH (RB dir) (tr (.conn c A B) i :: trSeq (Γ ++ Δ))
    rw [show tr (.conn c A B) i = MLL.tensor (tr A i) (tr B i) by simp [tr, h]]
    simp only [trSeq, List.map_append]
    exact MLL.DerivH.tensorR ih₁ ih₂
  | @orR Γ c A B i h _ ih =>
    show MLL.DerivH (RB dir) (tr (.conn c A B) i :: trSeq Γ)
    rw [show tr (.conn c A B) i = MLL.par (tr A i) (tr B i) by simp [tr, h]]
    exact MLL.DerivH.parR ih
  | @cut Γ Δ A i _ _ ih₁ ih₂ =>
    show MLL.DerivH (RB dir) (trSeq (Γ ++ Δ))
    have h₂ : MLL.DerivH (RB dir) (MLL.dual (tr A i) :: trSeq Δ) := by
      rw [← tr_add_two]; exact ih₂
    simp only [trSeq, List.map_append]
    exact MLL.DerivH.cut ih₁ h₂
  | tie p hp =>
    show MLL.DerivH (RB dir) [trAtom p 1, trAtom p 2]
    have e1 : trAtom p (1 : Side) = MLL.pos (p, true) := rfl
    have e2 : trAtom p (2 : Side) = MLL.neg (p, false) := rfl
    rw [e1, e2]
    exact MLL.DerivH.exch (List.Perm.swap _ _ [])
      (MLL.DerivH.hyp (p, false) (p, true) (Or.inl ⟨rfl, rfl, hp⟩))
  | eit q hq =>
    show MLL.DerivH (RB dir) [trAtom q 0, trAtom q 3]
    have e1 : trAtom q (0 : Side) = MLL.pos (q, false) := rfl
    have e2 : trAtom q (3 : Side) = MLL.neg (q, true) := rfl
    rw [e1, e2]
    exact MLL.DerivH.exch (List.Perm.swap _ _ [])
      (MLL.DerivH.hyp (q, true) (q, false) (Or.inr ⟨rfl, rfl, hq⟩))

theorem trAtom_neg_true {p q : α} {j : Side} (h : trAtom q j = MLL.neg (p, true)) :
    q = p ∧ j = 3 := by
  have key : ∀ j : Side, ¬ j.val < 2 → decide (j.val % 2 = 1) = true → j = 3 := by decide
  unfold trAtom at h
  split at h
  · cases h
  · rename_i hj
    injection h with h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1, key j hj h.2⟩

theorem trAtom_pos_false {p q : α} {j : Side} (h : trAtom q j = MLL.pos (p, false)) :
    q = p ∧ j = 0 := by
  have key : ∀ j : Side, j.val < 2 → decide (j.val % 2 = 1) = false → j = 0 := by decide
  unfold trAtom at h
  split at h
  · rename_i hj
    injection h with h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1, key j hj h.2⟩
  · cases h

theorem unstripB {dir : α → Bool} (F : Fm α) (i : Side) {Δ : Seq α} :
    DerivBCF dir (strip F i :: Δ) → DerivBCF dir ((F, i) :: Δ) := by
  induction F generalizing i with
  | atom p => exact id
  | neg A ih => intro d; exact DerivBCF.negI (ih (i + 2) d)
  | half A ih => intro d; exact DerivBCF.halfI (ih (i + 1) d)
  | conn c A B _ _ => exact id

variable [DecidableEq α]

theorem lift {dir : α → Bool} {Θ : List (MLL (α × Bool))} (d : MLL.CFH (RB dir) Θ) :
    ∀ {Γ : Seq α}, (trSeq Γ).Perm Θ → DerivBCF dir Γ := by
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
        have d0 : DerivBCF dir [(.atom q, j1), (.atom q, j1 + 2)] := DerivBCF.ax q j1
        have d1 : DerivBCF dir ((F, i) :: [(.atom q, j1 + 2)]) := by
          apply unstripB; rw [hs]; exact d0
        have d2 : DerivBCF dir ((.atom q, j1 + 2) :: [(F, i)]) :=
          DerivBCF.exch (List.Perm.swap _ _ []) d1
        have d3 : DerivBCF dir ((G, j) :: [(F, i)]) := by
          apply unstripB; rw [ht]; exact d2
        exact DerivBCF.exch (by perm_count e e') d3
      · rw [ht] at hG'; exact absurd (hG'.trans hG) (tr_conn_ne_neg _ _ _ _ _)
    · rw [hs] at hF'; exact absurd (hF'.trans hF) (tr_conn_ne_pos _ _ _ _ _)
  | hyp a b hr =>
    intro Γ h
    obtain ⟨p0, f0⟩ := a
    rcases hr with ⟨hf, rfl, hd⟩ | ⟨hf, rfl, hd⟩
    · have hf' : f0 = false := hf
      subst hf'
      have hd' : dir p0 = true := hd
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
          have d0 : DerivBCF dir [((.atom q : Fm α), (1 : Side)), (.atom q, (2 : Side))] :=
            DerivBCF.tie q hd'
          have d0' : DerivBCF dir [((.atom q : Fm α), (2 : Side)), (.atom q, (1 : Side))] :=
            DerivBCF.exch (List.Perm.swap _ _ []) d0
          have d1 : DerivBCF dir ((F, i) :: [((.atom q : Fm α), (1 : Side))]) := by
            apply unstripB; rw [hs]; exact d0'
          have d2 : DerivBCF dir (((.atom q : Fm α), (1 : Side)) :: [(F, i)]) :=
            DerivBCF.exch (List.Perm.swap _ _ []) d1
          have d3 : DerivBCF dir ((G, j) :: [(F, i)]) := by
            apply unstripB; rw [ht]; exact d2
          exact DerivBCF.exch (by perm_count e e') d3
        · rw [ht] at hG'; exact absurd (hG'.trans hG) (tr_conn_ne_pos _ _ _ _ _)
      · rw [hs] at hF'; exact absurd (hF'.trans hF) (tr_conn_ne_neg _ _ _ _ _)
    · have hf' : f0 = true := hf
      subst hf'
      have hd' : dir p0 = false := hd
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
          have h1 : trAtom p j1 = MLL.neg (p0, true) := hF'.trans hF
          have h2 : trAtom q k1 = MLL.pos (p0, false) := hG'.trans hG
          obtain ⟨rfl, rfl⟩ := trAtom_neg_true h1
          obtain ⟨rfl, rfl⟩ := trAtom_pos_false h2
          have d0 : DerivBCF dir [((.atom q : Fm α), (0 : Side)), (.atom q, (3 : Side))] :=
            DerivBCF.eit q hd'
          have d0' : DerivBCF dir [((.atom q : Fm α), (3 : Side)), (.atom q, (0 : Side))] :=
            DerivBCF.exch (List.Perm.swap _ _ []) d0
          have d1 : DerivBCF dir ((F, i) :: [((.atom q : Fm α), (0 : Side))]) := by
            apply unstripB; rw [hs]; exact d0'
          have d2 : DerivBCF dir (((.atom q : Fm α), (0 : Side)) :: [(F, i)]) :=
            DerivBCF.exch (List.Perm.swap _ _ []) d1
          have d3 : DerivBCF dir ((G, j) :: [(F, i)]) := by
            apply unstripB; rw [ht]; exact d2
          exact DerivBCF.exch (by perm_count e e') d3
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
        have k1 : DerivBCF dir ((F1, j) :: Γa) :=
          ih1 (Γ := (F1, j) :: Γa) (by simp only [trSeq, List.map_cons]; rw [hA]; exact ha.cons A)
        have k2 : DerivBCF dir ((F2, j) :: Γb) :=
          ih2 (Γ := (F2, j) :: Γb) (by simp only [trSeq, List.map_cons]; rw [hB]; exact hb.cons B)
        have k3 : DerivBCF dir ((F, i) :: (Γa ++ Γb)) := by
          apply unstripB; rw [hs]; exact DerivBCF.andR hc k1 k2
        exact DerivBCF.exch (by perm_count e eab) k3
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
        have k1 : DerivBCF dir ((F1, j) :: (F2, j) :: Γ') :=
          ih (Γ := (F1, j) :: (F2, j) :: Γ')
            (by simp only [trSeq, List.map_cons]; rw [hA, hB]; exact (h'.cons B).cons A)
        have k2 : DerivBCF dir ((F, i) :: Γ') := by
          apply unstripB; rw [hs]; exact DerivBCF.orR hc k1
        exact DerivBCF.exch e.symm k2
      · simp [tr, hc] at hF'

/-- Cut-elimination with shadows both ways. -/
theorem cutElim {dir : α → Bool} {Γ : Seq α} (d : DerivB dir Γ) : DerivBCF dir Γ :=
  lift (MLL.DerivH.cutElim (RB_trans dir) (translate d)) (List.Perm.refl _)

/-! ## Nothing new on sides 0 and 2 -/

open AtomTie in
omit [DecidableEq α] in
theorem toBaseB {dir : α → Bool} {Γ : Seq α} (d : DerivB dir Γ) : Deriv (T Γ) := by
  induction d with
  | exch h _ ih => exact Deriv.exch (T_perm h) ih
  | ax p i =>
    show Deriv [(tau (.atom p) (odd i), i), (tau (.atom p) (odd (i + 2)), i + 2)]
    rw [odd_add_two]
    exact Deriv.identity _ i
  | @negI Γ A i _ ih =>
    have ih' : Deriv ((tau A (odd (i + 2)), i + 2) :: T Γ) := ih
    rw [odd_add_two] at ih'
    show Deriv ((.neg (tau A (odd i)), i) :: T Γ)
    exact Deriv.negI ih'
  | @negE Γ A i _ ih =>
    have ih' : Deriv ((.neg (tau A (odd i)), i) :: T Γ) := ih
    show Deriv ((tau A (odd (i + 2)), i + 2) :: T Γ)
    rw [odd_add_two]
    exact Deriv.negE ih'
  | @halfI Γ A i _ ih =>
    have ih' : Deriv ((tau A (odd (i + 1)), i + 1) :: T Γ) := ih
    rw [odd_add_one] at ih'
    show Deriv ((.half (tau A (!odd i)), i) :: T Γ)
    exact Deriv.halfI ih'
  | @halfE Γ A i _ ih =>
    have ih' : Deriv ((.half (tau A (!odd i)), i) :: T Γ) := ih
    show Deriv ((tau A (odd (i + 1)), i + 1) :: T Γ)
    rw [odd_add_one]
    exact Deriv.halfE ih'
  | @andR Γ Δ c A B i h _ _ ih1 ih2 =>
    have i1 : Deriv ((tau A (odd i), i) :: T Γ) := ih1
    have i2 : Deriv ((tau B (odd i), i) :: T Δ) := ih2
    show Deriv ((.conn c (tau A (odd i)) (tau B (odd i)), i) :: T (Γ ++ Δ))
    rw [T_append]
    exact Deriv.andR h i1 i2
  | @orR Γ c A B i h _ ih =>
    have i1 : Deriv ((tau A (odd i), i) :: (tau B (odd i), i) :: T Γ) := ih
    show Deriv ((.conn c (tau A (odd i)) (tau B (odd i)), i) :: T Γ)
    exact Deriv.orR h i1
  | @cut Γ Δ A i _ _ ih1 ih2 =>
    have i1 : Deriv ((tau A (odd i), i) :: T Γ) := ih1
    have i2 : Deriv ((tau A (odd (i + 2)), i + 2) :: T Δ) := ih2
    rw [odd_add_two] at i2
    rw [T_append]
    exact Deriv.cut i1 i2
  | tie p _ =>
    have h1 : odd (1 : Side) = true := by decide
    have h2 : odd (2 : Side) = false := by decide
    show Deriv [(tau (.atom p) (odd 1), (1 : Side)), (tau (.atom p) (odd 2), (2 : Side))]
    rw [h1, h2]
    show Deriv [(.half (.half (.half (.atom p))), (1 : Side)), (.atom p, (2 : Side))]
    have d0 : Deriv [((.atom p : Fm α), (3 : Side) + 1), (.atom p, (2 : Side))] := Deriv.ax p 0
    have d1 : Deriv [(.half (.atom p), (3 : Side)), ((.atom p : Fm α), (2 : Side))] :=
      Deriv.halfI d0
    have d2 : Deriv [(.half (.half (.atom p)), (2 : Side)), ((.atom p : Fm α), (2 : Side))] :=
      Deriv.halfI (d1 : Deriv [(.half (.atom p), (2 : Side) + 1), ((.atom p : Fm α), (2 : Side))])
    exact Deriv.halfI
      (d2 : Deriv [(.half (.half (.atom p)), (1 : Side) + 1), ((.atom p : Fm α), (2 : Side))])
  | eit q _ =>
    have h0 : odd (0 : Side) = false := by decide
    have h3 : odd (3 : Side) = true := by decide
    show Deriv [(tau (.atom q) (odd 0), (0 : Side)), (tau (.atom q) (odd 3), (3 : Side))]
    rw [h0, h3]
    show Deriv [(.atom q, (0 : Side)), (.half (.half (.half (.atom q))), (3 : Side))]
    have a0 : Deriv [((.atom q : Fm α), (0 : Side)), (.atom q, (0 : Side) + 2)] := Deriv.ax q 0
    have d0 : Deriv [((.atom q : Fm α), (1 : Side) + 1), (.atom q, (0 : Side))] :=
      Deriv.exch (List.Perm.swap _ _ []) a0
    have d1 : Deriv [(.half (.atom q), (1 : Side)), ((.atom q : Fm α), (0 : Side))] :=
      Deriv.halfI d0
    have d2 : Deriv [(.half (.half (.atom q)), (0 : Side)), ((.atom q : Fm α), (0 : Side))] :=
      Deriv.halfI (d1 : Deriv [(.half (.atom q), (0 : Side) + 1), ((.atom q : Fm α), (0 : Side))])
    have d3 : Deriv [(.half (.half (.half (.atom q))), (3 : Side)), ((.atom q : Fm α), (0 : Side))] :=
      Deriv.halfI
        (d2 : Deriv [(.half (.half (.atom q)), (3 : Side) + 1), ((.atom q : Fm α), (0 : Side))])
    exact Deriv.exch (List.Perm.swap _ _ []) d3

open AtomTie in
omit [DecidableEq α] in
/-- Nothing new on sides 0 and 2, for formulas without h. -/
theorem conservative {dir : α → Bool} {Γ : Seq α} (d : DerivB dir Γ)
    (h : ∀ x ∈ Γ, noHalf x.1 = true ∧ odd x.2 = false) : Deriv Γ := by
  have e := toBaseB d
  rw [T_outer Γ h] at e
  exact e

/-! ## Both links are sharp -/

open AtomTie in
theorem G_zeroB (r : α) {dir : α → Bool} {Γ : Seq α} (d : DerivB dir Γ) : G r Γ = 0 := by
  induction d with
  | exch h _ ih => rw [← G_perm r h]; exact ih
  | ax p i =>
    have := bal_opp r (.atom p) i
    show bal r (.atom p) i + (bal r (.atom p) (i + 2) + 0) = 0
    omega
  | @negI Γ A i _ ih => show bal r A (i + 2) + G r Γ = 0; exact ih
  | @negE Γ A i _ ih => show bal r A (i + 2) + G r Γ = 0; exact ih
  | @halfI Γ A i _ ih => show bal r A (i + 1) + G r Γ = 0; exact ih
  | @halfE Γ A i _ ih => show bal r A (i + 1) + G r Γ = 0; exact ih
  | @andR Γ Δ c A B i _ _ _ ih1 ih2 =>
    have e1 : bal r A i + G r Γ = 0 := ih1
    have e2 : bal r B i + G r Δ = 0 := ih2
    show bal r A i + bal r B i + G r (Γ ++ Δ) = 0
    rw [G_append]
    omega
  | @orR Γ c A B i _ _ ih =>
    have e : bal r A i + (bal r B i + G r Γ) = 0 := ih
    show bal r A i + bal r B i + G r Γ = 0
    omega
  | @cut Γ Δ A i _ _ ih1 ih2 =>
    have e1 : bal r A i + G r Γ = 0 := ih1
    have e2 : bal r A (i + 2) + G r Δ = 0 := ih2
    have k := bal_opp r A i
    rw [G_append]
    omega
  | tie p _ =>
    show (if p = r then sg 1 else 0) + ((if p = r then sg 2 else 0) + 0) = 0
    by_cases h : p = r
    · simp [h, sg12]
    · simp [h]
  | eit q _ =>
    have s03 : sg (0 : Side) + sg 3 = 0 := by decide
    show (if q = r then sg 0 else 0) + ((if q = r then sg 3 else 0) + 0) = 0
    by_cases h : q = r
    · simp [h, s03]
    · simp [h]

open AtomTie in
theorem sharp_fwd {dir : α → Bool} (p q : α) (hp : dir p = true) (hq : q ≠ p) :
    DerivB dir [((.atom p : Fm α), (1 : Side)), (.atom p, (2 : Side))] ∧
      ¬ DerivB dir [((.atom q : Fm α), (1 : Side)), (.atom p, (2 : Side))] := by
  refine ⟨DerivB.tie p hp, fun d => ?_⟩
  have h := G_zeroB q d
  have hpq : p ≠ q := fun e => hq e.symm
  have h1 : sg (1 : Side) = 1 := by decide
  have e : G q [((.atom q : Fm α), (1 : Side)), (.atom p, (2 : Side))] = 1 := by
    show (if q = q then sg 1 else 0) + ((if p = q then sg 2 else 0) + 0) = 1
    simp [hpq, h1]
  omega

open AtomTie in
theorem sharp_back {dir : α → Bool} (q r : α) (hq : dir q = false) (hr : r ≠ q) :
    DerivB dir [((.atom q : Fm α), (0 : Side)), (.atom q, (3 : Side))] ∧
      ¬ DerivB dir [((.atom r : Fm α), (0 : Side)), (.atom q, (3 : Side))] := by
  refine ⟨DerivB.eit q hq, fun d => ?_⟩
  have h := G_zeroB r d
  have hqr : q ≠ r := fun e => hr e.symm
  have h0 : sg (0 : Side) = 1 := by decide
  have e : G r [((.atom r : Fm α), (0 : Side)), (.atom q, (3 : Side))] = 1 := by
    show (if r = r then sg 0 else 0) + ((if q = r then sg 3 else 0) + 0) = 1
    simp [hqr, h0]
  omega

/-! ## Each runs one way -/

open AtomTie in
omit [DecidableEq α] in
theorem soundB (dir : α → Bool) (v v' : α → Bool)
    (hv : ∀ p, (dir p = true → v p = true → v' p = true) ∧
      (dir p = false → v' p = true → v p = true))
    {Γ : Seq α} (d : DerivB dir Γ) : Holds v v' Γ := by
  induction d with
  | exch h _ ih =>
    obtain ⟨x, hx, e⟩ := ih
    exact ⟨x, h.mem_iff.mp hx, e⟩
  | ax p i =>
    have e := ev_opp v v' (.atom p) i
    cases hc : ev v v' (.atom p) i
    · exact ⟨(.atom p, i + 2), by simp, by rw [e, hc]; rfl⟩
    · exact ⟨(.atom p, i), by simp, hc⟩
  | @negI Γ A i _ ih => rw [holds_cons] at ih ⊢; exact ih
  | @negE Γ A i _ ih => rw [holds_cons] at ih ⊢; exact ih
  | @halfI Γ A i _ ih => rw [holds_cons] at ih ⊢; exact ih
  | @halfE Γ A i _ ih => rw [holds_cons] at ih ⊢; exact ih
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
  | tie p hp =>
    cases hvp : v p
    · exact ⟨(.atom p, (2 : Side)), by simp, by simp [ev, hvp]⟩
    · exact ⟨(.atom p, (1 : Side)), by simp, by simp [ev, (hv p).1 hp hvp]⟩
  | eit q hq =>
    cases hvq : v' q
    · exact ⟨(.atom q, (3 : Side)), by simp, by simp [ev, hvq]⟩
    · exact ⟨(.atom q, (0 : Side)), by simp, by simp [ev, (hv q).2 hq hvq]⟩

open AtomTie in
omit [DecidableEq α] in
/-- An outer-to-inner atom p does not run back: p does not follow from p′. -/
theorem fwd_one_way {dir : α → Bool} (p : α) (hp : dir p = true) :
    ¬ DerivB dir [((.neg (.atom p) : Fm α), (2 : Side)), (.neg (.atom p), (1 : Side))] := by
  intro d
  obtain ⟨x, hx, e⟩ := soundB dir (fun _ => false) dir
    (fun a => ⟨fun _ h => by simp at h, fun hd h => by simp [hd] at h⟩) d
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [ev, hp] at e

open AtomTie in
omit [DecidableEq α] in
/-- An inner-to-outer atom q does not run forward: q′ does not follow from q. -/
theorem back_one_way {dir : α → Bool} (q : α) (hq : dir q = false) :
    ¬ DerivB dir [((.atom q : Fm α), (2 : Side)), (.atom q, (1 : Side))] := by
  intro d
  obtain ⟨x, hx, e⟩ := soundB dir (fun a => !dir a) (fun _ => false)
    (fun a => ⟨fun hd h => by simp [hd] at h, fun _ h => by simp at h⟩) d
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [ev, hq] at e

open AtomTie in
omit [DecidableEq α] in
/-- A formula mixing directions does not cross outward to inward: with p pointing in and
q pointing out, (p ⊗ q) on side 0 does not entail (p ⊗ q) on side 1. -/
theorem mixed_fwd {dir : α → Bool} (p q : α) (hp : dir p = true) (hq : dir q = false) :
    ¬ DerivB dir [((.conn 0 (.atom p) (.atom q) : Fm α), (2 : Side)),
      (.conn 0 (.atom p) (.atom q), (1 : Side))] := by
  intro d
  obtain ⟨x, hx, e⟩ := soundB dir (fun _ => true) dir
    (fun a => ⟨fun hd _ => by simp [hd], fun hd h => by simp [hd] at h⟩) d
  have h02 : isAnd 0 2 = false := by decide
  have h01 : isAnd 0 1 = true := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [ev, hp, hq, h02, h01] at e

open AtomTie in
omit [DecidableEq α] in
/-- Nor inward to outward: (p ⊗ q) on side 1 does not entail (p ⊗ q) on side 0. -/
theorem mixed_back {dir : α → Bool} (p q : α) (hp : dir p = true) (hq : dir q = false) :
    ¬ DerivB dir [((.conn 0 (.atom p) (.atom q) : Fm α), (3 : Side)),
      (.conn 0 (.atom p) (.atom q), (0 : Side))] := by
  intro d
  obtain ⟨x, hx, e⟩ := soundB dir (fun a => !dir a) (fun _ => true)
    (fun a => ⟨fun hd h => by simp [hd] at h, fun hd _ => by simp [hd]⟩) d
  have h03 : isAnd 0 3 = false := by decide
  have h00 : isAnd 0 0 = true := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [ev, hp, hq, h03, h00] at e

end BothWays

end FourSided
