/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
Four-Sided Calculus: First Draft, section 8.11 ("The tie as a rule").

Linear adjoint logic over the diamond of modes B ≤ O, I ≤ T, with ⊸ and the shifts,
and with the top and the bottom tie. This file sets up the calculus without cut and the
first lemmas, and proves that cut is admissible.

Sequents are intuitionistic: a list of hypotheses and one conclusion. A sequent is well
formed when every hypothesis lies in a mode at least that of the conclusion; every rule
asks this of its conclusion, and the side conditions of the shift rules are exactly this
asked of their premises (Pruiksma, Chargin, Pfenning and Reed, Adjoint Logic, 2018).

Plain Lean, no Mathlib.
-/

namespace FourSided.Adjoint

/-! ## Modes -/

/-- The four modes of the diamond: bottom, the outer half O, the inner half I, top. -/
inductive Mode where
  | B
  | O
  | I
  | T
  deriving DecidableEq, Repr

/-- `m.ge k`: m lies at or above k in the diamond B ≤ O, I ≤ T. -/
def Mode.ge : Mode → Mode → Bool
  | _, .B => true
  | .T, _ => true
  | .O, .O => true
  | .I, .I => true
  | _, _ => false

theorem Mode.ge_refl (m : Mode) : m.ge m = true := by
  cases m <;> rfl

theorem Mode.ge_trans (a b c : Mode) : a.ge b = true → b.ge c = true → a.ge c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- The two halves are not ranked: neither lies above the other. -/
theorem Mode.ge_B (m : Mode) : m.ge .B = true := by
  cases m <;> rfl

theorem Mode.ge_T (k : Mode) : Mode.T.ge k = true := by
  cases k <;> rfl

theorem Mode.halves_unranked : Mode.O.ge .I = false ∧ Mode.I.ge .O = false := by
  decide

/-- Exchange the two halves; the shared modes stay. -/
def Mode.swap : Mode → Mode
  | .O => .I
  | .I => .O
  | m => m

/-! ## Formulas and sequents -/

/-- Formulas: atoms in a mode, tensor and linear implication in a mode, the shift up to
mode m and the shift down to mode k. -/
inductive Fm where
  | atom : Nat → Mode → Fm
  | ten : Mode → Fm → Fm → Fm
  | lol : Mode → Fm → Fm → Fm
  | up : Mode → Fm → Fm
  | dn : Mode → Fm → Fm
  deriving DecidableEq, Repr

/-- The mode a formula lives in. -/
def Fm.mode : Fm → Mode
  | .atom _ m => m
  | .ten m _ _ => m
  | .lol m _ _ => m
  | .up m _ => m
  | .dn k _ => k

/-- Well formed: every hypothesis lies at or above the conclusion. -/
def WF (Γ : List Fm) (C : Fm) : Prop := ∀ x ∈ Γ, x.mode.ge C.mode = true

theorem WF.perm {Γ Δ : List Fm} {C : Fm} (h : WF Γ C) (p : Γ.Perm Δ) : WF Δ C :=
  fun x hx => h x (p.mem_iff.mpr hx)

/-! ## The calculus without cut -/

/-- Derivability without cut. Left rules act on a hypothesis anywhere in the list, which
the permutation in each left rule expresses. -/
inductive CF : List Fm → Fm → Prop where
  | id (n : Nat) (m : Mode) : CF [.atom n m] (.atom n m)
  | tenR {Γ Γ₁ Γ₂ : List Fm} {m : Mode} {A B : Fm} :
      Γ.Perm (Γ₁ ++ Γ₂) → CF Γ₁ A → CF Γ₂ B → WF Γ (.ten m A B) → CF Γ (.ten m A B)
  | tenL {Γ Γ' : List Fm} {m : Mode} {A B C : Fm} :
      Γ.Perm (.ten m A B :: Γ') → CF (A :: B :: Γ') C → WF Γ C → CF Γ C
  | lolR {Γ : List Fm} {m : Mode} {A B : Fm} :
      CF (A :: Γ) B → WF Γ (.lol m A B) → CF Γ (.lol m A B)
  | lolL {Γ Γ₁ Γ₂ : List Fm} {m : Mode} {A B C : Fm} :
      Γ.Perm (.lol m A B :: (Γ₁ ++ Γ₂)) → CF Γ₁ A → CF (B :: Γ₂) C → WF Γ C → CF Γ C
  | upR {Γ : List Fm} {m : Mode} {A : Fm} :
      CF Γ A → WF Γ (.up m A) → CF Γ (.up m A)
  | upL {Γ Γ' : List Fm} {m : Mode} {A C : Fm} :
      Γ.Perm (.up m A :: Γ') → CF (A :: Γ') C → WF Γ C → CF Γ C
  | dnR {Γ : List Fm} {k : Mode} {A : Fm} :
      CF Γ A → WF Γ (.dn k A) → CF Γ (.dn k A)
  | dnL {Γ Γ' : List Fm} {k : Mode} {A C : Fm} :
      Γ.Perm (.dn k A :: Γ') → CF (A :: Γ') C → WF Γ C → CF Γ C
  /-- The top tie: from Γ ⊢ p in one half infer Γ ⊢ p in the other, when all of Γ lies in
  the top mode. -/
  | tieT {Γ : List Fm} {n : Nat} {m : Mode} :
      (m = .O ∨ m = .I) → (∀ x ∈ Γ, x.mode = .T) →
      CF Γ (.atom n m) → CF Γ (.atom n m.swap)
  /-- The bottom tie: from Γ, p in one half ⊢ C infer Γ, p in the other half ⊢ C, when C
  lies in the bottom mode. -/
  | tieB {Γ Γ' : List Fm} {n : Nat} {m : Mode} {C : Fm} :
      (m = .O ∨ m = .I) → C.mode = .B →
      Γ.Perm (.atom n m.swap :: Γ') → CF (.atom n m :: Γ') C → CF Γ C

/-! ## First lemmas -/

/-- Every derivable sequent is well formed. -/
theorem CF.wf {Γ : List Fm} {C : Fm} (d : CF Γ C) : WF Γ C := by
  cases d with
  | id n m =>
    intro x hx
    simp at hx
    subst hx
    exact Mode.ge_refl _
  | tenR _ _ _ h => exact h
  | tenL _ _ h => exact h
  | lolR _ h => exact h
  | lolL _ _ _ h => exact h
  | upR _ h => exact h
  | upL _ _ h => exact h
  | dnR _ h => exact h
  | dnL _ _ h => exact h
  | tieT _ hT _ =>
    intro x hx
    rw [hT x hx]
    exact Mode.ge_T _
  | tieB _ hB _ _ =>
    intro x _
    rw [hB]
    exact Mode.ge_B _

/-- Exchange: the order of hypotheses does not matter. -/
theorem CF.perm {Γ : List Fm} {C : Fm} (d : CF Γ C) :
    ∀ {Δ : List Fm}, Γ.Perm Δ → CF Δ C := by
  induction d with
  | id n m =>
    intro Δ p
    have : Δ = [.atom n m] := List.perm_singleton.mp p.symm
    subst this
    exact CF.id n m
  | tenR hp d₁ d₂ h _ _ => intro Δ p; exact CF.tenR (p.symm.trans hp) d₁ d₂ (h.perm p)
  | tenL hp d h _ => intro Δ p; exact CF.tenL (p.symm.trans hp) d (h.perm p)
  | lolR _ h ih => intro Δ p; exact CF.lolR (ih (p.cons _)) (h.perm p)
  | lolL hp d₁ d₂ h _ _ => intro Δ p; exact CF.lolL (p.symm.trans hp) d₁ d₂ (h.perm p)
  | upR _ h ih => intro Δ p; exact CF.upR (ih p) (h.perm p)
  | upL hp d h _ => intro Δ p; exact CF.upL (p.symm.trans hp) d (h.perm p)
  | dnR _ h ih => intro Δ p; exact CF.dnR (ih p) (h.perm p)
  | dnL hp d h _ => intro Δ p; exact CF.dnL (p.symm.trans hp) d (h.perm p)
  | tieT hm hT _ ih =>
    intro Δ p; exact CF.tieT hm (fun x hx => hT x (p.mem_iff.mpr hx)) (ih p)
  | tieB hm hB hp d _ => intro Δ p; exact CF.tieB hm hB (p.symm.trans hp) d

/-! ## The link (section 8.11, "What follows") -/

/-- ↓↑p_I ⊢ p_O: the inner p, lifted to the top and brought down into the outer half,
gives the outer p. -/
theorem link (n : Nat) :
    CF [.dn .O (.up .T (.atom n .I))] (.atom n .O) := by
  have d1 : CF [.atom n .I] (.atom n .I) := CF.id n .I
  have d2 : CF [.up .T (.atom n .I)] (.atom n .I) :=
    CF.upL (Γ' := []) (List.Perm.refl _) d1 (by simp [WF, Fm.mode, Mode.ge])
  have d3 : CF [.up .T (.atom n .I)] (.atom n Mode.I.swap) :=
    CF.tieT (Or.inr rfl) (by simp [Fm.mode]) d2
  exact CF.dnL (Γ' := []) (List.Perm.refl _) d3 (by simp [WF, Fm.mode, Mode.ge])

/-! ## More facts about modes -/

theorem Mode.eq_T_of_ge_T : ∀ m : Mode, m.ge .T = true → m = .T := by
  intro m; cases m <;> decide

theorem Mode.eq_B_of_B_ge : ∀ c : Mode, Mode.B.ge c = true → c = .B := by
  intro c; cases c <;> decide

theorem Mode.swap_inj : ∀ m m' : Mode, (m = .O ∨ m = .I) → (m' = .O ∨ m' = .I) →
    m.swap = m'.swap → m = m' := by
  intro m m'; cases m <;> cases m' <;> decide

/-! ## Size of a formula -/

def Fm.size : Fm → Nat
  | .atom _ _ => 1
  | .ten _ A B => A.size + B.size + 1
  | .lol _ A B => A.size + B.size + 1
  | .up _ A => A.size + 1
  | .dn _ A => A.size + 1

theorem Fm.size_pos (A : Fm) : 0 < A.size := by
  cases A <;> simp only [Fm.size] <;> omega

/-! ## Lists up to order -/

/-- Where a formula X sits in a list that is A :: Δ up to order: either X is that A, or X
is in Δ. -/
theorem perm_cons_cases {X A : Fm} {Θ Δ : List Fm} (p : (X :: Θ).Perm (A :: Δ)) :
    (X = A ∧ Θ.Perm Δ) ∨ (∃ Δ', Δ.Perm (X :: Δ') ∧ Θ.Perm (A :: Δ')) := by
  by_cases hXA : X = A
  · subst hXA
    exact Or.inl ⟨rfl, p.cons_inv⟩
  · right
    have hX : X ∈ Δ := by
      have h : X ∈ A :: Δ := p.mem_iff.mp (by simp)
      simp at h
      cases h with
      | inl h => exact absurd h hXA
      | inr h => exact h
    refine ⟨Δ.erase X, List.perm_cons_erase hX, ?_⟩
    have q : (X :: Θ).Perm (X :: A :: Δ.erase X) :=
      p.trans (((List.perm_cons_erase hX).cons A).trans (List.Perm.swap X A _))
    exact q.cons_inv

/-- Where a formula A sits in Θ₁ ++ Θ₂: in Θ₁ or in Θ₂. -/
theorem perm_append_cases {A : Fm} {Θ₁ Θ₂ Δ : List Fm} (p : (Θ₁ ++ Θ₂).Perm (A :: Δ)) :
    (∃ E, Θ₁.Perm (A :: E) ∧ Δ.Perm (E ++ Θ₂)) ∨
    (∃ E, Θ₂.Perm (A :: E) ∧ Δ.Perm (Θ₁ ++ E)) := by
  have hA : A ∈ Θ₁ ++ Θ₂ := p.mem_iff.mpr (by simp)
  cases List.mem_append.mp hA with
  | inl h =>
    left
    refine ⟨Θ₁.erase A, List.perm_cons_erase h, ?_⟩
    have q : (A :: Δ).Perm (A :: (Θ₁.erase A ++ Θ₂)) :=
      p.symm.trans ((List.perm_cons_erase h).append_right Θ₂)
    exact q.cons_inv
  | inr h =>
    right
    refine ⟨Θ₂.erase A, List.perm_cons_erase h, ?_⟩
    have q : (A :: Δ).Perm (A :: (Θ₁ ++ Θ₂.erase A)) :=
      p.symm.trans (((List.perm_cons_erase h).append_left Θ₁).trans List.perm_middle)
    exact q.cons_inv

/-- Well-formedness survives a cut. -/
theorem WF.mid {Γ Θ Δ : List Fm} {X D : Fm} (hΓ : WF Γ X) (hΘ : WF Θ D)
    (p : Θ.Perm (X :: Δ)) : WF (Γ ++ Δ) D := by
  intro x hx
  cases List.mem_append.mp hx with
  | inl h => exact Mode.ge_trans _ _ _ (hΓ x h) (hΘ X (p.mem_iff.mpr (by simp)))
  | inr h => exact hΘ x (p.mem_iff.mpr (by simp [h]))

/-! ## Moving a cut up the right premise -/

/-- A cut on X, with a fixed left premise Γ ⊢ X, can be moved up the right premise. What
remains are the cases where the right premise acts on X itself, one for each kind of X,
which the hypotheses provide. -/
theorem right_comm {X : Fm} {Γ : List Fm} (hwf : WF Γ X) (hid : CF Γ X)
    (hlol : ∀ m A B Θ₁ Θ₂ C, X = .lol m A B → CF Θ₁ A → CF (B :: Θ₂) C →
      CF (Γ ++ (Θ₁ ++ Θ₂)) C)
    (hup : ∀ m A Θ C, X = .up m A → CF (A :: Θ) C → CF (Γ ++ Θ) C)
    (hdn : ∀ k A Θ C, X = .dn k A → CF (A :: Θ) C → CF (Γ ++ Θ) C)
    (htie : ∀ n m Θ C, (m = .O ∨ m = .I) → C.mode = .B → X = .atom n m.swap →
      CF (.atom n m :: Θ) C → CF (Γ ++ Θ) C)
    (hten : ∀ m A B Θ C, X = .ten m A B → CF (A :: B :: Θ) C → CF (Γ ++ Θ) C) :
    ∀ {Θ : List Fm} {C : Fm}, CF Θ C → ∀ {Δ : List Fm}, Θ.Perm (X :: Δ) → CF (Γ ++ Δ) C := by
  intro Θ C d2
  induction d2 with
  | id n m =>
    intro Δ p
    cases perm_cons_cases p with
    | inl hh =>
      obtain ⟨hX, hΔ⟩ := hh
      have hΔ' : Δ = [] := hΔ.symm.eq_nil
      subst hΔ'
      subst hX
      simpa using hid
    | inr hh =>
      obtain ⟨Δ', _, h0⟩ := hh
      have := h0.length_eq
      simp at this
  | @tenR Θ0 Θ₁ Θ₂ m A B hp d₁ d₂ h ih₁ ih₂ =>
    intro Δ p
    have p' : (Θ₁ ++ Θ₂).Perm (X :: Δ) := hp.symm.trans p
    cases perm_append_cases p' with
    | inl h1 =>
      obtain ⟨E, hE, hΔ⟩ := h1
      have r : CF (Γ ++ E) A := ih₁ hE
      have s1 : (Γ ++ Δ).Perm (Γ ++ (E ++ Θ₂)) := hΔ.append_left Γ
      have e : Γ ++ (E ++ Θ₂) = (Γ ++ E) ++ Θ₂ := (List.append_assoc _ _ _).symm
      rw [e] at s1
      exact CF.tenR s1 r d₂ (WF.mid hwf h p)
    | inr h2 =>
      obtain ⟨E, hE, hΔ⟩ := h2
      have r : CF (Γ ++ E) B := ih₂ hE
      have t : (Γ ++ (Θ₁ ++ E)).Perm (Θ₁ ++ (Γ ++ E)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right E
      have s1 : (Γ ++ Δ).Perm (Θ₁ ++ (Γ ++ E)) := (hΔ.append_left Γ).trans t
      exact CF.tenR s1 d₁ r (WF.mid hwf h p)
  | @tenL Θ0 Θ' m A B C0 hp d h ih =>
    intro Δ p
    have p' : (Fm.ten m A B :: Θ').Perm (X :: Δ) := hp.symm.trans p
    cases perm_cons_cases p' with
    | inl hh =>
      obtain ⟨hX, hΘ'⟩ := hh
      exact (hten _ _ _ _ _ hX.symm d).perm (hΘ'.append_left Γ)
    | inr hh =>
      obtain ⟨Δ', hΔ, hq⟩ := hh
      have q : (A :: B :: Θ').Perm (X :: (A :: B :: Δ')) :=
        ((hq.cons B).cons A).trans (List.perm_middle (l₁ := [A, B]))
      have r : CF (A :: B :: (Γ ++ Δ')) C0 :=
        (ih q).perm (List.perm_middle.trans (List.perm_middle.cons A))
      have s : (Γ ++ Δ).Perm (Fm.ten m A B :: (Γ ++ Δ')) :=
        (hΔ.append_left Γ).trans List.perm_middle
      exact CF.tenL s r (WF.mid hwf h p)
  | @lolR Θ0 m A B d h ih =>
    intro Δ p
    have q : (A :: Θ0).Perm (X :: (A :: Δ)) := (p.cons A).trans (List.Perm.swap X A Δ)
    have r : CF (A :: (Γ ++ Δ)) B := (ih q).perm List.perm_middle
    exact CF.lolR r (WF.mid hwf h p)
  | @lolL Θ0 Θ₁ Θ₂ m A B C0 hp d₁ d₂ h ih₁ ih₂ =>
    intro Δ p
    have p' : (Fm.lol m A B :: (Θ₁ ++ Θ₂)).Perm (X :: Δ) := hp.symm.trans p
    cases perm_cons_cases p' with
    | inl hh =>
      obtain ⟨hX, hΔ⟩ := hh
      exact (hlol _ _ _ _ _ _ hX.symm d₁ d₂).perm (hΔ.append_left Γ)
    | inr hh =>
      obtain ⟨Δ', hΔ, hq⟩ := hh
      cases perm_append_cases hq with
      | inl h1 =>
        obtain ⟨E, hE, hΔ'⟩ := h1
        have r : CF (Γ ++ E) A := ih₁ hE
        have s1 : (Γ ++ Δ).Perm (Fm.lol m A B :: (Γ ++ (E ++ Θ₂))) :=
          ((hΔ.trans (hΔ'.cons _)).append_left Γ).trans List.perm_middle
        have e : Γ ++ (E ++ Θ₂) = (Γ ++ E) ++ Θ₂ := (List.append_assoc _ _ _).symm
        rw [e] at s1
        exact CF.lolL s1 r d₂ (WF.mid hwf h p)
      | inr h2 =>
        obtain ⟨E, hE, hΔ'⟩ := h2
        have q : (B :: Θ₂).Perm (X :: (B :: E)) := (hE.cons B).trans (List.Perm.swap X B E)
        have r : CF (B :: (Γ ++ E)) C0 := (ih₂ q).perm List.perm_middle
        have t : (Γ ++ (Θ₁ ++ E)).Perm (Θ₁ ++ (Γ ++ E)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right E
        have s1 : (Γ ++ Δ).Perm (Fm.lol m A B :: (Θ₁ ++ (Γ ++ E))) :=
          ((hΔ.trans (hΔ'.cons _)).append_left Γ).trans (List.perm_middle.trans (t.cons _))
        exact CF.lolL s1 d₁ r (WF.mid hwf h p)
  | @upR Θ0 m A d h ih =>
    intro Δ p
    exact CF.upR (ih p) (WF.mid hwf h p)
  | @upL Θ0 Θ' m A C0 hp d h ih =>
    intro Δ p
    have p' : (Fm.up m A :: Θ').Perm (X :: Δ) := hp.symm.trans p
    cases perm_cons_cases p' with
    | inl hh =>
      obtain ⟨hX, hΘ'⟩ := hh
      exact (hup _ _ _ _ hX.symm d).perm (hΘ'.append_left Γ)
    | inr hh =>
      obtain ⟨Δ', hΔ, hq⟩ := hh
      have q : (A :: Θ').Perm (X :: (A :: Δ')) := (hq.cons A).trans (List.Perm.swap X A Δ')
      have r : CF (A :: (Γ ++ Δ')) C0 := (ih q).perm List.perm_middle
      have s : (Γ ++ Δ).Perm (Fm.up m A :: (Γ ++ Δ')) :=
        (hΔ.append_left Γ).trans List.perm_middle
      exact CF.upL s r (WF.mid hwf h p)
  | @dnR Θ0 k A d h ih =>
    intro Δ p
    exact CF.dnR (ih p) (WF.mid hwf h p)
  | @dnL Θ0 Θ' k A C0 hp d h ih =>
    intro Δ p
    have p' : (Fm.dn k A :: Θ').Perm (X :: Δ) := hp.symm.trans p
    cases perm_cons_cases p' with
    | inl hh =>
      obtain ⟨hX, hΘ'⟩ := hh
      exact (hdn _ _ _ _ hX.symm d).perm (hΘ'.append_left Γ)
    | inr hh =>
      obtain ⟨Δ', hΔ, hq⟩ := hh
      have q : (A :: Θ').Perm (X :: (A :: Δ')) := (hq.cons A).trans (List.Perm.swap X A Δ')
      have r : CF (A :: (Γ ++ Δ')) C0 := (ih q).perm List.perm_middle
      have s : (Γ ++ Δ).Perm (Fm.dn k A :: (Γ ++ Δ')) :=
        (hΔ.append_left Γ).trans List.perm_middle
      exact CF.dnL s r (WF.mid hwf h p)
  | @tieT Θ0 n m hm hT d ih =>
    intro Δ p
    have hXT : X.mode = .T := hT X (p.mem_iff.mpr (by simp))
    have hall : ∀ x ∈ Γ ++ Δ, x.mode = .T := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h' =>
        have h1 := hwf x h'
        rw [hXT] at h1
        exact Mode.eq_T_of_ge_T _ h1
      | inr h' => exact hT x (p.mem_iff.mpr (by simp [h']))
    exact CF.tieT hm hall (ih p)
  | @tieB Θ0 Θ' n m C0 hm hB hp d ih =>
    intro Δ p
    have p' : (Fm.atom n m.swap :: Θ').Perm (X :: Δ) := hp.symm.trans p
    cases perm_cons_cases p' with
    | inl hh =>
      obtain ⟨hX, hΘ'⟩ := hh
      exact (htie _ _ _ _ hm hB hX.symm d).perm (hΘ'.append_left Γ)
    | inr hh =>
      obtain ⟨Δ', hΔ, hq⟩ := hh
      have q : (Fm.atom n m :: Θ').Perm (X :: (Fm.atom n m :: Δ')) :=
        (hq.cons _).trans (List.Perm.swap X _ Δ')
      have r : CF (Fm.atom n m :: (Γ ++ Δ')) C0 := (ih q).perm List.perm_middle
      have s : (Γ ++ Δ).Perm (Fm.atom n m.swap :: (Γ ++ Δ')) :=
        (hΔ.append_left Γ).trans List.perm_middle
      exact CF.tieB hm hB s r

/-! ## Cut admissibility -/

/-- Cut admissibility for cut formulas of size at most k, by induction on k and then on
the left premise. -/
theorem cut_aux : ∀ (k : Nat) {Γ : List Fm} {X : Fm}, CF Γ X → X.size ≤ k →
    ∀ {Δ : List Fm} {C : Fm}, CF (X :: Δ) C → CF (Γ ++ Δ) C := by
  intro k
  induction k with
  | zero =>
    intro Γ X _ hs
    exact absurd hs (by have := Fm.size_pos X; omega)
  | succ k IH =>
    intro Γ X d1
    induction d1 with
    | id n m =>
      intro _ Δ C d2
      simpa using d2
    | @tenR Γ0 Γ₁ Γ₂ m A B hp d₁ d₂ h _ _ =>
      intro hs Δ C d2
      have hA : A.size ≤ k := by simp only [Fm.size] at hs; omega
      have hB : B.size ≤ k := by simp only [Fm.size] at hs; omega
      refine right_comm h (CF.tenR hp d₁ d₂ h) ?_ ?_ ?_ ?_ ?_ d2 (List.Perm.refl _)
      · intro _ _ _ _ _ _ hX _ _; cases hX
      · intro _ _ _ _ hX _; cases hX
      · intro _ _ _ _ hX _; cases hX
      · intro _ _ _ _ _ _ hX _; cases hX
      · intro m' A' B' Θ C' hX e
        cases hX
        have c1 : CF (Γ₁ ++ (B :: Θ)) C' := IH d₁ hA e
        have c2 : CF (Γ₂ ++ (Γ₁ ++ Θ)) C' := IH d₂ hB (c1.perm List.perm_middle)
        have p0 : (Γ0 ++ Θ).Perm (Γ₂ ++ (Γ₁ ++ Θ)) := by
          refine (hp.append_right Θ).trans ?_
          rw [← List.append_assoc]
          exact List.perm_append_comm.append_right Θ
        exact c2.perm p0.symm
    | @tenL Γ0 Γ' m A B X0 hp d h ih =>
      intro hs Δ C d2
      have r : CF (A :: B :: (Γ' ++ Δ)) C := ih hs d2
      exact CF.tenL (hp.append_right Δ) r (WF.mid h d2.wf (List.Perm.refl _))
    | @lolR Γ0 m A B d h _ =>
      intro hs Δ C d2
      have hA : A.size ≤ k := by simp only [Fm.size] at hs; omega
      have hB : B.size ≤ k := by simp only [Fm.size] at hs; omega
      refine right_comm h (CF.lolR d h) ?_ ?_ ?_ ?_ ?_ d2 (List.Perm.refl _)
      · intro m' A' B' Θ₁ Θ₂ C' hX e1 e2
        cases hX
        have c1 : CF (Θ₁ ++ Γ0) B := IH e1 hA d
        have c2 : CF ((Θ₁ ++ Γ0) ++ Θ₂) C' := IH c1 hB e2
        rw [← List.append_assoc]
        exact c2.perm (List.perm_append_comm.append_right Θ₂)
      · intro _ _ _ _ hX _; cases hX
      · intro _ _ _ _ hX _; cases hX
      · intro _ _ _ _ _ _ hX _; cases hX
      · intro _ _ _ _ _ hX _; cases hX
    | @upR Γ0 m A d h _ =>
      intro hs Δ C d2
      have hA : A.size ≤ k := by simp only [Fm.size] at hs; omega
      refine right_comm h (CF.upR d h) ?_ ?_ ?_ ?_ ?_ d2 (List.Perm.refl _)
      · intro _ _ _ _ _ _ hX _ _; cases hX
      · intro m' A' Θ C' hX e
        cases hX
        exact IH d hA e
      · intro _ _ _ _ hX _; cases hX
      · intro _ _ _ _ _ _ hX _; cases hX
      · intro _ _ _ _ _ hX _; cases hX
    | @dnR Γ0 k' A d h _ =>
      intro hs Δ C d2
      have hA : A.size ≤ k := by simp only [Fm.size] at hs; omega
      refine right_comm h (CF.dnR d h) ?_ ?_ ?_ ?_ ?_ d2 (List.Perm.refl _)
      · intro _ _ _ _ _ _ hX _ _; cases hX
      · intro _ _ _ _ hX _; cases hX
      · intro k'' A' Θ C' hX e
        cases hX
        exact IH d hA e
      · intro _ _ _ _ _ _ hX _; cases hX
      · intro _ _ _ _ _ hX _; cases hX
    | @lolL Γ0 Γ₁ Γ₂ m A B X0 hp d₁ d₂ h _ ih₂ =>
      intro hs Δ C d2
      have r : CF (B :: (Γ₂ ++ Δ)) C := ih₂ hs d2
      have s : (Γ0 ++ Δ).Perm (Fm.lol m A B :: (Γ₁ ++ (Γ₂ ++ Δ))) := by
        have s0 := hp.append_right Δ
        rw [List.cons_append, List.append_assoc] at s0
        exact s0
      exact CF.lolL s d₁ r (WF.mid h d2.wf (List.Perm.refl _))
    | @upL Γ0 Γ' m A X0 hp d h ih =>
      intro hs Δ C d2
      have r : CF (A :: (Γ' ++ Δ)) C := ih hs d2
      exact CF.upL (hp.append_right Δ) r (WF.mid h d2.wf (List.Perm.refl _))
    | @dnL Γ0 Γ' k' A X0 hp d h ih =>
      intro hs Δ C d2
      have r : CF (A :: (Γ' ++ Δ)) C := ih hs d2
      exact CF.dnL (hp.append_right Δ) r (WF.mid h d2.wf (List.Perm.refl _))
    | @tieB Γ0 Γ' n m X0 hm hB hp d ih =>
      intro hs Δ C d2
      have r : CF (Fm.atom n m :: (Γ' ++ Δ)) C := ih hs d2
      have hge : X0.mode.ge C.mode = true := d2.wf X0 (by simp)
      rw [hB] at hge
      exact CF.tieB hm (Mode.eq_B_of_B_ge _ hge) (hp.append_right Δ) r
    | @tieT Γ0 n m hm hT d ih =>
      intro hs Δ C d2
      have d1 : CF Γ0 (.atom n m.swap) := CF.tieT hm hT d
      refine right_comm d1.wf d1 ?_ ?_ ?_ ?_ ?_ d2 (List.Perm.refl _)
      · intro _ _ _ _ _ _ hX _ _; cases hX
      · intro _ _ _ _ hX _; cases hX
      · intro _ _ _ _ hX _; cases hX
      · intro n' m' Θ C' hm' _ hX e
        injection hX with hn hmm
        have hmeq : m' = m := Mode.swap_inj _ _ hm' hm hmm.symm
        subst hmeq
        subst hn
        exact ih (by simp only [Fm.size]; omega) e
      · intro _ _ _ _ _ hX _; cases hX

/-- Cut admissibility: what follows with a cut follows without one. -/
theorem cut_admissible (A : Fm) {Γ Δ : List Fm} {C : Fm} :
    CF Γ A → CF (A :: Δ) C → CF (Γ ++ Δ) C :=
  fun d1 d2 => cut_aux A.size d1 (Nat.le_refl _) d2

end FourSided.Adjoint
