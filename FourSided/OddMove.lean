/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Definitions
import FourSided.MLLCut

/-!
Four-Sided Calculus: First Draft, section 8.5.

Lemma: if every added link is balanced and no added rule makes an odd move, the calculus
does not link the halves in the sharp sense.

The proof here is direct. With Mix, twin replacement turns every derivation into a
derivation. Twin replacement looks only at whether an occurrence sits on an even or an odd
side, and a rule without an odd move keeps each of its variables on sides of one parity,
so a replaced instance of a rule is again an instance of the same rule. A balanced link
whose odd occurrences are replaced is, with Mix, a Mix of ordinary axioms.
-/

namespace FourSided

variable {α : Type} [DecidableEq α]

private theorem par_add2 : ∀ i j : Side, i.val % 2 = j.val % 2 → (i + 2).val % 2 = (j + 2).val % 2 := by
  decide
private theorem par_add1 : ∀ i j : Side, i.val % 2 = j.val % 2 → (i + 1).val % 2 = (j + 1).val % 2 := by
  decide
private theorem par_self2 : ∀ i : Side, (i + 2).val % 2 = i.val % 2 := by decide
private theorem par_addk : ∀ i k k' : Side, k.val % 2 = k'.val % 2 → (i + k).val % 2 = (i + k').val % 2 := by
  decide
private theorem add_two_ne : ∀ i : Side, i + 2 ≠ i := by decide

/-! ## Twin replacement looks only at parity -/

/-- Twin replacement depends only on whether the side is even or odd. -/
theorem Fm.twinRepl_parity (p q : α) (A : Fm α) :
    ∀ i j : Side, i.val % 2 = j.val % 2 → A.twinRepl p q i = A.twinRepl p q j := by
  induction A with
  | atom a => intro i j h; simp only [Fm.twinRepl, h]
  | neg A ih => intro i j h; simp only [Fm.twinRepl, ih (i + 2) (j + 2) (par_add2 i j h)]
  | half A ih => intro i j h; simp only [Fm.twinRepl, ih (i + 1) (j + 1) (par_add1 i j h)]
  | conn c A B ihA ihB => intro i j h; simp only [Fm.twinRepl, ihA i j h, ihB i j h]

theorem Seq.twinRepl_append (p q : α) (Γ Δ : Seq α) :
    (Γ ++ Δ).twinRepl p q = Γ.twinRepl p q ++ Δ.twinRepl p q := by
  simp [Seq.twinRepl]

/-! ## Balanced links, replaced, are Mixes of axioms -/

/-- p on the even sides, q on the odd sides. -/
def pairAt (a b : α) (i : Side) : Fm α × Side := (Fm.atom (if i.val % 2 = 1 then b else a), i)

omit [DecidableEq α] in
theorem balanced_mix {E : Ext} (hm : E.mix = true) (a b : α) :
    ∀ (n : Nat) (T : LinkType), T.length ≤ n → T.balanced = true → T ≠ [] →
      DerivX E (T.map (pairAt a b)) := by
  intro n
  induction n with
  | zero => intro T hl _ hne; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ n ih =>
    intro T hl hb hne
    simp only [LinkType.balanced, Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨h02, h13⟩ := hb
    have hex : ∃ i : Side, i.val < 2 ∧ i ∈ T ∧ i + 2 ∈ T := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil T hne
      have hc : ∀ y : Side, y ∈ T ↔ 0 < T.count y := fun y => List.count_pos_iff.symm
      rcases (by decide : ∀ y : Side, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) x with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, hx, (hc 2).mpr (by have := (hc 0).mp hx; omega)⟩
      · exact ⟨1, by decide, hx, (hc 3).mpr (by have := (hc 1).mp hx; omega)⟩
      · exact ⟨0, by decide, (hc 0).mpr (by have := (hc 2).mp hx; omega), hx⟩
      · exact ⟨1, by decide, (hc 1).mpr (by have := (hc 3).mp hx; omega), hx⟩
    obtain ⟨i, hi, hiT, hi2T⟩ := hex
    obtain ⟨T1, e1⟩ := MLL.perm_cons_of_mem hiT
    have hi2T1 : i + 2 ∈ T1 := by
      rcases List.mem_cons.mp (e1.mem_iff.mp hi2T) with h | h
      · exact absurd h (add_two_ne i)
      · exact h
    obtain ⟨T', e2⟩ := MLL.perm_cons_of_mem hi2T1
    have e : T.Perm (i :: (i + 2) :: T') := e1.trans (e2.cons i)
    have hlen : T.length = T'.length + 2 := by simp [e.length_eq]
    have hb' : LinkType.balanced T' = true := by
      have c0 := e.count_eq 0; have c1 := e.count_eq 1
      have c2 := e.count_eq 2; have c3 := e.count_eq 3
      simp only [LinkType.balanced, Bool.and_eq_true, beq_iff_eq]
      rcases (by decide : ∀ y : Side, y.val < 2 → y = 0 ∨ y = 1) i hi with rfl | rfl <;>
        simp at c0 c1 c2 c3 <;> omega
    have hmap : (T.map (pairAt a b)).Perm (pairAt a b i :: pairAt a b (i + 2) :: T'.map (pairAt a b)) := by
      simpa using e.map (pairAt a b)
    have hax : DerivX E [pairAt a b i, pairAt a b (i + 2)] := by
      have hs : (if (i + 2).val % 2 = 1 then b else a) = (if i.val % 2 = 1 then b else a) := by
        rw [par_self2 i]
      simp only [pairAt]; rw [hs]; exact DerivX.ax _ i
    by_cases hT' : T' = []
    · subst hT'; exact DerivX.exch hmap.symm hax
    · exact DerivX.exch hmap.symm (DerivX.mix hm hax (ih T' (by omega) hb' hT'))

/-! ## Rules without an odd move commute with twin replacement -/

theorem oddApart_eq_false : ∀ i j : Side, oddApart i j = false ↔ i.val % 2 = j.val % 2 := by
  decide

theorem flatMap_congr' {γ δ : Type} {f g : γ → List δ} :
    ∀ {l : List γ}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons]
    rw [h a (by simp), flatMap_congr' (fun x hx => h x (by simp [hx]))]

/-- Without an odd move, two occurrences of one formula variable sit on sides of one parity. -/
theorem Rule.fm_parity {R : Rule} (h : R.hasOddMove = false) {x y : Nat × Side}
    (hx : x ∈ R.fmOcc) (hy : y ∈ R.fmOcc) (hxy : x.1 = y.1) : x.2.val % 2 = y.2.val % 2 := by
  simp only [Rule.hasOddMove, Bool.or_eq_false_iff, List.any_eq_false] at h
  have h1 := h.1 x hx
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and] at h1
  have h2 := h1 y hy hxy
  exact (oddApart_eq_false _ _).mp (by simpa using h2)

/-- The same for a variable for the rest of the sequent. -/
theorem Rule.ctx_parity {R : Rule} (h : R.hasOddMove = false) {x y : Nat × Side}
    (hx : x ∈ R.ctxOcc) (hy : y ∈ R.ctxOcc) (hxy : x.1 = y.1) : x.2.val % 2 = y.2.val % 2 := by
  simp only [Rule.hasOddMove, Bool.or_eq_false_iff, List.any_eq_false] at h
  have h1 := h.2 x hx
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and] at h1
  have h2 := h1 y hy hxy
  exact (oddApart_eq_false _ _).mp (by simpa using h2)

/-- A side where the formula variable `n` sits in the rule (0 if it does not occur). -/
def Rule.fmRep (R : Rule) (n : Nat) : Side :=
  match R.fmOcc.find? (fun x => x.1 == n) with
  | some x => x.2
  | none => 0

/-- A side by which the rule turns the context variable `n` (0 if it does not occur). -/
def Rule.ctxRep (R : Rule) (n : Nat) : Side :=
  match R.ctxOcc.find? (fun x => x.1 == n) with
  | some x => x.2
  | none => 0

theorem Rule.fmRep_parity {R : Rule} (h : R.hasOddMove = false) {x : Nat × Side}
    (hx : x ∈ R.fmOcc) : x.2.val % 2 = (R.fmRep x.1).val % 2 := by
  unfold Rule.fmRep
  cases hf : R.fmOcc.find? (fun y => y.1 == x.1) with
  | none => exact absurd (by simp : (x.1 == x.1) = true) (List.find?_eq_none.mp hf x hx)
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    exact R.fm_parity h hx hy hp.symm

theorem Rule.ctxRep_parity {R : Rule} (h : R.hasOddMove = false) {x : Nat × Side}
    (hx : x ∈ R.ctxOcc) : x.2.val % 2 = (R.ctxRep x.1).val % 2 := by
  unfold Rule.ctxRep
  cases hf : R.ctxOcc.find? (fun y => y.1 == x.1) with
  | none => exact absurd (by simp : (x.1 == x.1) = true) (List.find?_eq_none.mp hf x hx)
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    exact R.ctx_parity h hx hy hp.symm

/-- Replacing inside an instance of a pattern = an instance with replaced formulas. -/
theorem subst_twinRepl (σ : Nat → Fm α) (rep : Nat → Side) (p q : α) :
    ∀ (P : Fm Nat) (i : Side), (∀ x ∈ P.atomSides i, x.2.val % 2 = (rep x.1).val % 2) →
      (P.subst σ).twinRepl p q i = P.subst (fun n => (σ n).twinRepl p q (rep n))
  | .atom n, i, h => Fm.twinRepl_parity p q (σ n) i (rep n) (h (n, i) (by simp [Fm.atomSides]))
  | .neg P, i, h => by
    simp only [Fm.subst, Fm.twinRepl]
    rw [subst_twinRepl σ rep p q P (i + 2) h]
  | .half P, i, h => by
    simp only [Fm.subst, Fm.twinRepl]
    rw [subst_twinRepl σ rep p q P (i + 1) h]
  | .conn c P Q, i, h => by
    simp only [Fm.subst, Fm.twinRepl]
    rw [subst_twinRepl σ rep p q P i (fun x hx => h x (by simp [Fm.atomSides, hx])),
      subst_twinRepl σ rep p q Q i (fun x hx => h x (by simp [Fm.atomSides, hx]))]

theorem mem_fmOcc {R : Rule} {P : SeqPat} (hP : P ∈ R.seqs) {x : Fm Nat × Side} (hx : x ∈ P.fms)
    {y : Nat × Side} (hy : y ∈ x.1.atomSides x.2) : y ∈ R.fmOcc :=
  List.mem_flatMap.mpr ⟨P, hP, List.mem_flatMap.mpr ⟨x, hx, hy⟩⟩

theorem mem_ctxOcc {R : Rule} {P : SeqPat} (hP : P ∈ R.seqs) {c : Nat × Side} (hc : c ∈ P.ctx) :
    c ∈ R.ctxOcc :=
  List.mem_flatMap.mpr ⟨P, hP, hc⟩

/-- A sequent of a rule without an odd move: replacing in an instance gives an instance. -/
theorem SeqPat.inst_twinRepl (R : Rule) (hno : R.hasOddMove = false) (σ : Nat → Fm α)
    (ρ : Nat → Seq α) (p q : α) (P : SeqPat) (hP : P ∈ R.seqs) :
    (P.inst σ ρ).twinRepl p q = P.inst (fun n => (σ n).twinRepl p q (R.fmRep n))
      (fun n => (ρ n).map fun x => (x.1.twinRepl p q (x.2 + R.ctxRep n), x.2)) := by
  unfold SeqPat.inst
  rw [Seq.twinRepl_append]
  congr 1
  · simp only [Seq.twinRepl, List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp]
    rw [subst_twinRepl σ R.fmRep p q x.1 x.2 (fun y hy => R.fmRep_parity hno (mem_fmOcc hP hx hy))]
  · simp only [Seq.twinRepl, List.map_flatMap]
    apply flatMap_congr'
    intro c hc
    simp only [Seq.turn, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    rw [Fm.twinRepl_parity p q x.1 (x.2 + c.2) (x.2 + R.ctxRep c.1)
      (par_addk _ _ _ (R.ctxRep_parity hno (mem_ctxOcc hP hc)))]

/-! ## The lemma -/

/-- With Mix, twin replacement turns every derivation into a derivation, when every added link
is balanced and no added rule makes an odd move. The replacing atom need not be new. -/
theorem DerivX.twinRepl {E : Ext}
    (hlink : ∀ T, E.link T → T.balanced = true)
    (hrule : ∀ R, E.rule R → R.hasOddMove = false) (p q : α) {Γ : Seq α}
    (d : DerivX E.withMix Γ) : DerivX E.withMix (Γ.twinRepl p q) := by
  induction d with
  | exch h _ ih => exact DerivX.exch (h.map _) ih
  | ax a i =>
    have e : (Fm.atom a).twinRepl p q (i + 2) = (Fm.atom a).twinRepl p q i :=
      Fm.twinRepl_parity p q _ _ _ (par_self2 i)
    show DerivX E.withMix
      [((Fm.atom a).twinRepl p q i, i), ((Fm.atom a).twinRepl p q (i + 2), i + 2)]
    rw [e]
    by_cases hc : a = p ∧ i.val % 2 = 1
    · rw [show (Fm.atom a).twinRepl p q i = Fm.atom q by simp [Fm.twinRepl, hc]]
      exact DerivX.ax q i
    · rw [show (Fm.atom a).twinRepl p q i = Fm.atom a by simp only [Fm.twinRepl, hc, ↓reduceIte]]
      exact DerivX.ax a i
  | negI _ ih => exact DerivX.negI ih
  | negE _ ih => exact DerivX.negE ih
  | halfI _ ih => exact DerivX.halfI ih
  | halfE _ ih => exact DerivX.halfE ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    show DerivX E.withMix ((Fm.conn c (A.twinRepl p q i) (B.twinRepl p q i), i) :: (Γ ++ Δ).twinRepl p q)
    rw [Seq.twinRepl_append]; exact DerivX.andR h ih₁ ih₂
  | orR h _ ih => exact DerivX.orR h ih
  | @cut Γ Δ A i _ _ ih₁ ih₂ =>
    have e : A.twinRepl p q (i + 2) = A.twinRepl p q i := Fm.twinRepl_parity p q A _ _ (par_self2 i)
    change DerivX E.withMix ((A.twinRepl p q i, i) :: Γ.twinRepl p q) at ih₁
    change DerivX E.withMix ((A.twinRepl p q (i + 2), i + 2) :: Δ.twinRepl p q) at ih₂
    rw [e] at ih₂
    rw [Seq.twinRepl_append]; exact DerivX.cut ih₁ ih₂
  | mix hm _ _ ih₁ ih₂ => rw [Seq.twinRepl_append]; exact DerivX.mix hm ih₁ ih₂
  | @link T a hT =>
    by_cases ha : a = p
    · subst ha
      have hr : (T.inst (Fm.atom a)).twinRepl a q = T.map (pairAt a q) := by
        simp only [LinkType.inst, Seq.twinRepl, List.map_map]
        apply List.map_congr_left
        intro i _
        by_cases hi : i.val % 2 = 1 <;> simp [Fm.twinRepl, pairAt, hi]
      rw [hr]
      by_cases hT0 : T = []
      · subst hT0; exact DerivX.link a hT
      · exact balanced_mix rfl a q _ T (Nat.le_refl _) (hlink T hT) hT0
    · have hr : (T.inst (Fm.atom a)).twinRepl p q = T.inst (Fm.atom a) := by
        simp only [LinkType.inst, Seq.twinRepl, List.map_map]
        apply List.map_congr_left
        intro i _
        simp [Fm.twinRepl, ha]
      rw [hr]; exact DerivX.link a hT
  | @rule R σ ρ hR _ ih =>
    have hno := hrule R hR
    rw [SeqPat.inst_twinRepl R hno σ ρ p q R.concl (by simp [Rule.seqs])]
    exact DerivX.rule _ _ hR (fun P hP => by
      rw [← SeqPat.inst_twinRepl R hno σ ρ p q P (by simp [Rule.seqs, hP])]
      exact ih P hP)

/-- The lemma of section 8.5: when every added link is balanced and no added rule makes an
odd move, the calculus does not link the halves in the sharp sense. Linear or not,
analytic or not, the rules may be any atom-free rules. -/
theorem no_linking_without_odd_move {E : Ext}
    (hlink : ∀ T, E.link T → T.balanced = true)
    (hrule : ∀ R, E.rule R → R.hasOddMove = false) : ¬ E.LinksHalves α := by
  rintro ⟨Γ, p, q, -, hd, hnd⟩
  exact hnd (DerivX.twinRepl hlink hrule p q hd)

/-- The calculus of section 3.2 does not link the halves. -/
theorem base_no_linking : ¬ Ext.base.LinksHalves α :=
  no_linking_without_odd_move (fun _ h => h.elim) (fun _ h => h.elim)

/-- Section 6.10: the four-side link ⊢ p@0, p@1, p@2, p@3 does not link the halves. -/
theorem fourSide_no_linking :
    ¬ (⟨fun T => T = [0, 1, 2, 3], fun _ => False, false⟩ : Ext).LinksHalves α :=
  no_linking_without_odd_move (by intro T h; subst h; decide) (fun _ h => h.elim)

/-- More: adding every balanced link at once, the four-side links of every size among them,
does not link the halves either. -/
theorem balanced_links_no_linking :
    ¬ (⟨fun T => T.balanced = true, fun _ => False, false⟩ : Ext).LinksHalves α :=
  no_linking_without_odd_move (fun _ h => h) (fun _ h => h.elim)

end FourSided
