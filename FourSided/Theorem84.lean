/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.OddMove
import FourSided.MixTranslation

/-!
Four-Sided Calculus: First Draft, section 8.4.

Theorem: let C be the calculus of section 3.2 with links added. If C is schematic, has
cut-elimination and is conservative over MLL, then every link of C is balanced, and C does
not link the halves in the sharp sense. Step 4, the last part, is proved both ways: by the
lemma of 8.5, and by the paper's route through MLL with Mix.
-/

namespace FourSided

/-! ## MLL derivations keep each atom balanced -/

namespace MLL
variable {β : Type} [DecidableEq β]

/-- Occurrences of `a` minus occurrences of its dual. -/
def bal (a : β) : MLL β → Int
  | pos b => if b = a then 1 else 0
  | neg b => if b = a then -1 else 0
  | tensor A B => bal a A + bal a B
  | par A B => bal a A + bal a B

def balSeq (a : β) : List (MLL β) → Int
  | [] => 0
  | A :: Γ => bal a A + balSeq a Γ

theorem balSeq_append (a : β) (Γ Δ : List (MLL β)) :
    balSeq a (Γ ++ Δ) = balSeq a Γ + balSeq a Δ := by
  induction Γ with
  | nil => simp [balSeq]
  | cons A Γ ih => simp only [List.cons_append, balSeq, ih]; omega

theorem balSeq_perm (a : β) {Γ Δ : List (MLL β)} (h : Γ.Perm Δ) : balSeq a Γ = balSeq a Δ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [balSeq, ih]
  | swap x y l => simp only [balSeq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem bal_dual (a : β) (A : MLL β) : bal a (dual A) = - bal a A := by
  induction A with
  | pos b => by_cases h : b = a <;> simp [bal, dual, h]
  | neg b => by_cases h : b = a <;> simp [bal, dual, h]
  | tensor A B ihA ihB => simp only [bal, dual, ihA, ihB]; omega
  | par A B ihA ihB => simp only [bal, dual, ihA, ihB]; omega

/-- Every MLL-derivable sequent has each atom as often as its dual. -/
theorem Deriv.balSeq_zero (a : β) {Γ : List (MLL β)} (d : Deriv Γ) : balSeq a Γ = 0 := by
  induction d with
  | exch h _ ih => rw [← balSeq_perm a h]; exact ih
  | ax b => by_cases h : b = a <;> simp [balSeq, bal, h]
  | tensorR _ _ ih₁ ih₂ => simp only [balSeq, bal, balSeq_append] at *; omega
  | parR _ ih => simp only [balSeq, bal] at *; omega
  | cut _ _ ih₁ ih₂ => simp only [balSeq, bal_dual, balSeq_append] at *; omega

end MLL

variable {α : Type} [DecidableEq α]

/-! ## Step 1: turning a link, and links with at most two occurrences -/

/-- Add 1 to a side, n times. -/
def addN : Nat → Side → Side
  | 0, i => i
  | n + 1, i => addN n i + 1

/-- n signs h in front of a formula. -/
def hpow : Nat → Fm α → Fm α
  | 0, A => A
  | n + 1, A => hpow n (Fm.half A)

theorem addN_val : ∀ k i : Side, addN k.val i = i + k := by decide

theorem DerivX.unhalf_list {E : Ext} (A : Fm α) :
    ∀ (T : LinkType) (Γ : Seq α), DerivX E (T.map (fun i => (Fm.half A, i)) ++ Γ) →
      DerivX E (T.map (fun i => (A, i + 1)) ++ Γ)
  | [], _, d => d
  | i :: T, Γ, d => by
    have d1 : DerivX E ((A, i + 1) :: (T.map (fun i => (Fm.half A, i)) ++ Γ)) := DerivX.halfE d
    have d2 : DerivX E (T.map (fun i => (Fm.half A, i)) ++ (Γ ++ [(A, i + 1)])) :=
      DerivX.exch (by perm_count) d1
    have d3 := DerivX.unhalf_list A T (Γ ++ [(A, i + 1)]) d2
    exact DerivX.exch (by perm_count) d3

theorem DerivX.turn {E : Ext} :
    ∀ (n : Nat) (T : LinkType) (A : Fm α),
      DerivX E (T.map (fun i => (hpow n A, i))) → DerivX E (T.map (fun i => (A, addN n i)))
  | 0, _, _, d => d
  | n + 1, T, A, d => by
    have d1 := DerivX.turn n T (Fm.half A) d
    have d2 : DerivX E ((T.map (addN n)).map (fun i => (Fm.half A, i)) ++ []) := by
      simpa [List.map_map, Function.comp_def] using d1
    have d3 := DerivX.unhalf_list A (T.map (addN n)) [] d2
    simpa [List.map_map, Function.comp_def, addN] using d3

/-- A schematic link can be turned by any number of sides. -/
theorem link_turned {E : Ext} (hsch : E.Schematic α) {T : LinkType} (hT : E.link T) (p : α)
    (k : Side) : DerivX E (T.map (fun i => (Fm.atom p, i + k))) := by
  have d := DerivX.turn k.val T (Fm.atom p) (hsch T hT (hpow k.val (Fm.atom p)))
  simpa [addN_val] using d

/-- Step 1: links with at most two occurrences are the ordinary axioms. -/
theorem small_link_balanced {E : Ext} (p : α) (hsch : E.Schematic α) (hcons : E.Conservative α)
    {T : LinkType} (hT : E.link T) (hlen : T.length ≤ 2) : T.balanced = true := by
  have bad0 : ¬ DerivX E ([] : Seq α) := fun d =>
    MLL.Deriv.not_empty ((hcons [] []).mp (by simpa using d))
  have bad1 : ¬ DerivX E [(Fm.atom p, (0 : Side))] := fun d => by
    have h := (hcons [MLL.pos p] []).mp (by simpa [MLL.toFm] using d)
    have := MLL.Deriv.balSeq_zero p h
    simp [MLL.balSeq, MLL.bal] at this
  have bad2 : ¬ DerivX E [(Fm.atom p, (0 : Side)), (Fm.atom p, 0)] := fun d => by
    have h := (hcons [MLL.pos p, MLL.pos p] []).mp (by simpa [MLL.toFm] using d)
    have := MLL.Deriv.balSeq_zero p h
    simp [MLL.balSeq, MLL.bal] at this
  have e0 : ∀ i : Side, i + (0 - i) = 0 := by decide
  have e1 : ∀ i : Side, i + 1 + (0 - i) = 1 := by decide
  have e3 : ∀ i : Side, i + (3 - i) = 3 := by decide
  have e4 : ∀ i : Side, i + 1 + (3 - i) = 0 := by decide
  have tw := link_turned hsch hT p
  match T, hT, hlen, tw with
  | [], _, _, tw => exact absurd (tw 0) bad0
  | [i], _, _, tw =>
    have d := tw (0 - i)
    simp only [List.map_cons, List.map_nil] at d
    rw [e0 i] at d
    exact absurd d bad1
  | [i, j], _, _, tw =>
    by_cases hb : LinkType.balanced [i, j] = true
    · exact hb
    · exfalso
      have cls := (by decide : ∀ i j : Side,
        LinkType.balanced [i, j] = false → j = i ∨ j = i + 1 ∨ i = j + 1) i j (by simpa using hb)
      rcases cls with rfl | rfl | rfl
      · have d := tw (0 - j)
        simp only [List.map_cons, List.map_nil] at d
        rw [e0 j] at d
        exact bad2 d
      · have d1 := tw (0 - i)
        have d2 := tw (3 - i)
        simp only [List.map_cons, List.map_nil] at d1 d2
        rw [e0 i, e1 i] at d1
        rw [e3 i, e4 i] at d2
        have c1 : DerivX E ((Fm.atom p, (1 : Side)) :: [(Fm.atom p, 0)]) :=
          DerivX.exch (List.Perm.swap _ _ []) d1
        have c2 : DerivX E ((Fm.atom p, (1 : Side) + 2) :: [(Fm.atom p, 0)]) := d2
        exact bad2 (DerivX.cut c1 c2)
      · have d1 := tw (0 - j)
        have d2 := tw (3 - j)
        simp only [List.map_cons, List.map_nil] at d1 d2
        rw [e0 j, e1 j] at d1
        rw [e3 j, e4 j] at d2
        have c2 : DerivX E ((Fm.atom p, (1 : Side) + 2) :: [(Fm.atom p, 0)]) :=
          DerivX.exch (List.Perm.swap _ _ []) d2
        exact bad2 (DerivX.cut d1 c2)
  | _ :: _ :: _ :: _, _, hlen, _ => simp at hlen

/-! ## Step 2: counting and tracing in cut-free derivations -/

/-- The connectives of `A@i` that sit where their rule is "and". -/
def Fm.andCount : Fm α → Side → Nat
  | .atom _, _ => 0
  | .neg A, i => A.andCount (i + 2)
  | .half A, i => A.andCount (i + 1)
  | .conn c A B, i => (if isAnd c i then 1 else 0) + A.andCount i + B.andCount i

def Seq.andCount (Γ : Seq α) : Nat := (Γ.map fun x => x.1.andCount x.2).sum

/-- How often side `s` occurs among the links on atom `a` in a list of leaves. -/
def lc (L : List (α × LinkType)) (a : α) (s : Side) : Nat :=
  (L.map fun l => if l.1 = a then l.2.count s else 0).sum

theorem perm_sum_map {γ : Type} (f : γ → Nat) {l1 l2 : List γ} (h : l1.Perm l2) :
    (l1.map f).sum = (l2.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem count_link (T : LinkType) (p a : α) (s : Side) :
    (T.inst (Fm.atom p)).atomSides.count (a, s) = lc [(p, T)] a s := by
  induction T with
  | nil => simp [LinkType.inst, Seq.atomSides, lc]
  | cons i T ih =>
    simp only [LinkType.inst, Seq.atomSides, lc] at ih ⊢
    simp only [List.map_cons, List.flatMap_cons, Fm.atomSides, List.count_append] at ih ⊢
    rw [ih]
    by_cases ha : p = a <;> by_cases hs : i = s <;> simp_all <;> omega

omit [DecidableEq α] in
theorem andCount_link (T : LinkType) (p : α) : (T.inst (Fm.atom p)).andCount = 0 := by
  induction T with
  | nil => rfl
  | cons i T ih => simpa [LinkType.inst, Seq.andCount, Fm.andCount] using ih

/-- Step 2. In a cut-free derivation that uses only links (no other added rule, no Mix),
the axioms and links at its leaves account for every atom occurrence of the conclusion,
and there is exactly one more of them than "and" connectives in the conclusion. -/
theorem DerivCF.leaves {E : Ext} (hrule : ∀ R, ¬ E.rule R) (hmix : E.mix = false)
    (hne : ∀ T, E.link T → T ≠ []) {Γ : Seq α} (d : DerivCF E Γ) :
    ∃ L : List (α × LinkType),
      (∀ l ∈ L, l.2 ≠ [] ∧ (l.2.balanced = true ∨ E.link l.2)) ∧
      (∀ a s, Γ.atomSides.count (a, s) = lc L a s) ∧
      L.length = Γ.andCount + 1 := by
  induction d with
  | @exch Γ Δ h _ ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih
    refine ⟨L, h1, fun a s => ?_, ?_⟩
    · rw [← h2]; simp only [Seq.atomSides, List.count_flatMap]; exact (perm_sum_map _ h).symm
    · rw [h3]; simp only [Seq.andCount]; rw [perm_sum_map _ h]
  | ax p i =>
    refine ⟨[(p, [i, i + 2])], ?_, ?_, rfl⟩
    · intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      exact ⟨by simp, Or.inl ((by decide : ∀ i : Side, LinkType.balanced [i, i + 2] = true) i)⟩
    · intro a s
      have hne2 : ∀ i : Side, i + 2 ≠ i := by decide
      have h2 := hne2 i
      by_cases ha : p = a <;> by_cases hs : i = s <;> by_cases hs2 : i + 2 = s <;>
        simp_all [Seq.atomSides, Fm.atomSides, lc]
  | negI _ ih => exact ih
  | negE _ ih => exact ih
  | halfI _ ih => exact ih
  | halfE _ ih => exact ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    obtain ⟨L1, a1, b1, c1⟩ := ih₁
    obtain ⟨L2, a2, b2, c2⟩ := ih₂
    refine ⟨L1 ++ L2, fun l hl => ?_, fun a s => ?_, ?_⟩
    · rcases List.mem_append.mp hl with hl | hl
      · exact a1 l hl
      · exact a2 l hl
    · have e1 := b1 a s
      have e2 := b2 a s
      simp only [Seq.atomSides, List.flatMap_cons, List.flatMap_append, Fm.atomSides,
        List.count_append, lc, List.map_append, List.sum_append] at e1 e2 ⊢
      omega
    · simp only [Seq.andCount, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        Fm.andCount, h, ite_true, List.length_append] at c1 c2 ⊢
      omega
  | @orR Γ c A B i h _ ih =>
    obtain ⟨L, a1, b1, c1⟩ := ih
    refine ⟨L, a1, fun a s => ?_, ?_⟩
    · have e := b1 a s
      simp only [Seq.atomSides, List.flatMap_cons, Fm.atomSides, List.count_append] at e ⊢
      omega
    · simp only [Seq.andCount, List.map_cons, List.sum_cons, Fm.andCount, h] at c1 ⊢
      simp only [Bool.false_eq_true, ite_false] at c1 ⊢
      omega
  | @link T p hT =>
    refine ⟨[(p, T)], ?_, fun a s => count_link T p a s, ?_⟩
    · intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      exact ⟨hne T hT, Or.inr hT⟩
    · simp [andCount_link]
  | rule σ ρ hr _ _ => exact absurd hr (hrule _)
  | mix hm _ _ _ _ => rw [hmix] at hm; cases hm

/-! ## Step 3: no link is unbalanced -/

omit [DecidableEq α] in
theorem len_counts (T : LinkType) : T.length = T.count 0 + T.count 1 + T.count 2 + T.count 3 := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl <;> simp [ih] <;> omega

/-- The number of leaves on atom `a`, and the total size of their links. -/
def nA (L : List (α × LinkType)) (a : α) : Nat := (L.map fun l => if l.1 = a then 1 else 0).sum
def lenA (L : List (α × LinkType)) (a : α) : Nat :=
  (L.map fun l => if l.1 = a then l.2.length else 0).sum

theorem lenA_eq (L : List (α × LinkType)) (a : α) :
    lenA L a = lc L a 0 + lc L a 1 + lc L a 2 + lc L a 3 := by
  induction L with
  | nil => simp [lenA, lc]
  | cons l L ih =>
    simp only [lenA, lc, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : l.1 = a
    · simp only [h, ite_true]; rw [len_counts l.2]; omega
    · simp only [h, ite_false]; omega

theorem lc_ge (L : List (α × LinkType)) (a : α) (s : Side) {l : α × LinkType} (hl : l ∈ L)
    (h : l.1 = a) : l.2.count s ≤ lc L a s := by
  induction L with
  | nil => simp at hl
  | cons l' L ih =>
    simp only [lc, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hl with rfl | hl
    · simp [h]
    · have := ih hl; omega

theorem nA_le_lenA (L : List (α × LinkType)) (a : α) (hpos : ∀ l ∈ L, 1 ≤ l.2.length) :
    nA L a ≤ lenA L a := by
  induction L with
  | nil => simp [nA, lenA]
  | cons l L ih =>
    simp only [nA, lenA, List.map_cons, List.sum_cons] at ih ⊢
    have := ih (fun l' hl' => hpos l' (List.mem_cons_of_mem _ hl'))
    have hl := hpos l (by simp)
    by_cases h : l.1 = a <;> simp only [h, ite_true, ite_false] <;> omega

theorem lenA_ge (L : List (α × LinkType)) (a : α) (hpos : ∀ l ∈ L, 1 ≤ l.2.length)
    {l : α × LinkType} (hl : l ∈ L) (h : l.1 = a) : l.2.length + nA L a ≤ lenA L a + 1 := by
  induction L with
  | nil => simp at hl
  | cons l' L ih =>
    simp only [nA, lenA, List.map_cons, List.sum_cons] at ih ⊢
    have hpos' : ∀ l ∈ L, 1 ≤ l.2.length := fun l' hl' => hpos l' (List.mem_cons_of_mem _ hl')
    rcases List.mem_cons.mp hl with rfl | hl
    · have := nA_le_lenA L a hpos'
      simp only [nA, lenA] at this
      simp only [h, ite_true]; omega
    · have := ih hpos' hl
      have h1 := hpos l' (by simp)
      by_cases h' : l'.1 = a <;> simp only [h', ite_true, ite_false] <;> omega

theorem lc_bal (L : List (α × LinkType)) (a : α)
    (hb : ∀ l ∈ L, l.1 = a → l.2.balanced = true) :
    lc L a 0 = lc L a 2 ∧ lc L a 1 = lc L a 3 := by
  induction L with
  | nil => simp [lc]
  | cons l L ih =>
    have ih' := ih (fun l' hl' h' => hb l' (List.mem_cons_of_mem _ hl') h')
    simp only [lc, List.map_cons, List.sum_cons] at ih' ⊢
    by_cases h : l.1 = a
    · have hbl := hb l (by simp) h
      simp only [LinkType.balanced, Bool.and_eq_true, beq_iff_eq] at hbl
      simp only [h, ite_true]; omega
    · simp only [h, ite_false]; omega

theorem len_split (L : List (α × LinkType)) (p q : α) (hpq : p ≠ q) :
    L.length = nA L p + nA L q + (L.map fun l => if l.1 = p ∨ l.1 = q then 0 else 1).sum := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [nA, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    by_cases hp : l.1 = p
    · simp [hp, hpq]; omega
    · by_cases hq : l.1 = q
      · simp [hq, Ne.symm hpq]; omega
      · simp [hp, hq]; omega

/-- The heart of step 3: when a link of type T is unbalanced and every shorter leaf is
balanced, ⊢ (p • q)@T has at most two leaves, one for p and one for q. -/
theorem leaves_le_two (T : LinkType) (hTb : T.balanced = false) (p q : α) (hpq : p ≠ q)
    (L : List (α × LinkType))
    (hL : ∀ l ∈ L, l.2 ≠ [] ∧ (l.2.length < T.length → l.2.balanced = true))
    (hc : ∀ a s, lc L a s = if a = p ∨ a = q then T.count s else 0) : L.length ≤ 2 := by
  have hpos : ∀ l ∈ L, 1 ≤ l.2.length := fun l hl => by
    have := (hL l hl).1
    cases h : l.2 with
    | nil => exact absurd h this
    | cons _ _ => simp
  have one : ∀ a, (a = p ∨ a = q) → nA L a ≤ 1 := by
    intro a ha
    apply Classical.byContradiction
    intro hmany
    have hlen : lenA L a = T.length := by
      rw [lenA_eq, hc, hc, hc, hc]; simp only [ha, ite_true]; rw [len_counts]
    have hshort : ∀ l ∈ L, l.1 = a → l.2.balanced = true := fun l hl hla =>
      (hL l hl).2 (by have := lenA_ge L a hpos hl hla; omega)
    obtain ⟨h0, h1⟩ := lc_bal L a hshort
    rw [hc, hc] at h0 h1
    simp only [ha, ite_true] at h0 h1
    simp [LinkType.balanced, h0, h1] at hTb
  have none : (L.map fun l => if l.1 = p ∨ l.1 = q then 0 else 1).sum = 0 := by
    have key : ∀ l ∈ L, (if l.1 = p ∨ l.1 = q then 0 else 1) = 0 := by
      intro l hl
      by_cases h : l.1 = p ∨ l.1 = q
      · simp [h]
      · exfalso
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil l.2 (hL l hl).1
        have h1 : 0 < l.2.count s := List.count_pos_iff.mpr hs
        have h2 := lc_ge L l.1 s hl rfl
        rw [hc] at h2
        simp only [h, ite_false] at h2
        omega
    clear one hpos hc hL
    induction L with
    | nil => rfl
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [key l (by simp), ih (fun l' hl' => key l' (List.mem_cons_of_mem _ hl'))]
  have := len_split L p q hpq
  have h1 := one p (Or.inl rfl)
  have h2 := one q (Or.inr rfl)
  omega

theorem count_S (T : LinkType) (c : Conn) (p q : α) (hpq : p ≠ q) (a : α) (s : Side) :
    (T.inst (Fm.conn c (Fm.atom p) (Fm.atom q))).atomSides.count (a, s) =
      if a = p ∨ a = q then T.count s else 0 := by
  induction T with
  | nil => simp [LinkType.inst, Seq.atomSides]
  | cons i T ih =>
    simp only [LinkType.inst, Seq.atomSides] at ih ⊢
    simp only [List.map_cons, List.flatMap_cons, Fm.atomSides, List.count_append] at ih ⊢
    rw [ih]
    have hqp := Ne.symm hpq
    by_cases hp : a = p <;> by_cases hq : a = q <;> by_cases hs : i = s <;>
      simp_all [List.count_cons] <;>
      first | omega | exact ⟨fun h => hp h.symm, fun h => hq h.symm⟩

omit [DecidableEq α] in
theorem andCount_tp (T : LinkType) (p q : α) :
    (T.inst (Fm.conn 0 (Fm.atom p) (Fm.atom q))).andCount +
      (T.inst (Fm.conn 2 (Fm.atom p) (Fm.atom q))).andCount = T.length := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    have h : ∀ i : Side, (if isAnd 0 i then 1 else 0) + (if isAnd 2 i then 1 else 0) = 1 := by
      decide
    have hi := h i
    simp only [LinkType.inst, Seq.andCount, List.map_cons, List.sum_cons, Fm.andCount,
      List.length_cons] at ih ⊢
    omega

/-! ## The theorem -/

/-- Steps 1 to 3: in a calculus that adds only links, schematic, with cut-elimination and
conservative over MLL, every link is balanced. Two distinct atoms are needed. -/
theorem links_balanced {E : Ext} (p q : α) (hpq : p ≠ q) (hrule : ∀ R, ¬ E.rule R)
    (hmix : E.mix = false) (hsch : E.Schematic α) (hce : E.CutElim α)
    (hcons : E.Conservative α) : (∀ T, E.link T → T.balanced = true) ∧ (∀ T, E.link T → T ≠ []) := by
  have hne : ∀ T, E.link T → T ≠ [] := by
    intro T hT h
    subst h
    have d : DerivX E ([] : Seq α) := DerivX.link p hT
    exact MLL.Deriv.not_empty ((hcons [] []).mp (by simpa using d))
  have hbal : ∀ n T, T.length ≤ n → E.link T → T.balanced = true := by
    intro n
    induction n with
    | zero => intro T hl hT; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) (hne T hT)
    | succ n ih =>
      intro T hl hT
      by_cases h2 : T.length ≤ 2
      · exact small_link_balanced p hsch hcons hT h2
      · apply Classical.byContradiction
        intro hb
        have hb' : T.balanced = false := by simpa using hb
        have key : ∀ c : Conn, (T.inst (Fm.conn c (Fm.atom p) (Fm.atom q))).andCount ≤ 1 := by
          intro c
          obtain ⟨L, hL1, hL2, hL3⟩ :=
            DerivCF.leaves hrule hmix hne (hce _ (hsch T hT (Fm.conn c (Fm.atom p) (Fm.atom q))))
          have hle := leaves_le_two T hb' p q hpq L
            (fun l hl => ⟨(hL1 l hl).1, fun hlt => by
              rcases (hL1 l hl).2 with hbl | hlk
              · exact hbl
              · exact ih l.2 (by omega) hlk⟩)
            (fun a s => by rw [← hL2]; exact count_S T c p q hpq a s)
          omega
        have k0 := key 0
        have k2 := key 2
        have := andCount_tp T p q
        omega
  exact ⟨fun T hT => hbal _ T (Nat.le_refl _) hT, hne⟩

/-- Theorem of section 8.4, with step 4 by the lemma of section 8.5. -/
theorem theorem_8_4 {E : Ext} (p q : α) (hpq : p ≠ q) (hrule : ∀ R, ¬ E.rule R)
    (hmix : E.mix = false) (hsch : E.Schematic α) (hce : E.CutElim α)
    (hcons : E.Conservative α) : (∀ T, E.link T → T.balanced = true) ∧ ¬ E.LinksHalves α := by
  have h := links_balanced p q hpq hrule hmix hsch hce hcons
  exact ⟨h.1, no_linking_without_odd_move h.1 (fun R hR => absurd hR (hrule R))⟩

/-- The same theorem, with step 4 by the paper's route through MLL with Mix. -/
theorem theorem_8_4' {E : Ext} (p q : α) (hpq : p ≠ q) (hrule : ∀ R, ¬ E.rule R)
    (hmix : E.mix = false) (hsch : E.Schematic α) (hce : E.CutElim α)
    (hcons : E.Conservative α) : (∀ T, E.link T → T.balanced = true) ∧ ¬ E.LinksHalves α := by
  have h := links_balanced p q hpq hrule hmix hsch hce hcons
  exact ⟨h.1, no_linking_balanced_links hrule (fun T hT => ⟨h.1 T hT, h.2 T hT⟩)⟩

end FourSided
