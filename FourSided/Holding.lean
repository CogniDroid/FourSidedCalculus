/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus

/-!
Self-Duality and Half-Duality, section 15: holding as a mark that depends on the side.

Like the connectives of section 3.3, the mark μₘ has a rule that depends on the side it
sits on: on two neighbouring sides it is a box (linear logic's !), on the other two it is
held (linear logic's ?). The half-step turns it one side and negation two, so ! and ?
swap under negation. A held formula may be copied on its own side; there is no rule that
merges a formula with a copy on another side.

The translation of section 4.2 carries over, now into linear logic with ! and ? on twice
the atoms. Here: the translation, that a formula two sides on translates to the dual,
and that every derivation translates rule by rule (the forward half).
-/

namespace FourSided

/-! ## Linear logic with ! and ? -/

/-- One-sided formulas of linear logic with ⊗, ⅋, ! and ?. -/
inductive ML (β : Type) where
  | pos : β → ML β
  | neg : β → ML β
  | tensor : ML β → ML β → ML β
  | par : ML β → ML β → ML β
  | bang : ML β → ML β
  | quest : ML β → ML β
  deriving DecidableEq, Repr

namespace ML

variable {β : Type}

/-- Linear negation. -/
def dual : ML β → ML β
  | pos a => neg a
  | neg a => pos a
  | tensor A B => par (dual A) (dual B)
  | par A B => tensor (dual A) (dual B)
  | bang A => quest (dual A)
  | quest A => bang (dual A)

/-- Derivability, with cut, dereliction, weakening, contraction and promotion. -/
inductive Deriv : List (ML β) → Prop where
  | exch {Γ Δ : List (ML β)} : Γ.Perm Δ → Deriv Γ → Deriv Δ
  | ax (a : β) : Deriv [pos a, neg a]
  | tensorR {Γ Δ : List (ML β)} {A B : ML β} :
      Deriv (A :: Γ) → Deriv (B :: Δ) → Deriv (ML.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (ML β)} {A B : ML β} :
      Deriv (A :: B :: Γ) → Deriv (ML.par A B :: Γ)
  | cut {Γ Δ : List (ML β)} {A : ML β} :
      Deriv (A :: Γ) → Deriv (dual A :: Δ) → Deriv (Γ ++ Δ)
  | der {Γ : List (ML β)} {A : ML β} : Deriv (A :: Γ) → Deriv (ML.quest A :: Γ)
  | weak {Γ : List (ML β)} {A : ML β} : Deriv Γ → Deriv (ML.quest A :: Γ)
  | contr {Γ : List (ML β)} {A : ML β} :
      Deriv (ML.quest A :: ML.quest A :: Γ) → Deriv (ML.quest A :: Γ)
  | prom {Γ : List (ML β)} {A : ML β} :
      (∀ B ∈ Γ, ∃ C, B = ML.quest C) → Deriv (A :: Γ) → Deriv (ML.bang A :: Γ)

/-- The identity holds for every formula. -/
theorem Deriv.id (A : ML β) : Deriv [A, dual A] := by
  induction A with
  | pos a => exact Deriv.ax a
  | neg a => exact Deriv.exch (List.Perm.swap _ _ []) (Deriv.ax a)
  | tensor A B ihA ihB =>
    have h1 : Deriv (tensor A B :: ([dual A] ++ [dual B])) := Deriv.tensorR ihA ihB
    have h2 : Deriv (dual A :: dual B :: [tensor A B]) :=
      Deriv.exch (List.perm_append_comm (l₁ := [tensor A B]) (l₂ := [dual A, dual B])) h1
    exact Deriv.exch (List.Perm.swap _ _ []) (Deriv.parR h2)
  | par A B ihA ihB =>
    have hA : Deriv [dual A, A] := Deriv.exch (List.Perm.swap _ _ []) ihA
    have hB : Deriv [dual B, B] := Deriv.exch (List.Perm.swap _ _ []) ihB
    have h1 : Deriv (tensor (dual A) (dual B) :: ([A] ++ [B])) := Deriv.tensorR hA hB
    have h2 : Deriv (A :: B :: [tensor (dual A) (dual B)]) :=
      Deriv.exch (List.perm_append_comm (l₁ := [tensor (dual A) (dual B)]) (l₂ := [A, B])) h1
    exact Deriv.parR h2
  | bang A ih =>
    have h1 : Deriv [dual A, A] := Deriv.exch (List.Perm.swap _ _ []) ih
    have h2 : Deriv [quest (dual A), A] := Deriv.der h1
    have h3 : Deriv [A, quest (dual A)] := Deriv.exch (List.Perm.swap _ _ []) h2
    exact Deriv.prom (by intro B hB; simp at hB; exact ⟨_, hB⟩) h3
  | quest A ih =>
    have h1 : Deriv [quest A, dual A] := Deriv.der ih
    have h2 : Deriv [dual A, quest A] := Deriv.exch (List.Perm.swap _ _ []) h1
    have h3 : Deriv [bang (dual A), quest A] :=
      Deriv.prom (by intro B hB; simp at hB; exact ⟨_, hB⟩) h2
    exact Deriv.exch (List.Perm.swap _ _ []) h3

end ML

/-! ## The four-sided calculus with the mark -/

/-- Formulas with the mark μₘ. -/
inductive HFm (α : Type) where
  | atom : α → HFm α
  | neg : HFm α → HFm α
  | half : HFm α → HFm α
  | conn : Conn → HFm α → HFm α → HFm α
  | mark : Fin 4 → HFm α → HFm α
  deriving DecidableEq, Repr

/-- The mark `m` on side `i`: `true` for a box (!), `false` for held (?). -/
def isBox (m : Fin 4) (i : Side) : Bool := (m + i).val < 2

/-- Opposite kinds on opposite sides: negation swaps ! and ?. -/
theorem isBox_add_two (m i : Fin 4) : isBox m (i + 2) = !isBox m i := by
  revert m i; decide

/-- Moving the mark one side turns it into the next mark. -/
theorem isBox_add_one (m i : Fin 4) : isBox m (i + 1) = isBox (m + 1) i := by
  revert m i; decide

/-- With the first mark, the finite context {0, 1} is boxed and the infinite one {2, 3}
held. -/
theorem isBox_zero :
    [isBox 0 0, isBox 0 1, isBox 0 2, isBox 0 3] = [true, true, false, false] := by
  decide

abbrev HSeq (α : Type) := List (HFm α × Side)

variable {α : Type}

/-- A formula on a side is held when it is a mark that is held there. -/
def Held : HFm α × Side → Prop
  | (.mark m _, i) => isBox m i = false
  | _ => False

/-- Derivability: the rules of section 3.2, and for the mark: on a held side,
dereliction, weakening and contraction with a copy on the same side; on a boxed side,
the box, when every other formula is held. -/
inductive HDeriv : HSeq α → Prop where
  | exch {Γ Δ : HSeq α} : Γ.Perm Δ → HDeriv Γ → HDeriv Δ
  | ax (p : α) (i : Side) : HDeriv [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDeriv ((A, i + 2) :: Γ) → HDeriv ((.neg A, i) :: Γ)
  | negE {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDeriv ((.neg A, i) :: Γ) → HDeriv ((A, i + 2) :: Γ)
  | halfI {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDeriv ((A, i + 1) :: Γ) → HDeriv ((.half A, i) :: Γ)
  | halfE {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDeriv ((.half A, i) :: Γ) → HDeriv ((A, i + 1) :: Γ)
  | andR {Γ Δ : HSeq α} {c : Conn} {A B : HFm α} {i : Side} :
      isAnd c i = true → HDeriv ((A, i) :: Γ) → HDeriv ((B, i) :: Δ) →
      HDeriv ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : HSeq α} {c : Conn} {A B : HFm α} {i : Side} :
      isAnd c i = false → HDeriv ((A, i) :: (B, i) :: Γ) → HDeriv ((.conn c A B, i) :: Γ)
  | cut {Γ Δ : HSeq α} {A : HFm α} {i : Side} :
      HDeriv ((A, i) :: Γ) → HDeriv ((A, i + 2) :: Δ) → HDeriv (Γ ++ Δ)
  | der {Γ : HSeq α} {A : HFm α} {m : Fin 4} {i : Side} :
      isBox m i = false → HDeriv ((A, i) :: Γ) → HDeriv ((.mark m A, i) :: Γ)
  | weak {Γ : HSeq α} {A : HFm α} {m : Fin 4} {i : Side} :
      isBox m i = false → HDeriv Γ → HDeriv ((.mark m A, i) :: Γ)
  | contr {Γ : HSeq α} {A : HFm α} {m : Fin 4} {i : Side} :
      isBox m i = false → HDeriv ((.mark m A, i) :: (.mark m A, i) :: Γ) →
      HDeriv ((.mark m A, i) :: Γ)
  | box {Γ : HSeq α} {A : HFm α} {m : Fin 4} {i : Side} :
      isBox m i = true → (∀ x ∈ Γ, Held x) → HDeriv ((A, i) :: Γ) →
      HDeriv ((.mark m A, i) :: Γ)

/-! ## The translation -/

/-- An atom on side 0, 1, 2 or 3 becomes p, p′, ∼p or ∼p′, as in section 4.2. -/
def htrAtom (p : α) (i : Side) : ML (α × Bool) :=
  if i.val < 2 then .pos (p, decide (i.val % 2 = 1)) else .neg (p, decide (i.val % 2 = 1))

/-- The translation of section 4.2 with the mark: a mark becomes ! or ? by its rule on
the side where it sits. -/
def htr : HFm α → Side → ML (α × Bool)
  | .atom p, i => htrAtom p i
  | .neg A, i => htr A (i + 2)
  | .half A, i => htr A (i + 1)
  | .conn c A B, i =>
    if isAnd c i then .tensor (htr A i) (htr B i) else .par (htr A i) (htr B i)
  | .mark m A, i => if isBox m i then .bang (htr A i) else .quest (htr A i)

/-- hμₘA and μₘ₊₁hA sit the same way on every side. -/
theorem htr_half_mark (m : Fin 4) (A : HFm α) (i : Side) :
    htr (.half (.mark m A)) i = htr (.mark (m + 1) (.half A)) i := by
  simp only [htr, isBox_add_one]

/-- ∼μₘA and μₘ₊₂∼A sit the same way on every side. -/
theorem htr_neg_mark (m : Fin 4) (A : HFm α) (i : Side) :
    htr (.neg (.mark m A)) i = htr (.mark (m + 2) (.neg A)) i := by
  have h : ∀ m i : Fin 4, isBox m (i + 2) = isBox (m + 2) i := by decide
  simp only [htr, h]

private theorem hfin4_cases (i : Side) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

/-- A formula two sides on translates to the dual, the mark included. -/
theorem htr_add_two (A : HFm α) (i : Side) : htr A (i + 2) = ML.dual (htr A i) := by
  induction A generalizing i with
  | atom p =>
    rcases hfin4_cases i with rfl | rfl | rfl | rfl <;> rfl
  | neg A ih => exact ih (i + 2)
  | half A ih =>
    have h : i + 2 + 1 = i + 1 + 2 := by revert i; decide
    show htr A (i + 2 + 1) = ML.dual (htr A (i + 1))
    rw [h]; exact ih (i + 1)
  | conn c A B ihA ihB =>
    simp only [htr, isAnd_add_two, ihA, ihB]
    cases isAnd c i <;> rfl
  | mark m A ih =>
    simp only [htr, isBox_add_two, ih]
    cases isBox m i <;> rfl

/-- The translation of a sequent. -/
def htrSeq (Γ : HSeq α) : List (ML (α × Bool)) := Γ.map fun x => htr x.1 x.2

/-- A held formula translates to a formula under ?. -/
theorem held_htr (x : HFm α × Side) (h : Held x) : ∃ C, htr x.1 x.2 = .quest C := by
  obtain ⟨F, j⟩ := x
  cases F with
  | mark m C =>
    refine ⟨htr C j, ?_⟩
    have h' : isBox m j = false := h
    simp [htr, h']
  | atom _ => exact (h : False).elim
  | neg _ => exact (h : False).elim
  | half _ => exact (h : False).elim
  | conn _ _ _ => exact (h : False).elim

/-- Every derivation with the mark translates, rule by rule, into a derivation in linear
logic with ! and ? on twice the atoms. -/
theorem HDeriv.translate {Γ : HSeq α} (d : HDeriv Γ) : ML.Deriv (htrSeq Γ) := by
  induction d with
  | exch h _ ih => exact ML.Deriv.exch (h.map _) ih
  | ax p i =>
    show ML.Deriv [htr (.atom p) i, htr (.atom p) (i + 2)]
    rw [htr_add_two]; exact ML.Deriv.id _
  | negI _ ih => exact ih
  | negE _ ih => exact ih
  | halfI _ ih => exact ih
  | halfE _ ih => exact ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    show ML.Deriv (htr (.conn c A B) i :: htrSeq (Γ ++ Δ))
    rw [show htr (.conn c A B) i = ML.tensor (htr A i) (htr B i) by simp [htr, h]]
    simp only [htrSeq, List.map_append]
    exact ML.Deriv.tensorR ih₁ ih₂
  | @orR Γ c A B i h _ ih =>
    show ML.Deriv (htr (.conn c A B) i :: htrSeq Γ)
    rw [show htr (.conn c A B) i = ML.par (htr A i) (htr B i) by simp [htr, h]]
    exact ML.Deriv.parR ih
  | @cut Γ Δ A i _ _ ih₁ ih₂ =>
    show ML.Deriv (htrSeq (Γ ++ Δ))
    have h₂ : ML.Deriv (ML.dual (htr A i) :: htrSeq Δ) := by
      rw [← htr_add_two]; exact ih₂
    simp only [htrSeq, List.map_append]
    exact ML.Deriv.cut ih₁ h₂
  | @der Γ A m i h _ ih =>
    show ML.Deriv (htr (.mark m A) i :: htrSeq Γ)
    rw [show htr (.mark m A) i = ML.quest (htr A i) by simp [htr, h]]
    exact ML.Deriv.der ih
  | @weak Γ A m i h _ ih =>
    show ML.Deriv (htr (.mark m A) i :: htrSeq Γ)
    rw [show htr (.mark m A) i = ML.quest (htr A i) by simp [htr, h]]
    exact ML.Deriv.weak ih
  | @contr Γ A m i h _ ih =>
    have e : htr (.mark m A) i = ML.quest (htr A i) := by simp [htr, h]
    have ih' : ML.Deriv (htr (.mark m A) i :: htr (.mark m A) i :: htrSeq Γ) := ih
    show ML.Deriv (htr (.mark m A) i :: htrSeq Γ)
    rw [e] at ih' ⊢
    exact ML.Deriv.contr ih'
  | @box Γ A m i h hΓ _ ih =>
    show ML.Deriv (htr (.mark m A) i :: htrSeq Γ)
    rw [show htr (.mark m A) i = ML.bang (htr A i) by simp [htr, h]]
    refine ML.Deriv.prom ?_ ih
    intro B hB
    simp only [htrSeq, List.mem_map] at hB
    obtain ⟨x, hx, rfl⟩ := hB
    exact held_htr x (hΓ x hx)

end FourSided
