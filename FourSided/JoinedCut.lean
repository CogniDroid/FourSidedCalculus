/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus
import FourSided.JoinedCopy

/-!
Four-Sided Calculus: First Draft, section 8.11 (the joined copy loses cut-elimination).

The calculus of `JoinedCopy.lean` without Mix: the rules of section 3.2 and the crossing
from ⊢ X on side 0 to ⊢ X ⊗ X on side 1. Take P = p ⅋ ∼p and X = P ⊙ P. With a cut the
calculus derives ⊢ P ⊗ X, P, both on side 1. Without cut it does not: a cut-free derivation
either uses no crossing, and then its weight is 2, or it leaves a "twin" X' ⊗ X' in the
conclusion; this sequent has weight 6 and no twin.

Plain Lean, no Mathlib.
-/

namespace FourSided

namespace Joined
variable {α : Type}

/-- Every base derivation is one here. -/
theorem ofDeriv {m : Bool} {Γ : Seq α} (d : Deriv Γ) : DerivJ m Γ := by
  induction d with
  | exch h _ ih => exact DerivJ.exch h ih
  | ax p i => exact DerivJ.ax p i
  | negI _ ih => exact DerivJ.negI ih
  | negE _ ih => exact DerivJ.negE ih
  | halfI _ ih => exact DerivJ.halfI ih
  | halfE _ ih => exact DerivJ.halfE ih
  | andR h _ _ ih1 ih2 => exact DerivJ.andR h ih1 ih2
  | orR h _ ih => exact DerivJ.orR h ih
  | cut _ _ ih1 ih2 => exact DerivJ.cut ih1 ih2

/-- Cut-free derivations with the joined copy, without Mix. -/
inductive DerivJCF : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → DerivJCF Γ → DerivJCF Δ
  | ax (p : α) (i : Side) : DerivJCF [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJCF ((A, i + 2) :: Γ) → DerivJCF ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJCF ((.neg A, i) :: Γ) → DerivJCF ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJCF ((A, i + 1) :: Γ) → DerivJCF ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivJCF ((.half A, i) :: Γ) → DerivJCF ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → DerivJCF ((A, i) :: Γ) → DerivJCF ((B, i) :: Δ) →
      DerivJCF ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → DerivJCF ((A, i) :: (B, i) :: Γ) →
      DerivJCF ((.conn c A B, i) :: Γ)
  | cross {X : Fm α} :
      DerivJCF [(X, (0 : Side))] → DerivJCF [(.conn 0 X X, (1 : Side))]

/-- A formula contains a twin: a ⊗ (connective 0) with two equal parts. -/
def twin [DecidableEq α] : Fm α → Bool
  | .atom _ => false
  | .neg A => twin A
  | .half A => twin A
  | .conn c A B => (decide (c = 0) && decide (A = B)) || twin A || twin B

/-- A cut-free derivation has weight 2, or its conclusion contains a twin. -/
theorem cf_inv [DecidableEq α] {Γ : Seq α} (d : DerivJCF Γ) :
    w Γ = 2 ∨ ∃ x ∈ Γ, twin x.1 = true := by
  induction d with
  | exch h _ ih =>
    rcases ih with e | ⟨x, hx, ht⟩
    · left; rw [← w_perm h]; exact e
    · right; exact ⟨x, h.mem_iff.mp hx, ht⟩
  | ax p i => left; simp [w, atoms, ands]
  | @negI Γ A i _ ih =>
    rcases ih with e | ⟨x, hx, ht⟩
    · left; simp only [w, atoms, ands] at e ⊢; exact e
    · right
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have ht' : twin A = true := ht
        exact ⟨(.neg A, i), by simp, by simp [twin, ht']⟩
      · exact ⟨x, by simp [hx], ht⟩
  | @negE Γ A i _ ih =>
    rcases ih with e | ⟨x, hx, ht⟩
    · left; simp only [w, atoms, ands] at e ⊢; exact e
    · right
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have ht' : twin A = true := by simpa [twin] using ht
        exact ⟨(A, i + 2), by simp, ht'⟩
      · exact ⟨x, by simp [hx], ht⟩
  | @halfI Γ A i _ ih =>
    rcases ih with e | ⟨x, hx, ht⟩
    · left; simp only [w, atoms, ands] at e ⊢; exact e
    · right
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have ht' : twin A = true := ht
        exact ⟨(.half A, i), by simp, by simp [twin, ht']⟩
      · exact ⟨x, by simp [hx], ht⟩
  | @halfE Γ A i _ ih =>
    rcases ih with e | ⟨x, hx, ht⟩
    · left; simp only [w, atoms, ands] at e ⊢; exact e
    · right
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have ht' : twin A = true := by simpa [twin] using ht
        exact ⟨(A, i + 1), by simp, ht'⟩
      · exact ⟨x, by simp [hx], ht⟩
  | @andR Γ Δ c A B i h _ _ ih1 ih2 =>
    rcases ih1 with e1 | ⟨x, hx, ht⟩
    · rcases ih2 with e2 | ⟨y, hy, ht2⟩
      · left
        simp [w, atoms, ands, h, w_append] at e1 e2 ⊢
        omega
      · right
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · have ht' : twin B = true := ht2
          exact ⟨(.conn c A B, i), by simp, by simp [twin, ht']⟩
        · exact ⟨y, by simp [hy], ht2⟩
    · right
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have ht' : twin A = true := ht
        exact ⟨(.conn c A B, i), by simp, by simp [twin, ht']⟩
      · exact ⟨x, by simp [hx], ht⟩
  | @orR Γ c A B i h _ ih =>
    rcases ih with e | ⟨x, hx, ht⟩
    · left
      simp [w, atoms, ands, h] at e ⊢
      omega
    · right
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · have ht' : twin A = true := ht
        exact ⟨(.conn c A B, i), by simp, by simp [twin, ht']⟩
      · have ht' : twin B = true := ht
        exact ⟨(.conn c A B, i), by simp, by simp [twin, ht']⟩
      · exact ⟨x, by simp [hx], ht⟩
  | @cross X _ _ =>
    right
    exact ⟨(.conn 0 X X, 1), by simp, by simp [twin]⟩

/-- With a cut, the calculus derives ⊢ P ⊗ X, P on side 1 (P = p ⅋ ∼p, X = P ⊙ P);
without cut it does not. So the joined copy loses cut-elimination. -/
theorem cut_needed [DecidableEq α] (p : α) :
    let P : Fm α := .conn 2 (.atom p) (.neg (.atom p))
    let X : Fm α := .conn 1 P P
    DerivJ false [(.conn 0 P X, (1 : Side)), (P, (1 : Side))] ∧
      ¬ DerivJCF [(.conn 0 P X, (1 : Side)), (P, (1 : Side))] := by
  intro P X
  constructor
  · -- P on side 0, and X = P ⊙ P on side 0, where ⊙ is an "and"
    have dP : DerivJ false [(P, (0 : Side))] := by
      have a1 : DerivJ false [((.atom p : Fm α), (0 : Side)), (.atom p, (0 : Side) + 2)] :=
        DerivJ.ax p 0
      have a2 : DerivJ false [((.atom p : Fm α), (0 : Side) + 2), (.atom p, (0 : Side))] :=
        DerivJ.exch (List.Perm.swap _ _ []) a1
      have a3 : DerivJ false [((.neg (.atom p) : Fm α), (0 : Side)), (.atom p, (0 : Side))] :=
        DerivJ.negI a2
      have a4 : DerivJ false [((.atom p : Fm α), (0 : Side)), (.neg (.atom p), (0 : Side))] :=
        DerivJ.exch (List.Perm.swap _ _ []) a3
      exact DerivJ.orR (by decide) a4
    have dX : DerivJ false [(X, (0 : Side))] :=
      DerivJ.andR (Γ := []) (Δ := []) (by decide) dP dP
    -- the crossing: X ⊗ X on side 1
    have cr : DerivJ false [(.conn 0 X X, (1 : Side))] := DerivJ.cross dX
    -- X ⊗ X on side 3 next to P ⊗ X and P on side 1, from identities
    have iP : DerivJ false [(P, (1 : Side)), (P, (1 : Side) + 2)] := ofDeriv (Deriv.identity P 1)
    have iP' : DerivJ false [(P, (1 : Side) + 2), (P, (1 : Side))] :=
      DerivJ.exch (List.Perm.swap _ _ []) iP
    have j : DerivJ false ((X, (1 : Side) + 2) :: ([(P, (1 : Side))] ++ [(P, (1 : Side))])) :=
      DerivJ.andR (by decide) iP' iP'
    have jj : DerivJ false [(P, (1 : Side)), (X, (1 : Side) + 2), (P, (1 : Side))] :=
      DerivJ.exch (List.Perm.swap _ _ [(P, (1 : Side))]) j
    have iX : DerivJ false [(X, (1 : Side)), (X, (1 : Side) + 2)] := ofDeriv (Deriv.identity X 1)
    have k : DerivJ false ((.conn 0 P X, (1 : Side)) ::
        ([(X, (1 : Side) + 2), (P, (1 : Side))] ++ [(X, (1 : Side) + 2)])) :=
      DerivJ.andR (by decide) jj iX
    -- reorder to X, X, P ⊗ X, P
    let a : Fm α × Side := (.conn 0 P X, 1)
    let b : Fm α × Side := (X, (1 : Side) + 2)
    let c : Fm α × Side := (P, 1)
    have perm : List.Perm [a, b, c, b] [b, b, a, c] :=
      (List.Perm.swap b a [c, b]).trans
        (List.Perm.cons b ((List.Perm.cons a (List.Perm.swap b c [])).trans
          (List.Perm.swap b a [c])))
    have l0 : DerivJ false [b, b, a, c] := DerivJ.exch perm k
    have l : DerivJ false ((.conn 0 X X, (1 : Side) + 2) :: [a, c]) :=
      DerivJ.orR (by decide) l0
    have e : DerivJ false (([] : Seq α) ++ [(.conn 0 P X, (1 : Side)), (P, (1 : Side))]) :=
      DerivJ.cut cr l
    simpa using e
  · intro d
    rcases cf_inv d with h | ⟨x, hx, ht⟩
    · have h01 : isAnd 0 1 = true := by decide
      have h11 : isAnd 1 1 = false := by decide
      have h21 : isAnd 2 1 = false := by decide
      simp [w, atoms, ands, h01, h11, h21, P, X] at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [twin, P, X] at ht

end Joined

end FourSided
