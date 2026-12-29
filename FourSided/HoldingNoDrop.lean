/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Holding

/-!
Self-Duality and Half-Duality, section 15: holding without dropping.

Linear logic lets a held formula be dropped (weakening on ?). Here both calculi lose that
one rule: in linear logic, ? may be derelicted and contracted but never dropped; with the
mark, a held formula may be derelicted and copied on its own side but never dropped. The
identity still holds for every formula, without dropping, and every derivation with the
mark still translates rule by rule (the forward half), now into linear logic without
weakening. Each calculus without dropping is contained in the calculus with it.
-/

namespace FourSided

namespace ML

/-- Derivability without weakening: cut, dereliction, contraction and promotion. -/
inductive DerivND : List (ML β) → Prop where
  | exch {Γ Δ : List (ML β)} : Γ.Perm Δ → DerivND Γ → DerivND Δ
  | ax (a : β) : DerivND [pos a, neg a]
  | tensorR {Γ Δ : List (ML β)} {A B : ML β} :
      DerivND (A :: Γ) → DerivND (B :: Δ) → DerivND (ML.tensor A B :: (Γ ++ Δ))
  | parR {Γ : List (ML β)} {A B : ML β} :
      DerivND (A :: B :: Γ) → DerivND (ML.par A B :: Γ)
  | cut {Γ Δ : List (ML β)} {A : ML β} :
      DerivND (A :: Γ) → DerivND (dual A :: Δ) → DerivND (Γ ++ Δ)
  | der {Γ : List (ML β)} {A : ML β} : DerivND (A :: Γ) → DerivND (ML.quest A :: Γ)
  | contr {Γ : List (ML β)} {A : ML β} :
      DerivND (ML.quest A :: ML.quest A :: Γ) → DerivND (ML.quest A :: Γ)
  | prom {Γ : List (ML β)} {A : ML β} :
      (∀ B ∈ Γ, ∃ C, B = ML.quest C) → DerivND (A :: Γ) → DerivND (ML.bang A :: Γ)

/-- Without dropping is contained in with dropping. -/
theorem DerivND.toDeriv {Γ : List (ML β)} (d : DerivND Γ) : Deriv Γ := by
  induction d with
  | exch h _ ih => exact Deriv.exch h ih
  | ax a => exact Deriv.ax a
  | tensorR _ _ ih₁ ih₂ => exact Deriv.tensorR ih₁ ih₂
  | parR _ ih => exact Deriv.parR ih
  | cut _ _ ih₁ ih₂ => exact Deriv.cut ih₁ ih₂
  | der _ ih => exact Deriv.der ih
  | contr _ ih => exact Deriv.contr ih
  | prom h _ ih => exact Deriv.prom h ih

/-- The identity holds for every formula, without dropping. -/
theorem DerivND.id (A : ML β) : DerivND [A, dual A] := by
  induction A with
  | pos a => exact DerivND.ax a
  | neg a => exact DerivND.exch (List.Perm.swap _ _ []) (DerivND.ax a)
  | tensor A B ihA ihB =>
    have h1 : DerivND (tensor A B :: ([dual A] ++ [dual B])) := DerivND.tensorR ihA ihB
    have h2 : DerivND (dual A :: dual B :: [tensor A B]) :=
      DerivND.exch (List.perm_append_comm (l₁ := [tensor A B]) (l₂ := [dual A, dual B])) h1
    exact DerivND.exch (List.Perm.swap _ _ []) (DerivND.parR h2)
  | par A B ihA ihB =>
    have hA : DerivND [dual A, A] := DerivND.exch (List.Perm.swap _ _ []) ihA
    have hB : DerivND [dual B, B] := DerivND.exch (List.Perm.swap _ _ []) ihB
    have h1 : DerivND (tensor (dual A) (dual B) :: ([A] ++ [B])) := DerivND.tensorR hA hB
    have h2 : DerivND (A :: B :: [tensor (dual A) (dual B)]) :=
      DerivND.exch (List.perm_append_comm (l₁ := [tensor (dual A) (dual B)]) (l₂ := [A, B])) h1
    exact DerivND.parR h2
  | bang A ih =>
    have h1 : DerivND [dual A, A] := DerivND.exch (List.Perm.swap _ _ []) ih
    have h2 : DerivND [quest (dual A), A] := DerivND.der h1
    have h3 : DerivND [A, quest (dual A)] := DerivND.exch (List.Perm.swap _ _ []) h2
    exact DerivND.prom (by intro B hB; simp at hB; exact ⟨_, hB⟩) h3
  | quest A ih =>
    have h1 : DerivND [quest A, dual A] := DerivND.der ih
    have h2 : DerivND [dual A, quest A] := DerivND.exch (List.Perm.swap _ _ []) h1
    have h3 : DerivND [bang (dual A), quest A] :=
      DerivND.prom (by intro B hB; simp at hB; exact ⟨_, hB⟩) h2
    exact DerivND.exch (List.Perm.swap _ _ []) h3

end ML

/-- Derivability with the mark, without dropping: on a held side, dereliction and
contraction with a copy on the same side; on a boxed side, the box, when every other
formula is held. -/
inductive HDerivND : HSeq α → Prop where
  | exch {Γ Δ : HSeq α} : Γ.Perm Δ → HDerivND Γ → HDerivND Δ
  | ax (p : α) (i : Side) : HDerivND [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDerivND ((A, i + 2) :: Γ) → HDerivND ((.neg A, i) :: Γ)
  | negE {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDerivND ((.neg A, i) :: Γ) → HDerivND ((A, i + 2) :: Γ)
  | halfI {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDerivND ((A, i + 1) :: Γ) → HDerivND ((.half A, i) :: Γ)
  | halfE {Γ : HSeq α} {A : HFm α} {i : Side} :
      HDerivND ((.half A, i) :: Γ) → HDerivND ((A, i + 1) :: Γ)
  | andR {Γ Δ : HSeq α} {c : Conn} {A B : HFm α} {i : Side} :
      isAnd c i = true → HDerivND ((A, i) :: Γ) → HDerivND ((B, i) :: Δ) →
      HDerivND ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : HSeq α} {c : Conn} {A B : HFm α} {i : Side} :
      isAnd c i = false → HDerivND ((A, i) :: (B, i) :: Γ) →
      HDerivND ((.conn c A B, i) :: Γ)
  | cut {Γ Δ : HSeq α} {A : HFm α} {i : Side} :
      HDerivND ((A, i) :: Γ) → HDerivND ((A, i + 2) :: Δ) → HDerivND (Γ ++ Δ)
  | der {Γ : HSeq α} {A : HFm α} {m : Fin 4} {i : Side} :
      isBox m i = false → HDerivND ((A, i) :: Γ) → HDerivND ((.mark m A, i) :: Γ)
  | contr {Γ : HSeq α} {A : HFm α} {m : Fin 4} {i : Side} :
      isBox m i = false → HDerivND ((.mark m A, i) :: (.mark m A, i) :: Γ) →
      HDerivND ((.mark m A, i) :: Γ)
  | box {Γ : HSeq α} {A : HFm α} {m : Fin 4} {i : Side} :
      isBox m i = true → (∀ x ∈ Γ, Held x) → HDerivND ((A, i) :: Γ) →
      HDerivND ((.mark m A, i) :: Γ)

/-- Without dropping is contained in with dropping. -/
theorem HDerivND.toHDeriv {Γ : HSeq α} (d : HDerivND Γ) : HDeriv Γ := by
  induction d with
  | exch h _ ih => exact HDeriv.exch h ih
  | ax p i => exact HDeriv.ax p i
  | negI _ ih => exact HDeriv.negI ih
  | negE _ ih => exact HDeriv.negE ih
  | halfI _ ih => exact HDeriv.halfI ih
  | halfE _ ih => exact HDeriv.halfE ih
  | andR h _ _ ih₁ ih₂ => exact HDeriv.andR h ih₁ ih₂
  | orR h _ ih => exact HDeriv.orR h ih
  | cut _ _ ih₁ ih₂ => exact HDeriv.cut ih₁ ih₂
  | der h _ ih => exact HDeriv.der h ih
  | contr h _ ih => exact HDeriv.contr h ih
  | box h hΓ _ ih => exact HDeriv.box h hΓ ih

/-- Every derivation with the mark and without dropping translates, rule by rule, into
linear logic without weakening on twice the atoms. -/
theorem HDerivND.translate {Γ : HSeq α} (d : HDerivND Γ) : ML.DerivND (htrSeq Γ) := by
  induction d with
  | exch h _ ih => exact ML.DerivND.exch (h.map _) ih
  | ax p i =>
    show ML.DerivND [htr (.atom p) i, htr (.atom p) (i + 2)]
    rw [htr_add_two]; exact ML.DerivND.id _
  | negI _ ih => exact ih
  | negE _ ih => exact ih
  | halfI _ ih => exact ih
  | halfE _ ih => exact ih
  | @andR Γ Δ c A B i h _ _ ih₁ ih₂ =>
    show ML.DerivND (htr (.conn c A B) i :: htrSeq (Γ ++ Δ))
    rw [show htr (.conn c A B) i = ML.tensor (htr A i) (htr B i) by simp [htr, h]]
    simp only [htrSeq, List.map_append]
    exact ML.DerivND.tensorR ih₁ ih₂
  | @orR Γ c A B i h _ ih =>
    show ML.DerivND (htr (.conn c A B) i :: htrSeq Γ)
    rw [show htr (.conn c A B) i = ML.par (htr A i) (htr B i) by simp [htr, h]]
    exact ML.DerivND.parR ih
  | @cut Γ Δ A i _ _ ih₁ ih₂ =>
    show ML.DerivND (htrSeq (Γ ++ Δ))
    have h₂ : ML.DerivND (ML.dual (htr A i) :: htrSeq Δ) := by
      rw [← htr_add_two]; exact ih₂
    simp only [htrSeq, List.map_append]
    exact ML.DerivND.cut ih₁ h₂
  | @der Γ A m i h _ ih =>
    show ML.DerivND (htr (.mark m A) i :: htrSeq Γ)
    rw [show htr (.mark m A) i = ML.quest (htr A i) by simp [htr, h]]
    exact ML.DerivND.der ih
  | @contr Γ A m i h _ ih =>
    have e : htr (.mark m A) i = ML.quest (htr A i) := by simp [htr, h]
    have ih' : ML.DerivND (htr (.mark m A) i :: htr (.mark m A) i :: htrSeq Γ) := ih
    show ML.DerivND (htr (.mark m A) i :: htrSeq Γ)
    rw [e] at ih' ⊢
    exact ML.DerivND.contr ih'
  | @box Γ A m i h hΓ _ ih =>
    show ML.DerivND (htr (.mark m A) i :: htrSeq Γ)
    rw [show htr (.mark m A) i = ML.bang (htr A i) by simp [htr, h]]
    refine ML.DerivND.prom ?_ ih
    intro B hB
    simp only [htrSeq, List.mem_map] at hB
    obtain ⟨x, hx, rfl⟩ := hB
    exact held_htr x (hΓ x hx)

end FourSided
