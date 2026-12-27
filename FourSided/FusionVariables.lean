/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# The order of fusion with variables, for constellations without loops

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`FusionOrder` and `FusionCopies` prove that without competition the order of fusion does not
matter, in settings without variables; `LateClash` shows that with variables a late clash of
unification can make it matter. This file proves the statement with variables, for
constellations without loops.

**Unification** is an interface, `Unif`: a most general unifier, assumed sound and most
general, which leaves alone any term that shares no variable with the equations it solves.
This file assumes the laws; `RobinsonUnifier` proves them for first-order terms with Robinson's
unification, so the theorems below hold there with no assumption left.

**Rays** sit at slots (star, place), each with a sign and a term. Two live slots can connect
when their signs differ and their terms have a common instance (they unify once renamed
apart).

**Runs.** Without loops (no ray can meet a ray of its own star, and the stars with their
possible connections form a forest), Eng's execution uses each star once: each connected
group of stars fuses along all its possible connections, with one unifier for all of them.
That once-only run is what is formalised; with loops, copies of stars enter, and nothing here
applies. Without competition (no slot has two possible partners) every maximal diagram uses
every possible connection (`FusionOrder.max_eq`), so a run is fixed by its list of links:
`Linked L s t ↔ Conn …`.

* `isMGU_append`: unifying two lists of equations together is unifying the first, then the
  second under the result. Proved from the laws of the interface alone.
* `staged_eq_joint`: without competition and without a late clash (all links of the joint run
  unify together), a run in two stages, any set of stars first, then the rest together with
  the results of the first, makes in its second stage exactly the joint links that the first
  stage left; and its composed unifier is as general as the joint one, each an instance of
  the other.
* `links_same`, `free_same`: the two stages together use the same links as the joint run and
  leave the same rays free, so the result stars group the same rays, with terms that agree up
  to renaming of variables.
* `second_fixed`: rays of stars outside the first stage enter the second stage unchanged,
  since the variables of different stars are apart.
* `noComp_second`: the second stage has no competition either.

Both conditions are needed: `FusionOrder.competition_two_outcomes` (competition) and
`LateClash` (a late clash).
-/

namespace FusionVariables

/-- First-order unification, as an interface. `comp σ τ` is `σ` followed by `τ`. -/
structure Unif where
  Term : Type
  Subst : Type
  Var : Type
  app : Subst → Term → Term
  comp : Subst → Subst → Subst
  app_comp : ∀ σ τ t, app (comp σ τ) t = app τ (app σ t)
  vars : Term → List Var
  mgu : List (Term × Term) → Option Subst
  /-- The unifier found solves every equation. -/
  sound : ∀ E σ, mgu E = some σ → ∀ p ∈ E, app σ p.1 = app σ p.2
  /-- Whatever solves the equations is found, and is an instance of what is found. -/
  general : ∀ E θ, (∀ p ∈ E, app θ p.1 = app θ p.2) →
    ∃ σ, mgu E = some σ ∧ ∃ ρ, ∀ t, app θ t = app ρ (app σ t)
  /-- The unifier found leaves alone a term that shares no variable with the equations. -/
  fixes : ∀ E σ u, mgu E = some σ →
    (∀ x ∈ vars u, ∀ p ∈ E, x ∉ vars p.1 ∧ x ∉ vars p.2) → app σ u = u

variable (U : Unif)

/-- `θ` solves every equation of `E`. -/
def Unifies (θ : U.Subst) (E : List (U.Term × U.Term)) : Prop :=
  ∀ p ∈ E, U.app θ p.1 = U.app θ p.2

/-- `σ` is at least as general as `τ`: `τ` is an instance of `σ`. -/
def MoreGeneral (σ τ : U.Subst) : Prop := ∃ ρ : U.Subst, ∀ t, U.app τ t = U.app ρ (U.app σ t)

/-- Each is an instance of the other: the same up to renaming of variables. -/
def EquallyGeneral (σ τ : U.Subst) : Prop := MoreGeneral U σ τ ∧ MoreGeneral U τ σ

/-- `σ` solves `E` and is at least as general as anything that does. -/
def IsMGU (σ : U.Subst) (E : List (U.Term × U.Term)) : Prop :=
  Unifies U σ E ∧ ∀ θ, Unifies U θ E → MoreGeneral U σ θ

/-- The equations `E` with `σ` applied. -/
def appE (σ : U.Subst) (E : List (U.Term × U.Term)) : List (U.Term × U.Term) :=
  E.map (fun p => (U.app σ p.1, U.app σ p.2))

/-- Two terms have a common instance: they unify once renamed apart. -/
def CommonInstance (u v : U.Term) : Prop := ∃ θ₁ θ₂ : U.Subst, U.app θ₁ u = U.app θ₂ v

variable {U}

theorem mgu_isMGU {E : List (U.Term × U.Term)} {σ : U.Subst} (h : U.mgu E = some σ) :
    IsMGU U σ E := by
  refine ⟨U.sound E σ h, ?_⟩
  intro θ hθ
  obtain ⟨σ', h', ρ, hρ⟩ := U.general E θ hθ
  rw [h] at h'
  have e := Option.some.inj h'
  subst e
  exact ⟨ρ, hρ⟩

theorem equallyGeneral_of_isMGU {E : List (U.Term × U.Term)} {σ τ : U.Subst}
    (hσ : IsMGU U σ E) (hτ : IsMGU U τ E) : EquallyGeneral U σ τ :=
  ⟨hσ.2 τ hτ.1, hτ.2 σ hσ.1⟩

theorem isMGU_congr {E F : List (U.Term × U.Term)} {σ : U.Subst}
    (hEF : ∀ θ, Unifies U θ E ↔ Unifies U θ F) (h : IsMGU U σ E) : IsMGU U σ F :=
  ⟨(hEF σ).1 h.1, fun θ hθ => h.2 θ ((hEF θ).2 hθ)⟩

theorem unifies_append {θ : U.Subst} {E F : List (U.Term × U.Term)} :
    Unifies U θ (E ++ F) ↔ Unifies U θ E ∧ Unifies U θ F := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append.2 (Or.inl hp)),
      fun p hp => h p (List.mem_append.2 (Or.inr hp))⟩
  · rintro ⟨h₁, h₂⟩ p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h₁ p hp
    · exact h₂ p hp

theorem unifies_appE {θ σ : U.Subst} {E : List (U.Term × U.Term)} :
    Unifies U θ (appE U σ E) ↔ Unifies U (U.comp σ θ) E := by
  constructor
  · intro h p hp
    rw [U.app_comp, U.app_comp]
    exact h (U.app σ p.1, U.app σ p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    have e := h p hp
    rw [U.app_comp, U.app_comp] at e
    exact e

/-- Unifying `E ++ F` together is unifying `E`, then `F` under the result. -/
theorem isMGU_append {E F : List (U.Term × U.Term)} {σ₁ σ₂ : U.Subst}
    (h₁ : U.mgu E = some σ₁) (h₂ : U.mgu (appE U σ₁ F) = some σ₂) :
    IsMGU U (U.comp σ₁ σ₂) (E ++ F) := by
  obtain ⟨u₁, g₁⟩ := mgu_isMGU h₁
  obtain ⟨u₂, g₂⟩ := mgu_isMGU h₂
  refine ⟨unifies_append.2 ⟨?_, unifies_appE.1 u₂⟩, ?_⟩
  · intro p hp
    rw [U.app_comp, U.app_comp, u₁ p hp]
  · intro θ hθ
    obtain ⟨hE, hF⟩ := unifies_append.1 hθ
    obtain ⟨ρ₁, hρ₁⟩ := g₁ θ hE
    have hρF : Unifies U ρ₁ (appE U σ₁ F) := by
      apply unifies_appE.2
      intro p hp
      rw [U.app_comp, U.app_comp, ← hρ₁, ← hρ₁]
      exact hF p hp
    obtain ⟨ρ₂, hρ₂⟩ := g₂ ρ₁ hρF
    exact ⟨ρ₂, fun t => by rw [hρ₁, hρ₂, U.app_comp]⟩

/-- If `E ++ F` can be solved, `F` can be solved after `E`. -/
theorem exists_mgu_appE {E F : List (U.Term × U.Term)} {σ₁ θ : U.Subst}
    (h₁ : U.mgu E = some σ₁) (hθ : Unifies U θ (E ++ F)) :
    ∃ σ₂, U.mgu (appE U σ₁ F) = some σ₂ := by
  obtain ⟨hE, hF⟩ := unifies_append.1 hθ
  obtain ⟨ρ₁, hρ₁⟩ := (mgu_isMGU h₁).2 θ hE
  have hρF : Unifies U ρ₁ (appE U σ₁ F) := by
    apply unifies_appE.2
    intro p hp
    rw [U.app_comp, U.app_comp, ← hρ₁, ← hρ₁]
    exact hF p hp
  obtain ⟨σ₂, h₂, -⟩ := U.general (appE U σ₁ F) ρ₁ hρF
  exact ⟨σ₂, h₂⟩

/-- Instances with a common instance come from terms with a common instance. -/
theorem commonInstance_of_instances {u v : U.Term} {σ τ : U.Subst}
    (h : CommonInstance U (U.app σ u) (U.app τ v)) : CommonInstance U u v := by
  obtain ⟨θ₁, θ₂, h⟩ := h
  exact ⟨U.comp σ θ₁, U.comp τ θ₂, by rw [U.app_comp, U.app_comp]; exact h⟩

/-! ## Constellations, links and runs -/

/-- A ray position: (star, place in the star). -/
abbrev Slot := Nat × Nat

/-- `s` and `t` are joined by a link of `L`, in either direction. -/
def Linked (L : List (Slot × Slot)) (s t : Slot) : Prop := (s, t) ∈ L ∨ (t, s) ∈ L

theorem linked_symm {L : List (Slot × Slot)} {s t : Slot} (h : Linked L s t) : Linked L t s :=
  Or.symm h

/-- The equations of the links `L`, reading each slot's term with `term`. -/
def eqs (term : Slot → U.Term) (L : List (Slot × Slot)) : List (U.Term × U.Term) :=
  L.map (fun p => (term p.1, term p.2))

theorem unifies_eqs {θ : U.Subst} {term : Slot → U.Term} {L : List (Slot × Slot)} :
    Unifies U θ (eqs term L) ↔ ∀ s t, Linked L s t → U.app θ (term s) = U.app θ (term t) := by
  constructor
  · intro h s t hst
    rcases hst with hst | hst
    · exact h (term s, term t) (List.mem_map.2 ⟨(s, t), hst, rfl⟩)
    · exact (h (term t, term s) (List.mem_map.2 ⟨(t, s), hst, rfl⟩)).symm
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact h p.1 p.2 (Or.inl hp)

theorem appE_eqs (σ : U.Subst) (term : Slot → U.Term) (L : List (Slot × Slot)) :
    appE U σ (eqs term L) = eqs (fun s => U.app σ (term s)) L := by
  unfold appE eqs
  rw [List.map_map]
  rfl

/-- A constellation: its slots, and the sign and term of each. -/
structure Constellation (U : Unif) where
  slots : List Slot
  sign : Slot → Bool
  term : Slot → U.Term

variable (C : Constellation U)

/-- A possible connection between two live slots, their terms read with `term`. -/
def Conn (term : Slot → U.Term) (live : Slot → Prop) (s t : Slot) : Prop :=
  live s ∧ live t ∧ s ≠ t ∧ C.sign s ≠ C.sign t ∧ CommonInstance U (term s) (term t)

/-- No competition: no slot has two different possible partners. -/
def NoComp (conn : Slot → Slot → Prop) : Prop := ∀ s t u, conn s t → conn s u → t = u

/-- The variables of different stars are apart. -/
def Apart : Prop := ∀ s t : Slot, s.1 ≠ t.1 → ∀ x ∈ U.vars (C.term s), x ∉ U.vars (C.term t)

theorem conn_symm {term : Slot → U.Term} {live : Slot → Prop} {s t : Slot}
    (h : Conn C term live s t) : Conn C term live t s := by
  obtain ⟨hs, ht, hne, hsg, θ₁, θ₂, h⟩ := h
  exact ⟨ht, hs, fun e => hne e.symm, fun e => hsg e.symm, θ₂, θ₁, h.symm⟩

/-- A connection between instances is a connection between the original terms. -/
theorem conn_of_instances {σ : U.Subst} {live : Slot → Prop} (hl : ∀ s, live s → s ∈ C.slots)
    {s t : Slot} (h : Conn C (fun s => U.app σ (C.term s)) live s t) :
    Conn C C.term (fun s => s ∈ C.slots) s t := by
  obtain ⟨hs, ht, hne, hsg, hci⟩ := h
  exact ⟨hl s hs, hl t ht, hne, hsg, commonInstance_of_instances hci⟩

theorem noComp_mono {c d : Slot → Slot → Prop} (h : NoComp d) (hcd : ∀ s t, c s t → d s t) :
    NoComp c :=
  fun s t u h₁ h₂ => h s t u (hcd s t h₁) (hcd s u h₂)

/-! ## The main theorem -/

/-- **Two stages agree with one run, with variables.** The joint run links `L` (all possible
connections) and solves them with `σ`. The first stage runs the stars marked `first`: it links
`L₁` and solves them with `σ₁`. The second stage runs the slots that the first left unlinked,
their terms instantiated by `σ₁`, and links `L₂`. Without competition and without a late
clash, `L₂` is exactly the joint links that `L₁` left, and the second stage's unifier `σ₂`,
composed after `σ₁`, is as general as `σ`. -/
theorem staged_eq_joint (first : Nat → Bool) (L L₁ : List (Slot × Slot)) (σ : U.Subst)
    (hL : ∀ s t, Linked L s t ↔ Conn C C.term (fun s => s ∈ C.slots) s t)
    (hL₁ : ∀ s t, Linked L₁ s t ↔
      Conn C C.term (fun s => s ∈ C.slots ∧ first s.1 = true) s t)
    (hnc : NoComp (Conn C C.term (fun s => s ∈ C.slots)))
    (hσ : U.mgu (eqs C.term L) = some σ) :
    ∃ σ₁, U.mgu (eqs C.term L₁) = some σ₁ ∧
    ∀ L₂ : List (Slot × Slot),
      (∀ s t, Linked L₂ s t ↔ Conn C (fun s => U.app σ₁ (C.term s))
        (fun s => s ∈ C.slots ∧ ¬ ∃ u, Linked L₁ s u) s t) →
      (∀ s t, Linked L₂ s t ↔ Linked L s t ∧ ¬ Linked L₁ s t) ∧
      ∃ σ₂, U.mgu (eqs (fun s => U.app σ₁ (C.term s)) L₂) = some σ₂ ∧
        EquallyGeneral U (U.comp σ₁ σ₂) σ := by
  have h10 : ∀ s t, Linked L₁ s t → Linked L s t := by
    intro s t h
    obtain ⟨⟨hs, -⟩, ⟨ht, -⟩, hne, hsg, hci⟩ := (hL₁ s t).1 h
    exact (hL s t).2 ⟨hs, ht, hne, hsg, hci⟩
  have hσu : Unifies U σ (eqs C.term L) := (mgu_isMGU hσ).1
  have hσu₁ : Unifies U σ (eqs C.term L₁) :=
    unifies_eqs.2 (fun s t h => unifies_eqs.1 hσu s t (h10 s t h))
  obtain ⟨σ₁, hσ₁, ρ, hρ⟩ := U.general (eqs C.term L₁) σ hσu₁
  refine ⟨σ₁, hσ₁, ?_⟩
  intro L₂ hL₂
  have ha : ∀ s t, Linked L₂ s t ↔ Linked L s t ∧ ¬ Linked L₁ s t := by
    intro s t
    rw [hL₂]
    constructor
    · rintro ⟨⟨hs, hs₁⟩, ⟨ht, -⟩, hne, hsg, hci⟩
      exact ⟨(hL s t).2 ⟨hs, ht, hne, hsg, commonInstance_of_instances hci⟩,
        fun h => hs₁ ⟨t, h⟩⟩
    · rintro ⟨hst, hn⟩
      have hc := (hL s t).1 hst
      obtain ⟨hs, ht, hne, hsg, -⟩ := (hL s t).1 hst
      refine ⟨⟨hs, ?_⟩, ⟨ht, ?_⟩, hne, hsg, ?_⟩
      · rintro ⟨u, hu⟩
        have e := hnc s t u hc ((hL s u).1 (h10 s u hu))
        subst e
        exact hn hu
      · rintro ⟨u, hu⟩
        have e := hnc t s u (conn_symm C hc) ((hL t u).1 (h10 t u hu))
        subst e
        exact hn (linked_symm hu)
      · refine ⟨ρ, ρ, ?_⟩
        show U.app ρ (U.app σ₁ (C.term s)) = U.app ρ (U.app σ₁ (C.term t))
        rw [← hρ, ← hρ]
        exact unifies_eqs.1 hσu s t hst
  refine ⟨ha, ?_⟩
  have hsplit : ∀ θ, Unifies U θ (eqs C.term L) ↔
      Unifies U θ (eqs C.term L₁ ++ eqs C.term L₂) := by
    intro θ
    rw [unifies_append, unifies_eqs, unifies_eqs, unifies_eqs]
    constructor
    · intro h
      exact ⟨fun s t hst => h s t (h10 s t hst), fun s t hst => h s t ((ha s t).1 hst).1⟩
    · rintro ⟨h₁, h₂⟩ s t hst
      rcases Classical.em (Linked L₁ s t) with h | h
      · exact h₁ s t h
      · exact h₂ s t ((ha s t).2 ⟨hst, h⟩)
  obtain ⟨σ₂, hσ₂⟩ := exists_mgu_appE hσ₁ ((hsplit σ).1 hσu)
  have hm : IsMGU U (U.comp σ₁ σ₂) (eqs C.term L₁ ++ eqs C.term L₂) := isMGU_append hσ₁ hσ₂
  rw [appE_eqs] at hσ₂
  exact ⟨σ₂, hσ₂,
    equallyGeneral_of_isMGU (isMGU_congr (fun θ => (hsplit θ).symm) hm) (mgu_isMGU hσ)⟩

/-- The two stages together use exactly the joint links. -/
theorem links_same {L L₁ L₂ : List (Slot × Slot)} (h10 : ∀ s t, Linked L₁ s t → Linked L s t)
    (ha : ∀ s t, Linked L₂ s t ↔ Linked L s t ∧ ¬ Linked L₁ s t) (s t : Slot) :
    Linked L s t ↔ Linked L₁ s t ∨ Linked L₂ s t := by
  constructor
  · intro h
    rcases Classical.em (Linked L₁ s t) with h₁ | h₁
    · exact Or.inl h₁
    · exact Or.inr ((ha s t).2 ⟨h, h₁⟩)
  · rintro (h | h)
    · exact h10 s t h
    · exact ((ha s t).1 h).1

/-- The two stages leave the same rays free as the joint run. -/
theorem free_same {L L₁ L₂ : List (Slot × Slot)} (h10 : ∀ s t, Linked L₁ s t → Linked L s t)
    (ha : ∀ s t, Linked L₂ s t ↔ Linked L s t ∧ ¬ Linked L₁ s t) (s : Slot) :
    (¬ ∃ t, Linked L s t) ↔ (¬ ∃ t, Linked L₁ s t) ∧ (¬ ∃ t, Linked L₂ s t) := by
  constructor
  · intro h
    exact ⟨fun ⟨t, ht⟩ => h ⟨t, h10 s t ht⟩, fun ⟨t, ht⟩ => h ⟨t, ((ha s t).1 ht).1⟩⟩
  · rintro ⟨h₁, h₂⟩ ⟨t, ht⟩
    rcases (links_same h10 ha s t).1 ht with h | h
    · exact h₁ ⟨t, h⟩
    · exact h₂ ⟨t, h⟩

/-- Rays of stars outside the first stage enter the second stage unchanged. -/
theorem second_fixed (first : Nat → Bool) (L₁ : List (Slot × Slot)) (σ₁ : U.Subst)
    (hap : Apart C)
    (hL₁ : ∀ s t, Linked L₁ s t ↔
      Conn C C.term (fun s => s ∈ C.slots ∧ first s.1 = true) s t)
    (hσ₁ : U.mgu (eqs C.term L₁) = some σ₁) (s : Slot) (hs : first s.1 = false) :
    U.app σ₁ (C.term s) = C.term s := by
  apply U.fixes _ σ₁ _ hσ₁
  intro x hx q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, -⟩ := (hL₁ p.1 p.2).1 (Or.inl hp)
  have hne : ∀ a : Slot, first a.1 = true → s.1 ≠ a.1 := by
    intro a ha' he
    rw [he, ha'] at hs
    cases hs
  exact ⟨hap s p.1 (hne p.1 ha) x hx, hap s p.2 (hne p.2 hb) x hx⟩

/-- The second stage has no competition either. -/
theorem noComp_second (L₁ : List (Slot × Slot)) (σ₁ : U.Subst)
    (hnc : NoComp (Conn C C.term (fun s => s ∈ C.slots))) :
    NoComp (Conn C (fun s => U.app σ₁ (C.term s))
      (fun s => s ∈ C.slots ∧ ¬ ∃ u, Linked L₁ s u)) :=
  noComp_mono hnc (fun _ _ h => conn_of_instances C (fun _ hs => hs.1) h)

end FusionVariables
