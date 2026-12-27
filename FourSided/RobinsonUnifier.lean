/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.FusionVariables

/-!
# Robinson's unification satisfies the laws of `FusionVariables.Unif`

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`FusionVariables` proves that the order of fusion does not matter, for constellations without
loops, without competition and without a late clash, assuming a unifier with three laws. This
file gives one: first-order terms (variables, constants, and a binary application from which
terms of any arity are built), with Robinson's algorithm, and proves the three laws for it.

* `solve`: Robinson's algorithm, with the occurs check. It terminates because each step either
  removes a variable for good or makes the equations smaller.
* `solve_correct`: when the variables of the equations are among `V`, `solve V E` finds a
  unifier exactly when one exists; the unifier found solves `E`, every solution `θ` of `E` is
  the unifier found followed by `θ` itself, and the unifier found moves no variable outside `E`.
* `robinson`: the instance of `FusionVariables.Unif`. So `FusionVariables.staged_eq_joint` and
  the theorems after it hold for these terms with no assumption left.
* `mgu_vars_inst`: the unifier found brings in no variable outside the term and the equations
  (used by `FusionLoops`).
-/

namespace RobinsonUnifier
inductive Term where
  | var : Nat → Term
  | sym : Nat → Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

abbrev Subst := Nat → Term

def inst (σ : Subst) : Term → Term
  | .var x => σ x
  | .sym f => .sym f
  | .app a b => .app (inst σ a) (inst σ b)

def vars : Term → List Nat
  | .var x => [x]
  | .sym _ => []
  | .app a b => vars a ++ vars b

def size : Term → Nat
  | .var _ => 1
  | .sym _ => 1
  | .app a b => size a + size b + 1

abbrev Eqn := Term × Term

def sizeE : List Eqn → Nat
  | [] => 0
  | p :: E => size p.1 + size p.2 + sizeE E

def single (x : Nat) (t : Term) : Subst := fun y => if y = x then t else .var y

def comp (σ τ : Subst) : Subst := fun x => inst τ (σ x)

def substE (σ : Subst) (E : List Eqn) : List Eqn := E.map (fun p => (inst σ p.1, inst σ p.2))

def remove (x : Nat) (V : List Nat) : List Nat := V.filter (fun y => y != x)

theorem length_remove_lt {x : Nat} : ∀ {V : List Nat}, x ∈ V → (remove x V).length < V.length
  | y :: V, h => by
    unfold remove
    by_cases hy : y = x
    · subst hy
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hx : x ∈ V := by
        cases h with
        | head => exact absurd rfl hy
        | tail _ h => exact h
      have hne : (y != x) = true := by simp [hy]
      simp only [List.filter_cons, hne, ite_true, List.length_cons]
      exact Nat.succ_lt_succ (length_remove_lt hx)

/-- Robinson's unification. `V` holds the variables still unsolved. -/
def solve (V : List Nat) (E : List Eqn) : Option Subst :=
  match E with
  | [] => some Term.var
  | (.var x, t) :: E =>
    if t = .var x then solve V E
    else if x ∈ vars t then none
    else if _hx : x ∈ V then
      (solve (remove x V) (substE (single x t) E)).map (comp (single x t))
    else none
  | (.sym f, .var x) :: E =>
    if _hx : x ∈ V then
      (solve (remove x V) (substE (single x (.sym f)) E)).map (comp (single x (.sym f)))
    else none
  | (.app a b, .var x) :: E =>
    if x ∈ vars (.app a b) then none
    else if _hx : x ∈ V then
      (solve (remove x V) (substE (single x (.app a b)) E)).map (comp (single x (.app a b)))
    else none
  | (.sym f, .sym g) :: E => if f = g then solve V E else none
  | (.app a b, .app c d) :: E => solve V ((a, c) :: (b, d) :: E)
  | _ :: _ => none
termination_by (V.length, sizeE E)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; exact length_remove_lt ‹_›)
    | (apply Prod.Lex.right; simp only [sizeE, size]; omega)

/-! ## Laws of substitution -/

def varsE : List Eqn → List Nat
  | [] => []
  | p :: E => vars p.1 ++ vars p.2 ++ varsE E

theorem mem_varsE_cons {y : Nat} {p : Eqn} {E : List Eqn} :
    y ∈ varsE (p :: E) ↔ y ∈ vars p.1 ∨ y ∈ vars p.2 ∨ y ∈ varsE E := by
  simp [varsE]

/-- `θ` solves every equation of `E`. -/
def Unifies (θ : Subst) (E : List Eqn) : Prop := ∀ p ∈ E, inst θ p.1 = inst θ p.2

theorem unifies_cons {θ : Subst} {p : Eqn} {E : List Eqn} :
    Unifies θ (p :: E) ↔ inst θ p.1 = inst θ p.2 ∧ Unifies θ E := by
  simp [Unifies]

theorem inst_comp (σ τ : Subst) : ∀ t, inst (comp σ τ) t = inst τ (inst σ t)
  | .var _ => rfl
  | .sym _ => rfl
  | .app a b => by simp only [inst, inst_comp σ τ a, inst_comp σ τ b]

theorem inst_congr {σ τ : Subst} : ∀ t, (∀ y ∈ vars t, σ y = τ y) → inst σ t = inst τ t
  | .var x, h => h x (by simp [vars])
  | .sym _, _ => rfl
  | .app a b, h => by
    simp only [inst]
    rw [inst_congr a (fun y hy => h y (by simp [vars, hy])),
      inst_congr b (fun y hy => h y (by simp [vars, hy]))]

theorem inst_id : ∀ t, inst Term.var t = t
  | .var _ => rfl
  | .sym _ => rfl
  | .app a b => by simp only [inst, inst_id a, inst_id b]

theorem inst_fix {σ : Subst} (t : Term) (h : ∀ y ∈ vars t, σ y = .var y) : inst σ t = t := by
  rw [inst_congr t h, inst_id]

theorem inst_general {σ θ : Subst} (h : ∀ y, θ y = inst θ (σ y)) (t : Term) :
    inst θ t = inst θ (inst σ t) := by
  rw [← inst_comp]
  exact inst_congr t (fun y _ => h y)

theorem unifies_substE {θ σ : Subst} {E : List Eqn} :
    Unifies θ (substE σ E) ↔ Unifies (comp σ θ) E := by
  simp only [Unifies, substE, List.forall_mem_map, inst_comp]

/-- If `θ` solves `x = t`, replacing `x` by `t` first changes nothing under `θ`. -/
theorem inst_single_elim {θ : Subst} {x : Nat} {t : Term} (h : θ x = inst θ t) :
    ∀ u, inst θ (inst (single x t) u) = inst θ u
  | .var y => by
    by_cases hy : y = x
    · rw [hy]; simp [inst, single, h]
    · simp [inst, single, hy]
  | .sym _ => rfl
  | .app a b => by simp only [inst, inst_single_elim h a, inst_single_elim h b]

theorem unifies_elim {θ : Subst} {x : Nat} {t : Term} {E : List Eqn} (h : θ x = inst θ t) :
    Unifies θ (substE (single x t) E) ↔ Unifies θ E := by
  simp only [Unifies, substE, List.forall_mem_map, inst_single_elim h]

theorem vars_inst_single {x y : Nat} {t : Term} :
    ∀ u, y ∈ vars (inst (single x t) u) → (y ∈ vars u ∧ y ≠ x) ∨ y ∈ vars t
  | .var z, h => by
    by_cases hz : z = x
    · simp only [inst, single, hz, ite_true] at h
      exact Or.inr h
    · simp only [inst, single, hz, ite_false, vars, List.mem_singleton] at h
      rw [h]
      exact Or.inl ⟨by simp [vars], hz⟩
  | .sym _, h => by simp [inst, vars] at h
  | .app a b, h => by
    simp only [inst, vars, List.mem_append] at h
    rcases h with h | h
    · rcases vars_inst_single a h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨by simp [vars, h1], h2⟩
      · exact Or.inr h1
    · rcases vars_inst_single b h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨by simp [vars, h1], h2⟩
      · exact Or.inr h1

theorem varsE_substE_single {x y : Nat} {t : Term} :
    ∀ E, y ∈ varsE (substE (single x t) E) → (y ∈ varsE E ∧ y ≠ x) ∨ y ∈ vars t
  | [], h => by simp [substE, varsE] at h
  | p :: E, h => by
    have h' : y ∈ vars (inst (single x t) p.1) ∨ y ∈ vars (inst (single x t) p.2) ∨
        y ∈ varsE (substE (single x t) E) := by
      simpa [substE, varsE, or_assoc] using h
    rcases h' with h | h | h
    · rcases vars_inst_single _ h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨mem_varsE_cons.2 (Or.inl h1), h2⟩
      · exact Or.inr h1
    · rcases vars_inst_single _ h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨mem_varsE_cons.2 (Or.inr (Or.inl h1)), h2⟩
      · exact Or.inr h1
    · rcases varsE_substE_single E h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨mem_varsE_cons.2 (Or.inr (Or.inr h1)), h2⟩
      · exact Or.inr h1

theorem size_le_of_mem {θ : Subst} {x : Nat} : ∀ t, x ∈ vars t → size (θ x) ≤ size (inst θ t)
  | .var y, h => by
    simp only [vars, List.mem_singleton] at h
    rw [h]; exact Nat.le_refl _
  | .sym _, h => by simp [vars] at h
  | .app a b, h => by
    simp only [vars, List.mem_append] at h
    simp only [inst, size]
    rcases h with h | h
    · have := size_le_of_mem (θ := θ) a h; omega
    · have := size_le_of_mem (θ := θ) b h; omega

/-- The occurs check: `x = t` has no solution when `x` sits strictly inside `t`. -/
theorem occurs_no_unifier {θ : Subst} {x : Nat} {t : Term} (hne : t ≠ .var x)
    (hx : x ∈ vars t) : θ x ≠ inst θ t := by
  cases t with
  | var y =>
    simp only [vars, List.mem_singleton] at hx
    exact absurd (by rw [hx]) hne
  | sym _ => simp [vars] at hx
  | app a b =>
    intro h
    have hlt : size (θ x) < size (inst θ (.app a b)) := by
      simp only [vars, List.mem_append] at hx
      simp only [inst, size]
      rcases hx with hx | hx
      · have := size_le_of_mem (θ := θ) a hx; omega
      · have := size_le_of_mem (θ := θ) b hx; omega
    rw [← h] at hlt
    exact Nat.lt_irrefl _ hlt

/-! ## Correctness of `solve` -/

/-- `σ` solves `E`, every solution `θ` of `E` factors as `σ` then `θ`, and `σ` moves no
variable outside `E`. -/
structure Good (σ : Subst) (E : List Eqn) : Prop where
  sound : Unifies σ E
  general : ∀ θ, Unifies θ E → ∀ y, θ y = inst θ (σ y)
  fixes : ∀ y, y ∉ varsE E → σ y = .var y

def Result (V : List Nat) (E : List Eqn) : Prop :=
  (∀ σ, solve V E = some σ → Good σ E) ∧ (∀ θ, Unifies θ E → ∃ σ, solve V E = some σ)

theorem of_none {V : List Nat} {E : List Eqn} (hs : solve V E = none)
    (hn : ∀ θ, ¬ Unifies θ E) : Result V E :=
  ⟨fun σ h => (by rw [hs] at h; cases h), fun θ h => absurd h (hn θ)⟩

theorem of_transfer {V : List Nat} {E0 E1 : List Eqn} (hs : solve V E0 = solve V E1)
    (hU : ∀ θ, Unifies θ E0 ↔ Unifies θ E1) (hV : ∀ y, y ∈ varsE E1 → y ∈ varsE E0)
    (ih : Result V E1) : Result V E0 := by
  refine ⟨fun σ h => ?_, fun θ h => ?_⟩
  · rw [hs] at h
    have g := ih.1 σ h
    exact ⟨(hU σ).2 g.sound, fun θ hθ => g.general θ ((hU θ).1 hθ),
      fun y hy => g.fixes y (fun h1 => hy (hV y h1))⟩
  · rw [hs]; exact ih.2 θ ((hU θ).1 h)

theorem of_step {V : List Nat} {x : Nat} {t : Term} {E E0 : List Eqn} (hxt : x ∉ vars t)
    (hU : ∀ θ, Unifies θ E0 ↔ θ x = inst θ t ∧ Unifies θ E)
    (hV : ∀ y, y ∈ varsE E0 ↔ y = x ∨ y ∈ vars t ∨ y ∈ varsE E)
    (hs : solve V E0 = (solve (remove x V) (substE (single x t) E)).map (comp (single x t)))
    (hinv : ∀ y ∈ varsE E0, y ∈ V)
    (ih : (∀ y ∈ varsE (substE (single x t) E), y ∈ remove x V) →
      Result (remove x V) (substE (single x t) E)) : Result V E0 := by
  have inv : ∀ y ∈ varsE (substE (single x t) E), y ∈ remove x V := by
    intro y hy
    have hne : y ≠ x ∧ y ∈ V := by
      rcases varsE_substE_single E hy with ⟨h1, h2⟩ | h1
      · exact ⟨h2, hinv y ((hV y).2 (Or.inr (Or.inr h1)))⟩
      · exact ⟨fun e => hxt (e ▸ h1), hinv y ((hV y).2 (Or.inr (Or.inl h1)))⟩
    simp [remove, hne.1, hne.2]
  have r := ih inv
  have tfix : inst (single x t) t = t :=
    inst_fix t (fun y hy => by
      have : y ≠ x := fun e => hxt (e ▸ hy)
      simp [single, this])
  refine ⟨fun σ h => ?_, fun θ h => ?_⟩
  · rw [hs] at h
    cases hσ : solve (remove x V) (substE (single x t) E) with
    | none => rw [hσ] at h; cases h
    | some σ' =>
      rw [hσ] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have g := r.1 σ' hσ
      refine ⟨(hU _).2 ⟨?_, ?_⟩, ?_, ?_⟩
      · show inst σ' (single x t x) = inst (comp (single x t) σ') t
        rw [inst_comp, tfix]; simp [single]
      · exact unifies_substE.1 g.sound
      · intro θ hθ y
        obtain ⟨hx, hE⟩ := (hU θ).1 hθ
        have gθ := g.general θ ((unifies_elim hx).2 hE)
        show θ y = inst θ (inst σ' (single x t y))
        by_cases hy : y = x
        · rw [hy]; simp only [single, ite_true]
          rw [← inst_general gθ t, hx]
        · simp only [single, hy, ite_false, inst]
          exact gθ y
      · intro y hy
        have h1 : y ≠ x := fun e => hy ((hV y).2 (Or.inl e))
        have h2 : y ∉ vars t := fun e => hy ((hV y).2 (Or.inr (Or.inl e)))
        have h3 : y ∉ varsE E := fun e => hy ((hV y).2 (Or.inr (Or.inr e)))
        show inst σ' (single x t y) = .var y
        simp only [single, h1, ite_false, inst]
        apply g.fixes
        intro hm
        rcases varsE_substE_single E hm with ⟨e, _⟩ | e
        · exact h3 e
        · exact h2 e
  · obtain ⟨hx, hE⟩ := (hU θ).1 h
    obtain ⟨σ', hσ'⟩ := r.2 θ ((unifies_elim hx).2 hE)
    exact ⟨comp (single x t) σ', by rw [hs, hσ']; rfl⟩

theorem solve_correct (V : List Nat) (E : List Eqn) :
    (∀ y ∈ varsE E, y ∈ V) → Result V E := by
  induction V, E using solve.induct with
  | case1 V =>
    intro _
    refine ⟨fun σ h => ?_, fun θ _ => ⟨Term.var, by simp [solve]⟩⟩
    simp only [solve, Option.some.injEq] at h
    subst h
    exact ⟨fun p hp => (by cases hp), fun θ _ y => rfl, fun y _ => rfl⟩
  | case2 V x E ih =>
    intro hinv
    refine of_transfer (by simp [solve]) (fun θ => by simp [unifies_cons, inst])
      (fun y hy => mem_varsE_cons.2 (Or.inr (Or.inr hy))) (ih ?_)
    exact fun y hy => hinv y (mem_varsE_cons.2 (Or.inr (Or.inr hy)))
  | case3 V x t E hne hx =>
    intro _
    exact of_none (by simp [solve, hne, hx])
      (fun θ h => occurs_no_unifier hne hx (unifies_cons.1 h).1)
  | case4 V x t E hne hxt hxV ih =>
    intro hinv
    exact of_step hxt (fun θ => by simp only [unifies_cons, inst])
      (fun y => by simp only [mem_varsE_cons, vars, List.mem_singleton])
      (by simp [solve, hne, hxt, hxV]) hinv ih
  | case5 V x t E hne hxt hxV =>
    intro hinv
    exact absurd (hinv x (mem_varsE_cons.2 (Or.inl (by simp [vars])))) hxV
  | case6 V f x E hxV ih =>
    intro hinv
    exact of_step (t := .sym f) (by simp [vars])
      (fun θ => by
        simp only [unifies_cons, inst]
        exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩)
      (fun y => by simp [mem_varsE_cons, vars])
      (by simp [solve, hxV]) hinv ih
  | case7 V f x E hxV =>
    intro hinv
    exact absurd (hinv x (mem_varsE_cons.2 (Or.inr (Or.inl (by simp [vars]))))) hxV
  | case8 V a b x E hx =>
    intro _
    exact of_none (by simp [solve, hx])
      (fun θ h => occurs_no_unifier (by simp) hx (unifies_cons.1 h).1.symm)
  | case9 V a b x E hxt hxV ih =>
    intro hinv
    exact of_step (t := .app a b) hxt
      (fun θ => by
        simp only [unifies_cons]
        exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩)
      (fun y => by
        simp only [mem_varsE_cons, vars, List.mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h))
      (by simp [solve, hxt, hxV]) hinv ih
  | case10 V a b x E hxt hxV =>
    intro hinv
    exact absurd (hinv x (mem_varsE_cons.2 (Or.inr (Or.inl (by simp [vars]))))) hxV
  | case11 V g E ih =>
    intro hinv
    refine of_transfer (by simp [solve]) (fun θ => by simp [unifies_cons, inst])
      (fun y hy => mem_varsE_cons.2 (Or.inr (Or.inr hy))) (ih ?_)
    exact fun y hy => hinv y (mem_varsE_cons.2 (Or.inr (Or.inr hy)))
  | case12 V f g E hfg =>
    intro _
    exact of_none (by simp [solve, hfg])
      (fun θ h => by
        have := (unifies_cons.1 h).1
        simp only [inst, Term.sym.injEq] at this
        exact hfg this)
  | case13 V a b c d E ih =>
    intro hinv
    have hV : ∀ y, y ∈ varsE ((a, c) :: (b, d) :: E) →
        y ∈ varsE ((a.app b, c.app d) :: E) := by
      intro y hy
      simp only [mem_varsE_cons, vars, List.mem_append] at hy ⊢
      rcases hy with h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
    exact of_transfer (by rw [solve]) (fun θ => by simp [unifies_cons, inst, and_assoc])
      hV (ih (fun y hy => hinv y (hV y hy)))
  | case14 V head tail h1 h2 h3 h4 h5 =>
    intro _
    obtain ⟨l, r⟩ := head
    cases l with
    | var x => exact absurd rfl (h1 x r)
    | sym f =>
      cases r with
      | var x => exact absurd rfl (h2 f x)
      | sym g => exact absurd rfl (h4 f g)
      | app c d =>
        exact of_none (by rw [solve] <;> assumption) (fun θ h => by
          have := (unifies_cons.1 h).1
          simp [inst] at this)
    | app a b =>
      cases r with
      | var x => exact absurd rfl (h3 a b x)
      | sym g =>
        exact of_none (by rw [solve] <;> assumption) (fun θ h => by
          have := (unifies_cons.1 h).1
          simp [inst] at this)
      | app c d => exact absurd rfl (h5 a b c d)


/-! ## The unifier brings in no new variable -/

theorem vars_inst {σ : Subst} {x : Nat} : ∀ t, x ∈ vars (inst σ t) → ∃ z ∈ vars t, x ∈ vars (σ z)
  | .var z, h => ⟨z, by simp [vars], h⟩
  | .sym _, h => by simp [inst, vars] at h
  | .app a b, h => by
    simp only [inst, vars, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨z, hz, h⟩ := vars_inst a h
      exact ⟨z, by simp [vars, hz], h⟩
    · obtain ⟨z, hz, h⟩ := vars_inst b h
      exact ⟨z, by simp [vars, hz], h⟩

/-- Every variable that `σ` puts in place of `y` is `y` itself or a variable of `E`. -/
def Range (σ : Subst) (E : List Eqn) : Prop := ∀ y x, x ∈ vars (σ y) → x = y ∨ x ∈ varsE E

def RangeResult (V : List Nat) (E : List Eqn) : Prop := ∀ σ, solve V E = some σ → Range σ E

theorem range_none {V : List Nat} {E : List Eqn} (hs : solve V E = none) : RangeResult V E :=
  fun σ h => by rw [hs] at h; cases h

theorem range_transfer {V : List Nat} {E0 E1 : List Eqn} (hs : solve V E0 = solve V E1)
    (hV : ∀ y, y ∈ varsE E1 → y ∈ varsE E0) (ih : RangeResult V E1) : RangeResult V E0 := by
  intro σ h y x hx
  rw [hs] at h
  rcases ih σ h y x hx with e | e
  · exact Or.inl e
  · exact Or.inr (hV x e)

theorem range_step {V : List Nat} {x : Nat} {t : Term} {E E0 : List Eqn}
    (hV : ∀ y, y ∈ varsE E0 ↔ y = x ∨ y ∈ vars t ∨ y ∈ varsE E)
    (hs : solve V E0 = (solve (remove x V) (substE (single x t) E)).map (comp (single x t)))
    (ih : RangeResult (remove x V) (substE (single x t) E)) : RangeResult V E0 := by
  intro σ h y z hz
  rw [hs] at h
  cases hσ : solve (remove x V) (substE (single x t) E) with
  | none => rw [hσ] at h; cases h
  | some σ' =>
    rw [hσ] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have r := ih σ' hσ
    have lift : ∀ w, w ∈ varsE (substE (single x t) E) → w ∈ varsE E0 := by
      intro w hw
      rcases varsE_substE_single E hw with ⟨h1, _⟩ | h1
      · exact (hV w).2 (Or.inr (Or.inr h1))
      · exact (hV w).2 (Or.inr (Or.inl h1))
    change z ∈ vars (inst σ' (single x t y)) at hz
    obtain ⟨w, hw, hzw⟩ := vars_inst _ hz
    by_cases hy : y = x
    · subst hy
      simp only [single, ite_true] at hw
      rcases r w z hzw with e | e
      · exact Or.inr ((hV z).2 (Or.inr (Or.inl (e ▸ hw))))
      · exact Or.inr (lift z e)
    · simp only [single, hy, ite_false, vars, List.mem_singleton] at hw
      subst hw
      rcases r w z hzw with e | e
      · exact Or.inl e
      · exact Or.inr (lift z e)

theorem solve_range (V : List Nat) (E : List Eqn) : RangeResult V E := by
  induction V, E using solve.induct with
  | case1 V =>
    intro σ h y x hx
    simp only [solve, Option.some.injEq] at h
    subst h
    simp only [vars, List.mem_singleton] at hx
    exact Or.inl hx
  | case2 V x E ih =>
    exact range_transfer (by simp [solve]) (fun y hy => mem_varsE_cons.2 (Or.inr (Or.inr hy))) ih
  | case3 V x t E hne hx => exact range_none (by simp [solve, hne, hx])
  | case4 V x t E hne hxt hxV ih =>
    exact range_step (fun y => by simp only [mem_varsE_cons, vars, List.mem_singleton])
      (by simp [solve, hne, hxt, hxV]) ih
  | case5 V x t E hne hxt hxV => exact range_none (by simp [solve, hne, hxt, hxV])
  | case6 V f x E hxV ih =>
    exact range_step (t := .sym f) (fun y => by simp [mem_varsE_cons, vars])
      (by simp [solve, hxV]) ih
  | case7 V f x E hxV => exact range_none (by simp [solve, hxV])
  | case8 V a b x E hx => exact range_none (by simp [solve, hx])
  | case9 V a b x E hxt hxV ih =>
    exact range_step (t := .app a b)
      (fun y => by
        simp only [mem_varsE_cons, vars, List.mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h))
      (by simp [solve, hxt, hxV]) ih
  | case10 V a b x E hxt hxV => exact range_none (by simp [solve, hxt, hxV])
  | case11 V g E ih =>
    exact range_transfer (by simp [solve]) (fun y hy => mem_varsE_cons.2 (Or.inr (Or.inr hy))) ih
  | case12 V f g E hfg => exact range_none (by simp [solve, hfg])
  | case13 V a b c d E ih =>
    have hV : ∀ y, y ∈ varsE ((a, c) :: (b, d) :: E) →
        y ∈ varsE ((a.app b, c.app d) :: E) := by
      intro y hy
      simp only [mem_varsE_cons, vars, List.mem_append] at hy ⊢
      rcases hy with h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
    exact range_transfer (by rw [solve]) hV ih
  | case14 V head tail h1 h2 h3 h4 h5 =>
    obtain ⟨l, r⟩ := head
    cases l with
    | var x => exact absurd rfl (h1 x r)
    | sym f =>
      cases r with
      | var x => exact absurd rfl (h2 f x)
      | sym g => exact absurd rfl (h4 f g)
      | app c d => exact range_none (by rw [solve] <;> assumption)
    | app a b =>
      cases r with
      | var x => exact absurd rfl (h3 a b x)
      | sym g => exact range_none (by rw [solve] <;> assumption)
      | app c d => exact absurd rfl (h5 a b c d)

/-! ## The instance -/

theorem mem_varsE {y : Nat} : ∀ {E : List Eqn}, y ∈ varsE E →
    ∃ p ∈ E, y ∈ vars p.1 ∨ y ∈ vars p.2
  | p :: E, h => by
    rcases mem_varsE_cons.1 h with h | h | h
    · exact ⟨p, List.mem_cons_self .., Or.inl h⟩
    · exact ⟨p, List.mem_cons_self .., Or.inr h⟩
    · obtain ⟨q, hq, h⟩ := mem_varsE h
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- A most general unifier of `E`, if `E` has a solution. -/
def mgu (E : List Eqn) : Option Subst := solve (varsE E) E

theorem mgu_correct (E : List Eqn) : Result (varsE E) E :=
  solve_correct (varsE E) E (fun _ hy => hy)

/-- Robinson's unification on first-order terms, as an instance of the interface. -/
def robinson : FusionVariables.Unif where
  Term := Term
  Subst := Subst
  Var := Nat
  app := inst
  comp := comp
  app_comp := inst_comp
  vars := vars
  mgu := mgu
  sound := fun E σ h => ((mgu_correct E).1 σ h).sound
  general := fun E θ hθ => by
    obtain ⟨σ, hσ⟩ := (mgu_correct E).2 θ hθ
    exact ⟨σ, hσ, θ, inst_general (((mgu_correct E).1 σ hσ).general θ hθ)⟩
  fixes := fun E σ u h hu => inst_fix u (fun y hy => ((mgu_correct E).1 σ h).fixes y (by
    intro hm
    obtain ⟨p, hp, h1 | h1⟩ := mem_varsE hm
    · exact (hu y hy p hp).1 h1
    · exact (hu y hy p hp).2 h1))

/-- The unifier found brings in no variable outside the term and the equations. -/
theorem mgu_vars_inst {E : List Eqn} {σ : Subst} (h : mgu E = some σ) {t : Term} {x : Nat}
    (hx : x ∈ vars (inst σ t)) : x ∈ vars t ∨ ∃ p ∈ E, x ∈ vars p.1 ∨ x ∈ vars p.2 := by
  obtain ⟨z, hz, hxz⟩ := vars_inst t hx
  rcases solve_range (varsE E) E σ h z x hxz with e | e
  · exact Or.inl (e ▸ hz)
  · exact Or.inr (mem_varsE e)

end RobinsonUnifier
