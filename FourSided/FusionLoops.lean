/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.FusionVariables
import FourSided.RobinsonUnifier

/-!
# The order of fusion with loops and copies of stars

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`FusionVariables` proves that the order of fusion does not matter for constellations without
loops. This file treats loops and copies of stars, following Eng's execution: a result is the
actualisation of a correct saturated diagram, and a star may occur in a diagram many times.

**Mirrors** (`MConstellation`, `Compat`, `Partner`). A ray position may be a mirror, a self-dual
ray: it meets rays that are mirrors too, the same ray in a copy of its own star included. Other
rays meet rays of the opposite sign. With no mirrors this is Eng's duality and the possible
connections of `FusionVariables` (`partner_eng`). A mirror always meets itself in another copy
(`partner_mirror_self`), so without competition that is its only possible partner
(`noComp_mirror`): a lost or vanished partner below is always an ordinary ray's.

**Diagrams** (`Diagram`, `Diagram.WF`). Occurrences of stars, each labelled by its star; links
between two different ray occurrences, each used once, at possible connections (`Partner`, Eng's
dependency graph); each occurrence's variables renamed apart. Connected, saturated (every ray
occurrence with a possible partner is linked) and correct (the link equations have a solution).
`saturated_iff_maximal`: saturated is the same as Eng's maximality, since a free ray with a
possible partner can always be linked to a new copy of the partner's star.

**Stages by stars and colours.** The first stage runs the stars marked `first` and links only rays
of the colours marked `col` (`firstPart`; the other rays stay free, being inactive there,
`MConstellation.active`). Staging by stars takes every colour (`col` always true); staging by
colours, Eng's `Ex_C` followed by `Ex_D`, takes every star (`first` always true). The *pieces* of
a diagram are what is left of it when only first-stage links are kept (`FL`, `Pieces`;
`pieces_exist`, `pieces_unique`: every diagram has them, and they are fixed by the diagram). The
second stage sees each piece as one star: its free rays, with the piece's unifier applied (`qt`).
Its possible partners are rays of stars outside the first stage and free rays of any first-stage
result (`PsiPartner`). `Stage2` reads the second-stage diagram on the whole diagram.

**Conditions.** No late clash, in two parts:
* `CondA`, no lost partner: a free ray of a first-stage result can still meet each partner it has
  by a link the first stage does not make, after the unifiers of the first stage;
* `CondB`, no vanished partner: a ray whose partner is in the first stage, by a link the first
  stage does not make, can still meet that partner as a free ray of some first-stage result.
Each has a part for partners in stars outside the first stage (`CondARest`, `CondBRest`) and a part
for partners in first-stage results (`CondAResults`, `CondBResults`). Staging by stars needs only
the parts for stars outside the first stage (`condAResults_stars`, `condBResults_stars`), staging
by colours only the parts for first-stage results (`condARest_colours`, `condBRest_colours`).
Competition (a ray position with several possible partners, those of its own star counting) is
allowed. The one kind that could change the result, a first-stage ray with a possible partner in
the first stage and another that the first stage does not reach, is excluded by `CondB`
(`condB_no_split`): some correct saturated first-stage result would have that ray free while its
partner in the first stage is still there. Any other competition lies on one side of the cut, or
is a ray outside the first stage choosing between partners on both sides, and the two runs see it
alike.

**Results.**
* `cut_expand`: a diagram is a correct saturated diagram of the whole constellation exactly when
  its pieces are correct saturated diagrams of the first stage and the diagram they make with the
  rest is a correct saturated diagram of the second stage. For colours, this is Eng's confluence
  by colours (*An Exegesis of Transcendental Syntax*, Theorem 64.10), which needs these
  conditions.
* `results_agree`, `results_rename`: the results of the two runs agree up to renaming of
  variables: the joint unifier and the staged one are each an instance of the other, by the same
  two substitutions for every ray.
* `robinson_renaming`: with Robinson's terms the renamings that diagrams need always exist.

Unification is the interface of `FusionVariables` with one more law (`UnifV.vars_app`: the
unifier found brings in no variable outside the term and the equations), proved for Robinson's
algorithm (`robinsonV`, from `RobinsonUnifier.mgu_vars_inst`).

**Not proved here, and not true in general.** That the correspondence holds class by class, so
that the two runs give the same results with the same multiplicities: each joint diagram, up to
relabelling its occurrences, matching exactly one second-stage diagram. It fails when a piece has
a symmetry. With S = [+c(X), -c(X), +p(X)], whose copies close into cycles, and
B = [-p(Y), +b(Y), -b(Y)], whose copies close cycles too, there is no competition and both
conditions hold, yet up to six stars there are 11 joint diagrams and 15 staged ones, by stars or
by colours: a staged diagram fixes the order of a cycle's free rays, which a rotation of the cycle
changes in the joint diagram. Checked by computer, with the counts predicted by hand. The proposed
form, proved in `PieceSymmetry` for diagrams read by their skeletons (occurrences, stars and
links, without renamings of variables): two diagrams with the same first stage are isomorphic
exactly when their second-stage diagrams are, each first-stage result allowed an automorphism of
its piece (`PieceSymmetry.Cut.isomorphic_iff_staged`), and every diagram is the gluing of its own
second-stage diagram (`PieceSymmetry.Cut.cut_iso`). That correct and saturated depend only on
the skeleton, up to isomorphism, is `SkeletonBridge.correctSat_iff_of_iso`, for a unifier that
can combine substitutions on terms with no variable in common (Robinson's can). And every good
second-stage diagram, its links read both ways and each first-stage result the chosen
representative of its class, is the cut of a diagram, its own gluing
(`StagedCut.staged_is_cut`); so diagrams and second-stage diagrams up to the symmetries of the
pieces correspond one to one, each way. Checked
by computer: 11 and 11 in this example; on the random constellations below, every run where both
conditions held agrees when staged diagrams are counted up to them. The second stage's
constellation has a star for every first-stage result, infinitely many when there are loops,
while constellations here are finite lists of ray positions; so the second-stage diagrams are
read on the joint diagram (`Stage2`) and not built on their own. On random constellations the
counts agree, comparing diagrams by their size once expanded, up to six stars, each
constellation staged two ways: 747 random constellations of three stars without competition and
without mirrors, and 413 with mirrors allowed (12 of their 826 staged runs too slow to finish).
For staging by colours, the same 747 constellations, each staged two ways (one colour first, then
the other): the multiplicities agreed in all 1,488 runs where both conditions held, and the
results differed in the 6 where they did not; with competition, the result sets agreed wherever
both conditions held, but in 8 runs the multiplicities did not, each with a piece that has a
symmetry; counted up to the symmetries of the pieces, all 1,301 such runs agree.

Both conditions are needed: the late-clash constellation of `LateClash` loses a partner (fails
`CondA`), and a first part whose every diagram clashes leaves a partner without results (fails
`CondB`); in both the order changes the result. Staged by colours, the late-clash
constellation gives two stars in stages and none all at once, either colour first. Checked by
computer, they stay needed with mirrors present: with a mirror added to any one star of either
case, with its own variable or sharing one, the order still changes the result.

In Girard's reading, where a correct diagram gives a result only when it leaves no active ray
free, neither condition is needed once the first stage takes in every partner of its own rays
(`GirardReading`).
-/

namespace FusionLoops

open FusionVariables Classical

noncomputable section

/-- Unification as in `FusionVariables.Unif`, with one more law: the unifier found brings in no
variable outside the term and the equations. -/
structure UnifV extends Unif where
  vars_app : ∀ (E : List (Term × Term)) (σ : Subst) (t : Term) (x : Var), mgu E = some σ →
    x ∈ vars (app σ t) → x ∈ vars t ∨ ∃ p ∈ E, x ∈ vars p.1 ∨ x ∈ vars p.2

/-- Robinson's unification satisfies the extra law. -/
def robinsonV : UnifV :=
  { RobinsonUnifier.robinson with
    vars_app := fun _ _ _ _ h hx => RobinsonUnifier.mgu_vars_inst h hx }

variable {U : UnifV}

/-! ## Unifiers: composing, and common instances -/

/-- Where there is any substitution there is one that changes nothing: the unifier of no
equations. -/
theorem exists_id (θ : U.Subst) : ∃ ι : U.Subst, ∀ t, U.app ι t = t := by
  obtain ⟨σ, h, -⟩ := U.general [] θ (fun p hp => by cases hp)
  exact ⟨σ, fun t => U.fixes [] σ t h (fun _ _ p hp => by cases hp)⟩

/-- Unifying two lists together is unifying the first, then the second under the result
(as `FusionVariables.isMGU_append`, for any most general unifiers). -/
theorem isMGU_comp {E F : List (U.Term × U.Term)} {σ τ : U.Subst}
    (h₁ : IsMGU U.toUnif σ E) (h₂ : IsMGU U.toUnif τ (appE U.toUnif σ F)) :
    IsMGU U.toUnif (U.comp σ τ) (E ++ F) := by
  obtain ⟨u₁, g₁⟩ := h₁
  obtain ⟨u₂, g₂⟩ := h₂
  refine ⟨unifies_append.2 ⟨?_, unifies_appE.1 u₂⟩, ?_⟩
  · intro p hp
    rw [U.app_comp, U.app_comp, u₁ p hp]
  · intro θ hθ
    obtain ⟨hE, hF⟩ := unifies_append.1 hθ
    obtain ⟨ρ₁, hρ₁⟩ := g₁ θ hE
    have hρF : Unifies U.toUnif ρ₁ (appE U.toUnif σ F) := by
      apply unifies_appE.2
      intro p hp
      rw [U.app_comp, U.app_comp, ← hρ₁, ← hρ₁]
      exact hF p hp
    obtain ⟨ρ₂, hρ₂⟩ := g₂ ρ₁ hρF
    exact ⟨ρ₂, fun t => by rw [hρ₁, hρ₂, U.app_comp]⟩

theorem mgu_of_unifies {E : List (U.Term × U.Term)} {θ : U.Subst}
    (h : Unifies U.toUnif θ E) : ∃ σ, U.mgu E = some σ := by
  obtain ⟨σ, h, -⟩ := U.general E θ h
  exact ⟨σ, h⟩

theorem exists_mgu_appE' {E F : List (U.Term × U.Term)} {σ₁ θ : U.Subst}
    (h₁ : IsMGU U.toUnif σ₁ E) (hθ : Unifies U.toUnif θ (E ++ F)) :
    ∃ σ₂, U.mgu (appE U.toUnif σ₁ F) = some σ₂ := by
  obtain ⟨hE, hF⟩ := unifies_append.1 hθ
  obtain ⟨ρ₁, hρ₁⟩ := h₁.2 θ hE
  apply mgu_of_unifies (θ := ρ₁)
  apply unifies_appE.2
  intro p hp
  rw [U.app_comp, U.app_comp, ← hρ₁, ← hρ₁]
  exact hF p hp

theorem ci_symm {u v : U.Term} (h : CommonInstance U.toUnif u v) : CommonInstance U.toUnif v u := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨b, a, h.symm⟩

/-- A common instance of an instance is one of the term itself. -/
theorem ci_left {σ : U.Subst} {u v : U.Term} (h : CommonInstance U.toUnif (U.app σ u) v) :
    CommonInstance U.toUnif u v := by
  obtain ⟨θ₁, θ₂, h⟩ := h
  exact ⟨U.comp σ θ₁, θ₂, by rw [U.app_comp]; exact h⟩

theorem ci_right {σ : U.Subst} {u v : U.Term} (h : CommonInstance U.toUnif u (U.app σ v)) :
    CommonInstance U.toUnif u v :=
  ci_symm (ci_left (ci_symm h))

/-- Renaming a term keeps its common instances. -/
theorem ci_ren {ρ : U.Subst} (hρ : ∃ ρ' : U.Subst, ∀ t, U.app ρ' (U.app ρ t) = t) {u v : U.Term}
    (h : CommonInstance U.toUnif u v) : CommonInstance U.toUnif (U.app ρ u) v := by
  obtain ⟨ρ', hinv⟩ := hρ
  obtain ⟨θ₁, θ₂, h⟩ := h
  exact ⟨U.comp ρ' θ₁, θ₂, by rw [U.app_comp, hinv]; exact h⟩

theorem appE_fix {σ : U.Subst} : ∀ {F : List (U.Term × U.Term)},
    (∀ p ∈ F, U.app σ p.1 = p.1 ∧ U.app σ p.2 = p.2) → appE U.toUnif σ F = F
  | [], _ => rfl
  | p :: F, h => by
    have hp := h p (List.mem_cons_self ..)
    have hF := appE_fix (F := F) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    show (U.app σ p.1, U.app σ p.2) :: appE U.toUnif σ F = p :: F
    rw [hp.1, hp.2, hF]

theorem unifies_flatMap {θ : U.Subst} {E : Nat → List (U.Term × U.Term)} {cs : List Nat} :
    Unifies U.toUnif θ (cs.flatMap E) ↔ ∀ c ∈ cs, Unifies U.toUnif θ (E c) := by
  constructor
  · intro h c hc p hp
    exact h p (List.mem_flatMap.2 ⟨c, hc, hp⟩)
  · intro h p hp
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    exact h c hc p hp

/-! ## Lists of piece names -/

def dedup : List Nat → List Nat
  | [] => []
  | a :: l => if a ∈ dedup l then dedup l else a :: dedup l

theorem mem_dedup {a : Nat} : ∀ {l : List Nat}, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: l => by
    have ih := mem_dedup (a := a) (l := l)
    by_cases hb : b ∈ dedup l
    · simp only [dedup, hb, ite_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact ih.1 hb
        · exact h
    · simp only [dedup, hb, ite_false, List.mem_cons, ih]

/-- No name occurs twice. -/
def Distinct : List Nat → Prop
  | [] => True
  | a :: l => a ∉ l ∧ Distinct l

theorem distinct_dedup : ∀ l : List Nat, Distinct (dedup l)
  | [] => trivial
  | b :: l => by
    by_cases hb : b ∈ dedup l
    · simp only [dedup, hb, ite_true]; exact distinct_dedup l
    · simp only [dedup, hb, ite_false]; exact ⟨hb, distinct_dedup l⟩

/-! ## Composing the unifiers of pieces that share no variable -/

/-- Pieces named by `cs`, with equations `E c` and unifiers `σs c`, the variables of each piece
in `Var c` and apart from every other piece's. Composing the unifiers in turn gives a most general
unifier of all the equations, which acts on each piece's terms as that piece's own unifier and
leaves alone terms outside all pieces. -/
theorem compose (ι : U.Subst) (hι : ∀ t, U.app ι t = t) (E : Nat → List (U.Term × U.Term))
    (σs : Nat → U.Subst) (Var : Nat → U.Var → Prop)
    (hEvars : ∀ c, ∀ p ∈ E c, ∀ x, (x ∈ U.vars p.1 ∨ x ∈ U.vars p.2) → Var c x)
    (hdisj : ∀ c c', c ≠ c' → ∀ x, Var c x → ¬ Var c' x) :
    ∀ cs : List Nat, Distinct cs → (∀ c ∈ cs, U.mgu (E c) = some (σs c)) →
    ∃ σ₁, IsMGU U.toUnif σ₁ (cs.flatMap E) ∧
      (∀ c ∈ cs, ∀ u, (∀ x ∈ U.vars u, Var c x) → U.app σ₁ u = U.app (σs c) u) ∧
      (∀ u, (∀ x ∈ U.vars u, ∀ c ∈ cs, ¬ Var c x) → U.app σ₁ u = u)
  | [], _, _ =>
    ⟨ι, ⟨fun p hp => (by cases hp), fun θ _ => ⟨θ, fun t => by rw [hι]⟩⟩,
      fun c hc => (by cases hc), fun u _ => hι u⟩
  | c :: cs, ⟨hc, hd⟩, hσ => by
    obtain ⟨σ₁, hmgu, hon, hoff⟩ := compose ι hι E σs Var hEvars hdisj cs hd
      (fun c' hc' => hσ c' (List.mem_cons_of_mem _ hc'))
    have hσc := hσ c (List.mem_cons_self ..)
    -- σs c leaves alone every term whose variables lie outside piece c
    have fixc : ∀ u, (∀ x ∈ U.vars u, ¬ Var c x) → U.app (σs c) u = u := by
      intro u hu
      apply U.fixes (E c) (σs c) u hσc
      intro x hx p hp
      exact ⟨fun h => hu x hx (hEvars c p hp x (Or.inl h)),
        fun h => hu x hx (hEvars c p hp x (Or.inr h))⟩
    -- σs c keeps the terms of piece c inside piece c
    have inc : ∀ u, (∀ x ∈ U.vars u, Var c x) → ∀ x ∈ U.vars (U.app (σs c) u), Var c x := by
      intro u hu x hx
      rcases U.vars_app (E c) (σs c) u x hσc hx with h | ⟨p, hp, h⟩
      · exact hu x h
      · exact hEvars c p hp x h
    have notin : ∀ c' ∈ cs, c' ≠ c := fun c' hc' e => hc (e ▸ hc')
    refine ⟨U.comp (σs c) σ₁, ?_, ?_, ?_⟩
    · have hF : appE U.toUnif (σs c) (cs.flatMap E) = cs.flatMap E := by
        apply appE_fix
        intro p hp
        obtain ⟨c', hc', hp⟩ := List.mem_flatMap.1 hp
        exact ⟨fixc p.1 (fun x hx hxc => hdisj c' c (notin c' hc') x
            (hEvars c' p hp x (Or.inl hx)) hxc),
          fixc p.2 (fun x hx hxc => hdisj c' c (notin c' hc') x
            (hEvars c' p hp x (Or.inr hx)) hxc)⟩
      have := isMGU_comp (mgu_isMGU hσc) (by rw [hF]; exact hmgu)
      simpa [List.flatMap_cons] using this
    · intro c' hc' u hu
      rw [U.app_comp]
      rcases List.mem_cons.1 hc' with rfl | hc'
      · apply hoff
        intro x hx c'' hc'' hv
        exact hdisj c' c'' (fun e => hc (e ▸ hc'')) x (inc u hu x hx) hv
      · rw [fixc u (fun x hx hxc => hdisj c' c (notin c' hc') x (hu x hx) hxc)]
        exact hon c' hc' u hu
    · intro u hu
      rw [U.app_comp, fixc u (fun x hx => hu x hx c (List.mem_cons_self ..))]
      exact hoff u (fun x hx c' hc' => hu x hx c' (List.mem_cons_of_mem _ hc'))

/-! ## Diagrams with copies of stars -/

/-- A constellation whose ray positions may be mirrors: self-dual rays, which meet rays that are
mirrors too, the same ray in a copy of its own star included. Other rays meet rays of the
opposite sign. With no mirrors, every ray active, this is Eng's duality (`partner_eng`). An
inactive ray meets nothing. -/
structure MConstellation (U : UnifV) extends Constellation U.toUnif where
  mirror : Slot → Prop
  /-- The rays that may take part in links; the others stay free (a neutral ray, or a ray of a
  colour that is not run yet). -/
  active : Slot → Prop := fun _ => True

/-- A ray occurrence: (occurrence, place in its star). -/
abbrev ROcc := Nat × Nat

/-- A diagram: occurrences of stars (`occ`, each labelled by its star with `lab`), links between
ray occurrences (`link`, read both ways), and a renaming of the variables of each occurrence
(`ren`). -/
structure Diagram (U : UnifV) where
  occ : List Nat
  lab : Nat → Nat
  link : ROcc → Option ROcc
  ren : Nat → U.Subst

namespace Diagram

variable (C : MConstellation U) (d : Diagram U)

/-- The ray position of a ray occurrence. -/
def slot (r : ROcc) : Slot := (d.lab r.1, r.2)

/-- A ray occurrence of the diagram, with its position in the constellation. -/
def live (r : ROcc) : Prop := r.1 ∈ d.occ ∧ d.slot r ∈ C.slots

/-- The term of a ray occurrence: its position's term, renamed for its occurrence. -/
def ot (r : ROcc) : U.Term := U.app (d.ren r.1) (C.term (d.slot r))

/-- The ray occurrences, listed. -/
def rays : List ROcc :=
  d.occ.flatMap fun v => (C.slots.filter fun s => s.1 == d.lab v).map fun s => (v, s.2)

end Diagram

theorem mem_rays {C : MConstellation U} {d : Diagram U} {r : ROcc} :
    r ∈ d.rays C ↔ d.live C r := by
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    obtain ⟨hs, he⟩ := List.mem_filter.1 hs
    have e : s.1 = d.lab v := by simpa using he
    refine ⟨hv, ?_⟩
    show (d.lab v, s.2) ∈ C.slots
    rw [← e]
    exact hs
  · rintro ⟨hv, hs⟩
    exact List.mem_flatMap.2 ⟨r.1, hv, List.mem_map.2
      ⟨d.slot r, List.mem_filter.2 ⟨hs, by simp [Diagram.slot]⟩, rfl⟩⟩

/-- The equations of the links of `L` that `keep` selects, each ray occurrence read by `f`. -/
def linkEqs (L : List ROcc) (link : ROcc → Option ROcc) (keep : ROcc → ROcc → Prop)
    (f : ROcc → U.Term) : List (U.Term × U.Term) :=
  L.filterMap fun r => match link r with
    | some r' => if keep r r' then some (f r, f r') else none
    | none => none

theorem mem_linkEqs {L : List ROcc} {link : ROcc → Option ROcc} {keep : ROcc → ROcc → Prop}
    {f : ROcc → U.Term} {p : U.Term × U.Term} :
    p ∈ linkEqs L link keep f ↔ ∃ r ∈ L, ∃ r', link r = some r' ∧ keep r r' ∧ p = (f r, f r') := by
  unfold linkEqs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    cases hl : link r with
    | none => rw [hl] at h; cases h
    | some r' =>
      rw [hl] at h
      by_cases hk : keep r r'
      · simp only [hk, ite_true, Option.some.injEq] at h
        exact ⟨r, hr, r', hl, hk, h.symm⟩
      · simp only [hk, ite_false] at h; cases h
  · rintro ⟨r, hr, r', hl, hk, rfl⟩
    exact ⟨r, hr, by simp [hl, hk]⟩

theorem unifies_linkEqs {θ : U.Subst} {L : List ROcc} {link : ROcc → Option ROcc}
    {keep : ROcc → ROcc → Prop} {f : ROcc → U.Term} :
    Unifies U.toUnif θ (linkEqs L link keep f) ↔
      ∀ r ∈ L, ∀ r', link r = some r' → keep r r' → U.app θ (f r) = U.app θ (f r') := by
  constructor
  · intro h r hr r' hl hk
    exact h (f r, f r') (mem_linkEqs.2 ⟨r, hr, r', hl, hk, rfl⟩)
  · intro h p hp
    obtain ⟨r, hr, r', hl, hk, rfl⟩ := mem_linkEqs.1 hp
    exact h r hr r' hl hk

/-- A possible connection between two ray positions (Eng's dependency graph). -/
def Compat (C : MConstellation U) (s t : Slot) : Prop :=
  C.active s ∧ C.active t ∧
    ((¬ C.mirror s ∧ ¬ C.mirror t ∧ C.sign s ≠ C.sign t) ∨ (C.mirror s ∧ C.mirror t))

def Partner (C : MConstellation U) (s t : Slot) : Prop :=
  s ∈ C.slots ∧ t ∈ C.slots ∧ Compat C s t ∧ CommonInstance U.toUnif (C.term s) (C.term t)

theorem compat_symm {C : MConstellation U} {s t : Slot} (h : Compat C s t) : Compat C t s := by
  obtain ⟨ha, hb, h⟩ := h
  refine ⟨hb, ha, ?_⟩
  rcases h with ⟨a, b, c⟩ | ⟨a, b⟩
  · exact Or.inl ⟨b, a, fun e => c e.symm⟩
  · exact Or.inr ⟨b, a⟩

theorem partner_symm {C : MConstellation U} {s t : Slot} (h : Partner C s t) : Partner C t s :=
  ⟨h.2.1, h.1, compat_symm h.2.2.1, ci_symm h.2.2.2⟩

/-- An active mirror always meets the same ray in another copy of its own star: a term has a
common instance with itself. -/
theorem partner_mirror_self {C : MConstellation U} {s : Slot} (hs : s ∈ C.slots)
    (ha : C.active s) (hm : C.mirror s) (θ : U.Subst) : Partner C s s :=
  ⟨hs, hs, ⟨ha, ha, Or.inr ⟨hm, hm⟩⟩, θ, θ, rfl⟩

/-- So, without competition, a mirror's only possible partner is itself: a lost or a vanished
partner is never a mirror's. -/
theorem noComp_mirror {C : MConstellation U} (hnc : NoComp (Partner C)) {s t : Slot}
    (hm : C.mirror s) (θ : U.Subst) (h : Partner C s t) : t = s :=
  hnc s t s h (partner_mirror_self h.1 h.2.2.1.1 hm θ)

/-- With no mirrors and every ray active, a possible connection is one of `FusionVariables`:
opposite signs, and a common instance. -/
theorem partner_eng {C : MConstellation U} (hm : ∀ s, ¬ C.mirror s) (ha : ∀ s, C.active s)
    {s t : Slot} :
    Partner C s t ↔ Conn C.toConstellation C.term (fun s => s ∈ C.slots) s t := by
  constructor
  · rintro ⟨hs, ht, ⟨-, -, hc⟩, hci⟩
    rcases hc with ⟨-, -, hsg⟩ | ⟨h, -⟩
    · exact ⟨hs, ht, fun e => hsg (by rw [e]), hsg, hci⟩
    · exact absurd h (hm s)
  · rintro ⟨hs, ht, -, hsg, hci⟩
    exact ⟨hs, ht, ⟨ha s, ha t, Or.inl ⟨hm s, hm t, hsg⟩⟩, hci⟩

namespace Diagram

variable (C : MConstellation U) (d : Diagram U)

/-- All the link equations. -/
def eqsAll : List (U.Term × U.Term) := linkEqs (d.rays C) d.link (fun _ _ => True) (d.ot C)

/-- Well formed: links are read both ways, join live ray occurrences at possible connections;
each occurrence's renaming can be undone, and different occurrences share no variable. -/
structure WF : Prop where
  live : ∀ r r', d.link r = some r' → d.live C r ∧ d.live C r'
  ne : ∀ r r', d.link r = some r' → r ≠ r'
  symm : ∀ r r', d.link r = some r' → d.link r' = some r
  conn : ∀ r r', d.link r = some r' → Partner C (d.slot r) (d.slot r')
  inv : ∀ v, ∃ ρ : U.Subst, ∀ t, U.app ρ (U.app (d.ren v) t) = t
  apart : ∀ v w, v ≠ w → ∀ (s t : Slot) (x : U.Var),
    x ∈ U.vars (U.app (d.ren v) (C.term s)) → x ∉ U.vars (U.app (d.ren w) (C.term t))

/-- Paths along links that `ok` allows. -/
inductive Path (ok : ROcc → ROcc → Prop) : Nat → Nat → Prop
  | refl (v : Nat) : Path ok v v
  | tail {u v w : Nat} (j k : Nat) : Path ok u v → d.link (v, j) = some (w, k) →
      ok (v, j) (w, k) → Path ok u w

/-- Connected and not empty. -/
def Connected : Prop := d.occ ≠ [] ∧ ∀ v ∈ d.occ, ∀ w ∈ d.occ, d.Path (fun _ _ => True) v w

/-- Saturated: every ray occurrence that has a possible partner is linked. -/
def Saturated : Prop := ∀ r, d.live C r → (∃ t, Partner C (d.slot r) t) → d.link r ≠ none

/-- Correct: the link equations have a solution. -/
def Correct : Prop := ∃ σ, U.mgu (d.eqsAll C) = some σ

/-- What execution keeps: a correct saturated diagram. -/
def CorrectSat : Prop := d.WF C ∧ d.Connected ∧ d.Saturated C ∧ d.Correct C

end Diagram

theorem path_trans {d : Diagram U} {ok : ROcc → ROcc → Prop} {u v w : Nat}
    (h₁ : d.Path ok u v) (h₂ : d.Path ok v w) : d.Path ok u w := by
  induction h₂ with
  | refl => exact h₁
  | tail j k _ hl hok ih => exact Diagram.Path.tail j k ih hl hok

theorem path_mono {d : Diagram U} {ok ok' : ROcc → ROcc → Prop} (h : ∀ r r', ok r r' → ok' r r')
    {u v : Nat} (hp : d.Path ok u v) : d.Path ok' u v := by
  induction hp with
  | refl => exact Diagram.Path.refl _
  | tail j k _ hl hok ih => exact Diagram.Path.tail j k ih hl (h _ _ hok)

/-! ## The first stage, and the pieces of a diagram -/

/-- The first stage, as a constellation: the stars marked `first`, where only rays of the colours
marked `col` can link. -/
def firstPart (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) :
    MConstellation U where
  slots := C.slots.filter fun s => first s.1
  sign := C.sign
  term := C.term
  mirror := C.mirror
  active := fun s => C.active s ∧ col s = true

theorem mem_firstPart {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool} {s : Slot} :
    s ∈ (firstPart C first col).slots ↔ s ∈ C.slots ∧ first s.1 = true := by
  simp [firstPart, List.mem_filter]

theorem partner_firstPart {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool}
    {s t : Slot} : Partner (firstPart C first col) s t ↔
      Partner C s t ∧ first s.1 = true ∧ first t.1 = true ∧ col s = true ∧ col t = true := by
  unfold Partner
  simp only [mem_firstPart]
  constructor
  · rintro ⟨⟨hs, fs⟩, ⟨ht, ft⟩, ⟨⟨as, cs⟩, ⟨at', ct⟩, hc⟩, hci⟩
    exact ⟨⟨hs, ht, ⟨as, at', hc⟩, hci⟩, fs, ft, cs, ct⟩
  · rintro ⟨⟨hs, ht, ⟨as, at', hc⟩, hci⟩, fs, ft, cs, ct⟩
    exact ⟨⟨hs, fs⟩, ⟨ht, ft⟩, ⟨⟨as, cs⟩, ⟨at', ct⟩, hc⟩, hci⟩

/-- A link of the first stage: between stars marked `first`, by rays of colours marked `col`. -/
def FL (first : Nat → Bool) (col : Slot → Bool) (d : Diagram U) (r r' : ROcc) : Prop :=
  first (d.lab r.1) = true ∧ first (d.lab r'.1) = true ∧ col (d.slot r) = true ∧
    col (d.slot r') = true

theorem fl_symm {first : Nat → Bool} {col : Slot → Bool} {d : Diagram U} :
    ∀ r r', FL first col d r r' → FL first col d r' r :=
  fun _ _ h => ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- `pc` names the pieces: first-stage links stay inside a piece, and each piece is
connected by such links. -/
structure Pieces (first : Nat → Bool) (col : Slot → Bool) (d : Diagram U) (pc : Nat → Nat) :
    Prop where
  stay : ∀ r r', d.link r = some r' → FL first col d r r' → pc r.1 = pc r'.1
  conn : ∀ v ∈ d.occ, ∀ w ∈ d.occ, first (d.lab v) = true → first (d.lab w) = true →
    pc v = pc w → d.Path (FL first col d) v w

/-- The piece named `c`: its occurrences, and the links inside it. -/
def piece (first : Nat → Bool) (col : Slot → Bool) (d : Diagram U) (pc : Nat → Nat) (c : Nat) :
    Diagram U where
  occ := d.occ.filter fun v => first (d.lab v) && decide (pc v = c)
  lab := d.lab
  ren := d.ren
  link := fun r => if first (d.lab r.1) = true ∧ pc r.1 = c then
      match d.link r with
      | some r' => if FL first col d r r' then some r' else none
      | none => none
    else none

section pieces

variable {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool} {d : Diagram U}
  {pc : Nat → Nat}

theorem mem_piece_occ {c v : Nat} :
    v ∈ (piece first col d pc c).occ ↔ v ∈ d.occ ∧ first (d.lab v) = true ∧ pc v = c := by
  simp [piece, List.mem_filter]

theorem piece_link {c : Nat} {r r' : ROcc} :
    (piece first col d pc c).link r = some r' ↔
      first (d.lab r.1) = true ∧ pc r.1 = c ∧ d.link r = some r' ∧ FL first col d r r' := by
  simp only [piece]
  split
  next h =>
    cases hl : d.link r with
    | none => simp
    | some r'' =>
      by_cases hf : FL first col d r r''
      · simp only [hf, ite_true, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨h.1, h.2, rfl, hf⟩
        · rintro ⟨-, -, e, -⟩; exact e
      · simp only [hf, ite_false]
        constructor
        · intro e; cases e
        · rintro ⟨-, -, e, h'⟩; cases e; exact absurd h' hf
  next h =>
    constructor
    · intro e; cases e
    · rintro ⟨h1, h2, -, -⟩; exact absurd ⟨h1, h2⟩ h

theorem piece_link_none {c : Nat} {r : ROcc} (h : d.link r = none) :
    (piece first col d pc c).link r = none := by
  cases hp : (piece first col d pc c).link r with
  | none => rfl
  | some r' =>
    obtain ⟨-, -, e, -⟩ := piece_link.1 hp
    rw [h] at e; cases e

theorem piece_live {c : Nat} {r : ROcc} :
    (piece first col d pc c).live (firstPart C first col) r ↔
      d.live C r ∧ first (d.lab r.1) = true ∧ pc r.1 = c := by
  unfold Diagram.live Diagram.slot
  rw [mem_piece_occ, mem_firstPart]
  show (r.1 ∈ d.occ ∧ first (d.lab r.1) = true ∧ pc r.1 = c) ∧ (d.lab r.1, r.2) ∈ C.slots ∧
      first (d.lab r.1) = true ↔ _
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, -⟩; exact ⟨⟨h1, h4⟩, h2, h3⟩
  · rintro ⟨⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4, h2⟩

theorem piece_wf (hwf : d.WF C) (hpc : Pieces first col d pc) (c : Nat) :
    (piece first col d pc c).WF (firstPart C first col) where
  live r r' h := by
    obtain ⟨f1, hc, hl, hfl⟩ := piece_link.1 h
    have e := hpc.stay r r' hl hfl
    obtain ⟨l1, l2⟩ := hwf.live r r' hl
    exact ⟨piece_live.2 ⟨l1, f1, hc⟩, piece_live.2 ⟨l2, hfl.2.1, e ▸ hc⟩⟩
  ne r r' h := hwf.ne r r' (piece_link.1 h).2.2.1
  symm r r' h := by
    obtain ⟨-, hc, hl, hfl⟩ := piece_link.1 h
    have e := hpc.stay r r' hl hfl
    exact piece_link.2 ⟨hfl.2.1, e ▸ hc, hwf.symm r r' hl, fl_symm r r' hfl⟩
  conn r r' h := by
    obtain ⟨-, -, hl, hfl⟩ := piece_link.1 h
    exact partner_firstPart.2 ⟨hwf.conn r r' hl, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2⟩
  inv v := hwf.inv v
  apart v w hvw s t x hx := hwf.apart v w hvw s t x hx

/-- A path along first-stage links, starting in piece `c`, stays in piece `c`. -/
theorem piece_path (hpc : Pieces first col d pc) {c u : Nat} (fu : first (d.lab u) = true)
    (hu : pc u = c) {v : Nat} (hp : d.Path (FL first col d) u v) :
    (first (d.lab v) = true ∧ pc v = c) ∧ (piece first col d pc c).Path (fun _ _ => True) u v := by
  induction hp with
  | refl => exact ⟨⟨fu, hu⟩, Diagram.Path.refl _⟩
  | tail j k _ hl hok ih =>
    obtain ⟨⟨fv, hv⟩, p⟩ := ih
    have e := hpc.stay _ _ hl hok
    refine ⟨⟨hok.2.1, e ▸ hv⟩, Diagram.Path.tail j k p ?_ trivial⟩
    exact piece_link.2 ⟨fv, hv, hl, hok⟩

theorem piece_connected (hpc : Pieces first col d pc) {v : Nat} (hv : v ∈ d.occ)
    (fv : first (d.lab v) = true) : (piece first col d pc (pc v)).Connected := by
  refine ⟨fun h => ?_, fun u hu w hw => ?_⟩
  · have : v ∈ (piece first col d pc (pc v)).occ := mem_piece_occ.2 ⟨hv, fv, rfl⟩
    rw [h] at this; cases this
  · obtain ⟨hu, fu, cu⟩ := mem_piece_occ.1 hu
    obtain ⟨hw, fw, cw⟩ := mem_piece_occ.1 hw
    exact (piece_path hpc fu cu (hpc.conn u hu w hw fu fw (cu.trans cw.symm))).2

/-- The equations of a piece are the links of the diagram inside the piece. -/
theorem unifies_piece {θ : U.Subst} {c : Nat} :
    Unifies U.toUnif θ ((piece first col d pc c).eqsAll (firstPart C first col)) ↔
      ∀ r r', d.live C r → first (d.lab r.1) = true → pc r.1 = c → d.link r = some r' →
        FL first col d r r' → U.app θ (d.ot C r) = U.app θ (d.ot C r') := by
  unfold Diagram.eqsAll
  rw [unifies_linkEqs]
  constructor
  · intro h r r' hl f1 hc hlk f2
    exact h r (mem_rays.2 (piece_live.2 ⟨hl, f1, hc⟩)) r' (piece_link.2 ⟨f1, hc, hlk, f2⟩) trivial
  · intro h r hr r' hlk _
    obtain ⟨hl, f1, hc⟩ := piece_live.1 (mem_rays.1 hr)
    obtain ⟨-, -, hlk, f2⟩ := piece_link.1 hlk
    exact h r r' hl f1 hc hlk f2

end pieces

theorem path_single {d : Diagram U} {ok : ROcc → ROcc → Prop} {v w j k : Nat}
    (hl : d.link (v, j) = some (w, k)) (hok : ok (v, j) (w, k)) : d.Path ok v w :=
  Diagram.Path.tail j k (Diagram.Path.refl v) hl hok

/-- Paths go both ways, links being read both ways. -/
theorem path_symm {C : MConstellation U} {d : Diagram U} (hwf : d.WF C)
    {ok : ROcc → ROcc → Prop} (hok : ∀ r r', ok r r' → ok r' r) {u v : Nat}
    (hp : d.Path ok u v) : d.Path ok v u := by
  induction hp with
  | refl => exact Diagram.Path.refl _
  | tail j k _ hl h ih => exact path_trans (path_single (hwf.symm _ _ hl) (hok _ _ h)) ih

section pieces2

variable {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool} {d : Diagram U}

/-- Along first-stage links, the piece does not change. -/
theorem path_pc {pc : Nat → Nat} (hpc : Pieces first col d pc) {u v : Nat}
    (hp : d.Path (FL first col d) u v) : pc u = pc v := by
  induction hp with
  | refl => rfl
  | tail j k _ hl h ih => exact ih.trans (hpc.stay _ _ hl h)

/-- The pieces are fixed by the diagram: any two namings of them group the same occurrences. -/
theorem pieces_unique {pc pc' : Nat → Nat} (hpc : Pieces first col d pc)
    (hpc' : Pieces first col d pc')
    {v w : Nat} (hv : v ∈ d.occ) (hw : w ∈ d.occ) (fv : first (d.lab v) = true)
    (fw : first (d.lab w) = true) : pc v = pc w ↔ pc' v = pc' w :=
  ⟨fun e => path_pc hpc' (hpc.conn v hv w hw fv fw e),
    fun e => path_pc hpc (hpc'.conn v hv w hw fv fw e)⟩

/-- Every diagram has its pieces: name each by the first occurrence, in the list, that reaches
it by first-stage links. -/
theorem pieces_exist (hwf : d.WF C) : ∃ pc : Nat → Nat, Pieces first col d pc := by
  let pc : Nat → Nat := fun v =>
    (d.occ.find? fun w => decide (d.Path (FL first col d) w v)).getD 0
  have same : ∀ {u v : Nat}, d.Path (FL first col d) u v → pc u = pc v := by
    intro u v h
    have e : (fun w => decide (d.Path (FL first col d) w u)) =
        (fun w => decide (d.Path (FL first col d) w v)) := by
      funext w
      apply decide_eq_decide.2
      exact ⟨fun h' => path_trans h' h, fun h' => path_trans h' (path_symm hwf fl_symm h)⟩
    simp only [pc, e]
  have found : ∀ v ∈ d.occ, d.Path (FL first col d) (pc v) v := by
    intro v hv
    cases hf : d.occ.find? (fun w => decide (d.Path (FL first col d) w v)) with
    | none =>
      have := List.find?_eq_none.1 hf v hv
      simp only [decide_eq_true_eq] at this
      exact absurd (Diagram.Path.refl v) this
    | some w0 =>
      have h0 := List.find?_some hf
      simp only [decide_eq_true_eq] at h0
      simp only [pc, hf, Option.getD_some]
      exact h0
  refine ⟨pc, fun r r' hl h => same (path_single hl h), ?_⟩
  intro v hv w hw _ _ e
  have pv := found v hv
  have pw := found w hw
  rw [e] at pv
  exact path_trans (path_symm hwf fl_symm pv) pw

end pieces2

/-! ## The second stage, read on the diagram -/

section stage2

variable (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) (d : Diagram U)
  (pc : Nat → Nat)
  (σs : Nat → U.Subst)

/-- The term of a ray occurrence in the second stage: for an occurrence of a first-stage star, its
piece's unifier applied. -/
def qt (r : ROcc) : U.Term :=
  if first (d.lab r.1) = true then U.app (σs (pc r.1)) (d.ot C r) else d.ot C r

/-- The equations of the first-stage links. -/
def eqsFirst : List (U.Term × U.Term) := linkEqs (d.rays C) d.link (FL first col d) (d.ot C)

/-- The equations of the other links. -/
def eqsCross : List (U.Term × U.Term) :=
  linkEqs (d.rays C) d.link (fun r r' => ¬ FL first col d r r') (d.ot C)

/-- The equations of the second stage: the other links, with second-stage terms. -/
def eqsQ : List (U.Term × U.Term) :=
  linkEqs (d.rays C) d.link (fun r r' => ¬ FL first col d r r') (qt C first d pc σs)

/-- A possible partner in the second stage, for a ray from the position `s` with term `u`: a ray
of a star outside the first stage, or a free ray of some first-stage result. -/
def PsiPartner (s : Slot) (u : U.Term) : Prop :=
  (∃ t ∈ C.slots, first t.1 = false ∧ Compat C s t ∧ CommonInstance U.toUnif u (C.term t)) ∨
  (∃ (P : Diagram U) (σ : U.Subst) (r : ROcc), P.CorrectSat (firstPart C first col) ∧
    U.mgu (P.eqsAll (firstPart C first col)) = some σ ∧ P.live (firstPart C first col) r ∧
    P.link r = none ∧ Compat C s (P.slot r) ∧ CommonInstance U.toUnif u (U.app σ (P.ot C r)))

/-- Paths of the second stage: along links the first stage does not make, or within a piece. -/
inductive QPath : Nat → Nat → Prop
  | refl (v : Nat) : QPath v v
  | link {u v w : Nat} (j k : Nat) : QPath u v → d.link (v, j) = some (w, k) →
      ¬ FL first col d (v, j) (w, k) → QPath u w
  | jump {u v w : Nat} : QPath u v → first (d.lab v) = true → first (d.lab w) = true →
      w ∈ d.occ → pc v = pc w → QPath u w

/-- The second-stage diagram, read on `d`: its occurrences are the pieces and the occurrences
outside the first stage. It is connected, its links are possible connections of the second
stage, it is saturated there (a free ray has no second-stage partner), and its equations have a
solution. -/
def Stage2 : Prop :=
  (d.occ ≠ [] ∧ ∀ v ∈ d.occ, ∀ w ∈ d.occ, QPath first col d pc v w) ∧
  (∀ r r', d.link r = some r' → ¬ FL first col d r r' →
    CommonInstance U.toUnif (qt C first d pc σs r) (qt C first d pc σs r')) ∧
  (∀ r, d.live C r → d.link r = none →
    ¬ PsiPartner C first col (d.slot r) (qt C first d pc σs r)) ∧
  (∃ σ₂, U.mgu (eqsQ C first col d pc σs) = some σ₂)

end stage2

/-- (a) No lost partner, for partners in stars outside the first stage: a free ray of a
first-stage result can still meet, after that result's unifier, every possible partner it has in a
star outside the first stage. -/
def CondARest (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  ∀ (P : Diagram U) (σ : U.Subst), P.CorrectSat (firstPart C first col) →
    U.mgu (P.eqsAll (firstPart C first col)) = some σ →
    ∀ r, P.live (firstPart C first col) r → P.link r = none →
    ∀ t ∈ C.slots, first t.1 = false → Partner C (P.slot r) t →
    CommonInstance U.toUnif (U.app σ (P.ot C r)) (C.term t)

/-- (a) No lost partner, for partners in first-stage results: two free rays of first-stage results
whose positions are possible partners, by a link the first stage does not make, can still meet
after their results' unifiers. -/
def CondAResults (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  ∀ (P : Diagram U) (σ : U.Subst), P.CorrectSat (firstPart C first col) →
    U.mgu (P.eqsAll (firstPart C first col)) = some σ →
    ∀ r, P.live (firstPart C first col) r → P.link r = none →
    ∀ (P' : Diagram U) (σ' : U.Subst) (r' : ROcc), P'.CorrectSat (firstPart C first col) →
      U.mgu (P'.eqsAll (firstPart C first col)) = some σ' → P'.live (firstPart C first col) r' →
      P'.link r' = none → Partner C (P.slot r) (P'.slot r') →
      ¬ (col (P.slot r) = true ∧ col (P'.slot r') = true) →
      CommonInstance U.toUnif (U.app σ (P.ot C r)) (U.app σ' (P'.ot C r'))

/-- (a) No lost partner, both parts. -/
def CondA (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  CondARest C first col ∧ CondAResults C first col

/-- (b) No vanished partner, for rays in stars outside the first stage: such a ray whose possible
partner is in the first stage can still meet that partner as a free ray of some first-stage
result. -/
def CondBRest (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  ∀ s ∈ C.slots, first s.1 = false → ∀ t, first t.1 = true → Partner C s t →
    ∃ (P : Diagram U) (σ : U.Subst) (r : ROcc), P.CorrectSat (firstPart C first col) ∧
      U.mgu (P.eqsAll (firstPart C first col)) = some σ ∧ P.live (firstPart C first col) r ∧
      P.link r = none ∧ P.slot r = t ∧
      CommonInstance U.toUnif (C.term s) (U.app σ (P.ot C r))

/-- (b) No vanished partner, for links between first-stage stars that the first stage does not
make: the partner is a free ray of some first-stage result (that the two can still meet is
`CondAResults`). -/
def CondBResults (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  ∀ s t, first s.1 = true → first t.1 = true → Partner C s t →
    ¬ (col s = true ∧ col t = true) →
    ∃ (P : Diagram U) (σ : U.Subst) (r : ROcc), P.CorrectSat (firstPart C first col) ∧
      U.mgu (P.eqsAll (firstPart C first col)) = some σ ∧ P.live (firstPart C first col) r ∧
      P.link r = none ∧ P.slot r = t

/-- (b) No vanished partner, both parts. -/
def CondB (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  CondBRest C first col ∧ CondBResults C first col

/-- Staging by stars (every colour in the first stage): the parts for first-stage results hold
by themselves, so the conditions are those for stars outside the first stage. -/
theorem condAResults_stars {C : MConstellation U} {first : Nat → Bool} :
    CondAResults C first (fun _ => true) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc
  exact absurd ⟨rfl, rfl⟩ hcc

theorem condBResults_stars {C : MConstellation U} {first : Nat → Bool} :
    CondBResults C first (fun _ => true) := by
  intro _ _ _ _ _ hcc
  exact absurd ⟨rfl, rfl⟩ hcc

/-- Staging by colours (every star in the first stage): the parts for stars outside the first
stage hold by themselves. -/
theorem condARest_colours {C : MConstellation U} {col : Slot → Bool} :
    CondARest C (fun _ => true) col := by
  intro _ _ _ _ _ _ _ _ _ hf
  simp at hf

theorem condBRest_colours {C : MConstellation U} {col : Slot → Bool} :
    CondBRest C (fun _ => true) col := by
  intro _ _ hf
  simp at hf

section main

variable {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool} {d : Diagram U}
  {pc : Nat → Nat} {σs : Nat → U.Subst}

theorem ci_qt_left {r : ROcc} {u : U.Term} (h : CommonInstance U.toUnif (qt C first d pc σs r) u) :
    CommonInstance U.toUnif (C.term (d.slot r)) u := by
  unfold qt Diagram.ot at h
  split at h
  · exact ci_left (ci_left h)
  · exact ci_left h

theorem partner_of_ci {r : ROcc} {t : Slot} (hr : d.live C r) (ht : t ∈ C.slots)
    (hc : Compat C (d.slot r) t)
    (h : CommonInstance U.toUnif (C.term (d.slot r)) (C.term t)) :
    Partner C (d.slot r) t :=
  ⟨hr.2, ht, hc, h⟩

theorem unifies_split {θ : U.Subst} :
    Unifies U.toUnif θ (d.eqsAll C) ↔
      Unifies U.toUnif θ (eqsFirst C first col d ++ eqsCross C first col d) := by
  rw [unifies_append]
  unfold Diagram.eqsAll eqsFirst eqsCross
  simp only [unifies_linkEqs]
  constructor
  · intro h
    exact ⟨fun r hr r' hl _ => h r hr r' hl trivial, fun r hr r' hl _ => h r hr r' hl trivial⟩
  · rintro ⟨h₁, h₂⟩ r hr r' hl -
    by_cases hf : FL first col d r r'
    · exact h₁ r hr r' hl hf
    · exact h₂ r hr r' hl hf

theorem unifies_Q (hwf : d.WF C) {σ₁ τ : U.Subst}
    (hq : ∀ r, d.live C r → U.app σ₁ (d.ot C r) = qt C first d pc σs r) :
    Unifies U.toUnif τ (appE U.toUnif σ₁ (eqsCross C first col d)) ↔
      Unifies U.toUnif τ (eqsQ C first col d pc σs) := by
  rw [unifies_appE]
  unfold eqsCross eqsQ
  simp only [unifies_linkEqs]
  constructor
  · intro h r hr r' hl hk
    have e := h r hr r' hl hk
    rw [U.app_comp, U.app_comp, hq r (mem_rays.1 hr), hq r' (hwf.live r r' hl).2] at e
    exact e
  · intro h r hr r' hl hk
    rw [U.app_comp, U.app_comp, hq r (mem_rays.1 hr), hq r' (hwf.live r r' hl).2]
    exact h r hr r' hl hk

/-- The first stage, on the pieces of `d`: their unifiers, composed, give a most general unifier
of the first-stage links, which turns each ray occurrence's term into its
second-stage term. -/
theorem first_stage (hwf : d.WF C) (hpc : Pieces first col d pc)
    (hσs : ∀ v ∈ d.occ, first (d.lab v) = true →
      U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v)))
    (θ : U.Subst) :
    ∃ σ₁, IsMGU U.toUnif σ₁ (eqsFirst C first col d) ∧
      ∀ r, d.live C r → U.app σ₁ (d.ot C r) = qt C first d pc σs r := by
  obtain ⟨ι, hι⟩ := exists_id θ
  let E : Nat → List (U.Term × U.Term) := fun c =>
    (piece first col d pc c).eqsAll (firstPart C first col)
  let Var : Nat → U.Var → Prop := fun c x => ∃ v ∈ d.occ, first (d.lab v) = true ∧ pc v = c ∧
    ∃ s : Slot, x ∈ U.vars (U.app (d.ren v) (C.term s))
  let cs := dedup ((d.occ.filter fun v => first (d.lab v)).map pc)
  have hEvars : ∀ c, ∀ p ∈ E c, ∀ x, (x ∈ U.vars p.1 ∨ x ∈ U.vars p.2) → Var c x := by
    intro c p hp x hx
    obtain ⟨r, hr, r', hl, -, rfl⟩ := mem_linkEqs.1 hp
    obtain ⟨hlr, f1, hc⟩ := piece_live.1 (mem_rays.1 hr)
    obtain ⟨-, -, hlk, hfl⟩ := piece_link.1 hl
    rcases hx with hx | hx
    · exact ⟨r.1, hlr.1, f1, hc, d.slot r, hx⟩
    · have e := hpc.stay r r' hlk hfl
      exact ⟨r'.1, (hwf.live r r' hlk).2.1, hfl.2.1, e ▸ hc, d.slot r', hx⟩
  have hdisj : ∀ c c', c ≠ c' → ∀ x, Var c x → ¬ Var c' x := by
    rintro c c' hcc' x ⟨v, -, -, hv, s, hx⟩ ⟨v', -, -, hv', s', hx'⟩
    exact hwf.apart v v' (fun e => hcc' (by rw [← hv, ← hv', e])) s s' x hx hx'
  have hcs : ∀ c ∈ cs, U.mgu (E c) = some (σs c) := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem_dedup.1 hc)
    obtain ⟨hvo, fv⟩ := List.mem_filter.1 hv
    exact hσs v hvo (by simpa using fv)
  obtain ⟨σ₁, hm, hon, hoff⟩ := compose ι hι E σs Var hEvars hdisj cs (distinct_dedup _) hcs
  refine ⟨σ₁, isMGU_congr (fun τ => ?_) hm, ?_⟩
  · rw [unifies_flatMap]
    unfold eqsFirst
    rw [unifies_linkEqs]
    constructor
    · intro h r hr r' hl hfl
      have hlr := mem_rays.1 hr
      have hc : pc r.1 ∈ cs := mem_dedup.2
        (List.mem_map.2 ⟨r.1, List.mem_filter.2 ⟨hlr.1, by simpa using hfl.1⟩, rfl⟩)
      exact (unifies_piece.1 (h _ hc)) r r' hlr hfl.1 rfl hl hfl
    · intro h c _
      apply unifies_piece.2
      intro r r' hlr _ _ hl hfl
      exact h r (mem_rays.2 hlr) r' hl hfl
  · intro r hr
    unfold qt
    split
    next fr =>
      exact hon (pc r.1) (mem_dedup.2 (List.mem_map.2
        ⟨r.1, List.mem_filter.2 ⟨hr.1, by simpa using fr⟩, rfl⟩)) _
        (fun x hx => ⟨r.1, hr.1, fr, rfl, d.slot r, hx⟩)
    next fr =>
      apply hoff
      rintro x hx c - ⟨v, -, fv, -, s, hxv⟩
      exact hwf.apart v r.1 (fun e => fr (e ▸ fv)) s (d.slot r) x hxv hx

theorem path_to_qpath (hwf : d.WF C) (hpc : Pieces first col d pc) {u v : Nat}
    (hp : d.Path (fun _ _ => True) u v) : QPath first col d pc u v := by
  induction hp with
  | refl => exact QPath.refl _
  | @tail v' w' j k _ hl _ ih =>
    by_cases hf : FL first col d (v', j) (w', k)
    · exact QPath.jump ih hf.1 hf.2.1 (hwf.live _ _ hl).2.1 (hpc.stay _ _ hl hf)
    · exact QPath.link j k ih hl hf

theorem qpath_to_path (hwf : d.WF C) (hpc : Pieces first col d pc) {u v : Nat}
    (hp : QPath first col d pc u v) (hu : u ∈ d.occ) :
    v ∈ d.occ ∧ d.Path (fun _ _ => True) u v := by
  induction hp with
  | refl => exact ⟨hu, Diagram.Path.refl _⟩
  | link j k _ hl _ ih =>
    obtain ⟨_, p⟩ := ih
    exact ⟨(hwf.live _ _ hl).2.1, Diagram.Path.tail j k p hl trivial⟩
  | jump _ fv fw hw e ih =>
    obtain ⟨hv, p⟩ := ih
    exact ⟨hw, path_trans p (path_mono (fun _ _ _ => trivial) (hpc.conn _ hv _ hw fv fw e))⟩

/-- No vanished partner rules out the one competition that matters: a first-stage ray that has a
possible partner inside the first stage (`t`) cannot be linked, in any diagram, to a ray that
the first stage does not reach (`u`). For then some correct saturated first-stage result would
have that ray free, while it still has the partner `t` there. -/
theorem condB_no_split (hb : CondB C first col) {s t u : Slot} (hst : Partner C s t)
    (fs : first s.1 = true) (ft : first t.1 = true) (cs : col s = true) (ct : col t = true)
    (hsu : Partner C s u) (hnot : ¬ (first u.1 = true ∧ col u = true)) : False := by
  have hus := partner_symm hsu
  have key : ∃ (P : Diagram U) (r : ROcc), P.CorrectSat (firstPart C first col) ∧
      P.live (firstPart C first col) r ∧ P.link r = none ∧ P.slot r = s := by
    by_cases fu : first u.1 = true
    · have cu : ¬ col u = true := fun h => hnot ⟨fu, h⟩
      obtain ⟨P, -, r, h1, -, h3, h4, h5⟩ := hb.2 u s fu fs hus (fun h => cu h.1)
      exact ⟨P, r, h1, h3, h4, h5⟩
    · have fu' : first u.1 = false := by simpa using fu
      obtain ⟨P, -, r, h1, -, h3, h4, h5, -⟩ := hb.1 u hus.1 fu' s fs hus
      exact ⟨P, r, h1, h3, h4, h5⟩
  obtain ⟨P, r, hP, hl, hn, hs⟩ := key
  have h1 : Partner C (P.slot r) t := by rw [hs]; exact hst
  have h2 : first (P.slot r).1 = true := by rw [hs]; exact fs
  have h3 : col (P.slot r) = true := by rw [hs]; exact cs
  exact hP.2.2.1 r hl ⟨t, partner_firstPart.2 ⟨h1, h2, ft, h3, ct⟩⟩ hn

/-- **Cutting a diagram into stages.** With no lost and no vanished partner (competition is allowed:
`condB_no_split` excludes the only kind that would matter), a diagram of the whole constellation is
correct and saturated exactly when its pieces are correct saturated diagrams of the first stage and
the diagram they form with the rest is a correct saturated diagram of the second stage. The first
stage is any choice of stars and of colours: staging by stars and staging by colours are two cases.
-/
theorem cut_expand (ha : CondA C first col) (hb : CondB C first col)
    (hwf : d.WF C) (hpc : Pieces first col d pc) :
    d.CorrectSat C ↔
      (∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectSat (firstPart C first col)) ∧
      ∃ σs : Nat → U.Subst, (∀ v ∈ d.occ, first (d.lab v) = true →
          U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v))) ∧
        Stage2 C first col d pc σs := by
  constructor
  · rintro ⟨-, hcon, hsat, σ, hσ⟩
    have hU : Unifies U.toUnif σ (d.eqsAll C) := (mgu_isMGU hσ).1
    have hUp : ∀ c, Unifies U.toUnif σ ((piece first col d pc c).eqsAll (firstPart C first col)) :=
      fun c => unifies_piece.2 (fun r r' hl _ _ hlk _ =>
        (unifies_linkEqs.1 hU) r (mem_rays.2 hl) r' hlk trivial)
    have pcs : ∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectSat (firstPart C first col) := by
      intro v hv fv
      refine ⟨piece_wf hwf hpc _, piece_connected hpc hv fv, ?_, mgu_of_unifies (hUp _)⟩
      rintro r hr ⟨t, ht⟩ hnone
      obtain ⟨hl, f1, hc⟩ := piece_live.1 hr
      obtain ⟨hpt, fs, ft, c1, ct⟩ := partner_firstPart.1 ht
      cases hlk : d.link r with
      | none => exact hsat r hl ⟨t, hpt⟩ hlk
      | some r' =>
        by_cases hin : first (d.lab r'.1) = true ∧ col (d.slot r') = true
        · have := piece_link.2 ⟨f1, hc, hlk, ⟨f1, hin.1, c1, hin.2⟩⟩
          rw [hnone] at this; cases this
        · exact condB_no_split hb hpt fs ft c1 ct (hwf.conn r r' hlk) hin
    let σs : Nat → U.Subst := fun c =>
      (U.mgu ((piece first col d pc c).eqsAll (firstPart C first col))).getD σ
    have hσs : ∀ v ∈ d.occ, first (d.lab v) = true →
        U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) =
          some (σs (pc v)) := by
      intro v hv fv
      obtain ⟨σ', h'⟩ := (pcs v hv fv).2.2.2
      simp [σs, h']
    refine ⟨pcs, σs, hσs, ?_, ?_, ?_, ?_⟩
    · -- connected
      exact ⟨hcon.1, fun v hv w hw => path_to_qpath hwf hpc (hcon.2 v hv w hw)⟩
    · -- the links of the second stage are possible connections there
      have inst : ∀ r, d.live C r → ∃ ρ : U.Subst,
          U.app σ (d.ot C r) = U.app ρ (qt C first d pc σs r) := by
        intro r hr
        unfold qt
        split
        next fr =>
          obtain ⟨ρ, hρ⟩ := (mgu_isMGU (hσs r.1 hr.1 fr)).2 σ (hUp _)
          exact ⟨ρ, hρ _⟩
        next => exact ⟨σ, rfl⟩
      intro r r' hl _
      obtain ⟨l1, l2⟩ := hwf.live r r' hl
      obtain ⟨ρ₁, h₁⟩ := inst r l1
      obtain ⟨ρ₂, h₂⟩ := inst r' l2
      exact ⟨ρ₁, ρ₂, by
        rw [← h₁, ← h₂]
        exact (unifies_linkEqs.1 hU) r (mem_rays.2 l1) r' hl trivial⟩
    · -- saturated in the second stage
      intro r hr hnone hpsi
      rcases hpsi with ⟨t, ht, -, hsg, hci⟩ | ⟨P, σ', r', -, -, hr', -, hsg, hci⟩
      · exact hsat r hr ⟨t, partner_of_ci hr ht hsg (ci_qt_left hci)⟩ hnone
      · have hs' : P.slot r' ∈ C.slots := (mem_firstPart.1 hr'.2).1
        have h1 := ci_right hci
        unfold Diagram.ot at h1
        exact hsat r hr ⟨P.slot r', partner_of_ci hr hs' hsg (ci_qt_left (ci_right h1))⟩ hnone
    · -- correct in the second stage
      obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ
      obtain ⟨σ₂, h₂⟩ := exists_mgu_appE' hm (unifies_split.1 hU)
      exact mgu_of_unifies ((unifies_Q hwf hq).1 (mgu_isMGU h₂).1)
  · rintro ⟨pcs, σs, hσs, ⟨hqn, hqc⟩, -, hqs, σ₂, hσ₂⟩
    refine ⟨hwf, ⟨hqn, fun v hv w hw => (qpath_to_path hwf hpc (hqc v hv w hw) hv).2⟩, ?_, ?_⟩
    · -- saturated
      rintro r hr ⟨t, ht⟩ hnone
      have hts : t ∈ C.slots := ht.2.1
      have hsg : Compat C (d.slot r) t := ht.2.2.1
      by_cases fr : first (d.lab r.1) = true
      · have hlive : (piece first col d pc (pc r.1)).live (firstPart C first col) r :=
          piece_live.2 ⟨hr, fr, rfl⟩
        have hA1 := ha.1 _ _ (pcs r.1 hr.1 fr) (hσs r.1 hr.1 fr) r hlive (piece_link_none hnone)
        have hA2 := ha.2 _ _ (pcs r.1 hr.1 fr) (hσs r.1 hr.1 fr) r hlive (piece_link_none hnone)
        by_cases ft : first t.1 = true
        · by_cases hcc : col (d.slot r) = true ∧ col t = true
          · exact (pcs r.1 hr.1 fr).2.2.1 r hlive
              ⟨t, partner_firstPart.2 ⟨ht, fr, ft, hcc.1, hcc.2⟩⟩ (piece_link_none hnone)
          · obtain ⟨P, σ', r', hP, hσ', hr', hn', hslot⟩ := hb.2 (d.slot r) t fr ft ht hcc
            have hci := hA2 P σ' r' hP hσ' hr' hn' (by rw [hslot]; exact ht)
              (by rw [hslot]; exact hcc)
            apply hqs r hr hnone
            right
            refine ⟨P, σ', r', hP, hσ', hr', hn', by rw [hslot]; exact hsg, ?_⟩
            simp only [qt, fr, ite_true]
            exact hci
        · have hci := hA1 t hts (by simpa using ft) ht
          apply hqs r hr hnone
          left
          refine ⟨t, hts, by simpa using ft, hsg, ?_⟩
          simp only [qt, fr, ite_true]
          exact hci
      · have hq : qt C first d pc σs r = d.ot C r := by simp [qt, fr]
        apply hqs r hr hnone
        by_cases ft : first t.1 = true
        · obtain ⟨P, σ', r', hP, hσ', hr', hn', hslot, hci⟩ :=
            hb.1 (d.slot r) hr.2 (by simp only [Diagram.slot]; simpa using fr) t ft ht
          right
          refine ⟨P, σ', r', hP, hσ', hr', hn', by rw [hslot]; exact hsg, ?_⟩
          rw [hq]
          exact ci_ren (hwf.inv r.1) hci
        · left
          refine ⟨t, hts, by simpa using ft, hsg, ?_⟩
          rw [hq]
          exact ci_ren (hwf.inv r.1) ht.2.2.2
    · -- correct
      obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ₂
      have h₂ : IsMGU U.toUnif σ₂ (appE U.toUnif σ₁ (eqsCross C first col d)) :=
        isMGU_congr (fun τ => (unifies_Q hwf hq).symm) (mgu_isMGU hσ₂)
      exact mgu_of_unifies (unifies_split.2 (isMGU_comp hm h₂).1)

/-- **The results agree up to renaming.** The joint unifier `σ` and the staged one (the first
stage's `σ₁`, then the second stage's `σ₂`) are each an instance of the other; `σ₁` turns every
ray occurrence's term into its second-stage term. -/
theorem results_agree (hwf : d.WF C) (hpc : Pieces first col d pc)
    (hσs : ∀ v ∈ d.occ, first (d.lab v) = true →
      U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v)))
    {σ σ₂ : U.Subst} (hσ : U.mgu (d.eqsAll C) = some σ)
    (hσ₂ : U.mgu (eqsQ C first col d pc σs) = some σ₂) :
    ∃ σ₁, (∀ r, d.live C r → U.app σ₁ (d.ot C r) = qt C first d pc σs r) ∧
      EquallyGeneral U.toUnif (U.comp σ₁ σ₂) σ := by
  obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ
  have h₂ : IsMGU U.toUnif σ₂ (appE U.toUnif σ₁ (eqsCross C first col d)) :=
    isMGU_congr (fun τ => (unifies_Q hwf hq).symm) (mgu_isMGU hσ₂)
  have hc : IsMGU U.toUnif (U.comp σ₁ σ₂) (d.eqsAll C) :=
    isMGU_congr (fun τ => unifies_split.symm) (isMGU_comp hm h₂)
  exact ⟨σ₁, hq, equallyGeneral_of_isMGU hc (mgu_isMGU hσ)⟩

/-- So each free ray's result in one run is an instance of its result in the other, by the same
two substitutions for every ray. -/
theorem results_rename (hwf : d.WF C) (hpc : Pieces first col d pc)
    (hσs : ∀ v ∈ d.occ, first (d.lab v) = true →
      U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v)))
    {σ σ₂ : U.Subst} (hσ : U.mgu (d.eqsAll C) = some σ)
    (hσ₂ : U.mgu (eqsQ C first col d pc σs) = some σ₂) :
    ∃ ρ ρ' : U.Subst, ∀ r, d.live C r →
      U.app σ (d.ot C r) = U.app ρ (U.app σ₂ (qt C first d pc σs r)) ∧
      U.app σ₂ (qt C first d pc σs r) = U.app ρ' (U.app σ (d.ot C r)) := by
  obtain ⟨σ₁, hq, ⟨ρ, hρ⟩, ⟨ρ', hρ'⟩⟩ := results_agree hwf hpc hσs hσ hσ₂
  refine ⟨ρ, ρ', fun r hr => ⟨?_, ?_⟩⟩
  · rw [hρ, U.app_comp, hq r hr]
  · rw [← hq r hr, ← U.app_comp, hρ']

end main

/-! ## Saturated is Eng's maximality -/

/-- `d'` extends `d`: it keeps `d`'s occurrences, their stars and their links. -/
def Extends (d d' : Diagram U) : Prop :=
  (∀ v ∈ d.occ, v ∈ d'.occ) ∧ (∀ v ∈ d.occ, d'.lab v = d.lab v) ∧
  (∀ r r', d.link r = some r' → d'.link r = some r')

/-- Maximal, Eng's saturation: no connected well-formed extension adds a link at a ray
occurrence of `d`. -/
def Maximal (C : MConstellation U) (d : Diagram U) : Prop :=
  ∀ d' : Diagram U, d'.WF C → d'.Connected → Extends d d' →
    ∀ r, d.live C r → d'.link r = d.link r

theorem lt_foldr_max_succ : ∀ {l : List Nat} {v : Nat}, v ∈ l → v < l.foldr max 0 + 1
  | a :: l, v, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_foldr_max_succ h) (Nat.succ_le_succ (Nat.le_max_right _ _))

/-- **Saturated means maximal.** A connected well-formed diagram is saturated, every ray
occurrence with a possible partner linked, exactly when no extension adds a link: a free ray
with a possible partner can always be linked to a new copy of the partner's star. -/
theorem saturated_iff_maximal {C : MConstellation U} {d : Diagram U} (hwf : d.WF C)
    (hcon : d.Connected) : d.Saturated C ↔ Maximal C d := by
  constructor
  · intro hsat d' hwf' _ hext r hr
    cases hl : d.link r with
    | some r' => exact hext.2.2 r r' hl
    | none =>
      cases hl' : d'.link r with
      | none => rfl
      | some r'' =>
        exfalso
        have hp := hwf'.conn r r'' hl'
        have e : d'.slot r = d.slot r := by
          simp only [Diagram.slot, hext.2.1 r.1 hr.1]
        rw [e] at hp
        exact hsat r hr ⟨_, hp⟩ hl
  · intro hmax r hr ⟨t, ht⟩ hnone
    let n := d.occ.foldr max 0 + 1
    have hn : ∀ v ∈ d.occ, v ≠ n := fun v hv e => by
      have := lt_foldr_max_succ hv
      simp only [n] at e
      omega
    have hrn : r.1 ≠ n := hn r.1 hr.1
    have hnr : (n, t.2) ≠ r := fun e => hrn (by rw [← e])
    let d' : Diagram U :=
      { occ := n :: d.occ
        lab := fun v => if v = n then t.1 else d.lab v
        link := fun q => if q = r then some (n, t.2) else if q = (n, t.2) then some r else d.link q
        ren := d.ren }
    have lab_old : ∀ v ∈ d.occ, d'.lab v = d.lab v := fun v hv => by simp [d', hn v hv]
    have slot_old : ∀ q, q.1 ∈ d.occ → d'.slot q = d.slot q := fun q hq => by
      simp only [Diagram.slot, lab_old q.1 hq]
    have slot_new : d'.slot (n, t.2) = t := by simp [d', Diagram.slot]
    have link_r : d'.link r = some (n, t.2) := by simp [d']
    have link_n : d'.link (n, t.2) = some r := by simp [d', hnr]
    have link_old : ∀ q, q.1 ∈ d.occ → q ≠ r → d'.link q = d.link q := fun q hq hqr => by
      have : q ≠ (n, t.2) := fun e => hn q.1 hq (by rw [e])
      simp [d', hqr, this]
    have live_old : ∀ q, d.live C q → d'.live C q := fun q ⟨h1, h2⟩ =>
      ⟨List.mem_cons_of_mem _ h1, by rw [slot_old q h1]; exact h2⟩
    have live_new : d'.live C (n, t.2) := ⟨List.mem_cons_self .., by rw [slot_new]; exact ht.2.1⟩
    -- old links are kept, and never touch `r` or the new occurrence
    have old : ∀ q q', d.link q = some q' → d'.link q = some q' := fun q q' h => by
      have hq := (hwf.live q q' h).1
      have hqr : q ≠ r := fun e => by rw [e, hnone] at h; cases h
      rw [link_old q hq.1 hqr, h]
    have hwf' : d'.WF C := by
      refine ⟨fun q q' h => ?_, fun q q' h => ?_, fun q q' h => ?_, fun q q' h => ?_, hwf.inv,
        hwf.apart⟩
      · by_cases hqr : q = r
        · subst hqr
          rw [link_r] at h; cases h
          exact ⟨live_old _ hr, live_new⟩
        · by_cases hqn : q = (n, t.2)
          · subst hqn
            rw [link_n] at h; cases h
            exact ⟨live_new, live_old _ hr⟩
          · have h' : d.link q = some q' := by simpa [d', hqr, hqn] using h
            obtain ⟨l1, l2⟩ := hwf.live q q' h'
            exact ⟨live_old q l1, live_old q' l2⟩
      · by_cases hqr : q = r
        · subst hqr
          rw [link_r] at h; cases h
          exact fun e => hnr e.symm
        · by_cases hqn : q = (n, t.2)
          · subst hqn
            rw [link_n] at h; cases h
            exact hnr
          · have h' : d.link q = some q' := by simpa [d', hqr, hqn] using h
            exact hwf.ne q q' h'
      · by_cases hqr : q = r
        · subst hqr
          rw [link_r] at h; cases h
          exact link_n
        · by_cases hqn : q = (n, t.2)
          · subst hqn
            rw [link_n] at h; cases h
            exact link_r
          · have h' : d.link q = some q' := by simpa [d', hqr, hqn] using h
            exact old q' q (hwf.symm q q' h')
      · by_cases hqr : q = r
        · subst hqr
          rw [link_r] at h; cases h
          rw [slot_new, slot_old _ hr.1]; exact ht
        · by_cases hqn : q = (n, t.2)
          · subst hqn
            rw [link_n] at h; cases h
            rw [slot_new, slot_old _ hr.1]; exact partner_symm ht
          · have h' : d.link q = some q' := by simpa [d', hqr, hqn] using h
            obtain ⟨l1, l2⟩ := hwf.live q q' h'
            rw [slot_old q l1.1, slot_old q' l2.1]
            exact hwf.conn q q' h'
    have lift : ∀ {u v : Nat}, d.Path (fun _ _ => True) u v → d'.Path (fun _ _ => True) u v := by
      intro u v hp
      induction hp with
      | refl => exact Diagram.Path.refl _
      | tail j k _ hl _ ih => exact Diagram.Path.tail j k ih (old _ _ hl) trivial
    have to_r : ∀ v ∈ d.occ, d'.Path (fun _ _ => True) v n :=
      fun v hv => Diagram.Path.tail r.2 t.2 (lift (hcon.2 v hv r.1 hr.1)) link_r trivial
    have from_r : ∀ w ∈ d.occ, d'.Path (fun _ _ => True) n w :=
      fun w hw => path_trans (path_single link_n trivial) (lift (hcon.2 r.1 hr.1 w hw))
    have hcon' : d'.Connected := by
      refine ⟨List.cons_ne_nil _ _, fun v hv w hw => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv <;> rcases List.mem_cons.1 hw with rfl | hw
      · exact Diagram.Path.refl _
      · exact from_r w hw
      · exact to_r v hv
      · exact lift (hcon.2 v hv w hw)
    have := hmax d' hwf' hcon' ⟨fun v hv => List.mem_cons_of_mem _ hv, lab_old, old⟩ r hr
    rw [link_r, hnone] at this
    cases this

/-! ## Robinson's terms can be renamed apart -/

theorem pow_odd_inj : ∀ {v w a b : Nat}, 2 ^ v * (2 * a + 1) = 2 ^ w * (2 * b + 1) → v = w
  | 0, 0, _, _, _ => rfl
  | 0, w + 1, a, b, h => by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_comm (2 ^ w) 2, Nat.mul_assoc] at h
    generalize 2 ^ w * (2 * b + 1) = k at h
    omega
  | v + 1, 0, a, b, h => by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc] at h
    generalize 2 ^ v * (2 * a + 1) = k at h
    omega
  | v + 1, w + 1, a, b, h => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_comm (2 ^ w) 2,
      Nat.mul_assoc, Nat.mul_assoc] at h
    exact congrArg (· + 1) (pow_odd_inj (Nat.eq_of_mul_eq_mul_left (by decide) h))

/-- With Robinson's terms, every occurrence can be given a renaming that can be undone, and
different occurrences share no variable: the variable `x` of occurrence `v` becomes
`2 ^ v * (2 x + 1)`. So the conditions `inv` and `apart` of `Diagram.WF` can always be met. -/
theorem robinson_renaming : ∃ ren : Nat → robinsonV.Subst,
    (∀ v, ∃ ρ : robinsonV.Subst, ∀ t, robinsonV.app ρ (robinsonV.app (ren v) t) = t) ∧
    (∀ v w, v ≠ w → ∀ (t u : robinsonV.Term) (x : robinsonV.Var),
      x ∈ robinsonV.vars (robinsonV.app (ren v) t) →
      x ∉ robinsonV.vars (robinsonV.app (ren w) u)) := by
  refine ⟨fun v x => RobinsonUnifier.Term.var (2 ^ v * (2 * x + 1)), fun v => ?_, ?_⟩
  · refine ⟨fun n => RobinsonUnifier.Term.var (n / 2 ^ v / 2), fun t => ?_⟩
    show RobinsonUnifier.inst _ (RobinsonUnifier.inst _ t) = t
    induction t with
    | var x =>
      show RobinsonUnifier.Term.var (2 ^ v * (2 * x + 1) / 2 ^ v / 2) = RobinsonUnifier.Term.var x
      rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
      congr 1
      omega
    | sym f => rfl
    | app a b iha ihb =>
      show RobinsonUnifier.Term.app _ _ = _
      rw [iha, ihb]
  · intro v w hvw t u x hx hx'
    obtain ⟨z, -, hz⟩ := RobinsonUnifier.vars_inst t hx
    obtain ⟨z', -, hz'⟩ := RobinsonUnifier.vars_inst u hx'
    simp only [RobinsonUnifier.vars] at hz hz'
    have e1 := List.mem_singleton.1 hz
    have e2 := List.mem_singleton.1 hz'
    exact hvw (pow_odd_inj (e1.symm.trans e2))

end

end FusionLoops
