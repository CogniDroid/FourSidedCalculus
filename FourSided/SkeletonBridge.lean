/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.FusionLoops
import FourSided.PieceSymmetry

/-!
# From diagrams to their skeletons: saturation

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`PieceSymmetry` counts diagrams by their skeletons: occurrences, the star of each, and links. This
file is the first small step from `FusionLoops`' diagrams, which also carry renamings of
variables, to those skeletons.

* `toSkel`: the skeleton of a diagram, its renamings dropped.
* `saturated_iff`: a diagram is saturated (every ray occurrence with a possible partner is
  linked) exactly when its skeleton is, for the ray positions that have a possible partner.
* `satS_of_iso`: isomorphic skeletons are saturated together.
* `connected_iff`: a diagram is connected (not empty, any two occurrences joined by a path of
  links) exactly when its skeleton is; `connS_iff_of_iso`: isomorphic skeletons whose links lead
  to occurrences are connected together; `toSkel_closed`: a well-formed diagram's skeleton is
  such a one.

So saturation and connectedness are properties of the skeleton, and of its isomorphism class.

**Combining substitutions**, the first step towards correctness, which depends on the renamings.
`UnifG` adds one law to the unifier interface of `FusionLoops`: two substitutions can be combined
into one that acts as the first on one family of terms and as the second on another, when no
variable occurs in both families (`UnifG.glue`). `robinson_glue` proves it for Robinson's terms,
so `robinsonG` is an instance with no assumption left. `translate`: what a well-formed diagram
already gives, with no further law: for each occurrence, a substitution that undoes one renaming
of its variables and does another (`Diagram.WF.inv` is enough). `glue_list`: the law repeated
over a list, many substitutions combined into one where their families of terms share no
variable two by two. `glue_occ`: the two together, for two diagrams with the same occurrences,
the second well formed: one substitution acts on every occurrence's terms, as renamed in the
second, as `θ` acts on them as renamed in the first (`Diagram.WF.apart` gives the condition).
`correct_of_skel`, `correct_iff_of_skel`: two well-formed diagrams with the same occurrences,
stars and links, differing at most in how their occurrences' variables are renamed apart, are
correct together. So correctness, like saturation and connectedness, is a property of the
skeleton, under the combining law (which Robinson's terms satisfy).
`correct_iff_of_iso`: the same for isomorphic skeletons numbered differently (the renamings are
moved along the isomorphism, `transport`). `correctSat_iff_of_iso`: so two well-formed diagrams
with isomorphic skeletons are correct and saturated together, which is what `PieceSymmetry`
needs to count executions by skeletons.
-/

namespace SkeletonBridge

open FusionVariables FusionLoops PieceSymmetry

variable {U : UnifV}

/-- The skeleton of a diagram: its renamings dropped. -/
def toSkel (d : Diagram U) : Skel Nat where
  occ v := v ∈ d.occ
  lab := d.lab
  link := d.link

/-- Saturated, for a skeleton: every ray occurrence whose position `P` marks is linked. -/
def SatS {α : Type} (e : Skel α) (P : Nat × Nat → Prop) : Prop :=
  ∀ v j, e.occ v → P (e.lab v, j) → e.link (v, j) ≠ none

/-- A diagram is saturated exactly when its skeleton is, for the positions with a partner. -/
theorem saturated_iff (C : MConstellation U) (d : Diagram U) :
    d.Saturated C ↔ SatS (toSkel d) (fun s => ∃ t, Partner C s t) := by
  constructor
  · intro h v j hv hp
    obtain ⟨t, ht⟩ := hp
    exact h (v, j) ⟨hv, ht.1⟩ ⟨t, ht⟩
  · intro h r hr hp
    exact h r.1 r.2 hr.1 hp

/-- Isomorphic skeletons are saturated together. -/
theorem satS_of_iso {α β : Type} {e : Skel α} {e' : Skel β} {f : α → β} {g : β → α}
    (hI : IsIso e e' f g) {P : Nat × Nat → Prop} (h : SatS e P) : SatS e' P := by
  intro w j hw hp
  have hv := hI.2.1.1 w hw
  have hl : e.lab (g w) = e'.lab w := hI.2.1.2.1 w hw
  have hn := h (g w) j hv (by rw [hl]; exact hp)
  have e1 := hI.1.2.2 (g w) hv j
  rw [hI.2.2.2 w hw] at e1
  rw [e1]
  intro hz
  cases hk : e.link (g w, j) with
  | none => exact hn hk
  | some q => rw [hk] at hz; cases hz

theorem satS_iff_of_iso {α β : Type} {e : Skel α} {e' : Skel β} {f : α → β} {g : β → α}
    (hI : IsIso e e' f g) {P : Nat × Nat → Prop} : SatS e P ↔ SatS e' P :=
  ⟨satS_of_iso hI, satS_of_iso (isIso_symm hI)⟩

/-- Connected, for a skeleton: an occurrence, and a path of links between any two. -/
def ConnS {α : Type} (e : Skel α) : Prop :=
  (∃ v, e.occ v) ∧ ∀ v w, e.occ v → e.occ w → PieceSymmetry.Path e v w

theorem path_iff (d : Diagram U) {v w : Nat} :
    d.Path (fun _ _ => True) v w ↔ PieceSymmetry.Path (toSkel d) v w := by
  constructor
  · intro h
    induction h with
    | refl => exact PieceSymmetry.Path.refl _
    | tail j k _ hl _ ih => exact PieceSymmetry.Path.tail j k ih hl
  · intro h
    induction h with
    | refl => exact Diagram.Path.refl _
    | tail j k _ hl ih => exact Diagram.Path.tail j k ih hl trivial

/-- A diagram is connected exactly when its skeleton is. -/
theorem connected_iff (d : Diagram U) : d.Connected ↔ ConnS (toSkel d) := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨?_, fun v w hv hw => (path_iff d).1 (h v hv w hw)⟩
    cases hl : d.occ with
    | nil => exact absurd hl hne
    | cons v _ => exact ⟨v, by show v ∈ d.occ; rw [hl]; exact List.mem_cons_self⟩
  · rintro ⟨⟨v, hv⟩, h⟩
    refine ⟨fun he => ?_, fun v hv w hw => (path_iff d).2 (h v w hv hw)⟩
    have hv' : v ∈ d.occ := hv
    rw [he] at hv'
    cases hv'

/-- A well-formed diagram's links lead to its occurrences. -/
theorem toSkel_closed {C : MConstellation U} {d : Diagram U} (hwf : d.WF C) :
    Closed (toSkel d) :=
  fun r q _ hl => (hwf.live r q hl).2.1

theorem connS_of_iso {α β : Type} {e : Skel α} {e' : Skel β} {f : α → β} {g : β → α}
    (hI : IsIso e e' f g) (hc : Closed e) (h : ConnS e) : ConnS e' := by
  obtain ⟨⟨v, hv⟩, hp⟩ := h
  refine ⟨⟨f v, hI.1.1 v hv⟩, fun w₁ w₂ h₁ h₂ => ?_⟩
  have p := (path_map hI.1 hc (hI.2.1.1 w₁ h₁) (hp _ _ (hI.2.1.1 w₁ h₁) (hI.2.1.1 w₂ h₂))).2
  rwa [hI.2.2.2 w₁ h₁, hI.2.2.2 w₂ h₂] at p

/-- Isomorphic skeletons whose links lead to occurrences are connected together. -/
theorem connS_iff_of_iso {α β : Type} {e : Skel α} {e' : Skel β} {f : α → β} {g : β → α}
    (hI : IsIso e e' f g) (hc : Closed e) : ConnS e ↔ ConnS e' :=
  ⟨connS_of_iso hI hc, connS_of_iso (isIso_symm hI) (iso_closed (isIso_symm hI) hc)⟩

/-! ## Combining substitutions -/

/-- The unifier interface of `FusionLoops` with one more law: substitutions that act on families
of terms with no variable in common combine into one. -/
structure UnifG extends UnifV where
  glue : ∀ (σ τ : Subst) (P Q : Term → Prop),
    (∀ t t', P t → Q t' → ∀ x ∈ vars t, x ∉ vars t') →
    ∃ θ : Subst, (∀ t, P t → app θ t = app σ t) ∧ (∀ t, Q t → app θ t = app τ t)

/-- For Robinson's terms: take each variable from the first substitution if it occurs in the
first family, and from the second otherwise. -/
theorem robinson_glue (σ τ : RobinsonUnifier.Subst) (P Q : RobinsonUnifier.Term → Prop)
    (h : ∀ t t', P t → Q t' → ∀ x ∈ RobinsonUnifier.vars t, x ∉ RobinsonUnifier.vars t') :
    ∃ θ : RobinsonUnifier.Subst, (∀ t, P t → RobinsonUnifier.inst θ t = RobinsonUnifier.inst σ t) ∧
      (∀ t, Q t → RobinsonUnifier.inst θ t = RobinsonUnifier.inst τ t) := by
  classical
  refine ⟨fun x => if ∃ t, P t ∧ x ∈ RobinsonUnifier.vars t then σ x else τ x, ?_, ?_⟩
  · intro t ht
    apply RobinsonUnifier.inst_congr
    intro y hy
    exact ite_eq_left ⟨t, ht, hy⟩
  · intro t ht
    apply RobinsonUnifier.inst_congr
    intro y hy
    apply ite_eq_right
    rintro ⟨t', ht', hy'⟩
    exact h t' t ht' ht y hy' hy

/-- Robinson's unification, with the law for combining substitutions. -/
def robinsonG : UnifG := { robinsonV with glue := robinson_glue }

/-- For each occurrence, a substitution that turns its terms as renamed in `d'` into its terms as
renamed in `d`, followed by `θ`: undo the renaming of `d'` (`Diagram.WF.inv`), rename as `d` does,
then apply `θ`. A well-formed `d'` is all that is needed. -/
theorem translate {C : MConstellation U} {d d' : Diagram U} (hwf' : d'.WF C) (θ : U.Subst)
    (v : Nat) : ∃ σ : U.Subst, ∀ t, U.app σ (U.app (d'.ren v) t) = U.app θ (U.app (d.ren v) t) := by
  obtain ⟨ρ, hρ⟩ := hwf'.inv v
  refine ⟨U.comp ρ (U.comp (d.ren v) θ), fun t => ?_⟩
  rw [U.app_comp, U.app_comp, hρ]

/-- **Many substitutions combined into one**: on a list of indices, each with a substitution and
a family of terms, the families sharing no variable two by two. -/
theorem glue_list {U : UnifG} (σ : Nat → U.Subst) (P : Nat → U.Term → Prop)
    (hap : ∀ v w, v ≠ w → ∀ t t', P v t → P w t' → ∀ x ∈ U.vars t, x ∉ U.vars t') :
    ∀ L : List Nat, ∃ θ : U.Subst, ∀ v ∈ L, ∀ t, P v t → U.app θ t = U.app (σ v) t
  | [] => ⟨σ 0, fun _ hv => by cases hv⟩
  | w :: L => by
    obtain ⟨θ, hθ⟩ := glue_list σ P hap L
    by_cases hw : w ∈ L
    · exact ⟨θ, fun v hv t ht => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hθ _ hw t ht
        · exact hθ v hv t ht⟩
    · obtain ⟨θ', h1, h2⟩ := U.glue θ (σ w) (fun t => ∃ v ∈ L, P v t) (P w)
        (fun t t' ⟨v, hv, ht⟩ ht' => hap v w (fun e => hw (e ▸ hv)) t t' ht ht')
      refine ⟨θ', fun v hv t ht => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h2 t ht
      · rw [h1 t ⟨v, hv, ht⟩, hθ v hv t ht]

/-- **One substitution for all occurrences.** For two diagrams with the same list of
occurrences, the second well formed, and any `θ`: one substitution acts on each occurrence's
terms as renamed in the second diagram as `θ` acts on them as renamed in the first. -/
theorem glue_occ {U : UnifG} {C : MConstellation U.toUnifV} {d d' : Diagram U.toUnifV}
    (hwf' : d'.WF C) (θ : U.Subst) :
    ∃ θ' : U.Subst, ∀ v ∈ d'.occ, ∀ s,
      U.app θ' (U.app (d'.ren v) (C.term s)) = U.app θ (U.app (d.ren v) (C.term s)) := by
  have hσ : ∀ v, ∃ σ : U.Subst, ∀ t,
      U.app σ (U.app (d'.ren v) t) = U.app θ (U.app (d.ren v) t) :=
    fun v => translate (d := d) hwf' θ v
  let σ : Nat → U.Subst := fun v => Classical.choose (hσ v)
  have hs : ∀ v t, U.app (σ v) (U.app (d'.ren v) t) = U.app θ (U.app (d.ren v) t) :=
    fun v => Classical.choose_spec (hσ v)
  let P : Nat → U.Term → Prop := fun v t => ∃ s, t = U.app (d'.ren v) (C.term s)
  have hap : ∀ v w, v ≠ w → ∀ t t', P v t → P w t' → ∀ x ∈ U.vars t, x ∉ U.vars t' := by
    rintro v w hvw t t' ⟨s, rfl⟩ ⟨s', rfl⟩ x hx
    exact hwf'.apart v w hvw s s' x hx
  obtain ⟨θ', hθ'⟩ := glue_list σ P hap d'.occ
  exact ⟨θ', fun v hv s => by rw [hθ' v hv _ ⟨s, rfl⟩, hs]⟩

/-- **Correctness does not depend on the renamings.** If a diagram is correct, so is any
well-formed diagram with the same occurrences, stars and links: a solution of the first one's
link equations, carried occurrence by occurrence to the second one's renamings, solves the
second one's. -/
theorem correct_of_skel {U : UnifG} {C : MConstellation U.toUnifV} {d d' : Diagram U.toUnifV}
    (hwf' : d'.WF C) (hocc : d'.occ = d.occ) (hlab : d'.lab = d.lab) (hlink : d'.link = d.link)
    (h : d.Correct C) : d'.Correct C := by
  obtain ⟨σ, hσ⟩ := h
  have hU := (mgu_isMGU hσ).1
  obtain ⟨θ', hθ'⟩ := glue_occ (d := d) hwf' σ
  have es : ∀ q : ROcc, d'.slot q = d.slot q := fun q => by
    show (d'.lab q.1, q.2) = (d.lab q.1, q.2)
    rw [hlab]
  have live : ∀ q, d'.live C q → d.live C q := fun q hq =>
    ⟨hocc ▸ hq.1, (es q) ▸ hq.2⟩
  apply mgu_of_unifies (θ := θ')
  show Unifies U.toUnif θ' (linkEqs (d'.rays C) d'.link (fun _ _ => True) (d'.ot C))
  rw [unifies_linkEqs]
  intro r hr r' hl _
  have hr' : d'.live C r := mem_rays.1 hr
  have hl2 := hwf'.live r r' hl
  show U.app θ' (U.app (d'.ren r.1) (C.term (d'.slot r))) =
    U.app θ' (U.app (d'.ren r'.1) (C.term (d'.slot r')))
  rw [hθ' r.1 hr'.1, hθ' r'.1 hl2.2.1, es r, es r']
  have hl' : d.link r = some r' := by rw [← hlink]; exact hl
  exact (unifies_linkEqs.1 hU) r (mem_rays.2 (live r hr')) r' hl' trivial

theorem correct_iff_of_skel {U : UnifG} {C : MConstellation U.toUnifV} {d d' : Diagram U.toUnifV}
    (hwf : d.WF C) (hwf' : d'.WF C) (hocc : d'.occ = d.occ) (hlab : d'.lab = d.lab)
    (hlink : d'.link = d.link) : d.Correct C ↔ d'.Correct C :=
  ⟨correct_of_skel hwf' hocc hlab hlink,
    correct_of_skel hwf hocc.symm hlab.symm hlink.symm⟩

/-- The skeleton of `d'` with the renamings of `d` moved along `g`. -/
def transport (d d' : Diagram U) (g : Nat → Nat) : Diagram U where
  occ := d'.occ
  lab := d'.lab
  link := d'.link
  ren w := d.ren (g w)

/-- Moving the renamings along an isomorphism keeps correctness: the equations are the same,
reindexed. -/
theorem correct_transport {C : MConstellation U} {d d' : Diagram U} {f g : Nat → Nat}
    (hwf' : d'.WF C) (hI : IsIso (toSkel d) (toSkel d') f g) (h : d.Correct C) :
    (transport d d' g).Correct C := by
  obtain ⟨σ, hσ⟩ := h
  have hU := (mgu_isMGU hσ).1
  apply mgu_of_unifies (θ := σ)
  show Unifies U.toUnif σ (linkEqs ((transport d d' g).rays C) d'.link (fun _ _ => True)
    ((transport d d' g).ot C))
  rw [unifies_linkEqs]
  intro r hr r' hl _
  have hr' : (transport d d' g).live C r := mem_rays.1 hr
  have hl2 := hwf'.live r r' hl
  have lab1 : d.lab (g r.1) = d'.lab r.1 := hI.2.1.2.1 r.1 hr'.1
  have lab2 : d.lab (g r'.1) = d'.lab r'.1 := hI.2.1.2.1 r'.1 hl2.2.1
  have hlk : d.link (g r.1, r.2) = some (g r'.1, r'.2) := by
    have e := hI.2.1.2.2 r.1 hr'.1 r.2
    show (toSkel d).link (g r.1, r.2) = _
    rw [e]
    show Option.map (mv g) (d'.link r) = _
    rw [hl]; rfl
  have hlive : d.live C (g r.1, r.2) := by
    refine ⟨hI.2.1.1 r.1 hr'.1, ?_⟩
    show (d.lab (g r.1), r.2) ∈ C.slots
    rw [lab1]; exact hr'.2
  have e := (unifies_linkEqs.1 hU) (g r.1, r.2) (mem_rays.2 hlive) (g r'.1, r'.2) hlk trivial
  show U.app σ (U.app (d.ren (g r.1)) (C.term (d'.lab r.1, r.2))) =
    U.app σ (U.app (d.ren (g r'.1)) (C.term (d'.lab r'.1, r'.2)))
  rw [← lab1, ← lab2]
  exact e

/-- **Correctness is a property of the skeleton's isomorphism class.** -/
theorem correct_of_iso {U : UnifG} {C : MConstellation U.toUnifV} {d d' : Diagram U.toUnifV}
    {f g : Nat → Nat} (hwf' : d'.WF C) (hI : IsIso (toSkel d) (toSkel d') f g)
    (h : d.Correct C) : d'.Correct C :=
  correct_of_skel (d := transport d d' g) hwf' rfl rfl rfl (correct_transport hwf' hI h)

theorem correct_iff_of_iso {U : UnifG} {C : MConstellation U.toUnifV} {d d' : Diagram U.toUnifV}
    {f g : Nat → Nat} (hwf : d.WF C) (hwf' : d'.WF C) (hI : IsIso (toSkel d) (toSkel d') f g) :
    d.Correct C ↔ d'.Correct C :=
  ⟨correct_of_iso hwf' hI, correct_of_iso hwf (isIso_symm hI)⟩

/-- **Two well-formed diagrams with isomorphic skeletons are correct and saturated together.** -/
theorem correctSat_iff_of_iso {U : UnifG} {C : MConstellation U.toUnifV}
    {d d' : Diagram U.toUnifV} {f g : Nat → Nat} (hwf : d.WF C) (hwf' : d'.WF C)
    (hI : IsIso (toSkel d) (toSkel d') f g) : d.CorrectSat C ↔ d'.CorrectSat C := by
  have hc := connected_iff d
  have hc' := connected_iff d'
  have hs := saturated_iff C d
  have hs' := saturated_iff C d'
  have cI := connS_iff_of_iso hI (toSkel_closed hwf)
  have sI := satS_iff_of_iso hI (P := fun s => ∃ t, Partner C s t)
  have kI := correct_iff_of_iso hwf hwf' hI
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨hwf', hc'.2 (cI.1 (hc.1 h1)), hs'.2 (sI.1 (hs.1 h2)), kI.1 h3⟩
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨hwf, hc.2 (cI.2 (hc'.1 h1)), hs.2 (sI.2 (hs'.1 h2)), kI.2 h3⟩

end SkeletonBridge
