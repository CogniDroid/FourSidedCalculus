/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.FusionLoops
import FourSided.SkeletonBridge

/-!
# The order of fusion in Girard's reading

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`FusionLoops` follows Eng's execution: a result is the actualisation of a correct *saturated*
diagram, saturation being judged among all diagrams, correct or not, so a correct diagram that can
still be extended gives nothing. Girard's execution (*Transcendental syntax I*, sections 2.2 to
2.4) keeps instead the correct diagrams with no free coloured ray: a diagram that leaves a ray of
an active colour free gives nothing, whether that ray has a possible partner or not, and nothing
is asked of the other diagrams. This file reads Girard's condition on the diagrams of
`FusionLoops`, loops and copies of stars included.

**Complete** (`Diagram.Complete`, `Diagram.CorrectComp`): every active ray occurrence is linked.
A complete diagram is saturated (`Diagram.saturated_of_complete`); the converse fails when a free
active ray has no possible partner, as in the first stage of the late-clash constellation.

**One assumption** (`PartnerClosed`): every possible partner of a ray that takes part in the first
stage takes part in it too. In Girard's staging by colours the first stage runs some pairs of
colours, and two rays can be linked only when their colours make a pair, so this holds by itself
(`partnerClosed_colours` gives its form there). For staging by stars it says that the first stage
leaves alone, as uncoloured, the rays that face the rest. It speaks only of pairs of ray positions,
so it can be checked on the constellation itself, unlike the conditions of `FusionLoops`, which
speak of every first-stage diagram. Without it the statement fails: with A = [+p(X), q(X)], q
neutral, and B = [-p(a)], staged by stars with A first and every colour, all at once gives q(a),
and in stages nothing, since the first stage leaves +p(X) free and active (argued by hand, and
checked by computer).

**Results.**
* `cut_complete`: with that assumption and no other (no conditions on lost or vanished partners;
  competition allowed), a diagram is correct and complete exactly when its pieces are correct
  complete diagrams of the first stage and the diagram they make with the rest is correct and
  complete in the second stage (`Stage2C`, read on the diagram as `Stage2` is). The free rays of
  that second-stage diagram are those of the whole diagram, so its completeness is the whole
  diagram's; what needs the assumption is that the pieces are complete.
* The results agree up to renaming of variables, by `results_agree` and `results_rename` of
  `FusionLoops`, which do not depend on saturation.
* `SkeletonBridge.correctComp_iff_of_iso`: being correct and complete depends only on the
  skeleton, up to isomorphism, for a unifier that can combine substitutions on terms with no
  variable in common (Robinson's can). So the results of `PieceSymmetry` and `StagedCut`, which
  are about skeletons, carry over as they do for correct saturated diagrams: the two runs agree
  in multiplicity up to the symmetries of the pieces.

No strong normalisation is needed: the statement is about each diagram, of any size, and says
nothing on whether there are finitely many.

**Trees.** Girard's diagrams are trees; here a diagram may have loops and copies, as in Eng's
execution. That a diagram is a tree exactly when its pieces and its second-stage diagram are is
`TreeCut.tree_cut`, for diagrams whose occurrences are listed once each, so the result holds for
trees too. With loops, pieces can have symmetries and the plain counts can differ: in the example
of `FusionLoops` every ray has a possible partner, so complete is the same as saturated there, and
staged by colours the counts are 11 and 15. Checked by computer, staging by colours, up to six
stars once expanded: with trees, staged and joint runs agree, with multiplicities, in all 2,988
runs on random constellations that finished (12 were too slow); with loops and copies, they give
the same result sets in all 2,992 runs that finished (4 constellations were too slow), and the
same multiplicities up to the symmetries of the pieces; and on the late clash and on a variant of
it whose stars meet Girard's conditions, both give nothing either way.
-/

namespace FusionLoops

open FusionVariables Classical

variable {U : UnifV}

namespace Diagram

variable (C : MConstellation U) (d : Diagram U)

/-- Complete, in Girard's sense: every ray occurrence that may take part in links (an active ray)
is linked. -/
def Complete : Prop := ∀ r, d.live C r → C.active (d.slot r) → d.link r ≠ none

/-- What Girard's execution keeps: a correct complete diagram. -/
def CorrectComp : Prop := d.WF C ∧ d.Connected ∧ d.Complete C ∧ d.Correct C

end Diagram

/-- A complete diagram is saturated: a ray with a possible partner is active. -/
theorem Diagram.saturated_of_complete {C : MConstellation U} {d : Diagram U}
    (h : d.Complete C) : d.Saturated C :=
  fun r hr ⟨_, ht⟩ => h r hr ht.2.2.1.1

/-- The first stage is closed under partners: every possible partner of a ray that takes part in
the first stage takes part in it too. -/
def PartnerClosed (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) : Prop :=
  ∀ s t, Partner C s t → first s.1 = true → col s = true → first t.1 = true ∧ col t = true

/-- Staging by colours (every star in the first stage): the assumption says that a ray of a
first-stage colour has its partners among rays of first-stage colours. -/
theorem partnerClosed_colours {C : MConstellation U} {col : Slot → Bool} :
    PartnerClosed C (fun _ => true) col ↔ ∀ s t, Partner C s t → col s = true → col t = true :=
  ⟨fun h s t hp hc => (h s t hp rfl hc).2, fun h s t hp _ hc => ⟨rfl, h s t hp hc⟩⟩

/-- The second stage in Girard's reading, read on `d`: connected, its links possible connections
of the second stage, complete (a free ray is not active), and correct. -/
def Stage2C (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) (d : Diagram U)
    (pc : Nat → Nat) (σs : Nat → U.Subst) : Prop :=
  (d.occ ≠ [] ∧ ∀ v ∈ d.occ, ∀ w ∈ d.occ, QPath first col d pc v w) ∧
  (∀ r r', d.link r = some r' → ¬ FL first col d r r' →
    CommonInstance U.toUnif (qt C first d pc σs r) (qt C first d pc σs r')) ∧
  (∀ r, d.live C r → d.link r = none → ¬ C.active (d.slot r)) ∧
  (∃ σ₂, U.mgu (eqsQ C first col d pc σs) = some σ₂)

section girard

variable {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool} {d : Diagram U}
  {pc : Nat → Nat}

/-- **Cutting a diagram into stages, in Girard's reading.** When the first stage is closed under
partners, and with no other condition, a diagram of the whole constellation is correct and
complete exactly when its pieces are correct complete diagrams of the first stage and the diagram
they form with the rest is correct and complete in the second stage. -/
theorem cut_complete (hcl : PartnerClosed C first col) (hwf : d.WF C)
    (hpc : Pieces first col d pc) :
    d.CorrectComp C ↔
      (∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectComp (firstPart C first col)) ∧
      ∃ σs : Nat → U.Subst, (∀ v ∈ d.occ, first (d.lab v) = true →
          U.mgu ((piece first col d pc (pc v)).eqsAll (firstPart C first col)) = some (σs (pc v))) ∧
        Stage2C C first col d pc σs := by
  constructor
  · rintro ⟨-, hcon, hcomp, σ, hσ⟩
    have hU : Unifies U.toUnif σ (d.eqsAll C) := (mgu_isMGU hσ).1
    have hUp : ∀ c, Unifies U.toUnif σ ((piece first col d pc c).eqsAll (firstPart C first col)) :=
      fun c => unifies_piece.2 (fun r r' hl _ _ hlk _ =>
        (unifies_linkEqs.1 hU) r (mem_rays.2 hl) r' hlk trivial)
    have pcs : ∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).CorrectComp (firstPart C first col) := by
      intro v hv fv
      refine ⟨piece_wf hwf hpc _, piece_connected hpc hv fv, ?_, mgu_of_unifies (hUp _)⟩
      intro r hr hact hnone
      have hact' : C.active (d.slot r) ∧ col (d.slot r) = true := hact
      obtain ⟨hl, f1, hc⟩ := piece_live.1 hr
      cases hlk : d.link r with
      | none => exact hcomp r hl hact'.1 hlk
      | some r' =>
        have hin := hcl _ _ (hwf.conn r r' hlk) f1 hact'.2
        have := piece_link.2 ⟨f1, hc, hlk, ⟨f1, hin.1, hact'.2, hin.2⟩⟩
        rw [hnone] at this
        cases this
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
    · -- complete in the second stage: its free rays are those of the whole diagram
      intro r hr hnone ha
      exact hcomp r hr ha hnone
    · -- correct in the second stage
      obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ
      obtain ⟨σ₂, h₂⟩ := exists_mgu_appE' hm (unifies_split.1 hU)
      exact mgu_of_unifies ((unifies_Q hwf hq).1 (mgu_isMGU h₂).1)
  · rintro ⟨-, σs, hσs, ⟨hqn, hqc⟩, -, hqs, σ₂, hσ₂⟩
    refine ⟨hwf, ⟨hqn, fun v hv w hw => (qpath_to_path hwf hpc (hqc v hv w hw) hv).2⟩, ?_, ?_⟩
    · -- complete
      intro r hr ha hnone
      exact hqs r hr hnone ha
    · -- correct
      obtain ⟨σ₁, hm, hq⟩ := first_stage hwf hpc hσs σ₂
      have h₂ : IsMGU U.toUnif σ₂ (appE U.toUnif σ₁ (eqsCross C first col d)) :=
        isMGU_congr (fun τ => (unifies_Q hwf hq).symm) (mgu_isMGU hσ₂)
      exact mgu_of_unifies (unifies_split.2 (isMGU_comp hm h₂).1)

end girard

end FusionLoops

namespace SkeletonBridge

open FusionVariables FusionLoops PieceSymmetry

/-- A diagram is complete exactly when its skeleton is saturated for the active positions. -/
theorem complete_iff {U : UnifV} (C : MConstellation U) (d : Diagram U) :
    d.Complete C ↔ SatS (toSkel d) (fun s => s ∈ C.slots ∧ C.active s) := by
  constructor
  · intro h v j hv hp
    exact h (v, j) ⟨hv, hp.1⟩ hp.2
  · intro h r hr ha
    exact h r.1 r.2 hr.1 ⟨hr.2, ha⟩

/-- **Two well-formed diagrams with isomorphic skeletons are correct and complete together.** -/
theorem correctComp_iff_of_iso {U : UnifG} {C : MConstellation U.toUnifV}
    {d d' : Diagram U.toUnifV} {f g : Nat → Nat} (hwf : d.WF C) (hwf' : d'.WF C)
    (hI : IsIso (toSkel d) (toSkel d') f g) : d.CorrectComp C ↔ d'.CorrectComp C := by
  have hc := connected_iff d
  have hc' := connected_iff d'
  have hs := complete_iff C d
  have hs' := complete_iff C d'
  have cI := connS_iff_of_iso hI (toSkel_closed hwf)
  have sI := satS_iff_of_iso hI (P := fun s => s ∈ C.slots ∧ C.active s)
  have kI := correct_iff_of_iso hwf hwf' hI
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨hwf', hc'.2 (cI.1 (hc.1 h1)), hs'.2 (sI.1 (hs.1 h2)), kI.1 h3⟩
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨hwf, hc.2 (cI.2 (hc'.1 h1)), hs.2 (sI.2 (hs'.1 h2)), kI.2 h3⟩

end SkeletonBridge
