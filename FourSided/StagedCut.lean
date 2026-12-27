/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.FusionLoops
import FourSided.PieceSymmetry

/-!
# Every second-stage diagram is the cut of a diagram

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`PieceSymmetry` shows that diagrams match their cuts up to the symmetries of the pieces, for
diagrams whose occurrences are numbered by natural numbers. A second-stage diagram glues to a
diagram numbered by pairs (node, occurrence inside the node). This file is the first small step
to the converse, that every second-stage diagram is the cut of some diagram:

* `renumber`: any skeleton whose occurrences carry an injective code into the natural numbers
  is isomorphic to one numbered by natural numbers, along that code.
* `pairCode`, `pairCode_inj`: such a code for pairs, `(u, v) ↦ 2 ^ u * (2 * v + 1)`.
* `renumber_pairs`: so every skeleton numbered by pairs, in particular every glued second-stage
  diagram, is isomorphic to one numbered by natural numbers.

* `restrict`, `restrict_iso`: links kept only at occurrences, which changes nothing up to
  isomorphism.
* `expand_symm`: when the links of a second-stage diagram and of its pieces are read both ways
  (an assumption: `Good` does not ask it, every run has it), so are the glued diagram's.
* `cut_pieces`: the renumbered gluing of such a good second-stage diagram, with each occurrence
  named by its node, has pieces in the sense of `PieceSymmetry.Cut.Pieces`.

* `staged_is_cut`: **every good second-stage diagram, read both ways, whose results are
  representatives (one for each class, as the cut chooses them), is the cut of a diagram up to
  the symmetries of the pieces**: of its own renumbered gluing.

With `PieceSymmetry.Cut.isomorphic_iff_staged` this closes the correspondence: classes of
diagrams and classes of second-stage diagrams up to the symmetries of the pieces match one to
one, each way.
-/

namespace StagedCut

open PieceSymmetry

attribute [local instance] Classical.propDecidable

/-- Renumbering along an injective code. -/
noncomputable def renum {α : Type} [Nonempty α] (e : α → Nat) (d : Skel α) : Skel Nat where
  occ n := ∃ x, d.occ x ∧ e x = n
  lab n := d.lab (if h : ∃ x, e x = n then Classical.choose h else Classical.choice ‹_›)
  link r := (d.link (if h : ∃ x, e x = r.1 then Classical.choose h else Classical.choice ‹_›,
    r.2)).map (mv e)

/-- The way back from the code. -/
noncomputable def back {α : Type} [Nonempty α] (e : α → Nat) (n : Nat) : α :=
  if h : ∃ x, e x = n then Classical.choose h else Classical.choice ‹_›

theorem back_code {α : Type} [Nonempty α] {e : α → Nat} (he : ∀ x y, e x = e y → x = y)
    (x : α) : back e (e x) = x := by
  have h : ∃ y, e y = e x := ⟨x, rfl⟩
  unfold back
  rw [dite_eq_left h]
  exact he _ _ (Classical.choose_spec h)

/-- **Renumbering.** A skeleton is isomorphic to its renumbering along an injective code. -/
theorem renumber {α : Type} [Nonempty α] {e : α → Nat} (he : ∀ x y, e x = e y → x = y)
    (d : Skel α) : IsIso d (renum e d) e (back e) := by
  have gf := back_code he
  refine ⟨⟨fun x hx => ⟨x, hx, rfl⟩, fun x _ => ?_, fun x _ j => ?_⟩,
    ⟨fun n hn => ?_, fun n _ => rfl, fun n _ j => ?_⟩, fun x _ => gf x, fun n hn => ?_⟩
  · show d.lab (back e (e x)) = d.lab x
    rw [gf]
  · show (d.link (back e (e x), j)).map (mv e) = _
    rw [gf]
  · obtain ⟨x, hx, rfl⟩ := hn
    rw [gf]; exact hx
  · show d.link (back e n, j) = ((d.link (back e n, j)).map (mv e)).map (mv (back e))
    rw [Option.map_map]
    cases d.link (back e n, j) with
    | none => rfl
    | some q =>
      show some q = some (back e (e q.1), q.2)
      rw [gf]
  · obtain ⟨x, _, rfl⟩ := hn
    rw [gf]

/-- A code for pairs. -/
def pairCode (p : Nat × Nat) : Nat := 2 ^ p.1 * (2 * p.2 + 1)

theorem pairCode_inj (p q : Nat × Nat) (h : pairCode p = pairCode q) : p = q := by
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := q
  have e1 : u = u' := FusionLoops.pow_odd_inj h
  subst e1
  have hpos : 0 < 2 ^ u := Nat.two_pow_pos u
  have e2 := Nat.eq_of_mul_eq_mul_left hpos h
  have : v = v' := by omega
  rw [this]

/-- **Every skeleton numbered by pairs is isomorphic to one numbered by natural numbers.** -/
theorem renumber_pairs (d : Skel (Nat × Nat)) :
    Isomorphic d (renum pairCode d) :=
  ⟨_, _, renumber pairCode_inj d⟩

/-- Links kept only at occurrences. -/
noncomputable def restrict {α : Type} (d : Skel α) : Skel α where
  occ := d.occ
  lab := d.lab
  link r := if d.occ r.1 then d.link r else none

theorem restrict_iso {α : Type} (d : Skel α) :
    IsIso d (restrict d) (fun x => x) (fun x => x) := by
  refine ⟨⟨fun _ h => h, fun _ _ => rfl, fun v hv j => ?_⟩,
    ⟨fun _ h => h, fun _ _ => rfl, fun v hv j => ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · show (if d.occ v then d.link (v, j) else none) = _
    rw [ite_eq_left hv, map_mv_id]
  · show d.link (v, j) = (if d.occ v then d.link (v, j) else none).map _
    rw [ite_eq_left (show d.occ v from hv), map_mv_id]

section cut

variable {first : Nat → Bool} {col : Nat × Nat → Bool} {S : Staged}

/-- A second-stage diagram whose links, and its pieces' links, are read both ways. -/
structure BothWays (S : Staged) : Prop where
  stage : ∀ p q, S.link p = some q → S.link q = some p
  piece : ∀ u R, S.kind u = some R → ∀ r q, R.occ r.1 → R.link r = some q → R.link q = some r

theorem expand_port_back (hS : Good first col S) (hB : BothWays S) {u v j : Nat}
    {p : Nat × (Nat × Nat)} (hp : S.link (u, (v, j)) = some p) :
    (expand S).link (out p) = some ((u, v), j) := by
  have hq := (hS.link_port _ _ hp).2
  have hback := hB.stage _ _ hp
  obtain ⟨-, hq2⟩ := hq
  show (expand S).link ((p.1, p.2.1), p.2.2) = _
  cases hk : S.kind p.1 with
  | none => rw [expand_link_none hk, show (p.1, (p.2.1, p.2.2)) = p from rfl, hback]; rfl
  | some R =>
    simp only [hk] at hq2
    rw [expand_link_port hk hq2.2, show (p.1, (p.2.1, p.2.2)) = p from rfl, hback]; rfl

/-- The glued diagram's links are read both ways. -/
theorem expand_symm (hS : Good first col S) (hB : BothWays S) {x : Nat × Nat} {j : Nat}
    {q : (Nat × Nat) × Nat} (hx : (expand S).occ x) (hl : (expand S).link (x, j) = some q) :
    (expand S).link q = some (x, j) := by
  obtain ⟨u, v⟩ := x
  have port : ∀ p, S.link (u, (v, j)) = some p →
      (S.link (u, (v, j))).map out = some q → (expand S).link q = some ((u, v), j) := by
    intro p hp hm
    rw [hp] at hm
    rw [← Option.some.inj hm]
    exact expand_port_back hS hB hp
  cases hk : S.kind u with
  | none =>
    rw [expand_link_none hk] at hl
    cases hs : S.link (u, (v, j)) with
    | none => rw [hs] at hl; cases hl
    | some p => exact port p hs hl
  | some R =>
    have hv : R.occ v := (inBlock_some hk).1 hx.2
    cases hr : R.link (v, j) with
    | some q' =>
      rw [expand_link_inner hk hr] at hl
      rw [← Option.some.inj hl]
      exact expand_link_inner hk (hB.piece u R hk (v, j) q' hv hr)
    | none =>
      rw [expand_link_port hk hr] at hl
      cases hs : S.link (u, (v, j)) with
      | none => rw [hs] at hl; cases hl
      | some p => exact port p hs hl

/-- The renumbered gluing, with links only at occurrences. -/
noncomputable def glued (S : Staged) : Skel Nat := restrict (renum pairCode (expand S))

/-- Each occurrence named by its node. -/
noncomputable def gluedCut (first : Nat → Bool) (col : Nat × Nat → Bool) (S : Staged) : Cut where
  first := first
  col := col
  d := glued S
  pc n := (back pairCode n).1

theorem glued_link {n j : Nat} {q : Nat × Nat} (h : (glued S).link (n, j) = some q) :
    ∃ x y, (expand S).occ x ∧ n = pairCode x ∧ (expand S).link (x, j) = some y ∧
      q = (pairCode y.1, y.2) := by
  change (if (renum pairCode (expand S)).occ n then _ else none) = some q at h
  split at h
  next hn =>
    obtain ⟨x, hx, rfl⟩ := hn
    change ((expand S).link (back pairCode (pairCode x), j)).map (mv pairCode) = some q at h
    rw [back_code pairCode_inj] at h
    cases hl : (expand S).link (x, j) with
    | none => rw [hl] at h; cases h
    | some y =>
      rw [hl] at h
      exact ⟨x, y, hx, rfl, hl, (Option.some.inj h).symm⟩
  next => cases h

theorem glued_link_of {x : Nat × Nat} {j : Nat} {y : (Nat × Nat) × Nat}
    (hx : (expand S).occ x) (h : (expand S).link (x, j) = some y) :
    (glued S).link (pairCode x, j) = some (pairCode y.1, y.2) := by
  change (if (renum pairCode (expand S)).occ (pairCode x) then _ else none) = _
  rw [ite_eq_left ⟨x, hx, rfl⟩]
  change ((expand S).link (back pairCode (pairCode x), j)).map (mv pairCode) = _
  rw [back_code pairCode_inj, h]
  rfl

theorem glued_lab (x : Nat × Nat) : (glued S).lab (pairCode x) = (expand S).lab x := by
  change (expand S).lab (back pairCode (pairCode x)) = _
  rw [back_code pairCode_inj]

/-- **The renumbered gluing has pieces**, each occurrence named by its node. -/
theorem cut_pieces (hS : Good first col S) (hB : BothWays S) : (gluedCut first col S).Pieces where
  occ r q h := by
    obtain ⟨n, j⟩ := r
    obtain ⟨x, y, hx, rfl, hl, rfl⟩ := glued_link h
    exact ⟨⟨x, hx, rfl⟩, ⟨y.1, expand_closed hS (x, j) y hx hl, rfl⟩⟩
  symm r q h := by
    obtain ⟨n, j⟩ := r
    obtain ⟨x, y, hx, rfl, hl, rfl⟩ := glued_link h
    have hy := expand_closed hS (x, j) y hx hl
    exact glued_link_of hy (expand_symm hS hB hx hl)
  stay r q h hf := by
    obtain ⟨n, j⟩ := r
    obtain ⟨x, y, hx, rfl, hl, rfl⟩ := glued_link h
    show (back pairCode (pairCode x)).1 = (back pairCode (pairCode y.1)).1
    rw [back_code pairCode_inj, back_code pairCode_inj]
    obtain ⟨a1, a2, a3, a4⟩ := hf
    change first ((glued S).lab (pairCode x)) = true at a1
    change first ((glued S).lab (pairCode y.1)) = true at a2
    change col ((glued S).lab (pairCode x), j) = true at a3
    change col ((glued S).lab (pairCode y.1), y.2) = true at a4
    rw [glued_lab] at a1 a2 a3 a4
    exact (fl_inner hS (y := y.1) (k := y.2) hl ⟨a1, a2, a3, a4⟩).symm
  conn v w hv hw := by
    obtain ⟨⟨x, hx, rfl⟩, fx, cx⟩ := hv
    obtain ⟨⟨x', hx', rfl⟩, fx', cx'⟩ := hw
    change (back pairCode (pairCode x)).1 = _ at cx
    change (back pairCode (pairCode x')).1 = _ at cx'
    rw [back_code pairCode_inj] at cx cx'
    change first ((glued S).lab (pairCode x)) = true at fx
    rw [glued_lab] at fx
    obtain ⟨u, a⟩ := x
    obtain ⟨u', b⟩ := x'
    simp only at cx cx'
    have hu : u' = u := cx'.trans cx.symm
    subst hu
    obtain ⟨hn, hba⟩ := hx
    obtain ⟨-, hbb⟩ := hx'
    cases hk : S.kind u' with
    | none =>
      rw [expand_lab_none hk] at fx
      rw [hS.rest_lab u' hn hk] at fx
      cases fx
    | some R =>
      have ha := (inBlock_some hk).1 hba
      have hb := (inBlock_some hk).1 hbb
      have hp := hS.piece_conn u' R hn hk a b ha hb
      have key : ∀ b', Path R a b' → R.occ b' ∧
          Path ((gluedCut first col S).piece ((gluedCut first col S).pc (pairCode (u', a))))
            (pairCode (u', a)) (pairCode (u', b')) := by
        intro b' hp'
        induction hp' with
        | refl => exact ⟨ha, Path.refl _⟩
        | @tail c e j k _ hl ih =>
          obtain ⟨hc, p⟩ := ih
          have he := hS.piece_occ u' R hk (c, j) (e, k) hc hl
          have hcx : (expand S).occ (u', c) := ⟨hn, (inBlock_some hk).2 hc⟩
          have hlink : (expand S).link ((u', c), j) = some ((u', e), k) :=
            expand_link_inner hk hl
          have cc := hS.piece_col u' R hk (c, j) (e, k) hc hl
          have lc : (glued S).lab (pairCode (u', c)) = R.lab c := by
            rw [glued_lab, expand_lab_some hk]
          have le : (glued S).lab (pairCode (u', e)) = R.lab e := by
            rw [glued_lab, expand_lab_some hk]
          have hpc : (gluedCut first col S).pc (pairCode (u', a)) = u' := by
            show (back pairCode (pairCode (u', a))).1 = u'
            rw [back_code pairCode_inj]
          refine ⟨he, Path.tail j k p ?_⟩
          rw [hpc]
          apply Cut.piece_link_iff.2
          refine ⟨⟨(u', c), hcx, rfl⟩, ?_, ?_, glued_link_of hcx hlink, ?_⟩
          · show first ((glued S).lab (pairCode (u', c))) = true
            rw [lc]; exact hS.piece_lab u' R hk c hc
          · show (back pairCode (pairCode (u', c))).1 = u'
            rw [back_code pairCode_inj]
          · refine ⟨?_, ?_, ?_, ?_⟩
            · show first ((glued S).lab (pairCode (u', c))) = true
              rw [lc]; exact hS.piece_lab u' R hk c hc
            · show first ((glued S).lab (pairCode (u', e))) = true
              rw [le]; exact hS.piece_lab u' R hk e he
            · show col ((glued S).lab (pairCode (u', c)), j) = true
              rw [lc]; exact cc.1
            · show col ((glued S).lab (pairCode (u', e)), k) = true
              rw [le]; exact cc.2
      exact (key b hp).2

/-- Representatives are their own representatives. -/
theorem rep_rep (R : Skel Nat) : rep (rep R) = rep R := rep_eq (rep_iso R)

/-- **Every good second-stage diagram is the cut of a diagram**, up to the symmetries of the
pieces: of its renumbered gluing. -/
theorem staged_is_cut (hS : Good first col S) (hB : BothWays S)
    (hrep : ∀ u R, S.kind u = some R → rep R = R) :
    (gluedCut first col S).Pieces ∧ ∃ h h' a a', SIso S (gluedCut first col S).stage h h' a a' := by
  have hK := cut_pieces hS hB
  refine ⟨hK, ?_⟩
  have canon : Canon S (gluedCut first col S).stage := by
    intro u u' R R' h1 h2 hi
    rcases Nat.mod_two_eq_zero_or_one u' with b | b
    · rw [Cut.kind_even b] at h2; cases h2
    rw [Cut.kind_odd b] at h2
    cases h2
    rw [← hrep u R h1, rep_eq hi, rep_rep]
  apply (expand_isomorphic_iff hS (Cut.stage_good hK) canon).1
  have i1 : Isomorphic (expand S) (renum pairCode (expand S)) := renumber_pairs _
  have i2 : Isomorphic (renum pairCode (expand S)) (glued S) := ⟨_, _, restrict_iso _⟩
  have i3 : Isomorphic (expand (gluedCut first col S).stage) (glued S) :=
    ⟨_, _, Cut.cut_iso hK⟩
  exact isomorphic_trans i1 (isomorphic_trans i2 (isomorphic_symm i3))

end cut

end StagedCut
