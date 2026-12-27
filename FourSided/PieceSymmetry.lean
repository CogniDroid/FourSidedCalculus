/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Diagrams in stages match up to the symmetries of the pieces

*Self-Duality and Half-Duality*, section 21, "The core, proved".

`FusionLoops` cuts a diagram into stages: its pieces, kept by first-stage links, are correct
saturated diagrams of the first stage, and the diagram they form with the rest is one of the
second stage. That fixes which diagrams the two runs make; this file counts them. A run counts
diagrams up to isomorphism; the staged run counts second-stage diagrams up to isomorphism, each
first-stage result being one star with its free rays in a fixed order. When a piece has a
symmetry (a cycle of copies of one star, turned), the staged run counts more: different
second-stage diagrams glue to the same diagram. This file proves that this is the only
difference.

Diagrams are read by their skeletons (`Skel`): occurrences, the star of each, and the links
between ray occurrences; renamings of variables and unifiers play no part in the counting, as
in Eng's execution, where diagrams are taken up to renaming. Isomorphisms (`IsIso`) are maps of
occurrences both ways, inverse to each other, keeping stars and links.

**Second stage** (`Staged`). A node is a star outside the first stage, or a first-stage result,
standing for the first-stage diagram it comes from; links join ports, the free ray occurrences
of the nodes. `expand` glues: each result node replaced by its diagram. `Good`: result nodes carry
connected diagrams made of first-stage links, stars outside the first stage carry none, and no
second-stage link is a first-stage link (in a run, saturation of the pieces gives this). `Canon`:
isomorphic pieces carry the same diagram, one representative for each class (`exists_rep`).
`SIso`: an isomorphism of second-stage diagrams in which each result node may also move its own
diagram by an automorphism; with every automorphism the identity it is a plain isomorphism, the
one the staged run counts by.

**Results.**
* `block_const` (A): any map of glued diagrams sends the occurrences of a piece into one node.
* `expand_iso` (C) and `siso_of_iso` (B), together `expand_isomorphic_iff`: two good staged
  diagrams glue to isomorphic diagrams exactly when an isomorphism of second-stage diagrams,
  up to the symmetries of the pieces, carries one to the other.
* `Cut.cut_iso` (D): every well-formed diagram with named pieces (`Cut.Pieces`) is isomorphic to
  the gluing of its cut (`Cut.stage`), each piece read through the representative of its class.
* `Cut.isomorphic_iff_staged`: two diagrams with the same first stage are isomorphic exactly
  when their cuts are isomorphic up to the symmetries of the pieces.

So a class of diagrams of the run all at once is a class of second-stage diagrams up to the
symmetries of the pieces: the staged run's count, divided out by those symmetries, is the joint
count. Without symmetric pieces every automorphism is the identity and the two counts agree.

**Covered elsewhere.** That being correct and saturated depends only on the skeleton, up to
isomorphism, is `SkeletonBridge.correctSat_iff_of_iso`, for a unifier that can combine
substitutions on terms with no variable in common (Robinson's can). That every good second-stage
diagram, its links read both ways and its results the chosen representatives, is the cut of a
diagram numbered by natural numbers is `StagedCut.staged_is_cut`.
-/

namespace PieceSymmetry

/-- The skeleton of a diagram: its occurrences, the star of each, and its links between ray
occurrences (occurrence, place), read both ways. -/
structure Skel (α : Type) where
  occ : α → Prop
  lab : α → Nat
  link : α × Nat → Option (α × Nat)

instance {α : Type} : Nonempty (Skel α) := ⟨⟨fun _ => False, fun _ => 0, fun _ => none⟩⟩

/-- Move a ray occurrence along a map of occurrences. -/
def mv {α β : Type} (f : α → β) (r : α × Nat) : β × Nat := (f r.1, r.2)

/-- Paths along links. -/
inductive Path {α : Type} (d : Skel α) : α → α → Prop
  | refl (v : α) : Path d v v
  | tail {u v w : α} (j k : Nat) : Path d u v → d.link (v, j) = some (w, k) → Path d u w

/-- `f` carries occurrences to occurrences, keeping stars and links. -/
def IsHom {α β : Type} (d : Skel α) (e : Skel β) (f : α → β) : Prop :=
  (∀ v, d.occ v → e.occ (f v)) ∧ (∀ v, d.occ v → e.lab (f v) = d.lab v) ∧
    (∀ v, d.occ v → ∀ j, e.link (f v, j) = (d.link (v, j)).map (mv f))

/-- An isomorphism: two such maps, inverse to each other on the occurrences. -/
def IsIso {α β : Type} (d : Skel α) (e : Skel β) (f : α → β) (g : β → α) : Prop :=
  IsHom d e f ∧ IsHom e d g ∧ (∀ v, d.occ v → g (f v) = v) ∧ (∀ w, e.occ w → f (g w) = w)

def Isomorphic {α β : Type} (d : Skel α) (e : Skel β) : Prop := ∃ f g, IsIso d e f g

theorem map_mv_id {α : Type} (o : Option (α × Nat)) : o.map (mv fun x => x) = o := by
  cases o <;> rfl

theorem isHom_id {α : Type} (d : Skel α) : IsHom d d (fun x => x) :=
  ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ => (map_mv_id _).symm⟩

theorem isHom_comp {α β γ : Type} {d : Skel α} {e : Skel β} {k : Skel γ} {f : α → β}
    {f' : β → γ} (h₁ : IsHom d e f) (h₂ : IsHom e k f') : IsHom d k (fun x => f' (f x)) := by
  refine ⟨fun v hv => h₂.1 _ (h₁.1 v hv), fun v hv => ?_, fun v hv j => ?_⟩
  · rw [h₂.2.1 _ (h₁.1 v hv), h₁.2.1 v hv]
  · rw [h₂.2.2 _ (h₁.1 v hv), h₁.2.2 v hv, Option.map_map]; rfl

theorem isomorphic_refl {α : Type} (d : Skel α) : Isomorphic d d :=
  ⟨_, _, isHom_id d, isHom_id d, fun _ _ => rfl, fun _ _ => rfl⟩

theorem isomorphic_symm {α β : Type} {d : Skel α} {e : Skel β} (h : Isomorphic d e) :
    Isomorphic e d := by
  obtain ⟨f, g, h1, h2, h3, h4⟩ := h
  exact ⟨g, f, h2, h1, h4, h3⟩

theorem isomorphic_trans {α β γ : Type} {d : Skel α} {e : Skel β} {k : Skel γ}
    (h : Isomorphic d e) (h' : Isomorphic e k) : Isomorphic d k := by
  obtain ⟨f, g, h1, h2, h3, h4⟩ := h
  obtain ⟨f', g', h1', h2', h3', h4'⟩ := h'
  refine ⟨_, _, isHom_comp h1 h1', isHom_comp h2' h2, fun v hv => ?_, fun w hw => ?_⟩
  · show g (g' (f' (f v))) = v
    rw [h3' _ (h1.1 v hv), h3 v hv]
  · show f' (f (g (g' w))) = w
    rw [h4 _ (h2'.1 w hw), h4' w hw]

/-- A representative of each class: one skeleton chosen for each class of isomorphic ones. -/
theorem exists_rep : ∃ rep : Skel Nat → Skel Nat,
    (∀ R, Isomorphic (rep R) R) ∧ (∀ R Q, Isomorphic R Q → rep R = rep Q) := by
  refine ⟨fun R => Classical.epsilon (fun Q => Isomorphic Q R), fun R => ?_, fun R Q h => ?_⟩
  · exact Classical.epsilon_spec (p := fun Q => Isomorphic Q R) ⟨R, isomorphic_refl R⟩
  · have e : (fun X : Skel Nat => Isomorphic X R) = (fun X => Isomorphic X Q) := by
      funext X
      exact propext ⟨fun hx => isomorphic_trans hx h, fun hx => isomorphic_trans hx
        (isomorphic_symm h)⟩
    show Classical.epsilon _ = Classical.epsilon _
    rw [e]


/-! ## Diagrams of the second stage, and gluing -/

/-- A diagram of the second stage. A node is an occurrence of a star outside the first stage
(`kind u = none`, its star `lab u`) or of a first-stage result (`kind u = some R`, `R` the
first-stage diagram it comes from). Links join ports `(u, (v, j))`: for a result, a free ray
occurrence `(v, j)` of `R`; for a star outside the first stage, `(0, j)`. -/
structure Staged where
  node : Nat → Prop
  kind : Nat → Option (Skel Nat)
  lab : Nat → Nat
  link : Nat × (Nat × Nat) → Option (Nat × (Nat × Nat))

/-- The occurrences that node `u` stands for. -/
def inBlock (S : Staged) (u v : Nat) : Prop :=
  match S.kind u with
  | none => v = 0
  | some R => R.occ v

/-- A port: a ray occurrence of a node that the first stage left free. -/
def port (S : Staged) (p : Nat × (Nat × Nat)) : Prop :=
  S.node p.1 ∧ match S.kind p.1 with
  | none => p.2.1 = 0
  | some R => R.occ p.2.1 ∧ R.link p.2 = none

/-- A port, as a ray occurrence of the glued diagram. -/
def out (p : Nat × (Nat × Nat)) : (Nat × Nat) × Nat := ((p.1, p.2.1), p.2.2)

/-- Gluing: every result node replaced by the first-stage diagram it comes from. -/
def expand (S : Staged) : Skel (Nat × Nat) where
  occ x := S.node x.1 ∧ inBlock S x.1 x.2
  lab x := match S.kind x.1 with
    | none => S.lab x.1
    | some R => R.lab x.2
  link r := match S.kind r.1.1 with
    | none => (S.link (r.1.1, (r.1.2, r.2))).map out
    | some R => match R.link (r.1.2, r.2) with
      | some q => some ((r.1.1, q.1), q.2)
      | none => (S.link (r.1.1, (r.1.2, r.2))).map out

section expand
variable {S : Staged} {u v j : Nat} {R : Skel Nat}

theorem expand_lab_none (hk : S.kind u = none) : (expand S).lab (u, v) = S.lab u := by
  simp only [expand, hk]

theorem expand_lab_some (hk : S.kind u = some R) : (expand S).lab (u, v) = R.lab v := by
  simp only [expand, hk]

theorem expand_link_none (hk : S.kind u = none) :
    (expand S).link ((u, v), j) = (S.link (u, (v, j))).map out := by
  simp only [expand, hk]

theorem expand_link_inner (hk : S.kind u = some R) {q : Nat × Nat} (hq : R.link (v, j) = some q) :
    (expand S).link ((u, v), j) = some ((u, q.1), q.2) := by
  simp only [expand, hk, hq]

theorem expand_link_port (hk : S.kind u = some R) (hq : R.link (v, j) = none) :
    (expand S).link ((u, v), j) = (S.link (u, (v, j))).map out := by
  simp only [expand, hk, hq]

theorem inBlock_none (hk : S.kind u = none) : inBlock S u v ↔ v = 0 := by
  simp only [inBlock, hk]

theorem inBlock_some (hk : S.kind u = some R) : inBlock S u v ↔ R.occ v := by
  simp only [inBlock, hk]

end expand

/-- A link of the first stage, read in a diagram: both ends in first-stage stars, both of colours
run first. -/
def FLe {α : Type} (first : Nat → Bool) (col : Nat × Nat → Bool) (d : Skel α) (r r' : α × Nat) :
    Prop :=
  first (d.lab r.1) = true ∧ first (d.lab r'.1) = true ∧ col (d.lab r.1, r.2) = true ∧
    col (d.lab r'.1, r'.2) = true

/-- What a second-stage diagram must be: stars outside the first stage at plain nodes; at result
nodes, connected first-stage diagrams made of first-stage links; and second-stage links between
ports, none of them a first-stage link. -/
structure Good (first : Nat → Bool) (col : Nat × Nat → Bool) (S : Staged) : Prop where
  rest_lab : ∀ u, S.node u → S.kind u = none → first (S.lab u) = false
  piece_lab : ∀ u R, S.kind u = some R → ∀ v, R.occ v → first (R.lab v) = true
  piece_ne : ∀ u R, S.node u → S.kind u = some R → ∃ v, R.occ v
  piece_occ : ∀ u R, S.kind u = some R → ∀ r q, R.occ r.1 → R.link r = some q → R.occ q.1
  piece_col : ∀ u R, S.kind u = some R → ∀ r q, R.occ r.1 → R.link r = some q →
    col (R.lab r.1, r.2) = true ∧ col (R.lab q.1, q.2) = true
  piece_conn : ∀ u R, S.node u → S.kind u = some R → ∀ v w, R.occ v → R.occ w → Path R v w
  link_port : ∀ p q, S.link p = some q → port S p ∧ port S q
  link_not_fl : ∀ p q, S.link p = some q → ¬ FLe first col (expand S) (out p) (out q)

/-- A map of second-stage diagrams: `h` on nodes, and on each result node `u` a map `a u` of its
first-stage diagram to itself, keeping stars and links. -/
structure SHom (S S' : Staged) (h : Nat → Nat) (a : Nat → Nat → Nat) : Prop where
  node : ∀ u, S.node u → S'.node (h u)
  kind : ∀ u, S.node u → S'.kind (h u) = S.kind u
  lab : ∀ u, S.node u → S.kind u = none → S'.lab (h u) = S.lab u
  rest : ∀ u, S.node u → S.kind u = none → a u 0 = 0
  piece : ∀ u R, S.node u → S.kind u = some R → IsHom R R (a u)
  link : ∀ p, port S p → S'.link (h p.1, (a p.1 p.2.1, p.2.2)) =
    (S.link p).map (fun q => (h q.1, (a q.1 q.2.1, q.2.2)))

/-- An isomorphism of second-stage diagrams up to the symmetries of the pieces: maps both ways,
inverse to each other. With every `a u` the identity it is a plain isomorphism. -/
structure SIso (S S' : Staged) (h h' : Nat → Nat) (a a' : Nat → Nat → Nat) : Prop where
  fwd : SHom S S' h a
  bwd : SHom S' S h' a'
  inv : ∀ u v, S.node u → inBlock S u v → h' (h u) = u ∧ a' (h u) (a u v) = v
  inv' : ∀ u v, S'.node u → inBlock S' u v → h (h' u) = u ∧ a (h' u) (a' u v) = v

/-- **Gluing keeps maps.** A map of second-stage diagrams glues to a map of the glued diagrams. -/
theorem expand_hom {S S' : Staged} {h : Nat → Nat} {a : Nat → Nat → Nat} (H : SHom S S' h a) :
    IsHom (expand S) (expand S') (fun x => (h x.1, a x.1 x.2)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx j => ?_⟩
  · obtain ⟨hn, hb⟩ := hx
    refine ⟨H.node _ hn, ?_⟩
    show inBlock S' (h x.1) (a x.1 x.2)
    cases hk : S.kind x.1 with
    | none =>
      rw [inBlock_none (H.kind _ hn ▸ hk)]
      rw [inBlock_none hk] at hb
      rw [hb]; exact H.rest _ hn hk
    | some R =>
      rw [inBlock_some (H.kind _ hn ▸ hk)]
      rw [inBlock_some hk] at hb
      exact (H.piece _ R hn hk).1 _ hb
  · obtain ⟨hn, hb⟩ := hx
    show (expand S').lab (h x.1, a x.1 x.2) = (expand S).lab (x.1, x.2)
    cases hk : S.kind x.1 with
    | none =>
      rw [expand_lab_none (H.kind _ hn ▸ hk), expand_lab_none hk]; exact H.lab _ hn hk
    | some R =>
      rw [expand_lab_some (H.kind _ hn ▸ hk), expand_lab_some hk]
      rw [inBlock_some hk] at hb
      exact (H.piece _ R hn hk).2.1 _ hb
  · obtain ⟨hn, hb⟩ := hx
    obtain ⟨u, v⟩ := x
    show (expand S').link ((h u, a u v), j) = ((expand S).link ((u, v), j)).map _
    have hmap : ∀ o : Option (Nat × (Nat × Nat)),
        (o.map fun q => (h q.1, (a q.1 q.2.1, q.2.2))).map out =
          (o.map out).map (mv fun x => (h x.1, a x.1 x.2)) := by
      intro o; cases o <;> rfl
    cases hk : S.kind u with
    | none =>
      have hb' : v = 0 := (inBlock_none hk).1 hb
      have hp : port S (u, (v, j)) := ⟨hn, by simp only [hk]; exact hb'⟩
      have hl := H.link _ hp
      rw [expand_link_none (H.kind _ hn ▸ hk), expand_link_none hk, hl, hmap]
    | some R =>
      have hb' : R.occ v := (inBlock_some hk).1 hb
      have hR := H.piece _ R hn hk
      cases hq : R.link (v, j) with
      | some q =>
        have e : R.link (a u v, j) = some (mv (a u) q) := by rw [hR.2.2 v hb' j, hq]; rfl
        rw [expand_link_inner (H.kind _ hn ▸ hk) e, expand_link_inner hk hq]; rfl
      | none =>
        have e : R.link (a u v, j) = none := by rw [hR.2.2 v hb' j, hq]; rfl
        have hp : port S (u, (v, j)) := ⟨hn, by simp only [hk]; exact ⟨hb', hq⟩⟩
        have hl := H.link _ hp
        rw [expand_link_port (H.kind _ hn ▸ hk) e, expand_link_port hk hq, hl, hmap]

/-- **Gluing keeps isomorphisms**, up to the symmetries of the pieces. -/
theorem expand_iso {S S' : Staged} {h h' : Nat → Nat} {a a' : Nat → Nat → Nat}
    (H : SIso S S' h h' a a') :
    IsIso (expand S) (expand S') (fun x => (h x.1, a x.1 x.2)) (fun x => (h' x.1, a' x.1 x.2)) :=
  ⟨expand_hom H.fwd, expand_hom H.bwd,
    fun x hx => by
      obtain ⟨e1, e2⟩ := H.inv x.1 x.2 hx.1 hx.2
      show (h' (h x.1), a' (h x.1) (a x.1 x.2)) = x
      rw [e1, e2],
    fun x hx => by
      obtain ⟨e1, e2⟩ := H.inv' x.1 x.2 hx.1 hx.2
      show (h (h' x.1), a (h' x.1) (a' x.1 x.2)) = x
      rw [e1, e2]⟩


/-! ## Every isomorphism of glued diagrams keeps the pieces together -/

section blocks

variable {first : Nat → Bool} {col : Nat × Nat → Bool} {S S' : Staged}

theorem out_inj {p q : Nat × (Nat × Nat)} (h : out p = out q) : p = q := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  simp only [out, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

theorem map_out_inj {x y : Option (Nat × (Nat × Nat))} (h : x.map out = y.map out) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some q => cases h
  | some p => cases y with
    | none => cases h
    | some q => rw [out_inj (Option.some.inj h)]

theorem port_inBlock {p : Nat × (Nat × Nat)} (hp : port S p) : inBlock S p.1 p.2.1 := by
  obtain ⟨-, hp⟩ := hp
  unfold inBlock
  cases hk : S.kind p.1 with
  | none => simp only [hk] at hp; exact hp
  | some R => simp only [hk] at hp; exact hp.1

/-- In a good second-stage diagram, a first-stage link of the glued diagram stays inside one
node. -/
theorem fl_inner (hS : Good first col S) {x y : Nat × Nat} {j k : Nat}
    (h : (expand S).link (x, j) = some (y, k)) (hf : FLe first col (expand S) (x, j) (y, k)) :
    y.1 = x.1 := by
  obtain ⟨u, v⟩ := x
  have hout : ∀ q, S.link (u, (v, j)) = some q →
      (S.link (u, (v, j))).map out = some (y, k) → False := by
    intro q hq hm
    rw [hq] at hm
    have e : out q = (y, k) := Option.some.inj hm
    exact hS.link_not_fl _ _ hq (by rw [e]; exact hf)
  cases hk : S.kind u with
  | none =>
    rw [expand_link_none hk] at h
    cases hq : S.link (u, (v, j)) with
    | none => rw [hq] at h; cases h
    | some q => exact (hout q hq h).elim
  | some R =>
    cases hq : R.link (v, j) with
    | some q =>
      rw [expand_link_inner hk hq] at h
      have e := Option.some.inj h
      exact (congrArg (fun z => z.1.1) e).symm
    | none =>
      rw [expand_link_port hk hq] at h
      cases hs : S.link (u, (v, j)) with
      | none => rw [hs] at h; cases h
      | some q => exact (hout q hs h).elim

/-- **(A)** A map of glued diagrams sends the occurrences of one piece into one node. -/
theorem block_const {F : Nat × Nat → Nat × Nat} (hF : IsHom (expand S) (expand S') F)
    (hS : Good first col S) (hS' : Good first col S') {u : Nat} {R : Skel Nat} (hn : S.node u)
    (hk : S.kind u = some R) {v w : Nat} (hv : R.occ v) (hp : Path R v w) :
    R.occ w ∧ (F (u, w)).1 = (F (u, v)).1 := by
  induction hp with
  | refl => exact ⟨hv, rfl⟩
  | @tail b c j k _ hl ih =>
    obtain ⟨hob, ih⟩ := ih
    have ho : R.occ b ∧ R.occ c := ⟨hob, hS.piece_occ u R hk (b, j) (c, k) hob hl⟩
    have hb : (expand S).occ (u, b) := ⟨hn, (inBlock_some hk).2 ho.1⟩
    have e := hF.2.2 (u, b) hb j
    rw [expand_link_inner hk hl] at e
    have e' : (expand S').link (F (u, b), j) = some (F (u, c), k) := by rw [e]; rfl
    have l1 := hF.2.1 (u, b) hb
    have l2 := hF.2.1 (u, c) ⟨hn, (inBlock_some hk).2 ho.2⟩
    rw [expand_lab_some hk] at l1 l2
    have cc := hS.piece_col u R hk (b, j) (c, k) hob hl
    have hf : FLe first col (expand S') (F (u, b), j) (F (u, c), k) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show first ((expand S').lab (F (u, b))) = true
        rw [l1]; exact hS.piece_lab u R hk b ho.1
      · show first ((expand S').lab (F (u, c))) = true
        rw [l2]; exact hS.piece_lab u R hk c ho.2
      · show col ((expand S').lab (F (u, b)), j) = true
        rw [l1]; exact cc.1
      · show col ((expand S').lab (F (u, c)), k) = true
        rw [l2]; exact cc.2
    exact ⟨ho.2, by rw [fl_inner hS' e' hf, ih]⟩

/-- An occurrence chosen in each node. -/
noncomputable def pick (S : Staged) (u : Nat) : Nat := Classical.epsilon (inBlock S u)

theorem pick_spec (hS : Good first col S) {u : Nat} (hn : S.node u) : inBlock S u (pick S u) := by
  apply Classical.epsilon_spec (p := inBlock S u)
  cases hk : S.kind u with
  | none => exact ⟨0, (inBlock_none hk).2 rfl⟩
  | some R =>
    obtain ⟨v, hv⟩ := hS.piece_ne u R hn hk
    exact ⟨v, (inBlock_some hk).2 hv⟩

/-- The map of nodes, and the map inside each node, that a map of glued diagrams gives. -/
noncomputable def hOf (S : Staged) (F : Nat × Nat → Nat × Nat) (u : Nat) : Nat :=
  (F (u, pick S u)).1

def aOf (F : Nat × Nat → Nat × Nat) (u v : Nat) : Nat := (F (u, v)).2

theorem block_eq {F : Nat × Nat → Nat × Nat} (hF : IsHom (expand S) (expand S') F)
    (hS : Good first col S) (hS' : Good first col S') {u v : Nat} (hn : S.node u)
    (hb : inBlock S u v) : F (u, v) = (hOf S F u, aOf F u v) := by
  have hp := pick_spec hS hn
  have e1 : (F (u, v)).1 = (F (u, pick S u)).1 := by
    cases hk : S.kind u with
    | none => rw [(inBlock_none hk).1 hb, (inBlock_none hk).1 hp]
    | some R =>
      have hv := (inBlock_some hk).1 hb
      have hw := (inBlock_some hk).1 hp
      exact (block_const hF hS hS' hn hk hv (hS.piece_conn u R hn hk v (pick S u) hv hw)).2.symm
  show F (u, v) = ((F (u, pick S u)).1, (F (u, v)).2)
  rw [← e1]

theorem kind_none_of {F : Nat × Nat → Nat × Nat} (hF : IsHom (expand S) (expand S') F)
    (hS : Good first col S) (hS' : Good first col S') {u : Nat} (hn : S.node u)
    (hk : S.kind u = none) : S'.kind (hOf S F u) = none := by
  have hb : inBlock S u 0 := (inBlock_none hk).2 rfl
  have hocc := hF.1 (u, 0) ⟨hn, hb⟩
  have hlab := hF.2.1 (u, 0) ⟨hn, hb⟩
  rw [block_eq hF hS hS' hn hb] at hocc hlab
  rw [expand_lab_none hk] at hlab
  cases hk' : S'.kind (hOf S F u) with
  | none => rfl
  | some R' =>
    rw [expand_lab_some hk'] at hlab
    have h1 := hS'.piece_lab _ R' hk' _ ((inBlock_some hk').1 hocc.2)
    have h2 := hS.rest_lab u hn hk
    rw [hlab] at h1
    rw [h1] at h2
    cases h2

theorem kind_some_of {F : Nat × Nat → Nat × Nat} (hF : IsHom (expand S) (expand S') F)
    (hS : Good first col S) (hS' : Good first col S') {u : Nat} {R : Skel Nat} (hn : S.node u)
    (hk : S.kind u = some R) : ∃ R', S'.kind (hOf S F u) = some R' := by
  have hb := pick_spec hS hn
  have hocc := hF.1 (u, pick S u) ⟨hn, hb⟩
  have hlab := hF.2.1 (u, pick S u) ⟨hn, hb⟩
  rw [block_eq hF hS hS' hn hb] at hocc hlab
  rw [expand_lab_some hk] at hlab
  cases hk' : S'.kind (hOf S F u) with
  | some R' => exact ⟨R', rfl⟩
  | none =>
    rw [expand_lab_none hk'] at hlab
    have h1 := hS'.rest_lab _ hocc.1 hk'
    have h2 := hS.piece_lab u R hk _ ((inBlock_some hk).1 hb)
    rw [hlab] at h1
    rw [h1] at h2
    cases h2

/-- A link inside a piece goes to a link inside the piece it is sent to. -/
theorem inner_transfer {F : Nat × Nat → Nat × Nat} (hF : IsHom (expand S) (expand S') F)
    (hS : Good first col S) (hS' : Good first col S') {u : Nat} {R R' : Skel Nat}
    (hn : S.node u) (hk : S.kind u = some R) (hk' : S'.kind (hOf S F u) = some R') {v j : Nat}
    (hv : R.occ v) {q : Nat × Nat} (hq : R.link (v, j) = some q) :
    R'.link (aOf F u v, j) = some (mv (aOf F u) q) := by
  have hq1 := hS.piece_occ u R hk _ _ hv hq
  have hb : inBlock S u v := (inBlock_some hk).2 hv
  have hb2 : inBlock S u q.1 := (inBlock_some hk).2 hq1
  have e := hF.2.2 (u, v) ⟨hn, hb⟩ j
  rw [expand_link_inner hk hq, block_eq hF hS hS' hn hb] at e
  have e' : (expand S').link ((hOf S F u, aOf F u v), j) =
      some ((hOf S F u, aOf F u q.1), q.2) := by
    rw [e]
    show some (F (u, q.1), q.2) = _
    rw [block_eq hF hS hS' hn hb2]
  cases hq' : R'.link (aOf F u v, j) with
  | some q' =>
    rw [expand_link_inner hk' hq'] at e'
    have e2 := Option.some.inj e'
    have e3 : q'.1 = aOf F u q.1 := congrArg (fun x => x.1.2) e2
    have e4 : q'.2 = q.2 := congrArg (fun x => x.2) e2
    show some q' = some (aOf F u q.1, q.2)
    rw [← e3, ← e4]
  | none =>
    exfalso
    rw [expand_link_port hk' hq'] at e'
    cases hs : S'.link (hOf S F u, (aOf F u v, j)) with
    | none => rw [hs] at e'; cases e'
    | some p =>
      rw [hs] at e'
      have eo : out p = ((hOf S F u, aOf F u q.1), q.2) := Option.some.inj e'
      apply hS'.link_not_fl _ _ hs
      rw [eo]
      have l1 := hF.2.1 (u, v) ⟨hn, hb⟩
      have l2 := hF.2.1 (u, q.1) ⟨hn, hb2⟩
      rw [block_eq hF hS hS' hn hb, expand_lab_some hk] at l1
      rw [block_eq hF hS hS' hn hb2, expand_lab_some hk] at l2
      have c := hS.piece_col u R hk _ _ hv hq
      refine ⟨?_, ?_, ?_, ?_⟩
      · show first ((expand S').lab (hOf S F u, aOf F u v)) = true
        rw [l1]; exact hS.piece_lab u R hk v hv
      · show first ((expand S').lab (hOf S F u, aOf F u q.1)) = true
        rw [l2]; exact hS.piece_lab u R hk q.1 hq1
      · show col ((expand S').lab (hOf S F u, aOf F u v), j) = true
        rw [l1]; exact c.1
      · show col ((expand S').lab (hOf S F u, aOf F u q.1), q.2) = true
        rw [l2]; exact c.2

theorem isIso_symm {α β : Type} {d : Skel α} {e : Skel β} {f : α → β} {g : β → α}
    (h : IsIso d e f g) : IsIso e d g f :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Results are read up to isomorphism: two result nodes carry the same first-stage diagram as
soon as theirs are isomorphic (one representative for each class, as `exists_rep`). -/
def Canon (S S' : Staged) : Prop :=
  ∀ u u' R R', S.kind u = some R → S'.kind u' = some R' → Isomorphic R R' → R = R'

theorem canon_symm (h : Canon S S') : Canon S' S :=
  fun u u' R R' h1 h2 hi => (h u' u R' R h2 h1 (isomorphic_symm hi)).symm

variable {F G : Nat × Nat → Nat × Nat}

theorem inv_pair (hI : IsIso (expand S) (expand S') F G) (hS : Good first col S)
    (hS' : Good first col S') {u v : Nat} (hn : S.node u) (hb : inBlock S u v) :
    hOf S' G (hOf S F u) = u ∧ aOf G (hOf S F u) (aOf F u v) = v := by
  have hx : (expand S).occ (u, v) := ⟨hn, hb⟩
  have e := hI.2.2.1 (u, v) hx
  have ho := hI.1.1 (u, v) hx
  rw [block_eq hI.1 hS hS' hn hb] at e ho
  rw [block_eq hI.2.1 hS' hS ho.1 ho.2] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **(B), inside a node.** An isomorphism of glued diagrams restricts, on each result node, to
an isomorphism of its first-stage diagram onto that of the node it is sent to. -/
theorem piece_hom (hI : IsIso (expand S) (expand S') F G) (hS : Good first col S)
    (hS' : Good first col S') {u : Nat} {R R' : Skel Nat} (hn : S.node u)
    (hk : S.kind u = some R) (hk' : S'.kind (hOf S F u) = some R') : IsHom R R' (aOf F u) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv j => ?_⟩
  · have hb : inBlock S u v := (inBlock_some hk).2 hv
    have ho := hI.1.1 (u, v) ⟨hn, hb⟩
    rw [block_eq hI.1 hS hS' hn hb] at ho
    exact (inBlock_some hk').1 ho.2
  · have hb : inBlock S u v := (inBlock_some hk).2 hv
    have hl := hI.1.2.1 (u, v) ⟨hn, hb⟩
    rw [block_eq hI.1 hS hS' hn hb, expand_lab_some hk', expand_lab_some hk] at hl
    exact hl
  · cases hq : R.link (v, j) with
    | some q => rw [inner_transfer hI.1 hS hS' hn hk hk' hv hq]; rfl
    | none =>
      show R'.link (aOf F u v, j) = none
      cases hq' : R'.link (aOf F u v, j) with
      | none => rfl
      | some q' =>
        exfalso
        have hb : inBlock S u v := (inBlock_some hk).2 hv
        have ho := hI.1.1 (u, v) ⟨hn, hb⟩
        rw [block_eq hI.1 hS hS' hn hb] at ho
        have hv' : R'.occ (aOf F u v) := (inBlock_some hk').1 ho.2
        have ip := inv_pair hI hS hS' hn hb
        have hk'' : S.kind (hOf S' G (hOf S F u)) = some R := by rw [ip.1]; exact hk
        have e := inner_transfer hI.2.1 hS' hS ho.1 hk' hk'' hv' hq'
        rw [ip.2, hq] at e
        cases e

theorem kind_eq (hI : IsIso (expand S) (expand S') F G) (hS : Good first col S)
    (hS' : Good first col S') (canon : Canon S S') {u : Nat} (hn : S.node u) :
    S'.kind (hOf S F u) = S.kind u := by
  cases hk : S.kind u with
  | none => exact kind_none_of hI.1 hS hS' hn hk
  | some R =>
    obtain ⟨R', hk'⟩ := kind_some_of hI.1 hS hS' hn hk
    have hp := pick_spec hS hn
    have ip := inv_pair hI hS hS' hn hp
    have ho := hI.1.1 (u, pick S u) ⟨hn, hp⟩
    rw [block_eq hI.1 hS hS' hn hp] at ho
    have hk'' : S.kind (hOf S' G (hOf S F u)) = some R := by rw [ip.1]; exact hk
    have h1 := piece_hom hI hS hS' hn hk hk'
    have h2 := piece_hom (isIso_symm hI) hS' hS ho.1 hk' hk''
    have iso : Isomorphic R R' := by
      refine ⟨aOf F u, aOf G (hOf S F u), h1, h2, fun v hv => ?_, fun w hw => ?_⟩
      · exact (inv_pair hI hS hS' hn ((inBlock_some hk).2 hv)).2
      · have ip' := inv_pair (isIso_symm hI) hS' hS ho.1 ((inBlock_some hk').2 hw)
        rw [ip.1] at ip'
        exact ip'.2
    rw [hk', canon u _ R R' hk hk' iso]

/-- **(B)** An isomorphism of glued diagrams gives a map of the second-stage diagrams, up to the
symmetries of the pieces. -/
theorem shom_of_iso (hI : IsIso (expand S) (expand S') F G) (hS : Good first col S)
    (hS' : Good first col S') (canon : Canon S S') : SHom S S' (hOf S F) (aOf F) where
  node u hn := (hI.1.1 _ ⟨hn, pick_spec hS hn⟩).1
  kind u hn := kind_eq hI hS hS' canon hn
  lab u hn hk := by
    have hb : inBlock S u 0 := (inBlock_none hk).2 rfl
    have hl := hI.1.2.1 (u, 0) ⟨hn, hb⟩
    rw [block_eq hI.1 hS hS' hn hb, expand_lab_none hk,
      expand_lab_none (kind_none_of hI.1 hS hS' hn hk)] at hl
    exact hl
  rest u hn hk := by
    have hb : inBlock S u 0 := (inBlock_none hk).2 rfl
    have ho := hI.1.1 (u, 0) ⟨hn, hb⟩
    rw [block_eq hI.1 hS hS' hn hb] at ho
    exact (inBlock_none (kind_none_of hI.1 hS hS' hn hk)).1 ho.2
  piece u R hn hk := piece_hom hI hS hS' hn hk (by rw [kind_eq hI hS hS' canon hn]; exact hk)
  link p hp := by
    obtain ⟨u, v, j⟩ := p
    have hb := port_inBlock hp
    obtain ⟨hn, hpp⟩ := hp
    have hke := kind_eq hI hS hS' canon hn
    have e0 : (expand S).link ((u, v), j) = (S.link (u, (v, j))).map out := by
      cases hk : S.kind u with
      | none => exact expand_link_none hk
      | some R =>
        simp only [hk] at hpp
        exact expand_link_port hk hpp.2
    have e1 : (expand S').link ((hOf S F u, aOf F u v), j) =
        (S'.link (hOf S F u, (aOf F u v, j))).map out := by
      cases hk : S.kind u with
      | none => exact expand_link_none (by rw [hke]; exact hk)
      | some R =>
        simp only [hk] at hpp
        have hR := piece_hom hI hS hS' hn hk (by rw [hke]; exact hk)
        have hz : R.link (aOf F u v, j) = none := by rw [hR.2.2 v hpp.1 j, hpp.2]; rfl
        exact expand_link_port (by rw [hke]; exact hk) hz
    have e := hI.1.2.2 (u, v) ⟨hn, hb⟩ j
    rw [block_eq hI.1 hS hS' hn hb, e1, e0, Option.map_map] at e
    apply map_out_inj
    show (S'.link (hOf S F u, (aOf F u v, j))).map out = _
    rw [e, Option.map_map]
    cases hs : S.link (u, (v, j)) with
    | none => rfl
    | some q =>
      have hq := (hS.link_port _ _ hs).2
      have hbq := port_inBlock hq
      show some (F (q.1, q.2.1), q.2.2) = some ((hOf S F q.1, aOf F q.1 q.2.1), q.2.2)
      rw [block_eq hI.1 hS hS' hq.1 hbq]

theorem siso_of_iso (hI : IsIso (expand S) (expand S') F G) (hS : Good first col S)
    (hS' : Good first col S') (canon : Canon S S') :
    SIso S S' (hOf S F) (hOf S' G) (aOf F) (aOf G) where
  fwd := shom_of_iso hI hS hS' canon
  bwd := shom_of_iso (isIso_symm hI) hS' hS (canon_symm canon)
  inv _ _ hn hb := inv_pair hI hS hS' hn hb
  inv' _ _ hn hb := inv_pair (isIso_symm hI) hS' hS hn hb

end blocks

/-- **Two staged diagrams glue to the same diagram, up to isomorphism, exactly when an
isomorphism of second-stage diagrams carries one to the other, up to the symmetries of the
pieces.** -/
theorem expand_isomorphic_iff {first : Nat → Bool} {col : Nat × Nat → Bool} {S S' : Staged}
    (hS : Good first col S) (hS' : Good first col S') (canon : Canon S S') :
    Isomorphic (expand S) (expand S') ↔ ∃ h h' a a', SIso S S' h h' a a' :=
  ⟨fun ⟨_, _, hI⟩ => ⟨_, _, _, _, siso_of_iso hI hS hS' canon⟩,
    fun ⟨_, _, _, _, H⟩ => ⟨_, _, expand_iso H⟩⟩

/-! ## Every diagram is the gluing of its pieces -/

/-- Closed: links from an occurrence lead to occurrences. -/
def Closed {α : Type} (d : Skel α) : Prop := ∀ r q, d.occ r.1 → d.link r = some q → d.occ q.1

theorem iso_closed {α β : Type} {d : Skel α} {e : Skel β} {f : α → β} {g : β → α}
    (hI : IsIso d e f g) (he : Closed e) : Closed d := by
  intro r q hr hl
  have e1 := hI.1.2.2 r.1 hr r.2
  rw [show (r.1, r.2) = r from rfl, hl] at e1
  have ho := he (f r.1, r.2) (mv f q) (hI.1.1 _ hr) e1
  have e2 := hI.2.1.2.2 (f r.1) (hI.1.1 _ hr) r.2
  rw [hI.2.2.1 _ hr, show (r.1, r.2) = r from rfl, hl, e1] at e2
  have e3 : q.1 = g (f q.1) := congrArg Prod.fst (Option.some.inj e2)
  rw [e3]
  exact hI.2.1.1 _ ho

theorem path_map {α β : Type} {d : Skel α} {e : Skel β} {f : α → β} (hf : IsHom d e f)
    (hc : Closed d) {v w : α} (hv : d.occ v) (hp : Path d v w) : d.occ w ∧ Path e (f v) (f w) := by
  induction hp with
  | refl => exact ⟨hv, Path.refl _⟩
  | @tail b c j k _ hl ih =>
    obtain ⟨hb, p⟩ := ih
    have e1 := hf.2.2 b hb j
    rw [hl] at e1
    exact ⟨hc (b, j) (c, k) hb hl, Path.tail j k p e1⟩

/-- The other half of an isomorphism comes for free on a closed diagram. -/
theorem hom_back {α β : Type} {d : Skel α} {e : Skel β} {f : α → β} {g : β → α}
    (hf : IsHom d e f) (hg : ∀ w, e.occ w → d.occ (g w)) (gf : ∀ v, d.occ v → g (f v) = v)
    (fg : ∀ w, e.occ w → f (g w) = w) (hc : Closed d) : IsHom e d g := by
  refine ⟨hg, fun w hw => ?_, fun w hw j => ?_⟩
  · rw [← hf.2.1 _ (hg w hw), fg w hw]
  · have e1 := hf.2.2 (g w) (hg w hw) j
    rw [fg w hw] at e1
    rw [e1, Option.map_map]
    cases hl : d.link (g w, j) with
    | none => rfl
    | some q =>
      show some q = some (g (f q.1), q.2)
      rw [gf _ (hc _ _ (hg w hw) hl)]

theorem expand_closed {first : Nat → Bool} {col : Nat × Nat → Bool} {S : Staged}
    (hS : Good first col S) : Closed (expand S) := by
  rintro ⟨⟨u, v⟩, j⟩ q ⟨hn, hb⟩ hl
  have viaPort : ∀ p, S.link (u, (v, j)) = some p → q = out p → (expand S).occ q.1 := by
    intro p hp e
    have hq := (hS.link_port _ _ hp).2
    rw [e]
    exact ⟨hq.1, port_inBlock hq⟩
  cases hk : S.kind u with
  | none =>
    rw [expand_link_none hk] at hl
    cases hs : S.link (u, (v, j)) with
    | none => rw [hs] at hl; cases hl
    | some p => rw [hs] at hl; exact viaPort p hs (Option.some.inj hl).symm
  | some R =>
    have hv : R.occ v := (inBlock_some hk).1 hb
    cases hr : R.link (v, j) with
    | some q' =>
      rw [expand_link_inner hk hr] at hl
      rw [← Option.some.inj hl]
      exact ⟨hn, (inBlock_some hk).2 (hS.piece_occ u R hk (v, j) q' hv hr)⟩
    | none =>
      rw [expand_link_port hk hr] at hl
      cases hs : S.link (u, (v, j)) with
      | none => rw [hs] at hl; cases hl
      | some p => rw [hs] at hl; exact viaPort p hs (Option.some.inj hl).symm

/-- One representative of each class of skeletons. -/
noncomputable def rep : Skel Nat → Skel Nat := Classical.choose exists_rep

theorem rep_iso (R : Skel Nat) : Isomorphic (rep R) R := (Classical.choose_spec exists_rep).1 R

theorem rep_eq {R Q : Skel Nat} (h : Isomorphic R Q) : rep R = rep Q :=
  (Classical.choose_spec exists_rep).2 R Q h

theorem fle_symm {α : Type} {first : Nat → Bool} {col : Nat × Nat → Bool} {d : Skel α}
    {r q : α × Nat} (h : FLe first col d r q) : FLe first col d q r :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- A diagram with a first stage (`first`, `col`) and a naming of its pieces (`pc`). -/
structure Cut where
  first : Nat → Bool
  col : Nat × Nat → Bool
  d : Skel Nat
  pc : Nat → Nat

namespace Cut

attribute [local instance] Classical.propDecidable

variable (K : Cut)

/-- The piece named `c`: its first-stage occurrences, and the first-stage links between them. -/
noncomputable def piece (c : Nat) : Skel Nat where
  occ v := K.d.occ v ∧ K.first (K.d.lab v) = true ∧ K.pc v = c
  lab := K.d.lab
  link r := if K.d.occ r.1 ∧ K.first (K.d.lab r.1) = true ∧ K.pc r.1 = c then
      (match K.d.link r with
        | some q => if FLe K.first K.col K.d r q then some q else none
        | none => none)
    else none

/-- Pieces: links join occurrences both ways, first-stage links stay inside a piece, and each
piece is connected. -/
structure Pieces : Prop where
  occ : ∀ r q, K.d.link r = some q → K.d.occ r.1 ∧ K.d.occ q.1
  symm : ∀ r q, K.d.link r = some q → K.d.link q = some r
  stay : ∀ r q, K.d.link r = some q → FLe K.first K.col K.d r q → K.pc r.1 = K.pc q.1
  conn : ∀ v w, (K.piece (K.pc v)).occ v → (K.piece (K.pc v)).occ w →
    Path (K.piece (K.pc v)) v w

/-- Each piece read through the representative of its class. -/
noncomputable def pF (c : Nat) : Nat → Nat := Classical.choose (rep_iso (K.piece c))

noncomputable def pG (c : Nat) : Nat → Nat :=
  Classical.choose (Classical.choose_spec (rep_iso (K.piece c)))

theorem p_iso (c : Nat) : IsIso (rep (K.piece c)) (K.piece c) (K.pF c) (K.pG c) :=
  Classical.choose_spec (Classical.choose_spec (rep_iso (K.piece c)))

/-- The node of an occurrence: its piece (odd numbers) or itself (even numbers). -/
noncomputable def nodeOf (y : Nat) : Nat :=
  if K.first (K.d.lab y) = true then 2 * K.pc y + 1 else 2 * y

noncomputable def portOf (y : Nat) : Nat :=
  if K.first (K.d.lab y) = true then K.pG (K.pc y) y else 0

noncomputable def occOf (n v : Nat) : Nat := if n % 2 = 1 then K.pF (n / 2) v else n / 2

/-- **The cut**: the second-stage diagram of a diagram, its pieces read as results. -/
noncomputable def stage : Staged where
  node n := if n % 2 = 1 then ∃ v, (K.piece (n / 2)).occ v
    else K.d.occ (n / 2) ∧ K.first (K.d.lab (n / 2)) = false
  kind n := if n % 2 = 1 then some (rep (K.piece (n / 2))) else none
  lab n := K.d.lab (n / 2)
  link p := if K.d.occ (K.occOf p.1 p.2.1) ∧ K.nodeOf (K.occOf p.1 p.2.1) = p.1 ∧
      K.portOf (K.occOf p.1 p.2.1) = p.2.1 then
      (match K.d.link (K.occOf p.1 p.2.1, p.2.2) with
        | some q => if FLe K.first K.col K.d (K.occOf p.1 p.2.1, p.2.2) q then none
          else some (K.nodeOf q.1, (K.portOf q.1, q.2))
        | none => none)
    else none

section cutlemmas

variable {K : Cut}

theorem piece_link_iff {c : Nat} {r q : Nat × Nat} :
    (K.piece c).link r = some q ↔ K.d.occ r.1 ∧ K.first (K.d.lab r.1) = true ∧ K.pc r.1 = c ∧
      K.d.link r = some q ∧ FLe K.first K.col K.d r q := by
  show (if _ then _ else _) = _ ↔ _
  by_cases h : K.d.occ r.1 ∧ K.first (K.d.lab r.1) = true ∧ K.pc r.1 = c
  · rw [ite_eq_left h]
    cases hl : K.d.link r with
    | none => simp
    | some q' =>
      by_cases hf : FLe K.first K.col K.d r q'
      · simp only [ite_eq_left hf, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨h.1, h.2.1, h.2.2, rfl, hf⟩
        · rintro ⟨-, -, -, e, -⟩; exact e
      · simp only [ite_eq_right hf]
        constructor
        · intro e; cases e
        · rintro ⟨-, -, -, e, hf'⟩; cases e; exact absurd hf' hf
  · rw [ite_eq_right h]
    constructor
    · intro e; cases e
    · rintro ⟨h1, h2, h3, -, -⟩; exact absurd ⟨h1, h2, h3⟩ h

theorem piece_closed (hK : K.Pieces) (c : Nat) : Closed (K.piece c) := by
  intro r q _ h
  obtain ⟨-, -, h3, hl, hf⟩ := piece_link_iff.1 h
  exact ⟨(hK.occ _ _ hl).2, hf.2.1, (hK.stay _ _ hl hf).symm.trans h3⟩

theorem nodeOf_first {y : Nat} (h : K.first (K.d.lab y) = true) : K.nodeOf y = 2 * K.pc y + 1 :=
  ite_eq_left h

theorem nodeOf_rest {y : Nat} (h : K.first (K.d.lab y) = false) : K.nodeOf y = 2 * y :=
  ite_eq_right (by rw [h]; decide)

theorem portOf_first {y : Nat} (h : K.first (K.d.lab y) = true) : K.portOf y = K.pG (K.pc y) y :=
  ite_eq_left h

theorem portOf_rest {y : Nat} (h : K.first (K.d.lab y) = false) : K.portOf y = 0 :=
  ite_eq_right (by rw [h]; decide)

theorem occOf_odd {n v : Nat} (h : n % 2 = 1) : K.occOf n v = K.pF (n / 2) v := ite_eq_left h

theorem occOf_even {n v : Nat} (h : n % 2 = 0) : K.occOf n v = n / 2 := ite_eq_right (by omega)

theorem kind_odd {n : Nat} (h : n % 2 = 1) : K.stage.kind n = some (rep (K.piece (n / 2))) :=
  ite_eq_left h

theorem kind_even {n : Nat} (h : n % 2 = 0) : K.stage.kind n = none := ite_eq_right (by omega)

theorem node_odd {n : Nat} (h : n % 2 = 1) : K.stage.node n ↔ ∃ v, (K.piece (n / 2)).occ v := by
  show (if _ then _ else _) ↔ _
  rw [ite_eq_left h]

theorem node_even {n : Nat} (h : n % 2 = 0) :
    K.stage.node n ↔ K.d.occ (n / 2) ∧ K.first (K.d.lab (n / 2)) = false := by
  show (if _ then _ else _) ↔ _
  rw [ite_eq_right (by omega)]

theorem occOf_nodeOf {x : Nat} (hx : K.d.occ x) : K.occOf (K.nodeOf x) (K.portOf x) = x := by
  cases hf : K.first (K.d.lab x)
  · rw [nodeOf_rest hf, portOf_rest hf, occOf_even (by omega)]; omega
  · rw [nodeOf_first hf, portOf_first hf, occOf_odd (by omega)]
    have e : (2 * K.pc x + 1) / 2 = K.pc x := by omega
    rw [e]
    exact (K.p_iso (K.pc x)).2.2.2 x ⟨hx, hf, rfl⟩

/-- Every occurrence of the glued cut is the place of an occurrence of the diagram. -/
theorem canon_of_occ {n v : Nat} (h : (expand K.stage).occ (n, v)) :
    K.d.occ (K.occOf n v) ∧ K.nodeOf (K.occOf n v) = n ∧ K.portOf (K.occOf n v) = v := by
  obtain ⟨hn, hb⟩ := h
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have hb' : v = 0 := (inBlock_none (kind_even h2)).1 hb
    have hn' := (node_even h2).1 hn
    subst hb'
    rw [occOf_even h2]
    refine ⟨hn'.1, ?_, portOf_rest hn'.2⟩
    rw [nodeOf_rest hn'.2]; omega
  · have hb' := (inBlock_some (kind_odd h2)).1 hb
    have hx := (K.p_iso (n / 2)).1.1 v hb'
    rw [occOf_odd h2]
    obtain ⟨h1, h2', h3⟩ := hx
    refine ⟨h1, ?_, ?_⟩
    · rw [nodeOf_first h2', h3]; omega
    · rw [portOf_first h2', h3]; exact (K.p_iso (n / 2)).2.2.1 v hb'

theorem occ_canon {x : Nat} (hx : K.d.occ x) : (expand K.stage).occ (K.nodeOf x, K.portOf x) := by
  cases hf : K.first (K.d.lab x)
  · refine ⟨?_, ?_⟩
    · show K.stage.node (K.nodeOf x)
      rw [nodeOf_rest hf, node_even (by omega)]
      have e : 2 * x / 2 = x := by omega
      rw [e]; exact ⟨hx, hf⟩
    · show inBlock K.stage (K.nodeOf x) (K.portOf x)
      rw [nodeOf_rest hf, inBlock_none (kind_even (by omega)), portOf_rest hf]
  · have e : (2 * K.pc x + 1) / 2 = K.pc x := by omega
    refine ⟨?_, ?_⟩
    · show K.stage.node (K.nodeOf x)
      rw [nodeOf_first hf, node_odd (by omega), e]
      exact ⟨x, hx, hf, rfl⟩
    · show inBlock K.stage (K.nodeOf x) (K.portOf x)
      rw [nodeOf_first hf, inBlock_some (kind_odd (by omega)), portOf_first hf, e]
      exact (K.p_iso (K.pc x)).2.1.1 x ⟨hx, hf, rfl⟩

theorem lab_canon {x : Nat} (hx : K.d.occ x) :
    (expand K.stage).lab (K.nodeOf x, K.portOf x) = K.d.lab x := by
  cases hf : K.first (K.d.lab x)
  · rw [nodeOf_rest hf, expand_lab_none (kind_even (by omega))]
    show K.d.lab (2 * x / 2) = K.d.lab x
    have e : 2 * x / 2 = x := by omega
    rw [e]
  · have e : (2 * K.pc x + 1) / 2 = K.pc x := by omega
    rw [nodeOf_first hf, expand_lab_some (kind_odd (by omega)), portOf_first hf, e]
    exact (K.p_iso (K.pc x)).2.1.2.1 x ⟨hx, hf, rfl⟩

theorem link_canon {x j : Nat} (hx : K.d.occ x) :
    K.stage.link (K.nodeOf x, (K.portOf x, j)) =
      (match K.d.link (x, j) with
        | some q => if FLe K.first K.col K.d (x, j) q then none
          else some (K.nodeOf q.1, (K.portOf q.1, q.2))
        | none => none) := by
  show (if _ then _ else _) = _
  have e := occOf_nodeOf hx
  rw [ite_eq_left ⟨by rw [e]; exact hx, by rw [e], by rw [e]⟩]
  simp only [e]

theorem link_some {p : Nat × (Nat × Nat)} {q' : Nat × (Nat × Nat)} (h : K.stage.link p = some q') :
    ∃ x y k, K.d.occ x ∧ p = (K.nodeOf x, (K.portOf x, p.2.2)) ∧ K.d.link (x, p.2.2) = some (y, k) ∧
      ¬ FLe K.first K.col K.d (x, p.2.2) (y, k) ∧ q' = (K.nodeOf y, (K.portOf y, k)) := by
  obtain ⟨n, v, j⟩ := p
  change (if _ then _ else _) = _ at h
  split at h
  next hc =>
    refine ⟨K.occOf n v, ?_⟩
    cases hl : K.d.link (K.occOf n v, j) with
    | none => simp only [hl] at h; cases h
    | some q =>
      simp only [hl] at h
      split at h
      next => cases h
      next hf =>
        refine ⟨q.1, q.2, hc.1, ?_, rfl, hf, (Option.some.inj h).symm⟩
        show (n, (v, j)) = (K.nodeOf (K.occOf n v), (K.portOf (K.occOf n v), j))
        rw [hc.2.1, hc.2.2]
  next => cases h

theorem port_canon {x j : Nat} (hx : K.d.occ x)
    (hfree : ∀ q, K.d.link (x, j) = some q → ¬ FLe K.first K.col K.d (x, j) q) :
    port K.stage (K.nodeOf x, (K.portOf x, j)) := by
  refine ⟨(occ_canon hx).1, ?_⟩
  cases hf : K.first (K.d.lab x)
  · show match K.stage.kind (K.nodeOf x) with
      | none => K.portOf x = 0
      | some R => R.occ (K.portOf x) ∧ R.link (K.portOf x, j) = none
    rw [nodeOf_rest hf, kind_even (by omega)]
    exact portOf_rest hf
  · have e : (2 * K.pc x + 1) / 2 = K.pc x := by omega
    show match K.stage.kind (K.nodeOf x) with
      | none => K.portOf x = 0
      | some R => R.occ (K.portOf x) ∧ R.link (K.portOf x, j) = none
    rw [nodeOf_first hf, kind_odd (by omega), e, portOf_first hf]
    have hxp : (K.piece (K.pc x)).occ x := ⟨hx, hf, rfl⟩
    refine ⟨(K.p_iso (K.pc x)).2.1.1 x hxp, ?_⟩
    rw [(K.p_iso (K.pc x)).2.1.2.2 x hxp j]
    cases hl : (K.piece (K.pc x)).link (x, j) with
    | none => rfl
    | some q =>
      obtain ⟨-, -, -, hl', hfl⟩ := piece_link_iff.1 hl
      exact absurd hfl (hfree q hl')

theorem stage_good (hK : K.Pieces) : Good K.first K.col K.stage where
  rest_lab u hn hk := by
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · exact ((node_even h2).1 hn).2
    · rw [kind_odd h2] at hk; cases hk
  piece_lab u R hk v hv := by
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · rw [kind_even h2] at hk; cases hk
    · rw [kind_odd h2] at hk
      cases hk
      have e := (K.p_iso (u / 2)).1.2.1 v hv
      rw [← e]
      exact ((K.p_iso (u / 2)).1.1 v hv).2.1
  piece_ne u R hn hk := by
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · rw [kind_even h2] at hk; cases hk
    · rw [kind_odd h2] at hk
      cases hk
      obtain ⟨v, hv⟩ := (node_odd h2).1 hn
      exact ⟨K.pG _ v, (K.p_iso _).2.1.1 v hv⟩
  piece_occ u R hk := by
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · rw [kind_even h2] at hk; cases hk
    · rw [kind_odd h2] at hk
      cases hk
      exact iso_closed (K.p_iso (u / 2)) (piece_closed hK _)
  piece_col u R hk r q hr hl := by
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · rw [kind_even h2] at hk; cases hk
    · rw [kind_odd h2] at hk
      cases hk
      have hI := K.p_iso (u / 2)
      have e1 := hI.1.2.2 r.1 hr r.2
      rw [show (r.1, r.2) = r from rfl, hl] at e1
      obtain ⟨-, -, -, -, hf⟩ := piece_link_iff.1 e1
      have hq := iso_closed hI (piece_closed hK _) r q hr hl
      have l1 := hI.1.2.1 r.1 hr
      have l2 := hI.1.2.1 q.1 hq
      constructor
      · rw [← l1]; exact hf.2.2.1
      · rw [← l2]; exact hf.2.2.2
  piece_conn u R hn hk v w hv hw := by
    rcases Nat.mod_two_eq_zero_or_one u with h2 | h2
    · rw [kind_even h2] at hk; cases hk
    · rw [kind_odd h2] at hk
      cases hk
      have hI := K.p_iso (u / 2)
      have hv' := hI.1.1 v hv
      have hw' := hI.1.1 w hw
      have hpc : K.pc (K.pF (u / 2) v) = u / 2 := hv'.2.2
      have hp := hK.conn (K.pF (u / 2) v) (K.pF (u / 2) w) (by rw [hpc]; exact hv')
        (by rw [hpc]; exact hw')
      rw [hpc] at hp
      have hp' := (path_map hI.2.1 (piece_closed hK _) hv' hp).2
      rwa [hI.2.2.1 v hv, hI.2.2.1 w hw] at hp'
  link_port p q' h := by
    obtain ⟨x, y, k, hx, hp, hl, hf, hq⟩ := link_some h
    have hy := (hK.occ _ _ hl).2
    have hl' := hK.symm _ _ hl
    constructor
    · rw [hp]
      exact port_canon hx (fun q hq' => by rw [hl] at hq'; cases hq'; exact hf)
    · rw [hq]
      exact port_canon hy (fun q hq' => by
        rw [hl'] at hq'; cases hq'; exact fun h' => hf (fle_symm h'))
  link_not_fl p q' h hfl := by
    obtain ⟨n, v, j⟩ := p
    obtain ⟨x, y, k, hx, hp, hl, hf, hq⟩ := link_some h
    have hy := (hK.occ _ _ hl).2
    apply hf
    rw [hp, hq] at hfl
    obtain ⟨a1, a2, a3, a4⟩ := hfl
    simp only [out] at a1 a2 a3 a4
    rw [lab_canon hx] at a1 a3
    rw [lab_canon hy] at a2 a4
    exact ⟨a1, a2, a3, a4⟩

theorem cut_link (hK : K.Pieces) {x j : Nat} (hx : K.d.occ x) :
    K.d.link (x, j) =
      ((expand K.stage).link ((K.nodeOf x, K.portOf x), j)).map (mv fun z => K.occOf z.1 z.2) := by
  cases hf : K.first (K.d.lab x)
  · have hk : K.stage.kind (K.nodeOf x) = none := by
      rw [nodeOf_rest hf]; exact kind_even (by omega)
    rw [expand_link_none hk, link_canon hx]
    cases hl : K.d.link (x, j) with
    | none => rfl
    | some q =>
      have hnf : ¬ FLe K.first K.col K.d (x, j) q := fun h => by
        have h1 := h.1
        simp only at h1
        rw [hf] at h1
        cases h1
      show some q = Option.map _ (Option.map out (if FLe K.first K.col K.d (x, j) q then none
        else some (K.nodeOf q.1, (K.portOf q.1, q.2))))
      rw [ite_eq_right hnf]
      show some q = some (K.occOf (K.nodeOf q.1) (K.portOf q.1), q.2)
      rw [occOf_nodeOf (hK.occ _ _ hl).2]
  · have e2 : (2 * K.pc x + 1) / 2 = K.pc x := by omega
    have hk : K.stage.kind (K.nodeOf x) = some (rep (K.piece (K.pc x))) := by
      rw [nodeOf_first hf, kind_odd (by omega), e2]
    have hxp : (K.piece (K.pc x)).occ x := ⟨hx, hf, rfl⟩
    have hI := K.p_iso (K.pc x)
    have er := hI.2.1.2.2 x hxp j
    cases hl : K.d.link (x, j) with
    | none =>
      have hpl : (K.piece (K.pc x)).link (x, j) = none := by
        cases h' : (K.piece (K.pc x)).link (x, j) with
        | none => rfl
        | some q =>
          obtain ⟨-, -, -, h'', -⟩ := piece_link_iff.1 h'
          rw [hl] at h''; cases h''
      have er' : (rep (K.piece (K.pc x))).link (K.portOf x, j) = none := by
        rw [portOf_first hf, er, hpl]; rfl
      rw [expand_link_port hk er', link_canon hx, hl]
      rfl
    | some q =>
      by_cases hfl : FLe K.first K.col K.d (x, j) q
      · have hpl : (K.piece (K.pc x)).link (x, j) = some q :=
          piece_link_iff.2 ⟨hx, hf, rfl, hl, hfl⟩
        have er' : (rep (K.piece (K.pc x))).link (K.portOf x, j) =
            some (mv (K.pG (K.pc x)) q) := by
          rw [portOf_first hf, er, hpl]; rfl
        rw [expand_link_inner hk er']
        show some q = some (K.occOf (K.nodeOf x) (K.pG (K.pc x) q.1), q.2)
        have hq : (K.piece (K.pc x)).occ q.1 := piece_closed hK _ (x, j) q hxp hpl
        rw [nodeOf_first hf, occOf_odd (by omega), e2, hI.2.2.2 q.1 hq]
      · have hpl : (K.piece (K.pc x)).link (x, j) = none := by
          cases h' : (K.piece (K.pc x)).link (x, j) with
          | none => rfl
          | some q' =>
            obtain ⟨-, -, -, h'', hf''⟩ := piece_link_iff.1 h'
            rw [hl] at h''; cases h''; exact absurd hf'' hfl
        have er' : (rep (K.piece (K.pc x))).link (K.portOf x, j) = none := by
          rw [portOf_first hf, er, hpl]; rfl
        rw [expand_link_port hk er', link_canon hx, hl]
        show some q = Option.map _ (Option.map out (if FLe K.first K.col K.d (x, j) q then none
          else some (K.nodeOf q.1, (K.portOf q.1, q.2))))
        rw [ite_eq_right hfl]
        show some q = some (K.occOf (K.nodeOf q.1) (K.portOf q.1), q.2)
        rw [occOf_nodeOf (hK.occ _ _ hl).2]

/-- **(D)** A diagram is isomorphic to the gluing of its cut. -/
theorem cut_iso (hK : K.Pieces) :
    IsIso (expand K.stage) K.d (fun z => K.occOf z.1 z.2) (fun y => (K.nodeOf y, K.portOf y)) := by
  have hF : IsHom (expand K.stage) K.d (fun z => K.occOf z.1 z.2) := by
    refine ⟨fun z hz => (canon_of_occ (n := z.1) (v := z.2) hz).1, fun z hz => ?_,
      fun z hz j => ?_⟩
    · have hc := canon_of_occ (n := z.1) (v := z.2) hz
      have e := lab_canon hc.1
      rw [hc.2.1, hc.2.2] at e
      exact e.symm
    · have hc := canon_of_occ (n := z.1) (v := z.2) hz
      have e := cut_link hK (j := j) hc.1
      rw [hc.2.1, hc.2.2] at e
      exact e
  have hg : ∀ y, K.d.occ y → (expand K.stage).occ (K.nodeOf y, K.portOf y) :=
    fun y hy => occ_canon hy
  have gf : ∀ z, (expand K.stage).occ z →
      (K.nodeOf (K.occOf z.1 z.2), K.portOf (K.occOf z.1 z.2)) = z := by
    intro z hz
    have hc := canon_of_occ (n := z.1) (v := z.2) hz
    rw [hc.2.1, hc.2.2]
  have fg : ∀ y, K.d.occ y → K.occOf (K.nodeOf y) (K.portOf y) = y := fun y hy => occOf_nodeOf hy
  exact ⟨hF, hom_back hF hg gf fg (expand_closed (stage_good hK)), gf, fg⟩

end cutlemmas

/-- The cuts of any two diagrams carry the same representative at isomorphic pieces. -/
theorem stage_canon (K K' : Cut) : Canon K.stage K'.stage := by
  intro u u' R R' h1 h2 hi
  rcases Nat.mod_two_eq_zero_or_one u with a | a
  · rw [kind_even a] at h1; cases h1
  rcases Nat.mod_two_eq_zero_or_one u' with b | b
  · rw [kind_even b] at h2; cases h2
  rw [kind_odd a] at h1
  rw [kind_odd b] at h2
  cases h1
  cases h2
  apply rep_eq
  exact isomorphic_trans (isomorphic_symm (rep_iso _)) (isomorphic_trans hi (rep_iso _))

/-- **Diagrams match up to the symmetries of the pieces.** Two diagrams with the same first
stage are isomorphic exactly when their cuts are isomorphic as second-stage diagrams, each
result node allowed an automorphism of its piece. -/
theorem isomorphic_iff_staged {K K' : Cut} (hK : K.Pieces) (hK' : K'.Pieces)
    (hf : K'.first = K.first) (hc : K'.col = K.col) :
    Isomorphic K.d K'.d ↔ ∃ h h' a a', SIso K.stage K'.stage h h' a a' := by
  have g1 := stage_good hK
  have g2 := stage_good hK'
  rw [hf, hc] at g2
  rw [← expand_isomorphic_iff g1 g2 (stage_canon K K')]
  have i1 : Isomorphic (expand K.stage) K.d := ⟨_, _, cut_iso hK⟩
  have i2 : Isomorphic (expand K'.stage) K'.d := ⟨_, _, cut_iso hK'⟩
  exact ⟨fun h => isomorphic_trans i1 (isomorphic_trans h (isomorphic_symm i2)),
    fun h => isomorphic_trans (isomorphic_symm i1) (isomorphic_trans h i2)⟩

end Cut

end PieceSymmetry
