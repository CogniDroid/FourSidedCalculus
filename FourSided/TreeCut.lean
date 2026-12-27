/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.GirardReading

/-!
# Cutting keeps trees

*Self-Duality and Half-Duality*, section 21, "The core, proved".

Girard's diagrams are trees (*Transcendental syntax I*, section 2.3); `GirardReading` proves its
result for the diagrams of `FusionLoops`, loops and copies of stars included. This file shows that
the cut into stages keeps trees, both ways, so that result holds for trees too.

**Trees** (`Diagram.linkCount`, `Diagram.Tree`). A diagram is a tree when it is connected and has
one link fewer than occurrences. `linkCount` counts the linked ray occurrences, each link twice,
when the occurrences and the constellation's ray positions are listed once each. For a connected
graph, one link fewer than vertices is the usual count of a tree: no cycle, no link inside one
occurrence, no two links between the same two occurrences (standard, not proved here).

**The second stage** (`Stage2Tree`), read on the diagram as `Stage2` and `Stage2C` are: its
occurrences are the pieces (`pieceNames`) and the occurrences outside the first stage
(`restOccs`); its links are those the first stage does not make (`crossCount`).

**Results.**
* `TreeCut.lower`: a connected graph has at least one link fewer than vertices. Start from one
  vertex and add the others one at a time, each by a link that leaves the vertices already taken;
  every such link brings two new linked ray occurrences.
* The counts add up across the cut: the links of a diagram are those of its pieces and those of
  its second stage (`linkCount_split`, `fl_partition`, `piece_linkCount`), and its occurrences are
  those of its pieces and those outside the first stage (`occ_partition`).
* `TreeCut.tree_cut`: so a diagram is a tree exactly when each of its pieces is a tree and its
  second-stage diagram is a tree. The pieces and the second stage are connected whenever the
  diagram is (`piece_connected`, `path_to_qpath`), each has at least one link fewer than
  occurrences, and the excesses add up to the diagram's.

One assumption beyond well-formedness: the occurrences of the diagram are listed once each
(`d.occ.Nodup`). Read beside `cut_complete` of `GirardReading`, under its assumption that the first
stage takes in every partner of its own rays (`PartnerClosed`): a diagram is a correct complete
tree exactly when its pieces are correct complete trees and its second-stage diagram is a correct
complete tree. The two theorems are not stated here as one.
-/

namespace TreeCut

open FusionVariables FusionLoops Classical

theorem len_le_of_nodup_sub {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hn, hs => by
    have ha : a ∉ t := (List.nodup_cons.1 hn).1
    have ht : t.Nodup := (List.nodup_cons.1 hn).2
    have hal : a ∈ l₂ := hs a (List.mem_cons_self ..)
    have hsub : ∀ b ∈ t, b ∈ l₂.erase a := fun b hb =>
      (List.mem_erase_of_ne (fun (e : b = a) => ha (by rw [← e]; exact hb))).2
        (hs b (List.mem_cons_of_mem _ hb))
    have h1 := len_le_of_nodup_sub ht hsub
    rw [List.length_erase_of_mem hal] at h1
    have hpos : 0 < l₂.length := List.length_pos_of_mem hal
    simp only [List.length_cons]
    omega

theorem two_le_length {α : Type} : ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l → x ≠ y → 2 ≤ l.length
  | [], _, _, hx, _, _ => by cases hx
  | [_], _, _, hx, hy, hxy => by
    simp only [List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | _ :: _ :: _, _, _, _, _, _ => by simp

theorem length_filter_split {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α,
      (l.filter q).length = (l.filter p).length + (l.filter fun a => q a && !p a).length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_split p q h l
    cases hp : p a
    · cases hq : q a
      · simp [hp, hq, ih]
      · simp [hp, hq] <;> omega
    · have hq := h a hp
      simp [hp, hq] <;> omega

theorem length_filter_mono {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true)
    (l : List α) : (l.filter p).length ≤ (l.filter q).length := by
  rw [length_filter_split p q h l]
  omega

section graph

variable {α : Type} (R : List ROcc) (link : ROcc → Option ROcc)
  (ok : ROcc → ROcc → Prop) (vert : ROcc → α)

/-- Reaching one vertex from another along links that `ok` allows. -/
inductive Reach : α → α → Prop
  | refl (a : α) : Reach a a
  | step {a : α} {r r' : ROcc} : Reach a (vert r) → r ∈ R → link r = some r' → ok r r' →
      Reach a (vert r')

/-- A ray occurrence in `T`, linked by a link that `ok` allows to one in `T`. -/
def InnerP (T : List α) (r : ROcc) : Prop :=
  vert r ∈ T ∧ ∃ r', link r = some r' ∧ ok r r' ∧ vert r' ∈ T

/-- Ray occurrences of `R` linked, by a link that `ok` allows, to one in `T`, and in `T`. -/
noncomputable def inner (T : List α) : Nat :=
  (R.filter fun r => decide (InnerP link ok vert T r)).length

/-- Ray occurrences of `R` linked by a link that `ok` allows. -/
noncomputable def okCount : Nat :=
  (R.filter fun r => decide (∃ r', link r = some r' ∧ ok r r')).length

/-- Links read both ways, between two different ray occurrences of `R`. -/
def Sym : Prop :=
  ∀ r ∈ R, ∀ r', link r = some r' → ok r r' → r' ∈ R ∧ link r' = some r ∧ ok r' r ∧ r ≠ r'

variable {R link ok vert}

theorem exits {T : List α} {a w : α} (h : Reach R link ok vert a w) (ha : a ∈ T) (hw : w ∉ T) :
    ∃ r ∈ R, ∃ r', link r = some r' ∧ ok r r' ∧ vert r ∈ T ∧ vert r' ∉ T := by
  induction h with
  | refl => exact absurd ha hw
  | @step r r' _ hr hl hk ih =>
    by_cases hb : vert r ∈ T
    · exact ⟨r, hr, r', hl, hk, hb, hw⟩
    · exact ih hb

theorem inner_add (hs : Sym R link ok) {T : List α} {r r' : ROcc} (hr : r ∈ R)
    (hl : link r = some r') (hk : ok r r') (hT : vert r ∈ T) (hT' : vert r' ∉ T) :
    inner R link ok vert T + 2 ≤ inner R link ok vert (vert r' :: T) := by
  obtain ⟨hr', hl', hk', hne⟩ := hs r hr r' hl hk
  have mono : ∀ a, decide (InnerP link ok vert T a) = true →
      decide (InnerP link ok vert (vert r' :: T) a) = true := by
    intro a ha
    obtain ⟨h1, r'', h2, h3, h4⟩ := of_decide_eq_true ha
    exact decide_eq_true ⟨List.mem_cons_of_mem _ h1, r'', h2, h3, List.mem_cons_of_mem _ h4⟩
  have split := length_filter_split _ _ mono R
  have hx : r ∈ R.filter (fun a => decide (InnerP link ok vert (vert r' :: T) a) &&
      !decide (InnerP link ok vert T a)) := by
    refine List.mem_filter.2 ⟨hr, ?_⟩
    rw [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨decide_eq_true ⟨List.mem_cons_of_mem _ hT, r', hl, hk, List.mem_cons_self ..⟩,
      decide_eq_false ?_⟩
    rintro ⟨-, r'', h1, -, h3⟩
    rw [hl] at h1
    cases h1
    exact hT' h3
  have hy : r' ∈ R.filter (fun a => decide (InnerP link ok vert (vert r' :: T) a) &&
      !decide (InnerP link ok vert T a)) := by
    refine List.mem_filter.2 ⟨hr', ?_⟩
    rw [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨decide_eq_true ⟨List.mem_cons_self .., r, hl', hk', List.mem_cons_of_mem _ hT⟩,
      decide_eq_false fun h => hT' h.1⟩
  have := two_le_length hx hy hne
  unfold inner
  omega

theorem inner_le_okCount (T : List α) : inner R link ok vert T ≤ okCount R link ok := by
  unfold inner okCount
  apply length_filter_mono
  intro a ha
  obtain ⟨-, r', h1, h2, -⟩ := of_decide_eq_true ha
  exact decide_eq_true ⟨r', h1, h2⟩

/-- **A connected graph has at least one link fewer than vertices**, counted here by ray
occurrences, each link twice. -/
theorem lower [DecidableEq α] (hs : Sym R link ok) {vs : List α} (hvs : vs.Nodup)
    (hin : ∀ r ∈ R, ∀ r', link r = some r' → ok r r' → vert r' ∈ vs) {v0 : α} (h0 : v0 ∈ vs)
    (hreach : ∀ w ∈ vs, Reach R link ok vert v0 w) :
    2 * vs.length ≤ okCount R link ok + 2 := by
  have grow : ∀ k, k + 1 ≤ vs.length → ∃ T : List α, T.Nodup ∧ (∀ a ∈ T, a ∈ vs) ∧ v0 ∈ T ∧
      T.length = k + 1 ∧ 2 * k ≤ inner R link ok vert T := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[v0], List.nodup_cons.2 ⟨(fun h => by cases h), List.nodup_nil⟩,
        fun a ha => by rw [List.mem_singleton.1 ha]; exact h0, List.mem_singleton_self _, rfl,
        Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTn, hTs, h0T, hTl, hTi⟩ := ih (by omega)
      have hw : ∃ w ∈ vs, w ∉ T := by
        refine Classical.byContradiction fun hno => ?_
        have hall : ∀ w ∈ vs, w ∈ T := fun w hw =>
          Classical.byContradiction fun hn => hno ⟨w, hw, hn⟩
        have := len_le_of_nodup_sub hvs hall
        omega
      obtain ⟨w, hwv, hwT⟩ := hw
      obtain ⟨r, hr, r', hl, hk, hrT, hr'T⟩ := exits (hreach w hwv) h0T hwT
      refine ⟨vert r' :: T, List.nodup_cons.2 ⟨hr'T, hTn⟩, ?_, List.mem_cons_of_mem _ h0T,
        by simp [hTl], ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hin r hr r' hl hk
        · exact hTs a ha
      · have := inner_add hs hr hl hk hrT hr'T
        omega
  have hpos : 0 < vs.length := List.length_pos_of_mem h0
  obtain ⟨T, -, -, -, -, hTi⟩ := grow (vs.length - 1) (by omega)
  have := inner_le_okCount (R := R) (link := link) (ok := ok) (vert := vert) T
  omega

end graph

/-! ## Sums over the names of the pieces -/

theorem sum_zero_map {β : Type} : ∀ cs : List β, (cs.map fun _ => (0 : Nat)).sum = 0
  | [] => rfl
  | _ :: cs => by simp only [List.map_cons, List.sum_cons, sum_zero_map cs]

theorem sum_map_add {β : Type} (f g : β → Nat) :
    ∀ cs : List β, (cs.map fun c => f c + g c).sum = (cs.map f).sum + (cs.map g).sum
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, List.sum_cons, sum_map_add f g cs]
    omega

theorem count_ite_zero {a : Nat} :
    ∀ {cs : List Nat}, a ∉ cs → (cs.map fun c => if a = c then 1 else 0).sum = 0
  | [], _ => rfl
  | c :: cs, h => by
    have hc : a ≠ c := fun e => h (by rw [e]; exact List.mem_cons_self ..)
    have := count_ite_zero (cs := cs) (fun hm => h (List.mem_cons_of_mem _ hm))
    simp [hc, this]

theorem count_ite_one {a : Nat} :
    ∀ {cs : List Nat}, Distinct cs → a ∈ cs → (cs.map fun c => if a = c then 1 else 0).sum = 1
  | [], _, h => by cases h
  | c :: cs, hd, h => by
    obtain ⟨hc, hd⟩ := hd
    by_cases e : a = c
    · subst e
      have := count_ite_zero hc
      simp [this]
    · have hm : a ∈ cs := (List.mem_cons.1 h).resolve_left e
      have := count_ite_one hd hm
      simp [e, this]

/-- Splitting a list by a key whose values are named, once each, in `cs`. -/
theorem length_partition {β : Type} (k : β → Nat) {cs : List Nat} (hd : Distinct cs) :
    ∀ l : List β, (∀ x ∈ l, k x ∈ cs) →
      l.length = (cs.map fun c => (l.filter fun x => decide (k x = c)).length).sum
  | [], _ => by
    simp only [List.filter_nil, List.length_nil]
    exact (sum_zero_map cs).symm
  | x :: l, h => by
    have ih := length_partition k hd l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := count_ite_one hd (h x (List.mem_cons_self ..))
    have e : (cs.map fun c => ((x :: l).filter fun y => decide (k y = c)).length) =
        cs.map fun c =>
          (if k x = c then 1 else 0) + (l.filter fun y => decide (k y = c)).length := by
      apply List.map_congr_left
      intro c _
      by_cases h' : k x = c
      · simp [h'] <;> omega
      · simp [h']
    rw [e, sum_map_add, hx, ← ih, List.length_cons]
    omega

/-- Adding up inequalities: the sum has a defect, zero exactly when each one is an equality. -/
theorem sum_defect {β : Type} (f g : β → Nat) :
    ∀ cs : List β, (∀ c ∈ cs, 2 * g c ≤ f c + 2) →
      ∃ A, (cs.map f).sum + 2 * cs.length = 2 * (cs.map g).sum + A ∧
        (A = 0 ↔ ∀ c ∈ cs, f c + 2 = 2 * g c)
  | [], _ => ⟨0, by simp, by simp⟩
  | c :: cs, h => by
    obtain ⟨A, h1, h2⟩ := sum_defect f g cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc := h c (List.mem_cons_self ..)
    refine ⟨f c + 2 - 2 * g c + A, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · constructor
      · intro h0 x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h2.1 (by omega) x hx
      · intro hall
        have e1 := hall c (List.mem_cons_self ..)
        have e2 := h2.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        omega

theorem distinct_nodup : ∀ {l : List Nat}, Distinct l → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, ⟨h, hd⟩ => List.nodup_cons.2 ⟨h, distinct_nodup hd⟩

theorem nodup_map_inj {β γ : Type} {f : β → γ} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List β}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_map_inj hf hl⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact ha (hf _ _ e ▸ hb)

theorem flatMap_filter (Q : Nat → Bool) (g g' : Nat → List ROcc)
    (hg : ∀ v, Q v = true → g' v = g v) (hfst : ∀ v, ∀ r ∈ g v, r.1 = v) :
    ∀ l : List Nat, (l.filter Q).flatMap g' = (l.flatMap g).filter fun r => Q r.1
  | [] => rfl
  | v :: l => by
    have ih := flatMap_filter Q g g' hg hfst l
    rw [List.filter_cons, List.flatMap_cons, List.filter_append]
    cases hq : Q v
    · have h0 : (g v).filter (fun r => Q r.1) = [] :=
        List.filter_eq_nil_iff.2 fun r hr => by rw [hfst v r hr, hq]; simp
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h0, List.nil_append, ih]
    · have h1 : (g v).filter (fun r => Q r.1) = g v :=
        List.filter_eq_self.2 fun r hr => by rw [hfst v r hr, hq]
      simp only [↓reduceIte, List.flatMap_cons]
      rw [h1, hg v hq, ih]

/-! ## Counting the links of a diagram, of its pieces and of its second stage -/

section diagrams

variable {U : UnifV}

/-- The number of linked ray occurrences: twice the number of links. -/
def _root_.FusionLoops.Diagram.linkCount (C : MConstellation U) (d : Diagram U) : Nat :=
  ((d.rays C).filter fun r => (d.link r).isSome).length

/-- A tree: connected, with one link fewer than occurrences (`linkCount` counts each link
twice). -/
def _root_.FusionLoops.Diagram.Tree (C : MConstellation U) (d : Diagram U) : Prop :=
  d.Connected ∧ d.linkCount C + 2 = 2 * d.occ.length

/-- The names of the pieces. -/
def pieceNames (first : Nat → Bool) (d : Diagram U) (pc : Nat → Nat) : List Nat :=
  dedup ((d.occ.filter fun v => first (d.lab v)).map pc)

/-- The occurrences outside the first stage. -/
def restOccs (first : Nat → Bool) (d : Diagram U) : List Nat :=
  d.occ.filter fun v => !first (d.lab v)

/-- The linked ray occurrences of the second stage: those linked by a link that the first stage
does not make. -/
noncomputable def crossCount (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool)
    (d : Diagram U) : Nat :=
  okCount (d.rays C) d.link (fun r r' => ¬ FL first col d r r')

/-- The second-stage diagram, read on `d`, is a tree: connected, with one link fewer than
occurrences, which are the pieces and the occurrences outside the first stage. -/
def Stage2Tree (C : MConstellation U) (first : Nat → Bool) (col : Slot → Bool) (d : Diagram U)
    (pc : Nat → Nat) : Prop :=
  (d.occ ≠ [] ∧ ∀ v ∈ d.occ, ∀ w ∈ d.occ, QPath first col d pc v w) ∧
  crossCount C first col d + 2 = 2 * ((pieceNames first d pc).length + (restOccs first d).length)

/-- The occurrence of the second stage that an occurrence of `d` belongs to: its piece, or
itself. -/
def qv (first : Nat → Bool) (d : Diagram U) (pc : Nat → Nat) (v : Nat) : Nat ⊕ Nat :=
  if first (d.lab v) = true then .inl (pc v) else .inr v

variable {C : MConstellation U} {first : Nat → Bool} {col : Slot → Bool} {d : Diagram U}
  {pc : Nat → Nat}

theorem piece_rays (c : Nat) :
    (piece first col d pc c).rays (firstPart C first col) =
      (d.rays C).filter fun r => first (d.lab r.1) && decide (pc r.1 = c) := by
  let g : Nat → List ROcc := fun v =>
    (C.slots.filter fun s => s.1 == d.lab v).map fun s => (v, s.2)
  let g' : Nat → List ROcc := fun v =>
    ((C.slots.filter fun s => first s.1).filter fun s => s.1 == d.lab v).map fun s => (v, s.2)
  show (d.occ.filter fun v => first (d.lab v) && decide (pc v = c)).flatMap g' =
    (d.occ.flatMap g).filter _
  refine flatMap_filter (fun v => first (d.lab v) && decide (pc v = c)) g g' ?_ ?_ d.occ
  · intro v hv
    have fv : first (d.lab v) = true := by
      simp only [Bool.and_eq_true] at hv
      exact hv.1
    show List.map _ _ = List.map _ _
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    by_cases hs : s.1 = d.lab v
    · simp [hs, fv]
    · simp [hs]
  · intro v r hr
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hr
    rfl

theorem piece_linkCount (c : Nat) :
    (piece first col d pc c).linkCount (firstPart C first col) =
      okCount (d.rays C) d.link (fun r r' => FL first col d r r' ∧ pc r.1 = c) := by
  unfold Diagram.linkCount okCount
  rw [piece_rays, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨r', h⟩, -⟩
    obtain ⟨-, hc, hl, hf⟩ := piece_link.1 h
    exact ⟨r', hl, hf, hc⟩
  · rintro ⟨r', hl, hf, hc⟩
    exact ⟨⟨r', piece_link.2 ⟨hf.1, hc, hl, hf⟩⟩, hf.1, hc⟩

theorem linkCount_split : d.linkCount C =
    okCount (d.rays C) d.link (FL first col d) + crossCount C first col d := by
  unfold Diagram.linkCount crossCount okCount
  have split := length_filter_split
    (fun r => decide (∃ r', d.link r = some r' ∧ FL first col d r r'))
    (fun r => (d.link r).isSome)
    (fun r hr => by
      obtain ⟨r', h, -⟩ := of_decide_eq_true hr
      simp [h]) (d.rays C)
  rw [split]
  congr 2
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨r', h⟩, hn⟩
    exact ⟨r', h, fun hf => hn ⟨r', h, hf⟩⟩
  · rintro ⟨r', h, hf⟩
    refine ⟨⟨r', h⟩, ?_⟩
    rintro ⟨r'', h', hf'⟩
    rw [h] at h'
    cases h'
    exact hf hf'

theorem fl_partition :
    okCount (d.rays C) d.link (FL first col d) =
      ((pieceNames first d pc).map fun c =>
        okCount (d.rays C) d.link (fun r r' => FL first col d r r' ∧ pc r.1 = c)).sum := by
  unfold okCount pieceNames
  rw [length_partition (fun r : ROcc => pc r.1) (distinct_dedup _) _ ?keys]
  · congr 1
    apply List.map_congr_left
    intro c _
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro r _
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hc, r', h, hf⟩
      exact ⟨r', h, hf, hc⟩
    · rintro ⟨r', h, hf, hc⟩
      exact ⟨hc, r', h, hf⟩
  · intro r hr
    obtain ⟨hr, hp⟩ := List.mem_filter.1 hr
    obtain ⟨r', -, hf⟩ := of_decide_eq_true hp
    have hl := mem_rays.1 hr
    exact mem_dedup.2 (List.mem_map.2 ⟨r.1, List.mem_filter.2 ⟨hl.1, hf.1⟩, rfl⟩)

theorem occ_partition : d.occ.length =
    ((pieceNames first d pc).map fun c => (piece first col d pc c).occ.length).sum +
      (restOccs first d).length := by
  have h1 := length_filter_split (fun v => first (d.lab v)) (fun _ => true) (fun _ _ => rfl) d.occ
  rw [List.filter_eq_self.2 (fun _ _ => rfl)] at h1
  have h2 := length_partition pc (distinct_dedup ((d.occ.filter fun v => first (d.lab v)).map pc))
    (d.occ.filter fun v => first (d.lab v)) (fun v hv => mem_dedup.2 (List.mem_map.2 ⟨v, hv, rfl⟩))
  have h3 : ((dedup ((d.occ.filter fun v => first (d.lab v)).map pc)).map fun c =>
        ((d.occ.filter fun v => first (d.lab v)).filter fun v => decide (pc v = c)).length) =
      (dedup ((d.occ.filter fun v => first (d.lab v)).map pc)).map fun c =>
        (piece first col d pc c).occ.length := by
    apply List.map_congr_left
    intro c _
    show _ = (d.occ.filter fun v => first (d.lab v) && decide (pc v = c)).length
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro v _
    exact Bool.and_comm ..
  have e2 : (d.occ.filter fun v => true && !first (d.lab v)) = restOccs first d := by
    unfold restOccs
    apply List.filter_congr
    intro v _
    simp
  unfold pieceNames
  rw [h1, h2, h3, e2]

theorem reach_of_path (hwf : d.WF C) (hpc : Pieces first col d pc) {u w : Nat}
    (hp : d.Path (FL first col d) u w) :
    Reach (d.rays C) d.link (fun r r' => FL first col d r r' ∧ pc r.1 = pc u) Prod.fst u w ∧
      pc w = pc u := by
  induction hp with
  | refl => exact ⟨Reach.refl _, rfl⟩
  | @tail v w j k _ hl hf ih =>
    obtain ⟨hr, hc⟩ := ih
    refine ⟨Reach.step (r := (v, j)) (r' := (w, k)) hr (mem_rays.2 (hwf.live _ _ hl).1) hl
      ⟨hf, hc⟩, ?_⟩
    rw [← hpc.stay _ _ hl hf]
    exact hc

theorem piece_lower (hwf : d.WF C) (hnd : d.occ.Nodup) (hpc : Pieces first col d pc) {v : Nat}
    (hv : v ∈ d.occ) (fv : first (d.lab v) = true) :
    2 * (piece first col d pc (pc v)).occ.length ≤
      okCount (d.rays C) d.link (fun r r' => FL first col d r r' ∧ pc r.1 = pc v) + 2 := by
  refine lower (vert := Prod.fst) ?_ ?_ ?_ (mem_piece_occ.2 ⟨hv, fv, rfl⟩) ?_
  · intro r hr r' hl hk
    obtain ⟨hf, hc⟩ := hk
    have hlv := hwf.live r r' hl
    refine ⟨mem_rays.2 hlv.2, hwf.symm r r' hl, ⟨fl_symm r r' hf, ?_⟩, hwf.ne r r' hl⟩
    rw [← hpc.stay r r' hl hf]
    exact hc
  · exact List.Nodup.sublist List.filter_sublist hnd
  · intro r _ r' hl hk
    obtain ⟨hf, hc⟩ := hk
    refine mem_piece_occ.2 ⟨(hwf.live r r' hl).2.1, hf.2.1, ?_⟩
    rw [← hpc.stay r r' hl hf]
    exact hc
  · intro w hw
    obtain ⟨hwo, fw, hcw⟩ := mem_piece_occ.1 hw
    exact (reach_of_path hwf hpc (hpc.conn v hv w hwo fv fw hcw.symm)).1

theorem reach_of_qpath (hwf : d.WF C) {u w : Nat} (hp : QPath first col d pc u w) :
    Reach (d.rays C) d.link (fun r r' => ¬ FL first col d r r') (fun r => qv first d pc r.1)
      (qv first d pc u) (qv first d pc w) := by
  induction hp with
  | refl => exact Reach.refl _
  | @link v w j k _ hl hf ih =>
    exact Reach.step (r := (v, j)) (r' := (w, k)) ih (mem_rays.2 (hwf.live _ _ hl).1) hl hf
  | @jump v w _ fv fw _ e ih =>
    have : qv first d pc v = qv first d pc w := by simp [qv, fv, fw, e]
    rw [← this]
    exact ih

theorem qv_mem {v : Nat} (hv : v ∈ d.occ) :
    qv first d pc v ∈ (pieceNames first d pc).map Sum.inl ++ (restOccs first d).map Sum.inr := by
  unfold qv
  split
  next h =>
    exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨pc v,
      mem_dedup.2 (List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, h⟩, rfl⟩), rfl⟩))
  next h =>
    exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨v,
      List.mem_filter.2 ⟨hv, by simpa using h⟩, rfl⟩))

theorem stage2_lower (hwf : d.WF C) (hnd : d.occ.Nodup)
    (hq : d.occ ≠ [] ∧ ∀ v ∈ d.occ, ∀ w ∈ d.occ, QPath first col d pc v w) :
    2 * ((pieceNames first d pc).length + (restOccs first d).length) ≤
      crossCount C first col d + 2 := by
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil d.occ hq.1
  have key := lower (R := d.rays C) (link := d.link) (ok := fun r r' => ¬ FL first col d r r')
    (vert := fun r => qv first d pc r.1)
    (vs := (pieceNames first d pc).map Sum.inl ++ (restOccs first d).map Sum.inr)
    ?sym ?nd ?inn (qv_mem hv0) ?reach
  · simpa [List.length_append, List.length_map, crossCount] using key
  · intro r hr r' hl hk
    have hlv := hwf.live r r' hl
    exact ⟨mem_rays.2 hlv.2, hwf.symm r r' hl, fun h => hk (fl_symm r' r h), hwf.ne r r' hl⟩
  · refine List.nodup_append.2 ⟨nodup_map_inj (fun a b e => Sum.inl.inj e)
      (distinct_nodup (distinct_dedup _)), nodup_map_inj (fun a b e => Sum.inr.inj e)
      (List.Nodup.sublist List.filter_sublist hnd), ?_⟩
    intro a ha b hb e
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
    cases e
  · intro r _ r' hl _
    exact qv_mem (hwf.live r r' hl).2.1
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem_dedup.1 hc)
      obtain ⟨hv, fv⟩ := List.mem_filter.1 hv
      have e : qv first d pc v = .inl (pc v) := by simp [qv, fv]
      rw [← e]
      exact reach_of_qpath hwf (hq.2 v0 hv0 v hv)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hv, fv⟩ := List.mem_filter.1 hv
      have e : qv first d pc v = .inr v := by simp [qv]; simpa using fv
      rw [← e]
      exact reach_of_qpath hwf (hq.2 v0 hv0 v hv)

/-- **Cutting keeps trees.** A diagram is a tree exactly when each of its pieces is a tree and the
second-stage diagram they make with the rest is a tree. -/
theorem tree_cut (hwf : d.WF C) (hnd : d.occ.Nodup) (hpc : Pieces first col d pc) :
    d.Tree C ↔
      (∀ v ∈ d.occ, first (d.lab v) = true →
        (piece first col d pc (pc v)).Tree (firstPart C first col)) ∧
      Stage2Tree C first col d pc := by
  have eL := linkCount_split (C := C) (first := first) (col := col) (d := d)
  have eF := fl_partition (C := C) (first := first) (col := col) (d := d) (pc := pc)
  have eV := occ_partition (first := first) (col := col) (d := d) (pc := pc)
  have names : ∀ c ∈ pieceNames first d pc, ∃ v ∈ d.occ, first (d.lab v) = true ∧ pc v = c := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem_dedup.1 hc)
    obtain ⟨hv, fv⟩ := List.mem_filter.1 hv
    exact ⟨v, hv, fv, rfl⟩
  have lowP : ∀ c ∈ pieceNames first d pc, 2 * (piece first col d pc c).occ.length ≤
      okCount (d.rays C) d.link (fun r r' => FL first col d r r' ∧ pc r.1 = c) + 2 := by
    intro c hc
    obtain ⟨v, hv, fv, rfl⟩ := names c hc
    exact piece_lower hwf hnd hpc hv fv
  obtain ⟨A, hA1, hA2⟩ := sum_defect
    (fun c => okCount (d.rays C) d.link (fun r r' => FL first col d r r' ∧ pc r.1 = c))
    (fun c => (piece first col d pc c).occ.length) (pieceNames first d pc) lowP
  constructor
  · rintro ⟨hcon, heq⟩
    have qcon : d.occ ≠ [] ∧ ∀ v ∈ d.occ, ∀ w ∈ d.occ, QPath first col d pc v w :=
      ⟨hcon.1, fun v hv w hw => path_to_qpath hwf hpc (hcon.2 v hv w hw)⟩
    have low2 := stage2_lower hwf hnd qcon
    unfold Diagram.Tree at *
    have hA0 : A = 0 := by omega
    refine ⟨fun v hv fv => ⟨piece_connected hpc hv fv, ?_⟩, qcon, by omega⟩
    rw [piece_linkCount]
    exact hA2.1 hA0 (pc v) (mem_dedup.2 (List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, fv⟩, rfl⟩))
  · rintro ⟨hp, qcon, hB⟩
    refine ⟨⟨qcon.1, fun v hv w hw => (qpath_to_path hwf hpc (qcon.2 v hv w hw) hv).2⟩, ?_⟩
    have hA0 : A = 0 := hA2.2 fun c hc => by
      obtain ⟨v, hv, fv, rfl⟩ := names c hc
      have := (hp v hv fv).2
      rw [piece_linkCount] at this
      exact this
    omega

end diagrams

end TreeCut
