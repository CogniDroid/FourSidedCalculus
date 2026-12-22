/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus
import FourSided.Translation

/-!
Four-Sided Calculus: First Draft, section 8.1, with the odd move of section 8.5.

A rule is written with variables for formulas and for the rest of the sequent, so it
names no atom: it is atom-free by construction. A calculus extends section 3.2 by links,
rules and, if wanted, Mix.
-/

namespace FourSided

/-! ## Where atoms sit -/

section Sides
variable {α : Type}

/-- Turn every formula of a sequent `k` sides. -/
def Seq.turn (k : Side) (Γ : Seq α) : Seq α := Γ.map fun x => (x.1, x.2 + k)

/-- The atom occurrences of `A@i` with the sides they sit on: under k signs h and m signs ∼
inside a formula on side i, the side i + k + 2m (section 8.1). -/
def Fm.atomSides : Fm α → Side → List (α × Side)
  | .atom p, i => [(p, i)]
  | .neg A, i => A.atomSides (i + 2)
  | .half A, i => A.atomSides (i + 1)
  | .conn _ A B, i => A.atomSides i ++ B.atomSides i

/-- The atom occurrences of a sequent with their sides. -/
def Seq.atomSides (Γ : Seq α) : List (α × Side) := Γ.flatMap fun x => x.1.atomSides x.2

/-- The atom `r` occurs in the formula. -/
def Fm.Occurs (r : α) : Fm α → Prop
  | .atom q => q = r
  | .neg A => A.Occurs r
  | .half A => A.Occurs r
  | .conn _ A B => A.Occurs r ∨ B.Occurs r

/-- The atom `r` occurs in the sequent. -/
def Seq.Occurs (r : α) (Γ : Seq α) : Prop := ∃ x ∈ Γ, x.1.Occurs r

end Sides

/-! ## Links -/

/-- The type of a link: the multiset of its sides, written as a list. -/
abbrev LinkType := List Side

/-- The link of type `T` with the formula `A` at every occurrence: ⊢ A@i₁, …, A@iₖ.
With `A` an atom this is the link itself (section 8.1). -/
def LinkType.inst {α : Type} (T : LinkType) (A : Fm α) : Seq α := T.map fun i => (A, i)

/-- A type is balanced: as many 0s as 2s, and as many 1s as 3s. -/
def LinkType.balanced (T : LinkType) : Bool :=
  T.count 0 == T.count 2 && T.count 1 == T.count 3

/-! ## Rules written with variables -/

/-- One sequent of a rule: formulas built from formula variables (numbered), each on a
side, and variables for the rest of the sequent, each turned some sides. -/
structure SeqPat where
  fms : List (Fm Nat × Side)
  ctx : List (Nat × Side)
  deriving DecidableEq, Repr

/-- A rule: its premises and its conclusion. A rule with no premise is an axiom. -/
structure Rule where
  prem : List SeqPat
  concl : SeqPat
  deriving DecidableEq, Repr

section Instances
variable {α : Type}

/-- Put formulas in place of the formula variables. -/
def Fm.subst (σ : Nat → Fm α) : Fm Nat → Fm α
  | .atom n => σ n
  | .neg A => .neg (A.subst σ)
  | .half A => .half (A.subst σ)
  | .conn c A B => .conn c (A.subst σ) (B.subst σ)

/-- An instance of one sequent of a rule. -/
def SeqPat.inst (P : SeqPat) (σ : Nat → Fm α) (ρ : Nat → Seq α) : Seq α :=
  P.fms.map (fun x => (x.1.subst σ, x.2)) ++ P.ctx.flatMap (fun x => (ρ x.1).turn x.2)

end Instances

/-! ### Linear -/

/-- How often the formula variable `n` occurs in a pattern. -/
def Fm.varCount (n : Nat) : Fm Nat → Nat
  | .atom m => if m = n then 1 else 0
  | .neg A => A.varCount n
  | .half A => A.varCount n
  | .conn _ A B => A.varCount n + B.varCount n

/-- The formula variables of a pattern, with repetitions. -/
def Fm.vars : Fm Nat → List Nat
  | .atom m => [m]
  | .neg A => A.vars
  | .half A => A.vars
  | .conn _ A B => A.vars ++ B.vars

def SeqPat.fmVarCount (n : Nat) (P : SeqPat) : Nat := (P.fms.map fun x => x.1.varCount n).sum
def SeqPat.ctxVarCount (n : Nat) (P : SeqPat) : Nat := (P.ctx.filter fun x => x.1 == n).length

/-- Every sequent of a rule, premises first. -/
def Rule.seqs (r : Rule) : List SeqPat := r.prem ++ [r.concl]
def Rule.fmVars (r : Rule) : List Nat := r.seqs.flatMap fun P => P.fms.flatMap fun x => x.1.vars
def Rule.ctxVars (r : Rule) : List Nat := r.seqs.flatMap fun P => P.ctx.map (·.1)

/-- Linear (section 8.1): each variable appears at most once among the premises and exactly
once in the conclusion. -/
def Rule.isLinear (r : Rule) : Bool :=
  r.fmVars.all (fun n => (r.prem.map (SeqPat.fmVarCount n)).sum ≤ 1 && r.concl.fmVarCount n == 1) &&
  r.ctxVars.all (fun n => (r.prem.map (SeqPat.ctxVarCount n)).sum ≤ 1 && r.concl.ctxVarCount n == 1)

/-! ### Shape, part, analytic -/

/-- The shape of a formula: what is left after deleting the signs h and ∼ and forgetting
which connective stands at each node. -/
inductive Shape (β : Type) where
  | leaf : β → Shape β
  | node : Shape β → Shape β → Shape β
  deriving DecidableEq, Repr

def Fm.shape {β : Type} : Fm β → Shape β
  | .atom p => .leaf p
  | .neg A => A.shape
  | .half A => A.shape
  | .conn _ A B => .node A.shape B.shape

/-- `s.isSubOf t`: the shape `s` is `t` itself or a branch inside `t`. -/
def Shape.isSubOf {β : Type} [DecidableEq β] (s : Shape β) : Shape β → Bool
  | .leaf q => decide (s = .leaf q)
  | .node l r => decide (s = .node l r) || s.isSubOf l || s.isSubOf r

/-- B is a part of A (section 8.1): the shape of B is the shape of A or of a formula
inside A. Sides are not compared. -/
def Fm.isPartOf {β : Type} [DecidableEq β] (B A : Fm β) : Bool := B.shape.isSubOf A.shape

/-- Analytic (section 8.1): at least one premise, and every formula of every premise is a
part of a formula of the conclusion. A variable for the rest of the sequent passes when
it appears in the conclusion, since its formulas then appear there. -/
def Rule.isAnalytic (r : Rule) : Bool :=
  !r.prem.isEmpty &&
  r.prem.all fun P =>
    P.fms.all (fun x => r.concl.fms.any fun y => x.1.isPartOf y.1) &&
    P.ctx.all (fun x => r.concl.ctx.any fun y => y.1 == x.1)

/-! ### Odd move (section 8.5) -/

def SeqPat.fmOcc (P : SeqPat) : List (Nat × Side) := P.fms.flatMap fun x => x.1.atomSides x.2
def Rule.fmOcc (r : Rule) : List (Nat × Side) := r.seqs.flatMap SeqPat.fmOcc
def Rule.ctxOcc (r : Rule) : List (Nat × Side) := r.seqs.flatMap SeqPat.ctx

/-- Two sides differ by 1 or 3. -/
def oddApart (i j : Side) : Bool := (i - j).val % 2 == 1

/-- A rule makes an odd move (section 8.5) when one of its variables has two occurrences
whose sides differ by 1 or 3. A variable for the rest of the sequent sits on the side by
which the rule turns it. -/
def Rule.hasOddMove (r : Rule) : Bool :=
  (r.fmOcc.any fun x => r.fmOcc.any fun y => x.1 == y.1 && oddApart x.2 y.2) ||
  (r.ctxOcc.any fun x => r.ctxOcc.any fun y => x.1 == y.1 && oddApart x.2 y.2)

/-! ## A calculus: section 3.2 with links, rules and Mix -/

/-- What a calculus adds to section 3.2: which link types, which rules, and Mix or not. -/
structure Ext where
  link : LinkType → Prop
  rule : Rule → Prop
  mix : Bool

/-- The calculus of section 3.2 itself: nothing added. -/
def Ext.base : Ext := ⟨fun _ => False, fun _ => False, false⟩

/-- The same calculus with Mix added. -/
def Ext.withMix (E : Ext) : Ext := ⟨E.link, E.rule, true⟩

/-- `E` adds no more than `F`. -/
def Ext.le (E F : Ext) : Prop :=
  (∀ T, E.link T → F.link T) ∧ (∀ r, E.rule r → F.rule r) ∧ (E.mix = true → F.mix = true)

/-- Derivability in the calculus of section 3.2 extended by `E`. -/
inductive DerivX (E : Ext) {α : Type} : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → DerivX E Γ → DerivX E Δ
  | ax (p : α) (i : Side) : DerivX E [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivX E ((A, i + 2) :: Γ) → DerivX E ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivX E ((.neg A, i) :: Γ) → DerivX E ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivX E ((A, i + 1) :: Γ) → DerivX E ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivX E ((.half A, i) :: Γ) → DerivX E ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → DerivX E ((A, i) :: Γ) → DerivX E ((B, i) :: Δ) →
      DerivX E ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → DerivX E ((A, i) :: (B, i) :: Γ) → DerivX E ((.conn c A B, i) :: Γ)
  | cut {Γ Δ : Seq α} {A : Fm α} {i : Side} :
      DerivX E ((A, i) :: Γ) → DerivX E ((A, i + 2) :: Δ) → DerivX E (Γ ++ Δ)
  | link {T : LinkType} (p : α) : E.link T → DerivX E (T.inst (.atom p))
  | rule {r : Rule} (σ : Nat → Fm α) (ρ : Nat → Seq α) :
      E.rule r → (∀ P ∈ r.prem, DerivX E (P.inst σ ρ)) → DerivX E (r.concl.inst σ ρ)
  | mix {Γ Δ : Seq α} : E.mix = true → DerivX E Γ → DerivX E Δ → DerivX E (Γ ++ Δ)

/-! ## The five properties of the target (section 8.2) -/

/-- Every added rule is analytic (condition 2 of section 8.2). -/
def Ext.Analytic (E : Ext) : Prop := ∀ r, E.rule r → r.isAnalytic = true

/-- Schematic (section 8.1): every link stays derivable when its atom is replaced, at every
occurrence, by any formula. -/
def Ext.Schematic (E : Ext) (α : Type) : Prop :=
  ∀ T, E.link T → ∀ A : Fm α, DerivX E (T.inst A)

/-- Cut-elimination: what the calculus derives, it derives without cut. Cut-free
derivability is the same inductive definition without its cut rule. -/
inductive DerivCF (E : Ext) {α : Type} : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → DerivCF E Γ → DerivCF E Δ
  | ax (p : α) (i : Side) : DerivCF E [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivCF E ((A, i + 2) :: Γ) → DerivCF E ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivCF E ((.neg A, i) :: Γ) → DerivCF E ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivCF E ((A, i + 1) :: Γ) → DerivCF E ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivCF E ((.half A, i) :: Γ) → DerivCF E ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → DerivCF E ((A, i) :: Γ) → DerivCF E ((B, i) :: Δ) →
      DerivCF E ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → DerivCF E ((A, i) :: (B, i) :: Γ) → DerivCF E ((.conn c A B, i) :: Γ)
  | link {T : LinkType} (p : α) : E.link T → DerivCF E (T.inst (.atom p))
  | rule {r : Rule} (σ : Nat → Fm α) (ρ : Nat → Seq α) :
      E.rule r → (∀ P ∈ r.prem, DerivCF E (P.inst σ ρ)) → DerivCF E (r.concl.inst σ ρ)
  | mix {Γ Δ : Seq α} : E.mix = true → DerivCF E Γ → DerivCF E Δ → DerivCF E (Γ ++ Δ)

def Ext.CutElim (E : Ext) (α : Type) : Prop := ∀ Γ : Seq α, DerivX E Γ → DerivCF E Γ

/-- Plain MLL formulas as formulas of the calculus: atoms, ∼ on atoms, ⊗ and ⅋. MLL
formulas are taken in the usual form where ∼ stands on atoms only. -/
def MLL.toFm {α : Type} : MLL α → Fm α
  | .pos a => .atom a
  | .neg a => .neg (.atom a)
  | .tensor A B => .conn 0 A.toFm B.toFm
  | .par A B => .conn 2 A.toFm B.toFm

/-- Conservative over MLL (section 8.1): a sequent with the formulas of Γ on side 0 and those
of Δ on side 2 is derivable exactly when MLL proves ⊢ Γ, ∼Δ. -/
def Ext.Conservative (E : Ext) (α : Type) : Prop :=
  ∀ Γ Δ : List (MLL α),
    DerivX E (Γ.map (fun A => (A.toFm, (0 : Side))) ++ Δ.map (fun A => (A.toFm, (2 : Side)))) ↔
    MLL.Deriv (Γ ++ Δ.map MLL.dual)

/-- Twin replacement (section 8.1): replace every occurrence of `p` that sits on side 1 or 3
by `r`. -/
def Fm.twinRepl {α : Type} [DecidableEq α] (p r : α) : Fm α → Side → Fm α
  | .atom q, i => if q = p ∧ i.val % 2 = 1 then .atom r else .atom q
  | .neg A, i => .neg (A.twinRepl p r (i + 2))
  | .half A, i => .half (A.twinRepl p r (i + 1))
  | .conn c A B, i => .conn c (A.twinRepl p r i) (B.twinRepl p r i)

def Seq.twinRepl {α : Type} [DecidableEq α] (p r : α) (Γ : Seq α) : Seq α :=
  Γ.map fun x => (x.1.twinRepl p r x.2, x.2)

/-- Linking the halves in the sharp sense (section 8.1): with Mix added, some derivable
sequent becomes underivable after a twin replacement by an atom that occurs nowhere in it. -/
def Ext.LinksHalves (E : Ext) (α : Type) [DecidableEq α] : Prop :=
  ∃ (Γ : Seq α) (p r : α),
    ¬ Γ.Occurs r ∧ DerivX E.withMix Γ ∧ ¬ DerivX E.withMix (Γ.twinRepl p r)

/-- The target of section 8.2 for a calculus that adds `E`: analytic rules, schematic links,
cut-elimination, conservative over MLL, and linking the halves. (Condition 1, the rules of
section 3.2, holds because `DerivX` contains them.) The conjecture says that no `E` meets it. -/
def Ext.MeetsTarget (E : Ext) (α : Type) [DecidableEq α] : Prop :=
  E.Analytic ∧ E.Schematic α ∧ E.CutElim α ∧ E.Conservative α ∧ E.LinksHalves α

/-! ## First lemmas -/

section Lemmas
variable {α : Type} {E F : Ext}

/-- A rule with no premise is never analytic. -/
theorem Rule.not_analytic_of_no_premise (r : Rule) (h : r.prem = []) : r.isAnalytic = false := by
  simp [Rule.isAnalytic, h]

/-- Every derivation of section 3.2 is a derivation in every extension. -/
theorem Deriv.toX {Γ : Seq α} (d : Deriv Γ) : DerivX E Γ := by
  induction d with
  | exch h _ ih => exact DerivX.exch h ih
  | ax p i => exact DerivX.ax p i
  | negI _ ih => exact DerivX.negI ih
  | negE _ ih => exact DerivX.negE ih
  | halfI _ ih => exact DerivX.halfI ih
  | halfE _ ih => exact DerivX.halfE ih
  | andR h _ _ ih₁ ih₂ => exact DerivX.andR h ih₁ ih₂
  | orR h _ ih => exact DerivX.orR h ih
  | cut _ _ ih₁ ih₂ => exact DerivX.cut ih₁ ih₂

/-- The identity for every formula holds in every extension. -/
theorem DerivX.identity (A : Fm α) (i : Side) : DerivX E [(A, i), (A, i + 2)] :=
  (Deriv.identity A i).toX

/-- Adding more never removes a derivation. -/
theorem DerivX.mono (h : E.le F) {Γ : Seq α} (d : DerivX E Γ) : DerivX F Γ := by
  induction d with
  | exch hp _ ih => exact DerivX.exch hp ih
  | ax p i => exact DerivX.ax p i
  | negI _ ih => exact DerivX.negI ih
  | negE _ ih => exact DerivX.negE ih
  | halfI _ ih => exact DerivX.halfI ih
  | halfE _ ih => exact DerivX.halfE ih
  | andR hc _ _ ih₁ ih₂ => exact DerivX.andR hc ih₁ ih₂
  | orR hc _ ih => exact DerivX.orR hc ih
  | cut _ _ ih₁ ih₂ => exact DerivX.cut ih₁ ih₂
  | link p hT => exact DerivX.link p (h.1 _ hT)
  | rule σ ρ hr _ ih => exact DerivX.rule σ ρ (h.2.1 _ hr) ih
  | mix hm _ _ ih₁ ih₂ => exact DerivX.mix (h.2.2 hm) ih₁ ih₂

/-- A cut-free derivation is a derivation. -/
theorem DerivCF.toX {Γ : Seq α} (d : DerivCF E Γ) : DerivX E Γ := by
  induction d with
  | exch hp _ ih => exact DerivX.exch hp ih
  | ax p i => exact DerivX.ax p i
  | negI _ ih => exact DerivX.negI ih
  | negE _ ih => exact DerivX.negE ih
  | halfI _ ih => exact DerivX.halfI ih
  | halfE _ ih => exact DerivX.halfE ih
  | andR hc _ _ ih₁ ih₂ => exact DerivX.andR hc ih₁ ih₂
  | orR hc _ ih => exact DerivX.orR hc ih
  | link p hT => exact DerivX.link p hT
  | rule σ ρ hr _ ih => exact DerivX.rule σ ρ hr ih
  | mix hm _ _ ih₁ ih₂ => exact DerivX.mix hm ih₁ ih₂

/-- With nothing added, the extended calculus is exactly the calculus of section 3.2. -/
theorem DerivX.base_iff {Γ : Seq α} : DerivX Ext.base Γ ↔ Deriv Γ := by
  constructor
  · intro d
    induction d with
    | exch hp _ ih => exact Deriv.exch hp ih
    | ax p i => exact Deriv.ax p i
    | negI _ ih => exact Deriv.negI ih
    | negE _ ih => exact Deriv.negE ih
    | halfI _ ih => exact Deriv.halfI ih
    | halfE _ ih => exact Deriv.halfE ih
    | andR hc _ _ ih₁ ih₂ => exact Deriv.andR hc ih₁ ih₂
    | orR hc _ ih => exact Deriv.orR hc ih
    | cut _ _ ih₁ ih₂ => exact Deriv.cut ih₁ ih₂
    | link p hT => exact (show False from hT).elim
    | rule σ ρ hr _ _ => exact (show False from hr).elim
    | mix hm _ _ _ _ => exact absurd hm (by simp [Ext.base])
  · exact Deriv.toX

end Lemmas

end FourSided
