/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import FourSided.Calculus

/-!
Four-Sided Calculus: First Draft, section 8.11 (a one-way tie for atoms only).

The calculus of section 3.2 with one more axiom for every atom: ⊢ p@1, p@2. With a cut it
gives the crossing "from ⊢ Γ, p on side 0 infer ⊢ Γ, p on side 1", and the crossing applied
to the identity gives it back. Checked here:
* the crossing follows from the link (`cross`);
* nothing new on sides 0 and 2 for formulas without h (`conservative`): every atom that
  stands on an odd side is read as hhh of itself, which turns each link into an identity;
* the link is sharp (`sharp`): with an unrelated atom in place of the twin, nothing is
  derivable, by a count that every derivation keeps (`G_zero`);
* the link is not schematic (`not_schematic`): with hp in place of p it gives ⊢ p@2, p@2.

Plain Lean, no Mathlib.
-/

namespace FourSided

namespace AtomTie
variable {α : Type}

/-- The calculus of section 3.2 with the link ⊢ p@1, p@2 for every atom p. No Mix. -/
inductive DerivA : Seq α → Prop where
  | exch {Γ Δ : Seq α} : Γ.Perm Δ → DerivA Γ → DerivA Δ
  | ax (p : α) (i : Side) : DerivA [(.atom p, i), (.atom p, i + 2)]
  | negI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivA ((A, i + 2) :: Γ) → DerivA ((.neg A, i) :: Γ)
  | negE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivA ((.neg A, i) :: Γ) → DerivA ((A, i + 2) :: Γ)
  | halfI {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivA ((A, i + 1) :: Γ) → DerivA ((.half A, i) :: Γ)
  | halfE {Γ : Seq α} {A : Fm α} {i : Side} :
      DerivA ((.half A, i) :: Γ) → DerivA ((A, i + 1) :: Γ)
  | andR {Γ Δ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = true → DerivA ((A, i) :: Γ) → DerivA ((B, i) :: Δ) →
      DerivA ((.conn c A B, i) :: (Γ ++ Δ))
  | orR {Γ : Seq α} {c : Conn} {A B : Fm α} {i : Side} :
      isAnd c i = false → DerivA ((A, i) :: (B, i) :: Γ) →
      DerivA ((.conn c A B, i) :: Γ)
  | cut {Γ Δ : Seq α} {A : Fm α} {i : Side} :
      DerivA ((A, i) :: Γ) → DerivA ((A, i + 2) :: Δ) → DerivA (Γ ++ Δ)
  | tie (p : α) : DerivA [(.atom p, (1 : Side)), (.atom p, (2 : Side))]

/-- The crossing for atoms: from ⊢ Γ, p on side 0 infer ⊢ Γ, p on side 1. -/
theorem cross {p : α} {Γ : Seq α} (d : DerivA ((.atom p, (0 : Side)) :: Γ)) :
    DerivA ((.atom p, (1 : Side)) :: Γ) := by
  have t : DerivA [((.atom p : Fm α), (0 : Side) + 2), (.atom p, (1 : Side))] :=
    DerivA.exch (List.Perm.swap _ _ []) (DerivA.tie p)
  have e : DerivA (Γ ++ [((.atom p : Fm α), (1 : Side))]) := DerivA.cut d t
  exact DerivA.exch
    (List.perm_append_comm (l₁ := Γ) (l₂ := [((.atom p : Fm α), (1 : Side))])) e

/-! ## Nothing new on sides 0 and 2 -/

/-- Whether a side is odd. -/
def odd (i : Side) : Bool := i.val % 2 == 1

theorem odd_add_two (i : Side) : odd (i + 2) = odd i := by revert i; decide
theorem odd_add_one (i : Side) : odd (i + 1) = !odd i := by revert i; decide

/-- Read every atom that stands on an odd side as hhh of itself. -/
def tau : Fm α → Bool → Fm α
  | .atom p, b => if b then .half (.half (.half (.atom p))) else .atom p
  | .neg A, b => .neg (tau A b)
  | .half A, b => .half (tau A (!b))
  | .conn c A B, b => .conn c (tau A b) (tau B b)

def T : Seq α → Seq α
  | [] => []
  | (A, i) :: Γ => (tau A (odd i), i) :: T Γ

theorem T_append (Γ Δ : Seq α) : T (Γ ++ Δ) = T Γ ++ T Δ := by
  induction Γ with
  | nil => rfl
  | cons x Γ ih =>
    rcases x with ⟨A, i⟩
    show (tau A (odd i), i) :: T (Γ ++ Δ) = (tau A (odd i), i) :: T Γ ++ T Δ
    rw [ih]
    rfl

theorem T_perm {Γ Δ : Seq α} (h : Γ.Perm Δ) : (T Γ).Perm (T Δ) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih =>
    rcases x with ⟨A, i⟩
    exact List.Perm.cons (tau A (odd i), i) ih
  | swap x y l =>
    rcases x with ⟨A, i⟩
    rcases y with ⟨B, j⟩
    exact List.Perm.swap (tau A (odd i), i) (tau B (odd j), j) (T l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every derivation becomes one of the calculus of section 3.2. -/
theorem toBase {Γ : Seq α} (d : DerivA Γ) : Deriv (T Γ) := by
  induction d with
  | exch h _ ih => exact Deriv.exch (T_perm h) ih
  | ax p i =>
    show Deriv [(tau (.atom p) (odd i), i), (tau (.atom p) (odd (i + 2)), i + 2)]
    rw [odd_add_two]
    exact Deriv.identity _ i
  | @negI Γ A i _ ih =>
    have ih' : Deriv ((tau A (odd (i + 2)), i + 2) :: T Γ) := ih
    rw [odd_add_two] at ih'
    show Deriv ((.neg (tau A (odd i)), i) :: T Γ)
    exact Deriv.negI ih'
  | @negE Γ A i _ ih =>
    have ih' : Deriv ((.neg (tau A (odd i)), i) :: T Γ) := ih
    show Deriv ((tau A (odd (i + 2)), i + 2) :: T Γ)
    rw [odd_add_two]
    exact Deriv.negE ih'
  | @halfI Γ A i _ ih =>
    have ih' : Deriv ((tau A (odd (i + 1)), i + 1) :: T Γ) := ih
    rw [odd_add_one] at ih'
    show Deriv ((.half (tau A (!odd i)), i) :: T Γ)
    exact Deriv.halfI ih'
  | @halfE Γ A i _ ih =>
    have ih' : Deriv ((.half (tau A (!odd i)), i) :: T Γ) := ih
    show Deriv ((tau A (odd (i + 1)), i + 1) :: T Γ)
    rw [odd_add_one]
    exact Deriv.halfE ih'
  | @andR Γ Δ c A B i h _ _ ih1 ih2 =>
    have i1 : Deriv ((tau A (odd i), i) :: T Γ) := ih1
    have i2 : Deriv ((tau B (odd i), i) :: T Δ) := ih2
    show Deriv ((.conn c (tau A (odd i)) (tau B (odd i)), i) :: T (Γ ++ Δ))
    rw [T_append]
    exact Deriv.andR h i1 i2
  | @orR Γ c A B i h _ ih =>
    have i1 : Deriv ((tau A (odd i), i) :: (tau B (odd i), i) :: T Γ) := ih
    show Deriv ((.conn c (tau A (odd i)) (tau B (odd i)), i) :: T Γ)
    exact Deriv.orR h i1
  | @cut Γ Δ A i _ _ ih1 ih2 =>
    have i1 : Deriv ((tau A (odd i), i) :: T Γ) := ih1
    have i2 : Deriv ((tau A (odd (i + 2)), i + 2) :: T Δ) := ih2
    rw [odd_add_two] at i2
    rw [T_append]
    exact Deriv.cut i1 i2
  | tie p =>
    have h1 : odd (1 : Side) = true := by decide
    have h2 : odd (2 : Side) = false := by decide
    show Deriv [(tau (.atom p) (odd 1), (1 : Side)), (tau (.atom p) (odd 2), (2 : Side))]
    rw [h1, h2]
    show Deriv [(.half (.half (.half (.atom p))), (1 : Side)), (.atom p, (2 : Side))]
    have d0 : Deriv [((.atom p : Fm α), (3 : Side) + 1), (.atom p, (2 : Side))] := Deriv.ax p 0
    have d1 : Deriv [(.half (.atom p), (3 : Side)), ((.atom p : Fm α), (2 : Side))] :=
      Deriv.halfI d0
    have d2 : Deriv [(.half (.half (.atom p)), (2 : Side)), ((.atom p : Fm α), (2 : Side))] :=
      Deriv.halfI (d1 : Deriv [(.half (.atom p), (2 : Side) + 1), ((.atom p : Fm α), (2 : Side))])
    exact Deriv.halfI
      (d2 : Deriv [(.half (.half (.atom p)), (1 : Side) + 1), ((.atom p : Fm α), (2 : Side))])

/-- A formula without h. -/
def noHalf : Fm α → Bool
  | .atom _ => true
  | .neg A => noHalf A
  | .half _ => false
  | .conn _ A B => noHalf A && noHalf B

theorem tau_plain (A : Fm α) (h : noHalf A = true) : tau A false = A := by
  induction A with
  | atom p => rfl
  | neg A ih =>
    show Fm.neg (tau A false) = Fm.neg A
    rw [ih h]
  | half A _ => simp [noHalf] at h
  | conn c A B iha ihb =>
    simp [noHalf] at h
    show Fm.conn c (tau A false) (tau B false) = Fm.conn c A B
    rw [iha h.1, ihb h.2]

theorem T_outer (Γ : Seq α) (h : ∀ x ∈ Γ, noHalf x.1 = true ∧ odd x.2 = false) : T Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons x Γ ih =>
    rcases x with ⟨A, i⟩
    have hx := h (A, i) (by simp)
    have h1 : noHalf A = true := hx.1
    have h2 : odd i = false := hx.2
    have hΓ : ∀ y ∈ Γ, noHalf y.1 = true ∧ odd y.2 = false := fun y hy => h y (by simp [hy])
    show (tau A (odd i), i) :: T Γ = (A, i) :: Γ
    rw [h2, tau_plain A h1, ih hΓ]

/-- Nothing new on sides 0 and 2: a sequent of formulas without h, all on sides 0 and 2,
derivable with the links, is derivable in the calculus of section 3.2. -/
theorem conservative {Γ : Seq α} (d : DerivA Γ)
    (h : ∀ x ∈ Γ, noHalf x.1 = true ∧ odd x.2 = false) : Deriv Γ := by
  have e := toBase d
  rw [T_outer Γ h] at e
  exact e

/-! ## The link is sharp, and not schematic -/

/-- +1 on sides 0 and 1, −1 on sides 2 and 3. -/
def sg (i : Side) : Int := if i.val < 2 then 1 else -1

theorem sg_opp (i : Side) : sg i + sg (i + 2) = 0 := by revert i; decide
theorem sg12 : sg (1 : Side) + sg 2 = 0 := by decide

/-- The signed count of the occurrences of the atom r. -/
def bal [DecidableEq α] (r : α) : Fm α → Side → Int
  | .atom p, i => if p = r then sg i else 0
  | .neg A, i => bal r A (i + 2)
  | .half A, i => bal r A (i + 1)
  | .conn _ A B, i => bal r A i + bal r B i

theorem bal_opp [DecidableEq α] (r : α) (A : Fm α) :
    ∀ i : Side, bal r A i + bal r A (i + 2) = 0 := by
  induction A with
  | atom p =>
    intro i
    show (if p = r then sg i else 0) + (if p = r then sg (i + 2) else 0) = 0
    by_cases h : p = r
    · simp [h, sg_opp]
    · simp [h]
  | neg A ih =>
    intro i
    show bal r A (i + 2) + bal r A (i + 2 + 2) = 0
    exact ih (i + 2)
  | half A ih =>
    intro i
    show bal r A (i + 1) + bal r A (i + 2 + 1) = 0
    have e : i + 2 + 1 = (i + 1) + 2 := by revert i; decide
    rw [e]
    exact ih (i + 1)
  | conn c A B iha ihb =>
    intro i
    show bal r A i + bal r B i + (bal r A (i + 2) + bal r B (i + 2)) = 0
    have ha := iha i
    have hb := ihb i
    omega

def G [DecidableEq α] (r : α) : Seq α → Int
  | [] => 0
  | (A, i) :: Γ => bal r A i + G r Γ

theorem G_append [DecidableEq α] (r : α) (Γ Δ : Seq α) : G r (Γ ++ Δ) = G r Γ + G r Δ := by
  induction Γ with
  | nil => simp [G]
  | cons x Γ ih =>
    rcases x with ⟨A, i⟩
    show bal r A i + G r (Γ ++ Δ) = bal r A i + G r Γ + G r Δ
    rw [ih]
    omega

theorem G_perm [DecidableEq α] (r : α) {Γ Δ : Seq α} (h : Γ.Perm Δ) : G r Γ = G r Δ := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨A, i⟩
    show bal r A i + _ = bal r A i + _
    rw [ih]
  | swap x y l =>
    rcases x with ⟨A, i⟩
    rcases y with ⟨B, j⟩
    show bal r B j + (bal r A i + G r l) = bal r A i + (bal r B j + G r l)
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every derivable sequent has signed count 0 for every atom. -/
theorem G_zero [DecidableEq α] (r : α) {Γ : Seq α} (d : DerivA Γ) : G r Γ = 0 := by
  induction d with
  | exch h _ ih => rw [← G_perm r h]; exact ih
  | ax p i =>
    have := bal_opp r (.atom p) i
    show bal r (.atom p) i + (bal r (.atom p) (i + 2) + 0) = 0
    omega
  | @negI Γ A i _ ih =>
    show bal r A (i + 2) + G r Γ = 0
    exact ih
  | @negE Γ A i _ ih =>
    show bal r A (i + 2) + G r Γ = 0
    exact ih
  | @halfI Γ A i _ ih =>
    show bal r A (i + 1) + G r Γ = 0
    exact ih
  | @halfE Γ A i _ ih =>
    show bal r A (i + 1) + G r Γ = 0
    exact ih
  | @andR Γ Δ c A B i _ _ _ ih1 ih2 =>
    have e1 : bal r A i + G r Γ = 0 := ih1
    have e2 : bal r B i + G r Δ = 0 := ih2
    show bal r A i + bal r B i + G r (Γ ++ Δ) = 0
    rw [G_append]
    omega
  | @orR Γ c A B i _ _ ih =>
    have e : bal r A i + (bal r B i + G r Γ) = 0 := ih
    show bal r A i + bal r B i + G r Γ = 0
    omega
  | @cut Γ Δ A i _ _ ih1 ih2 =>
    have e1 : bal r A i + G r Γ = 0 := ih1
    have e2 : bal r A (i + 2) + G r Δ = 0 := ih2
    have k := bal_opp r A i
    rw [G_append]
    omega
  | tie p =>
    show (if p = r then sg 1 else 0) + ((if p = r then sg 2 else 0) + 0) = 0
    by_cases h : p = r
    · simp [h, sg12]
    · simp [h]

/-- The link is sharp: ⊢ p@1, p@2 is derivable, and with an unrelated atom q in place of
the twin it is not. -/
theorem sharp [DecidableEq α] (p q : α) (hq : q ≠ p) :
    DerivA [((.atom p : Fm α), (1 : Side)), (.atom p, (2 : Side))] ∧
      ¬ DerivA [((.atom q : Fm α), (1 : Side)), (.atom p, (2 : Side))] := by
  refine ⟨DerivA.tie p, fun d => ?_⟩
  have h := G_zero q d
  have hp : p ≠ q := fun e => hq e.symm
  have h1 : sg (1 : Side) = 1 := by decide
  have e : G q [((.atom q : Fm α), (1 : Side)), (.atom p, (2 : Side))] = 1 := by
    show (if q = q then sg 1 else 0) + ((if p = q then sg 2 else 0) + 0) = 1
    simp [hp, h1]
  omega

/-- The link is not schematic: with hp in place of p it would give ⊢ p@2, p@2, which is
not derivable. -/
theorem not_schematic [DecidableEq α] (p : α) :
    (DerivA [((.half (.atom p) : Fm α), (1 : Side)), (.half (.atom p), (2 : Side))] →
      DerivA [((.atom p : Fm α), (2 : Side)), (.atom p, (2 : Side))]) ∧
    ¬ DerivA [((.atom p : Fm α), (2 : Side)), (.atom p, (2 : Side))] := by
  constructor
  · intro d
    have e1 : DerivA [((.atom p : Fm α), (1 : Side) + 1), (.half (.atom p), (2 : Side))] :=
      DerivA.halfE d
    have e2 : DerivA [((.half (.atom p) : Fm α), (2 : Side)), (.atom p, (1 : Side) + 1)] :=
      DerivA.exch (List.Perm.swap _ _ []) e1
    have e3 : DerivA [((.atom p : Fm α), (1 : Side) + 2), (.atom p, (1 : Side) + 1)] :=
      DerivA.halfE e2
    have e4 : DerivA ([((.atom p : Fm α), (2 : Side))] ++ [(.atom p, (1 : Side) + 1)]) :=
      DerivA.cut (DerivA.tie p) e3
    exact e4
  · intro d
    have h := G_zero p d
    have h2 : sg (2 : Side) = -1 := by decide
    have e : G p [((.atom p : Fm α), (2 : Side)), (.atom p, (2 : Side))] = -2 := by
      show (if p = p then sg 2 else 0) + ((if p = p then sg 2 else 0) + 0) = -2
      simp [h2]
    omega

end AtomTie

end FourSided
