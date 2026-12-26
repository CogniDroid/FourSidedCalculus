/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# A late clash breaks the order of fusion without any competition

*Self-Duality and Half-Duality*, section 21, "Beyond single cases".

`FusionOrder` and `FusionCopies` show that without competition the order of fusion does not
matter, in settings without variables. With variables there is a second cause, found by
computer: a late clash of unification. This file checks the smallest such case, with a
small first-order unification written out here.

Three stars, variables renamed apart:
* A = [−q(Y), +p(Y)], the middle;
* M = [+q(f X), −q(a)];
* B = [−p(a)].

Each ray has at most one possible partner: A's −q(Y) meets M's +q(f X), and A's +p(Y)
meets B's −p(a). There is no competition. Each link can be solved alone (Y = f X; Y = a),
but not both: f X = a clashes.

* All at once: the only diagram in which every connectable ray is connected uses both
  links, and it fails; a diagram with one link is not finished, since its other ray still
  has a possible partner. So no result.
* M and A first: B is absent, the diagram with the q-link is finished and succeeds, giving
  [+p(f X), −q(a)]; then +p(f X) no longer meets −p(a), so B stays as it is. Two stars.
-/

namespace LateClash

inductive Term where
  | v : Nat → Term
  | a : Term
  | f : Term → Term
  deriving DecidableEq, Repr

open Term

def subst1 (i : Nat) (u : Term) : Term → Term
  | v j => if i = j then u else v j
  | a => a
  | f t => f (subst1 i u t)

abbrev Subst := List (Nat × Term)

def apply (σ : Subst) : Term → Term
  | v j => match σ.lookup j with | some u => u | none => v j
  | a => a
  | f t => f (apply σ t)

def occurs (i : Nat) : Term → Bool
  | v j => i == j
  | a => false
  | f t => occurs i t

/-- Bind `i` to `u`, keeping the substitution idempotent. -/
def bind (i : Nat) (u : Term) (σ : Subst) : Subst :=
  (i, u) :: σ.map (fun p => (p.1, subst1 i u p.2))

/-- First-order unification of a list of equations, with fuel. -/
def unify : Nat → List (Term × Term) → Subst → Option Subst
  | 0, _, _ => none
  | _ + 1, [], σ => some σ
  | n + 1, (s, t) :: rest, σ =>
    match apply σ s, apply σ t with
    | v i, v j => if i = j then unify n rest σ else unify n rest (bind i (v j) σ)
    | v i, u => if occurs i u then none else unify n rest (bind i u σ)
    | u, v i => if occurs i u then none else unify n rest (bind i u σ)
    | a, a => unify n rest σ
    | f x, f y => unify n ((x, y) :: rest) σ
    | _, _ => none

def solvable (eqs : List (Term × Term)) : Bool := (unify 20 eqs []).isSome

/-- Variables: Y is 0 (in A), X is 1 (in M). -/
def Y : Term := v 0
def X : Term := v 1

/-- The q-link: A's −q(Y) against M's +q(f X). -/
def linkQ : Term × Term := (Y, f X)
/-- The p-link: A's +p(Y) against B's −p(a). -/
def linkP : Term × Term := (Y, a)


/-- Rays: (positive?, name, term), variables already renamed apart by star. Names: 0 = q, 1 = p. -/
def rays : List (Bool × Nat × Term) :=
  [(false, 0, Y), (true, 1, Y),          -- A
   (true, 0, f X), (false, 0, a),        -- M
   (false, 1, a)]                        -- B

/-- Two rays can connect: same name, opposite signs, terms unify. -/
def canMeet (r s : Bool × Nat × Term) : Bool :=
  r.2.1 == s.2.1 && r.1 != s.1 && solvable [(r.2.2, s.2.2)]

/-- No competition: every ray has at most one possible partner. (A's two rays are in one
star; they have different names, so they cannot meet each other.) -/
theorem no_competition : rays.all (fun r => (rays.filter (canMeet r)).length ≤ 1) = true := by
  decide

/-- Each link is solvable alone, but not both together. -/
theorem late_clash :
    solvable [linkQ] = true ∧ solvable [linkP] = true ∧ solvable [linkQ, linkP] = false := by
  decide

/-- After the first stage (the q-link), A's +p ray carries f X, which no longer meets −p(a). -/
theorem second_link_gone :
    (match unify 20 [linkQ] [] with
     | some σ => solvable [(apply σ Y, a)]
     | none => true) = false := by
  decide

/-- Results counted as Eng counts them, for this case. All at once, the only finished
diagram uses both links, so there is a result exactly when both are solvable together. -/
def jointResults : Nat := if solvable [linkQ, linkP] then 1 else 0

/-- In stages: first M and A, where the q-link's diagram is finished and succeeds (one star);
then that star and B, which connect only if the p-link still meets (else two stars). -/
def stagedResults : Nat :=
  if solvable [linkQ] then
    (match unify 20 [linkQ] [] with
     | some σ => if solvable [(apply σ Y, a)] then 1 else 2
     | none => 0)
  else 0

/-- No competition, yet the order matters: all at once gives nothing, in stages two stars. -/
theorem order_matters : jointResults = 0 ∧ stagedResults = 2 := by
  decide

end LateClash
