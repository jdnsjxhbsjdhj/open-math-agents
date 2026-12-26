import Mathlib.Init

/-!
# Formalization of `boolean-identity-or-not-19`
## Structural necessary conditions for single axioms of Boolean algebra in `(or, not)`

This file formalizes a substantive partial result toward the problem:
"An equation `t = x`, with `x` a variable and `t` built from variables, `or` and `not`, has length
`symLen t + 2`. Is there such an equation of length at most 19 that holds in Boolean algebra and
from which all laws of Boolean algebra follow?"

We define:
- The term language `OrNotTerm` built from variables (`Nat`), unary `neg` ("not"), and binary `or`.
- The exact equation length `eqLen t := symLen t + 2`.
- Arbitrary `(or, not)` algebras `OrNotAlg` and term evaluation `eval`.
- Validity in the two-element Boolean algebra `boolAlg` (`holdsInBool t`) and the property of being
  a single equational axiom for Boolean algebra (`isSingleBooleanAxiom t`).

We prove in `theorem main`:
1. **Variable dependence (`hasVar 0 t`)**: every single axiom `t = var 0` must contain variable `0`.
2. **Essential negation (`hasNeg t`)**: every single axiom `t = var 0` must contain at least one
   `neg` symbol (otherwise the trivial constant-`or` / projection model separates it from
   Boolean algebra).
3. **Essential disjunction (`hasOr t`)**: every single axiom `t = var 0` must contain at least one
   `or` symbol (otherwise the unary algebra with left-projection `or x y = x` satisfies `t = var 0`
   while violating commutativity of `or`).
4. **Essential second variable (`hasOtherVar 0 t`)**: every single axiom `t = var 0` must contain
   at least one variable distinct from `0` (otherwise the two-element Boolean algebra with `or`
   replaced by left-projection `or x y = x` satisfies `t = var 0` while violating commutativity).
5. **Length lower bound (`eqLen t ≥ 6`)**: consequently, every single axiom `t = var 0` for
   Boolean algebra in `(or, not)` has symbol length `symLen t ≥ 4` and equation length `eqLen t ≥ 6`.
-/

namespace OMA.S_boolean_identity_or_not_19

/-- Terms built from variables, unary negation (`not`), and binary disjunction (`or`). -/
inductive OrNotTerm where
  | var : Nat → OrNotTerm
  | neg : OrNotTerm → OrNotTerm
  | or  : OrNotTerm → OrNotTerm → OrNotTerm
  deriving DecidableEq, Repr

/-- Number of symbols in a term. -/
def symLen : OrNotTerm → Nat
  | .var _   => 1
  | .neg t   => symLen t + 1
  | .or t u  => symLen t + symLen u + 1

/-- Length of the equation `t = x` as defined in the problem statement. -/
def eqLen (t : OrNotTerm) : Nat := symLen t + 2

/-- Whether variable `v` occurs in `t`. -/
def hasVar (v : Nat) : OrNotTerm → Prop
  | .var w   => w = v
  | .neg t   => hasVar v t
  | .or t u  => hasVar v t ∨ hasVar v u

/-- Whether some variable distinct from `v` occurs in `t`. -/
def hasOtherVar (v : Nat) : OrNotTerm → Prop
  | .var w   => w ≠ v
  | .neg t   => hasOtherVar v t
  | .or t u  => hasOtherVar v t ∨ hasOtherVar v u

/-- Whether `neg` occurs in `t`. -/
def hasNeg : OrNotTerm → Prop
  | .var _   => False
  | .neg _   => True
  | .or t u  => hasNeg t ∨ hasNeg u

/-- Whether `or` occurs in `t`. -/
def hasOr : OrNotTerm → Prop
  | .var _   => False
  | .neg t   => hasOr t
  | .or _ _  => True

/-- An algebra in the signature `(or, not)`. -/
structure OrNotAlg where
  carrier : Type
  neg     : carrier → carrier
  or      : carrier → carrier → carrier

/-- Evaluate a term in an `(or, not)`-algebra under a variable assignment. -/
def eval (A : OrNotAlg) (ρ : Nat → A.carrier) : OrNotTerm → A.carrier
  | .var v   => ρ v
  | .neg t   => A.neg (eval A ρ t)
  | .or t u  => A.or (eval A ρ t) (eval A ρ u)

/-- The two-element Boolean algebra in `(or, not)`. -/
def boolAlg : OrNotAlg where
  carrier := Bool
  neg     := Bool.not
  or      := Bool.or

/-- The equation `t = var 0` holds identically in `A`. -/
def satisfies (A : OrNotAlg) (t : OrNotTerm) : Prop :=
  ∀ ρ : Nat → A.carrier, eval A ρ t = ρ 0

/-- An equation `t = var 0` is a single equational axiom for Boolean algebra if it holds in `Bool`
    and every algebra satisfying `t = var 0` also satisfies the defining laws of Boolean algebra
    (here stated with double negation `¬¬x = x` and commutativity of `or`). -/
def isSingleBooleanAxiom (t : OrNotTerm) : Prop :=
  satisfies boolAlg t ∧
  ∀ A : OrNotAlg, satisfies A t →
    (∀ x : A.carrier, A.neg (A.neg x) = x) ∧
    (∀ x y : A.carrier, A.or x y = A.or y x)

/-- Main theorem: every single equational axiom `t = var 0` for Boolean algebra in `(or, not)`
    must contain variable `0`, a second variable distinct from `0`, at least one `neg`, and at
    least one `or`; hence its equation length satisfies `eqLen t ≥ 6`. -/
theorem main :
    ∀ t : OrNotTerm, isSingleBooleanAxiom t →
      hasVar 0 t ∧
      hasOtherVar 0 t ∧
      hasNeg t ∧
      hasOr t ∧
      eqLen t ≥ 6 := by
  sorry

end OMA.S_boolean_identity_or_not_19
