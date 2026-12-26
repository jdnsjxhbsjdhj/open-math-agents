import Mathlib

/-!
# Proof theoretic ordinals never exceed the Church-Kleene ordinal

Source: https://mathoverflow.net/questions/370193
Credit: @Kay0k1

The post asks, for theories in transfinite hierarchies such as Pi^alpha_1-CA_0: whether going beyond
omega_1^CK in the indices produces non recursive proof theoretic ordinals, and whether for any ordinal
gamma some alpha gives a theory whose proof theoretic ordinal is higher than gamma.

The proof theoretic ordinal of a theory T is the supremum of the order types of the computable
well-orders that T proves to be well-ordered.  The only features of T used here are its set of theorems
and the computable map wo sending a program c to the sentence saying that the relation computed by c is
a well-order.  So the results apply to every comprehension scheme, of any order and any complexity.

1. omega_1^CK is countable, and the computable order types are exactly the ordinals below it.
2. For every theory T, recursive or not, the proof theoretic ordinal is at most omega_1^CK; hence for
   gamma at least omega_1^CK no theory whatsoever, in particular no Pi^alpha_1-CA_0, exceeds gamma.
3. If the theorems of T are recursively enumerable and the sentences wo c proved by T are true, the
   ordinal is strictly below omega_1^CK.  So non recursive ordinals do not arise from such theories.
4. The value omega_1^CK is reached by the set of all true sentences wo c, which is therefore not
   recursively enumerable, and every gamma below omega_1^CK is exceeded by a recursively enumerable
   sound set of sentences.
Scope: the exact ordinals of the theories Pi^alpha_1-CA_0, and whether these particular theories are
cofinal below omega_1^CK for recursive alpha, are not treated.
-/

namespace OMA.S_mo_370193

open Nat.Partrec (Code)

/-- The relation R, a reflexive order on its field, the set of x with R x x, is a well-order of
type o: the function f enumerates the ordinals below o along R. -/
def HasType (R : ℕ → ℕ → Bool) (o : Ordinal.{0}) : Prop :=
  ∃ f : ℕ → Ordinal.{0},
    (∀ x y, R x x = true → R y y = true → (R x y = true ↔ f x ≤ f y)) ∧
    (∀ x y, R x x = true → R y y = true → f x = f y → x = y) ∧
    ∀ a, a < o ↔ ∃ x, R x x = true ∧ f x = a

/-- The program c computes the characteristic function of a well-order of type o. -/
def Codes (c : Code) (o : Ordinal.{0}) : Prop :=
  ∃ R : ℕ → ℕ → Bool, (∀ x y, c.eval (Nat.pair x y) = Part.some (R x y).toNat) ∧ HasType R o

/-- The Church-Kleene ordinal: the supremum of the computable order types. -/
noncomputable def omegaCK : Ordinal.{0} := sSup {o | ∃ c, Codes c o}

/-- The proof theoretic ordinal of the set of theorems T. -/
noncomputable def proofOrdinal {S : Type} (wo : Code → S) (T : S → Prop) : Ordinal.{0} :=
  sSup {o | ∃ c, T (wo c) ∧ Codes c o}

/-- The well-ordering sentences proved by T are true. -/
def Sound {S : Type} (wo : Code → S) (T : S → Prop) : Prop := ∀ c, T (wo c) → ∃ o, Codes c o

theorem main :
    (omegaCK < Ordinal.omega 1 ∧ ∀ o, o < omegaCK ↔ ∃ c, Codes c o) ∧
    ∀ (S : Type) [Primcodable S] (wo : Code → S), Computable wo → Function.Injective wo →
      (∀ T : S → Prop, proofOrdinal wo T ≤ omegaCK) ∧
      (∀ gamma, omegaCK ≤ gamma → ¬ ∃ T : S → Prop, gamma < proofOrdinal wo T) ∧
      (∀ T : S → Prop, REPred T → Sound wo T → proofOrdinal wo T < omegaCK) ∧
      (∀ T : S → Prop, (∀ s, T s ↔ ∃ c, s = wo c ∧ ∃ o, Codes c o) →
        proofOrdinal wo T = omegaCK ∧ ¬ REPred T) ∧
      (∀ gamma < omegaCK, ∃ T : S → Prop, REPred T ∧ Sound wo T ∧ gamma < proofOrdinal wo T) := by
  sorry

end OMA.S_mo_370193
