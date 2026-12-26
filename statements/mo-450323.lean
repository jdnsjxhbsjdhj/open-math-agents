import Mathlib

/-!
# In a dependent type theory the well-formed types need not be a decidable set of expressions

Source: https://mathoverflow.net/questions/450323
Credit: @Kay0k1

The post asks what makes it difficult to give a precise definition of dependent type theories.  For first-order logic one
first defines the terms and formulas by a grammar, and then the provable formulas.  In a dependent type theory the types
contain terms, a term may be used at each type that is definitionally equal to its own type, and definitional equality is
itself a derivable judgement.  So the expressions that make sense cannot be separated from the derivations.

This file proves a precise form of this difficulty for a small theory.  It has the type N of natural numbers, identity types
Id A a b, contexts, zero, successor, reflexivity, and for each partial recursive program c a function symbol run c from N
to N with the equations of a general recursion: run c k is equal to run c (k + 1), and to 0 if the program c stops on the
input 0 with the bound k.  Each instance of a rule can be checked by a simple computation.  The parameter ext says if the rule of equality
reflection is present (extensional type theory) or not.

main says, for both versions:
1. the reflexivity term of 0 has the type Id N (run c 0) 0 if and only if the program c stops;
2. so it is undecidable if a given closed term has a given type;
3. it is also undecidable if a given closed expression is a type;
4. the theory is consistent: Id N 0 1 has no closed term.
-/

namespace OMA.S_mo_450323

open Nat.Partrec (Code)

/-- Raw terms.  Variables are de Bruijn indices. -/
inductive Tm : Type
  | var (i : ℕ) : Tm
  | zero : Tm
  | succ (a : Tm) : Tm
  | run (c : Code) (a : Tm) : Tm
  | refl (a : Tm) : Tm

/-- Raw types. -/
inductive Ty : Type
  | N : Ty
  | Id (A : Ty) (a b : Tm) : Ty

/-- The numeral of k. -/
def num : ℕ → Tm
  | 0 => .zero
  | k + 1 => .succ (num k)

/-- Shift of the variables of a term by n. -/
def Tm.lift (n : ℕ) : Tm → Tm
  | .var i => .var (i + n)
  | .zero => .zero
  | .succ a => .succ (a.lift n)
  | .run c a => .run c (a.lift n)
  | .refl a => .refl (a.lift n)

/-- Shift of the variables of a type by n. -/
def Ty.lift (n : ℕ) : Ty → Ty
  | .N => .N
  | .Id A a b => .Id (A.lift n) (a.lift n) (b.lift n)

/-- The five judgements.  A context is a list of types, with the type of the last variable first. -/
inductive Judgement : Type
  | ctx (Γ : List Ty) : Judgement
  | ty (Γ : List Ty) (A : Ty) : Judgement
  | tm (Γ : List Ty) (a : Tm) (A : Ty) : Judgement
  | tyEq (Γ : List Ty) (A B : Ty) : Judgement
  | tmEq (Γ : List Ty) (a b : Tm) (A : Ty) : Judgement

open Judgement

/-- The derivable judgements. -/
inductive Der (ext : Bool) : Judgement → Prop
  | nil : Der ext (ctx [])
  | cons {Γ A} : Der ext (ctx Γ) → Der ext (ty Γ A) → Der ext (ctx (A :: Γ))
  | nat {Γ} : Der ext (ctx Γ) → Der ext (ty Γ .N)
  | id {Γ A a b} : Der ext (ty Γ A) → Der ext (tm Γ a A) → Der ext (tm Γ b A) → Der ext (ty Γ (.Id A a b))
  | var {Γ A i} : Der ext (ctx Γ) → Γ[i]? = some A → Der ext (tm Γ (.var i) (A.lift (i + 1)))
  | zero {Γ} : Der ext (ctx Γ) → Der ext (tm Γ .zero .N)
  | succ {Γ a} : Der ext (tm Γ a .N) → Der ext (tm Γ (.succ a) .N)
  | run {Γ a} (c : Code) : Der ext (tm Γ a .N) → Der ext (tm Γ (.run c a) .N)
  | refl {Γ a A} : Der ext (tm Γ a A) → Der ext (tm Γ (.refl a) (.Id A a a))
  | conv {Γ a A B} : Der ext (tm Γ a A) → Der ext (tyEq Γ A B) → Der ext (tm Γ a B)
  | tyRefl {Γ A} : Der ext (ty Γ A) → Der ext (tyEq Γ A A)
  | tySymm {Γ A B} : Der ext (tyEq Γ A B) → Der ext (tyEq Γ B A)
  | tyTrans {Γ A B C} : Der ext (tyEq Γ A B) → Der ext (tyEq Γ B C) → Der ext (tyEq Γ A C)
  | idCongr {Γ A A' a a' b b'} : Der ext (tyEq Γ A A') → Der ext (tmEq Γ a a' A) → Der ext (tmEq Γ b b' A) →
      Der ext (tyEq Γ (.Id A a b) (.Id A' a' b'))
  | tmRefl {Γ a A} : Der ext (tm Γ a A) → Der ext (tmEq Γ a a A)
  | tmSymm {Γ a b A} : Der ext (tmEq Γ a b A) → Der ext (tmEq Γ b a A)
  | tmTrans {Γ a b c A} : Der ext (tmEq Γ a b A) → Der ext (tmEq Γ b c A) → Der ext (tmEq Γ a c A)
  | eqConv {Γ a b A B} : Der ext (tmEq Γ a b A) → Der ext (tyEq Γ A B) → Der ext (tmEq Γ a b B)
  | succCongr {Γ a b} : Der ext (tmEq Γ a b .N) → Der ext (tmEq Γ (.succ a) (.succ b) .N)
  | runCongr {Γ a b} (c : Code) : Der ext (tmEq Γ a b .N) → Der ext (tmEq Γ (.run c a) (.run c b) .N)
  | reflCongr {Γ a b A} : Der ext (tmEq Γ a b A) → Der ext (tmEq Γ (.refl a) (.refl b) (.Id A a a))
  | runStep {Γ a} (c : Code) : Der ext (tm Γ a .N) → Der ext (tmEq Γ (.run c a) (.run c (.succ a)) .N)
  | runStop {Γ} (c : Code) (k : ℕ) : Der ext (ctx Γ) → (Code.evaln k c 0).isSome = true →
      Der ext (tmEq Γ (.run c (num k)) .zero .N)
  | reflection {Γ p a b A} : ext = true → Der ext (tm Γ p (.Id A a b)) → Der ext (tmEq Γ a b A)

theorem main : ∀ ext : Bool,
    (∀ c : Code, Der ext (tm [] (.refl .zero) (.Id .N (.run c .zero) .zero)) ↔ (c.eval 0).Dom) ∧
    (¬ ComputablePred fun c : Code => Der ext (tm [] (.refl .zero) (.Id .N (.run c .zero) .zero))) ∧
    (¬ ComputablePred fun c : Code =>
      Der ext (ty [] (.Id (.Id .N (.run c .zero) .zero) (.refl .zero) (.refl .zero)))) ∧
    (∀ t : Tm, ¬ Der ext (tm [] t (.Id .N .zero (.succ .zero)))) := by
  sorry

end OMA.S_mo_450323
