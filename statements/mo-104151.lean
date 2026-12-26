import Mathlib

/-!
# The theory of finite dimensional modules over the free algebra on two generators, and finite monoids

Source: https://mathoverflow.net/questions/104151
Credit: @Kay0k1

The post asks for a source of the proof that the first order theory of finite dimensional modules over the free algebra on two
generators is undecidable.  The usual argument with finitely presented groups works for the theory of all modules only.  The post says
that for finite dimensional modules one should use the uniform word problem of FINITE groups or semigroups and Malcev's theorem.
main carries out this reduction, for each field K.

An instance of the problem is a finite list of equations between words, and one more equation.
* It holds in finite monoids if in each finite monoid the last equation follows from the list, for all values of the letters.
* For an instance with two letters, the sentence horn q is a first order sentence in the language with two unary functions.  It
  says of a module: if for each equation u = v of the list all elements m satisfy u m = v m, then the last equation has this property.
1. There is a computable function f such that q holds in finite monoids if and only if the sentence horn (f q) is true in all finite
   dimensional modules over the free algebra on two generators.
2. So if the problem for finite monoids is undecidable, there is no algorithm which decides which of the sentences horn q are true in all
   finite dimensional modules.
-/

namespace OMA.S_mo_104151

open FirstOrder

/-- A list of equations between words, and one more equation. -/
abbrev Instance (α : Type) : Type := List (List α × List α) × (List α × List α)

/-- In each finite monoid the last equation follows from the equations of the list. -/
def HoldsInFiniteMonoids (q : Instance ℕ) : Prop :=
  ∀ (S : Type) [Monoid S] [Finite S] (a : ℕ → S),
    (∀ e ∈ q.1, (e.1.map a).prod = (e.2.map a).prod) → (q.2.1.map a).prod = (q.2.2.map a).prod

/-- The function symbols: two unary functions. -/
inductive Op : ℕ → Type
  | gen (b : Bool) : Op 1

/-- The language with two unary functions. -/
def opLang : Language := ⟨Op, fun _ => Empty⟩

/-- The term u(x), for a word u in the two functions. -/
def wordTerm : List Bool → opLang.Term (Empty ⊕ Fin 1)
  | [] => Language.Term.var (Sum.inr 0)
  | b :: w => Language.Term.func (Op.gen b : opLang.Functions 1) fun _ => wordTerm w

/-- The sentence: for all x, u(x) = v(x). -/
def identity (e : List Bool × List Bool) : opLang.Sentence :=
  Language.BoundedFormula.all ((wordTerm e.1).bdEqual (wordTerm e.2))

/-- The sentence: if all identities of the list are true, then the last one is true. -/
def horn (q : Instance Bool) : opLang.Sentence :=
  ((q.1.map identity).foldr (· ⊓ ·) ⊤).imp (identity q.2)

/-- A module over the free algebra on two generators as a structure: the two functions are the actions of the generators. -/
def moduleStructure (K V : Type) [Field K] [AddCommGroup V] [Module (FreeAlgebra K Bool) V] : opLang.Structure V where
  funMap := fun f xs => match f, xs with
    | Op.gen b, xs => FreeAlgebra.ι K b • xs 0
  RelMap := fun r _ => r.elim

/-- The sentence φ is true in all finite dimensional modules over the free algebra on two generators. -/
def TrueInFdModules (K : Type) [Field K] (φ : opLang.Sentence) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] [Module (FreeAlgebra K Bool) V] [IsScalarTower K (FreeAlgebra K Bool) V]
    [FiniteDimensional K V], @Language.Sentence.Realize opLang V (moduleStructure K V) φ

theorem main :
    ∀ (K : Type) [Field K],
      (∃ f : Instance ℕ → Instance Bool, Computable f ∧ ∀ q, HoldsInFiniteMonoids q ↔ TrueInFdModules K (horn (f q))) ∧
      (¬ ComputablePred HoldsInFiniteMonoids → ¬ ComputablePred fun q : Instance Bool => TrueInFdModules K (horn q)) := by
  sorry

end OMA.S_mo_104151
