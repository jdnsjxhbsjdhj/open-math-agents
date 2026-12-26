import Mathlib

/-!
# If second order arithmetic were inconsistent: where the inconsistency would be, and what would survive

Source: https://mathoverflow.net/questions/459155

The post asks for the consequences of an inconsistency of full second order arithmetic Z₂, assuming that first order
Peano arithmetic PA is consistent, and for opinions that are justified by actual mathematics.

Z₂ is given by the basic axioms of arithmetic, the induction axiom for sets, and comprehension for all formulas `φ` of the
two-sorted language of numbers and sets. Here `level n` consists of the formulas with at most `n` set quantifiers, so
comprehension for `level 0` gives the system ACA₀, and the union over all `n` gives Z₂.

A theory is called consistent here if it has a model, where the set variables range over some collection of sets
of numbers of the model. By the completeness theorem this agrees with the absence of a formal contradiction.

`T` is an arbitrary set of additional axioms. For `T = ∅` the second part of `main` is the scenario of the post. As the
last part shows, that scenario cannot be realized in the logic of Lean, which proves that Z₂ is consistent. For other
`T`, such as axioms that hold in some model of ACA₀ but in no model of Z₂, it does occur.
-/

namespace OMA.S_mo_459155

/-- Terms for numbers. -/
inductive Tm : Type
  | var (i : ℕ) : Tm
  | zero : Tm
  | succ (t : Tm) : Tm
  | add (t s : Tm) : Tm
  | mul (t s : Tm) : Tm

/-- Formulas of second order arithmetic, with variables `x i` for numbers and `X i` for sets. -/
inductive Fm : Type
  | eq (t s : Tm) : Fm
  | mem (t : Tm) (i : ℕ) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | all (i : ℕ) (φ : Fm) : Fm
  | allSet (i : ℕ) (φ : Fm) : Fm

namespace Fm

def imp (φ ψ : Fm) : Fm := neg (and φ (neg ψ))

/-- The number of set quantifiers. -/
def setQuantifiers : Fm → ℕ
  | eq _ _ => 0
  | mem _ _ => 0
  | neg φ => setQuantifiers φ
  | and φ ψ => setQuantifiers φ + setQuantifiers ψ
  | all _ φ => setQuantifiers φ
  | allSet _ φ => setQuantifiers φ + 1

/-- The formulas of first order arithmetic: no set variables at all. -/
def FirstOrder : Fm → Prop
  | eq _ _ => True
  | mem _ _ => False
  | neg φ => FirstOrder φ
  | and φ ψ => FirstOrder φ ∧ FirstOrder ψ
  | all _ φ => FirstOrder φ
  | allSet _ _ => False

end Fm

/-- A structure for the language of first order arithmetic. -/
structure Arith where
  C : Type
  zero : C
  succ : C → C
  add : C → C → C
  mul : C → C → C

/-- The value of a term. -/
def Tm.val (M : Arith) (v : ℕ → M.C) : Tm → M.C
  | var i => v i
  | zero => M.zero
  | succ t => M.succ (t.val M v)
  | add t s => M.add (t.val M v) (s.val M v)
  | mul t s => M.mul (t.val M v) (s.val M v)

/-- Truth of a formula in `M`, where set quantifiers range over the collection `𝒮`. -/
def Sat (M : Arith) (𝒮 : Set (Set M.C)) : Fm → (ℕ → M.C) → (ℕ → Set M.C) → Prop
  | .eq t s, v, _ => t.val M v = s.val M v
  | .mem t i, v, E => t.val M v ∈ E i
  | .neg φ, v, E => ¬ Sat M 𝒮 φ v E
  | .and φ ψ, v, E => Sat M 𝒮 φ v E ∧ Sat M 𝒮 ψ v E
  | .all i φ, v, E => ∀ a, Sat M 𝒮 φ (Function.update v i a) E
  | .allSet i φ, v, E => ∀ A ∈ 𝒮, Sat M 𝒮 φ v (Function.update E i A)

section Axioms
open Fm Tm

/-- The basic axioms on zero, successor, sum and product. -/
def basic : Set Fm :=
  {neg (eq (succ (var 0)) zero),
   imp (eq (succ (var 0)) (succ (var 1))) (eq (var 0) (var 1)),
   eq (add (var 0) zero) (var 0),
   eq (add (var 0) (succ (var 1))) (succ (add (var 0) (var 1))),
   eq (mul (var 0) zero) zero,
   eq (mul (var 0) (succ (var 1))) (add (mul (var 0) (var 1)) (var 0))}

/-- The induction axiom: a set that contains zero and is closed under successors contains all numbers. -/
def induction : Fm :=
  imp (and (mem zero 0) (all 0 (imp (mem (var 0) 0) (mem (succ (var 0)) 0)))) (all 0 (mem (var 0) 0))

end Axioms

/-- `(M, 𝒮)` is a model of the basic axioms, induction, the axioms `T`, and comprehension for the formulas in `Φ`. -/
structure IsModel (T Φ : Set Fm) (M : Arith) (𝒮 : Set (Set M.C)) : Prop where
  nonempty : 𝒮.Nonempty
  ax : ∀ φ ∈ basic ∪ {induction} ∪ T, ∀ v E, (∀ n, E n ∈ 𝒮) → Sat M 𝒮 φ v E
  comprehension : ∀ φ ∈ Φ, ∀ i v E, (∀ n, E n ∈ 𝒮) → {a | Sat M 𝒮 φ (Function.update v i a) E} ∈ 𝒮

/-- Second order arithmetic with additional axioms `T` and with comprehension only for the formulas in `Φ` is
consistent. -/
def Consistent (T Φ : Set Fm) : Prop := ∃ M 𝒮, IsModel T Φ M 𝒮

/-- The formulas with at most `n` set quantifiers. -/
def level (n : ℕ) : Set Fm := {φ | φ.setQuantifiers ≤ n}

/-- `X` is definable in `M` by a formula of first order arithmetic with parameters. -/
def Definable (M : Arith) (X : Set M.C) : Prop :=
  ∃ φ : Fm, φ.FirstOrder ∧ ∃ i v, X = {a | Sat M ∅ φ (Function.update v i a) fun _ => ∅}

/-- `M` is a model of first order Peano arithmetic. -/
def IsPA (M : Arith) : Prop :=
  (∀ φ ∈ basic, ∀ v, Sat M ∅ φ v fun _ => ∅) ∧
  ∀ X, Definable M X → M.zero ∈ X → (∀ a ∈ X, M.succ a ∈ X) → ∀ a, a ∈ X

theorem main :
    -- 1. an inconsistency would only involve finitely many instances of comprehension
    (∀ T Φ : Set Fm, Consistent T Φ ↔ ∀ F : Finset Fm, (F : Set Fm) ⊆ Φ → Consistent T F) ∧
    -- 2. if ACA₀ is consistent and Z₂ is not, then there is a last consistent level `n`, and at this level one can prove
    -- that one of finitely many given formulas with `n + 1` set quantifiers defines a collection of numbers
    -- that is not a set
    (∀ T : Set Fm, Consistent T (level 0) → ¬ Consistent T Set.univ → ∃ n : ℕ,
      (∀ m, Consistent T (level m) ↔ m ≤ n) ∧
      ∃ F : Finset Fm, (∀ φ ∈ F, φ.setQuantifiers = n + 1) ∧
        ∀ M 𝒮, IsModel T (level n) M 𝒮 →
          ∃ φ ∈ F, ∃ i v E, (∀ m, E m ∈ 𝒮) ∧ {a | Sat M 𝒮 φ (Function.update v i a) E} ∉ 𝒮) ∧
    -- 3. ACA₀ is safe if PA is: each model of PA with its definable sets is a model of ACA₀
    (∀ M, IsPA M → IsModel ∅ (level 0) M {X | Definable M X}) ∧
    -- 4. so ACA₀ proves the same first order statements as PA, and all of these would survive
    (∀ φ : Fm, φ.FirstOrder →
      ((∀ M 𝒮, IsModel ∅ (level 0) M 𝒮 → ∀ v E, Sat M 𝒮 φ v E) ↔
        ∀ M, IsPA M → ∀ v, Sat M ∅ φ v fun _ => ∅)) ∧
    -- 5. for the logic of Lean the scenario is excluded: Z₂ has a model
    Consistent ∅ Set.univ := by
  sorry

end OMA.S_mo_459155
