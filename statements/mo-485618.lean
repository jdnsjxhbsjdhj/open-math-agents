import Mathlib

/-!
# Arithmetic consequences of a strong theory: a decidable axiomatization, and true sentences that stay open

Source: https://mathoverflow.net/questions/485618
Credit: @Kay0k1

The post asks two questions about second-order arithmetic Z_2.  Question 1: is there an interesting true first-order
arithmetic statement that Z_2 does not prove, and which theory proves it?  Question 2: is Z_2 a conservative extension of
a natural theory T_0 in the language of first-order arithmetic?

The words interesting and natural are informal.  The theorem gives the facts behind the questions, for every set T of
arithmetic sentences that is closed under logical consequence and recursively enumerable.  The set of arithmetic sentences
provable in Z_2 is an example, and so are those of ZFC and of ZFC with large cardinals.
* There is a theory T_0 in the language of arithmetic with a decidable set of axioms whose consequences are exactly the
  sentences in T.  (This is Craig's theorem.)  So Z_2 is conservative over such a T_0, for all arithmetic sentences.
* If all sentences in T are true in the natural numbers, then some true sentence is not in T.  So no effective true theory
  settles all arithmetic sentences.

Decidable and recursively enumerable refer to an explicit numbering of the sentences, which is injective.
-/

namespace OMA.S_mo_485618

open FirstOrder FirstOrder.Language

/-- The function symbols of arithmetic. -/
inductive ArithFn : ℕ → Type
  | zero : ArithFn 0
  | one : ArithFn 0
  | add : ArithFn 2
  | mul : ArithFn 2

/-- The language of first-order arithmetic. -/
def Arith : FirstOrder.Language := ⟨ArithFn, fun _ => Empty⟩

/-- The standard model. -/
instance : Arith.Structure ℕ where
  funMap := fun f => match f with
    | ArithFn.zero => fun _ => 0
    | ArithFn.one => fun _ => 1
    | ArithFn.add => fun v => v 0 + v 1
    | ArithFn.mul => fun v => v 0 * v 1
  RelMap := fun r => r.elim

/-- Numbers of the function symbols. -/
def symbol : ∀ {l : ℕ}, ArithFn l → ℕ
  | _, ArithFn.zero => 1
  | _, ArithFn.one => 2
  | _, ArithFn.add => 3
  | _, ArithFn.mul => 4

/-- Numbers of the terms. -/
def codeTerm {n : ℕ} : Arith.Term (Empty ⊕ Fin n) → ℕ
  | Term.var (Sum.inl e) => e.elim
  | Term.var (Sum.inr i) => Nat.pair 0 i
  | Term.func f ts => Nat.pair (symbol f) (Encodable.encode (List.ofFn fun i => codeTerm (ts i)))

/-- Numbers of the formulas. -/
def code : ∀ {n : ℕ}, Arith.BoundedFormula Empty n → ℕ
  | _, BoundedFormula.falsum => Nat.pair 0 0
  | _, BoundedFormula.equal t s => Nat.pair 1 (Nat.pair (codeTerm t) (codeTerm s))
  | _, BoundedFormula.rel r _ => Empty.elim r
  | _, BoundedFormula.imp φ ψ => Nat.pair 2 (Nat.pair (code φ) (code ψ))
  | _, BoundedFormula.all φ => Nat.pair 3 (code φ)

/-- The set of numbers of the sentences in `T` is recursively enumerable. -/
def Enumerable (T : Arith.Theory) : Prop := REPred fun c : ℕ => ∃ φ ∈ T, code φ = c

/-- The set of numbers of the sentences in `T` is decidable. -/
def DecidableAxioms (T : Arith.Theory) : Prop := ComputablePred fun c : ℕ => ∃ φ ∈ T, code φ = c

theorem main :
    (Function.Injective fun φ : Arith.Sentence => code φ) ∧
    ∀ T : Arith.Theory, (∀ φ : Arith.Sentence, T ⊨ᵇ φ → φ ∈ T) → Enumerable T →
      (∃ T₀ : Arith.Theory, DecidableAxioms T₀ ∧ ∀ φ : Arith.Sentence, φ ∈ T ↔ T₀ ⊨ᵇ φ) ∧
      ((∀ φ ∈ T, ℕ ⊨ φ) → ∃ φ : Arith.Sentence, ℕ ⊨ φ ∧ φ ∉ T ∧ φ.not ∉ T) := by
  sorry

end OMA.S_mo_485618
