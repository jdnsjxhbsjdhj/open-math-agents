import Mathlib

/-!
# Which choice schemes hold in every model of second-order arithmetic

Source: https://mathoverflow.net/questions/443990

The question asks which forms of the axiom of choice are provable in second-order arithmetic Z_2 and which are not. By the
completeness theorem, provable in Z_2 means true in all its models (M, S), where M is the number part and S is a family of
subsets of M over which the set variables range. The formulas of second-order arithmetic are defined below, with satisfaction
in (M, S). A model of Z_2 is a discretely ordered commutative semiring M, with a family S satisfying the induction axiom and
the comprehension scheme for all formulas with parameters.

`main` states: (1) the standard structure, ℕ with all its subsets, is a model; and in every model of Z_2 (2) the choice
scheme for numbers holds for every formula; (3) the choice scheme for sets, from ∀ n ∃ X φ(n, X) to ∃ Y ∀ n φ(n, (Y)_n), is
equivalent to the collection scheme, whose conclusion is only ∃ Y ∀ n ∃ k φ(n, (Y)_k); (4) the choice scheme for sets holds
if some formula with parameters defines a relation on S for which each nonempty definable class of sets has a unique least
element.
-/

namespace OMA.S_mo_443990

/-- Number terms; number variables are indexed by `ℕ`. -/
inductive Tm : Type
  | var (i : ℕ)
  | zero
  | one
  | add (s t : Tm)
  | mul (s t : Tm)

/-- Formulas of second-order arithmetic. Number variables and set variables are indexed separately by `ℕ`. -/
inductive Fm : Type
  | eq (s t : Tm)
  | lt (s t : Tm)
  | mem (t : Tm) (X : ℕ)
  | not (φ : Fm)
  | and (φ ψ : Fm)
  | imp (φ ψ : Fm)
  | allN (i : ℕ) (φ : Fm)
  | exN (i : ℕ) (φ : Fm)
  | allS (i : ℕ) (φ : Fm)
  | exS (i : ℕ) (φ : Fm)

variable {M : Type} [CommSemiring M] [LinearOrder M]

/-- The value of a term under the assignment `e` of the number variables. -/
def Tm.val (e : ℕ → M) : Tm → M
  | var i => e i
  | zero => 0
  | one => 1
  | add s t => s.val e + t.val e
  | mul s t => s.val e * t.val e

/-- Satisfaction in `(M, S)` under assignments `e` of the number variables and `s` of the set variables. -/
def Sat (S : Set (Set M)) : Fm → (ℕ → M) → (ℕ → Set M) → Prop
  | .eq a b, e, _ => a.val e = b.val e
  | .lt a b, e, _ => a.val e < b.val e
  | .mem a X, e, s => a.val e ∈ s X
  | .not φ, e, s => ¬ Sat S φ e s
  | .and φ ψ, e, s => Sat S φ e s ∧ Sat S ψ e s
  | .imp φ ψ, e, s => Sat S φ e s → Sat S ψ e s
  | .allN i φ, e, s => ∀ a : M, Sat S φ (Function.update e i a) s
  | .exN i φ, e, s => ∃ a : M, Sat S φ (Function.update e i a) s
  | .allS i φ, e, s => ∀ X ∈ S, Sat S φ e (Function.update s i X)
  | .exS i φ, e, s => ∃ X ∈ S, Sat S φ e (Function.update s i X)

/-- `(M, S)` is a model of `Z_2`: `M` is discretely ordered with least element `0`, and the induction axiom and the
comprehension scheme for all formulas with parameters hold. -/
def IsModel (S : Set (Set M)) : Prop :=
  (∀ a : M, 0 ≤ a) ∧ (∀ a b : M, a < b → a + 1 ≤ b) ∧
  (∀ X ∈ S, 0 ∈ X → (∀ n ∈ X, n + 1 ∈ X) → ∀ n, n ∈ X) ∧
  ∀ (φ : Fm) (e : ℕ → M) (s : ℕ → Set M), (∀ i, s i ∈ S) → {a | Sat S φ (Function.update e 0 a) s} ∈ S

/-- The usual code of a pair of numbers. -/
def pair (a b : M) : M := (a + b) * (a + b) + a

/-- The section `(Y)_n` of a set, i.e. the `n`-th member of the sequence of sets coded by `Y`. -/
def sec (Y : Set M) (n : M) : Set M := {x | pair n x ∈ Y}

/-- Choice for numbers: if `∀ n ∃ m φ(n, m)` then there is a function `F` in `S` with `φ(n, F(n))` for all `n`. -/
def NumberChoice (S : Set (Set M)) : Prop :=
  ∀ (φ : Fm) (e : ℕ → M) (s : ℕ → Set M), (∀ i, s i ∈ S) →
    (∀ n, ∃ m, Sat S φ (Function.update (Function.update e 0 n) 1 m) s) →
    ∃ F ∈ S, (∀ n, ∃! m, pair n m ∈ F) ∧
      ∀ n m, pair n m ∈ F → Sat S φ (Function.update (Function.update e 0 n) 1 m) s

/-- Choice for sets: if `∀ n ∃ X φ(n, X)` then there is `Y` in `S` with `φ(n, (Y)_n)` for all `n`. -/
def SetChoice (S : Set (Set M)) : Prop :=
  ∀ (φ : Fm) (e : ℕ → M) (s : ℕ → Set M), (∀ i, s i ∈ S) →
    (∀ n, ∃ X ∈ S, Sat S φ (Function.update e 0 n) (Function.update s 0 X)) →
    ∃ Y ∈ S, ∀ n, Sat S φ (Function.update e 0 n) (Function.update s 0 (sec Y n))

/-- Collection for sets: if `∀ n ∃ X φ(n, X)` then there is `Y` in `S` with `∀ n ∃ k φ(n, (Y)_k)`. -/
def SetCollection (S : Set (Set M)) : Prop :=
  ∀ (φ : Fm) (e : ℕ → M) (s : ℕ → Set M), (∀ i, s i ∈ S) →
    (∀ n, ∃ X ∈ S, Sat S φ (Function.update e 0 n) (Function.update s 0 X)) →
    ∃ Y ∈ S, ∀ n, ∃ k, Sat S φ (Function.update e 0 n) (Function.update s 0 (sec Y k))

/-- Some formula `ω(X, X')` with parameters defines a relation on `S` for which every nonempty class of sets defined by a
formula with parameters has a unique least element. -/
def DefinablyWellOrdered (S : Set (Set M)) : Prop :=
  ∃ (ω : Fm) (e₀ : ℕ → M) (s₀ : ℕ → Set M), (∀ i, s₀ i ∈ S) ∧
    ∀ (φ : Fm) (e : ℕ → M) (s : ℕ → Set M), (∀ i, s i ∈ S) →
      (∃ X ∈ S, Sat S φ e (Function.update s 0 X)) →
      ∃! X, X ∈ S ∧ Sat S φ e (Function.update s 0 X) ∧
        ∀ X' ∈ S, Sat S φ e (Function.update s 0 X') →
          Sat S ω e₀ (Function.update (Function.update s₀ 0 X) 1 X')

theorem main :
    IsModel (Set.univ : Set (Set ℕ)) ∧
    ∀ (M : Type) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] (S : Set (Set M)), IsModel S →
      NumberChoice S ∧ (SetChoice S ↔ SetCollection S) ∧ (DefinablyWellOrdered S → SetChoice S) := by
  sorry

end OMA.S_mo_443990
