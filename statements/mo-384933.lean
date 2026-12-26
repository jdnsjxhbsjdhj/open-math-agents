import Mathlib

/-!
# In ZFC, Sigma^1_(n+2) sets of reals are Sigma_n over H(omega_2)

Source: https://mathoverflow.net/questions/384933
Credit: @Kay0k1

The post asks for the complexity of the Sigma_n theory of H(omega_2) under the P_max axiom, which follows from MM++, and reports
the expected exact value Sigma^1_(n+2) for n ≥ 2, also with real parameters.  This entry proves the lower bound: Sigma_n
formulas over H(omega_2) define all Sigma^1_(n+2) sets of reals.  The lower bound is a theorem of ZFC, so neither forcing axioms
nor large cardinals are needed for it.  The upper bound is not treated.

main: let A be a Sigma^1_(n+2) set of reals, n ≥ 1.  Then A is defined over H(omega_2) by a Sigma_n formula with the constant
omega_1 and hereditarily countable parameters.  For n ≥ 2 the constant omega_1 is not needed.

Conventions.
* Reals are functions from ℕ to ℕ; enc x is the corresponding set of pairs in the universe ZFSet.
* The pointclasses are the boldface ones.  Proj 0 are the open sets, and A is in Proj (n + 1) if A is the projection of the
  complement of a set in Proj n.  So Proj n is Sigma^1_n for n ≥ 1.
* Hered k is the set of all a such that a, the elements of a, the elements of elements of a, ... have at most k elements.
  So Hered ℵ₁ is H(omega_2) and Hered ℵ₀ is H(omega_1).
* The Levy hierarchy: Sigma_0 formulas have only bounded quantifiers, and a Sigma_(n+1) formula is a block of existential
  quantifiers followed by the negation of a Sigma_n formula.
-/

namespace OMA.S_mo_384933

open ZFSet

/-- The reals. -/
abbrev R : Type := ℕ → ℕ

/-- The real with x on the even and y on the odd numbers. -/
def join (x y : R) : R := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- The projective hierarchy: Proj n is boldface Sigma^1_n for n ≥ 1. -/
def Proj : ℕ → Set R → Prop
  | 0, A => IsOpen A
  | n + 1, A => ∃ B, Proj n B ∧ ∀ x, x ∈ A ↔ ∃ y, join x y ∉ B

/-- The sets that are hereditarily of cardinality at most k. -/
def Hered (k : Cardinal.{0}) : Set ZFSet.{0} := {a | a.Hereditarily fun b => b.card ≤ k}

/-- Formulas of the language of set theory in de Bruijn style.  The quantifiers bind the variable 0;
ball i is the bounded quantifier over all elements of the variable i. -/
inductive Fm : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (φ : Fm)
  | and (φ ψ : Fm)
  | ball (i : ℕ) (φ : Fm)
  | all (φ : Fm)

/-- The assignment v shifted by one, with the value a for the variable 0. -/
def cons (a : ZFSet.{0}) (v : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => a
  | n + 1 => v n

/-- Satisfaction in H(omega_2). -/
def Sat : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg φ, v => ¬ Sat φ v
  | .and φ ψ, v => Sat φ v ∧ Sat ψ v
  | .ball i φ, v => ∀ a ∈ v i, Sat φ (cons a v)
  | .all φ, v => ∀ a ∈ Hered (Cardinal.aleph 1), Sat φ (cons a v)

/-- All quantifiers of the formula are bounded. -/
def Bounded : Fm → Prop
  | .mem _ _ => True
  | .eq _ _ => True
  | .neg φ => Bounded φ
  | .and φ ψ => Bounded φ ∧ Bounded ψ
  | .ball _ φ => Bounded φ
  | .all _ => False

/-- The unbounded existential quantifier. -/
def ex (φ : Fm) : Fm := .neg (.all (.neg φ))

/-- The Sigma_n formulas of the Levy hierarchy. -/
def IsSigma : ℕ → Fm → Prop
  | 0, φ => Bounded φ
  | n + 1, φ => ∃ k ψ, IsSigma n ψ ∧ φ = ex^[k] (.neg ψ)

/-- The von Neumann numeral. -/
def num : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (num n) (num n)

/-- The real x as a set of pairs. -/
noncomputable def enc (x : R) : ZFSet.{0} := ZFSet.range fun n => pair (num n) (num (x n))

/-- The set omega_1. -/
noncomputable def omega1 : ZFSet.{0} := (Ordinal.omega 1).toZFSet

theorem main : ∀ (n : ℕ) (A : Set R), 1 ≤ n → Proj (n + 2) A →
    (∃ (φ : Fm) (p : ℕ → ZFSet.{0}), IsSigma n φ ∧ (∀ i, p i ∈ Hered Cardinal.aleph0) ∧
      ∀ x, x ∈ A ↔ Sat φ (cons (enc x) (cons omega1 p))) ∧
    (2 ≤ n → ∃ (φ : Fm) (p : ℕ → ZFSet.{0}), IsSigma n φ ∧ (∀ i, p i ∈ Hered Cardinal.aleph0) ∧
      ∀ x, x ∈ A ↔ Sat φ (cons (enc x) p)) := by
  sorry

end OMA.S_mo_384933
