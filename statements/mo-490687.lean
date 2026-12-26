import Mathlib

/-!
# Models of Zermelo set theory between second order arithmetic and ZFC, sorted by the beth numbers

Source: https://mathoverflow.net/questions/490687
Credit: @Kay0k1

The post asks for a summary of consistency strengths between second order arithmetic and the minimal transitive model of
ZFC, especially in comparison with the beth numbers.  main gives the part of such a table which comes from the levels V_α
of the cumulative hierarchy.

* Formula is the type of formulas of the language of set theory, with variables named by natural numbers.
* Sat M φ v says that φ holds in M under the assignment v, where the quantifiers range over M.
* IsZermeloModel M says that the class M with the true membership relation satisfies the axioms of Zermelo set theory with
  foundation and choice, with the separation scheme for all formulas with parameters.
* Replacement M is the replacement scheme for all formulas with parameters, in the form of collection for functional relations.

main says:

(1) The level V_(ω + α) has cardinality ℶ_α.
(2) For each limit ordinal λ > ω the level V_λ is a model of Zermelo set theory with choice.
(3) For each β ≥ ω the level V_(β + ω) does not satisfy replacement.  In particular this holds for V_(ω + ω), which has
    cardinality ℶ_ω, for V_(ω + ω + ω), and so on.
(4) If ω < λ < μ are limit ordinals, then V_μ has V_λ as an element, and this set is a model of Zermelo set theory with choice.
    So the statement that such a set model exists holds in V_μ, and the levels form a strictly increasing chain.

Proof theoretic comparisons of theories are not part of the statement.
-/

namespace OMA.S_mo_490687

open ZFSet Ordinal Cardinal

/-- Formulas of the language of set theory. -/
inductive Formula : Type
  | mem (i j : ℕ) : Formula
  | eq (i j : ℕ) : Formula
  | neg (φ : Formula) : Formula
  | conj (φ ψ : Formula) : Formula
  | all (i : ℕ) (φ : Formula) : Formula

/-- Satisfaction in the class M with the true membership relation. -/
def Sat (M : Set ZFSet.{0}) : Formula → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg φ, v => ¬ Sat M φ v
  | .conj φ ψ, v => Sat M φ v ∧ Sat M ψ v
  | .all i φ, v => ∀ m ∈ M, Sat M φ (Function.update v i m)

/-- The axioms of Zermelo set theory with foundation and choice, relativized to a transitive class M. -/
structure IsZermeloModel (M : Set ZFSet.{0}) : Prop where
  transitive : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  extensionality : ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y
  foundation : ∀ x ∈ M, (∃ y ∈ M, y ∈ x) → ∃ y ∈ M, y ∈ x ∧ ∀ z ∈ M, z ∈ y → z ∉ x
  pairing : ∀ x ∈ M, ∀ y ∈ M, ∃ p ∈ M, ∀ z ∈ M, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x ∈ M, ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ ∃ y ∈ M, y ∈ x ∧ z ∈ y
  powerset : ∀ x ∈ M, ∃ p ∈ M, ∀ z ∈ M, z ∈ p ↔ ∀ w ∈ M, w ∈ z → w ∈ x
  infinity : ∃ a ∈ M, (∃ e ∈ M, e ∈ a ∧ ∀ z ∈ M, z ∉ e) ∧
    ∀ x ∈ M, x ∈ a → ∃ y ∈ M, y ∈ a ∧ ∀ z ∈ M, z ∈ y ↔ z ∈ x ∨ z = x
  separation : ∀ (φ : Formula) (v : ℕ → ZFSet.{0}), (∀ i, v i ∈ M) → ∀ a ∈ M, ∃ b ∈ M, ∀ x ∈ M,
    x ∈ b ↔ x ∈ a ∧ Sat M φ (Function.update v 0 x)
  choice : ∀ a ∈ M, (∀ x ∈ M, x ∈ a → ∃ y ∈ M, y ∈ x) →
    (∀ x ∈ M, ∀ y ∈ M, x ∈ a → y ∈ a → (∃ z ∈ M, z ∈ x ∧ z ∈ y) → x = y) →
      ∃ c ∈ M, ∀ x ∈ M, x ∈ a → ∃! z, z ∈ M ∧ z ∈ x ∧ z ∈ c

/-- The replacement scheme in M.  The variable 0 is the argument, the variable 1 is the value, the others are parameters. -/
def Replacement (M : Set ZFSet.{0}) : Prop :=
  ∀ (φ : Formula) (v : ℕ → ZFSet.{0}), (∀ i, v i ∈ M) → ∀ a ∈ M,
    (∀ x ∈ a, ∃! y, y ∈ M ∧ Sat M φ (Function.update (Function.update v 0 x) 1 y)) →
      ∃ b ∈ M, ∀ x ∈ a, ∀ y ∈ M, Sat M φ (Function.update (Function.update v 0 x) 1 y) → y ∈ b

/-- The level V_α of the cumulative hierarchy as a set of sets. -/
def Level (α : Ordinal.{0}) : Set ZFSet.{0} := {x | x ∈ vonNeumann α}

theorem main :
    -- (1)
    (∀ α : Ordinal.{0}, card (vonNeumann (ω + α)) = beth α) ∧
    -- (2)
    (∀ l : Ordinal.{0}, Order.IsSuccLimit l → ω < l → IsZermeloModel (Level l)) ∧
    -- (3)
    (∀ β : Ordinal.{0}, ω ≤ β → ¬ Replacement (Level (β + ω))) ∧
    -- (4)
    (∀ l m : Ordinal.{0}, Order.IsSuccLimit l → Order.IsSuccLimit m → ω < l → l < m →
      ∃ N ∈ Level m, IsZermeloModel {x | x ∈ N}) := by
  sorry

end OMA.S_mo_490687
