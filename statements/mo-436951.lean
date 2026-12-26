import Mathlib

namespace OMA.S_mo_436951

/- A fusion category with a Fibonacci sector cannot have a finite-dimensional vector space fiber functor preserving sums, tensor products and the unit. We prove the obstruction on natural number dimensions, also relevant to ordinary quasi-Hopf reconstruction. No net or sector is constructed. -/

theorem main : ∀ (C : Type) (unit X : C) (sum tensor : C → C → C),
    tensor X X = sum unit X →
    ¬ ∃ d : C → ℕ, d unit = 1 ∧
      (∀ a b, d (sum a b) = d a + d b) ∧
      (∀ a b, d (tensor a b) = d a * d b) := by sorry

end OMA.S_mo_436951
