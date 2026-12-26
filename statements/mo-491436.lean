import Mathlib

namespace OMA.S_mo_491436

/- Coefficient calculation for the completed negative cyclic complex of a mixed complex with b zero, as in a de Rham model. Cycles modulo boundaries are distinguished by a closed leading coefficient and cohomology classes in all positive slots. Grading, HKR comparison and sheaf descent are external. -/
def delta {A : Type} [AddCommGroup A] (d : A →+ A) (x : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => d (x n)

theorem main :
    ∀ (A : Type) [AddCommGroup A] (d : A →+ A), (∀ a, d (d a) = 0) →
      (∀ x, delta d (delta d x) = 0) ∧
      (∀ x, delta d x = 0 ↔ ∀ n, d (x n) = 0) ∧
      (∀ x y : ℕ → A, (∃ z, x - y = delta d z) ↔
        x 0 = y 0 ∧ ∀ n : ℕ, ∃ a, x (n+1) - y (n+1) = d a) := by
  sorry

end OMA.S_mo_491436
