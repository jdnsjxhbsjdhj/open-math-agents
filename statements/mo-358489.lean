import Mathlib

/- A two-reduction torsion test in the degree-zero class group. If the two reduction kernels on torsion have trivial intersection, torsion is equivalent to vanishing after multiplication by the lcm of the two reduced orders. No reduction injectivity result or curve arithmetic is assumed proved. -/
namespace OMA.S_mo_358489


theorem main : ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) (P Q : A) (m n : ℕ),
    0 < m → 0 < n → m • f (P-Q) = 0 → n • g (P-Q) = 0 →
    (∀ x, (∃ d : ℕ, 0 < d ∧ d • x = 0) → f x = 0 → g x = 0 → x = 0) →
    ((∃ d : ℕ, 0 < d ∧ d • (P-Q) = 0) ↔ Nat.lcm m n • (P-Q) = 0) := by
  sorry

end OMA.S_mo_358489
