import Mathlib

/- Homotopy criterion for a pullback on total de Rham complexes. Given commuting maps and two contracting homotopies, cycles lift modulo boundaries and exactness is reflected. Degrees are suppressed. No local model structure comparison is assumed to follow automatically. -/
namespace OMA.S_mo_61508

theorem main : ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (d : A →+ A) (e : B →+ B) (f : A →+ B) (g : B →+ A)
    (h : A →+ A) (k : B →+ B),
    (∀ x, e (f x) = f (d x)) → (∀ y, d (g y) = g (e y)) →
    (∀ x, g (f x) - x = d (h x) + h (d x)) →
    (∀ y, f (g y) - y = e (k y) + k (e y)) →
    (∀ y, e y = 0 → ∃ x, d x = 0 ∧ ∃ b, f x - y = e b) ∧
    (∀ x, d x = 0 → ((∃ b, f x = e b) ↔ ∃ a, x = d a)) := by
  sorry

end OMA.S_mo_61508
