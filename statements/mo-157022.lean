import Mathlib

namespace OMA.S_mo_157022

/- Pontryagin detection in positive degree 4n. Given a cyclic source, a nonzero rational characteristic number on a generator and factorization through the topological map, the map is injective. Bott periodicity, the number calculation and invariance are inputs. -/

theorem main :
    ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
      (f : A →+ B) (p : A →+ ℚ) (q : B → ℚ) (g : A),
      (∀ a, ∃ n : ℤ, n • g = a) → p g ≠ 0 → (∀ a, p a = q (f a)) →
      Function.Injective f := by
  sorry

end OMA.S_mo_157022
