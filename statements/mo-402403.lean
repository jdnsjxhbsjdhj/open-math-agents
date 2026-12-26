import Mathlib

/-!
# When is a unital C*-algebra quasidiagonal: the necessary conditions, and residually finite dimensional algebras

Source: https://mathoverflow.net/questions/402403

Quasidiagonality is taken in the form of Voiculescu: unital completely positive maps to matrix algebras which are almost
multiplicative and almost isometric on finite sets.
Part 1: a quasidiagonal unital algebra has a tracial state and is stably finite (one sided inverses of square matrices over A are
two sided). Part 2: if the representations on finite dimensional spaces separate the points of A, then A is quasidiagonal.
Part 3: every commutative unital C*-algebra is quasidiagonal.
-/

namespace OMA.S_mo_402403

open scoped CStarAlgebra ComplexOrder

/-- Matrix algebra with its C*-norm. -/
abbrev Mat (n : ℕ) : Type := CStarMatrix (Fin n) (Fin n) ℂ

/-- Quasidiagonality of a unital C*-algebra. -/
def IsQuasidiagonal (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (S : Finset A) (e : ℝ), 0 < e → ∃ (n : ℕ) (f : A →CP Mat n), f 1 = 1 ∧
    (∀ a ∈ S, ∀ b ∈ S, ‖f (a * b) - f a * f b‖ < e) ∧ ∀ a ∈ S, ‖a‖ - e < ‖f a‖

theorem main :
    ∀ (A : Type) [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A],
      (IsQuasidiagonal A →
        (∃ T : A →ₗ[ℂ] ℂ, T 1 = 1 ∧ (∀ a, 0 ≤ T (star a * a)) ∧ ∀ a b, T (a * b) = T (b * a)) ∧
        ∀ (k : ℕ) (x y : Matrix (Fin k) (Fin k) A), x * y = 1 → y * x = 1) ∧
      ((∀ a : A, a ≠ 0 → ∃ (n : ℕ) (p : A →⋆ₐ[ℂ] Mat n), p a ≠ 0) → IsQuasidiagonal A) ∧
      ((∀ a b : A, a * b = b * a) → IsQuasidiagonal A) := by
  sorry

end OMA.S_mo_402403
