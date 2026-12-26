import Mathlib

/- Two-step filtration argument for Lefschetz restriction on K-groups. A map bijective on a filtered subgroup and its quotient is bijective on the total group. The formulation uses coset representatives and assumes the graded comparisons, without proving a geometric range. -/
namespace OMA.S_mo_383703

theorem main :
    ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
      (U : AddSubgroup A) (V : AddSubgroup B) (f : A →+ B),
      (∀ a ∈ U, f a = 0 → a = 0) →
      (∀ b ∈ V, ∃ a ∈ U, f a = b) →
      (∀ a, f a ∈ V → a ∈ U) →
      (∀ b, ∃ a, b - f a ∈ V) → Function.Bijective f := by
  sorry

end OMA.S_mo_383703
