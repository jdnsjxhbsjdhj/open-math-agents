import Mathlib

/- Strict one object Segal model through dimension three. Unique triangles over consecutive edges define composition. Tetrahedral face compatibility and existence over every spine force associativity. This omits degeneracies, homotopy fibers and fibrant replacement. -/
namespace OMA.S_mo_480813

theorem main : ∀ (E T D : Type) (a b c : T → E) (u v w z : D → T),
    (∀ x y, ∃! t, a t = x ∧ b t = y) →
    (∀ d, a (w d) = c (u d) ∧ b (w d) = b (v d) ∧
      a (z d) = a (u d) ∧ b (z d) = c (v d) ∧ c (w d) = c (z d)) →
    (∀ x y r, ∃ d, a (u d) = x ∧ b (u d) = y ∧ a (v d) = y ∧ b (v d) = r) →
    ∃ mul : E → E → E, (∀ t, mul (a t) (b t) = c t) ∧
      ∀ x y r, mul (mul x y) r = mul x (mul y r) := by
  sorry

end OMA.S_mo_480813
