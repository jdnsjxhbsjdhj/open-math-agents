import Mathlib

/- Algebraic index-two mechanism for the even subalgebra in a graded crossed product. An odd invertible element and parity averaging yield a two-sided quasi-basis of index two and a unique even-coefficient expansion. No von Neumann completion, hyperfiniteness or type computation is proved. -/
namespace OMA.S_mo_345758

theorem main :
    ∀ (R : Type) [Ring R] (σ : R ≃+* R) (E : R →+ R)
      (u v : R), u * v = 1 → v * u = 1 → σ u = -u → σ v = -v →
      (∀ x, E x + E x = x + σ x) →
      (∀ x, σ (E x) = E x) →
      (∀ x y : R, x + x = y + y → x = y) →
      (∀ x, E x + u * E (v * x) = x ∧ E x + E (x * u) * v = x) ∧
      1 + u * v = (2 : R) ∧
      ∀ a b : R, σ a = a → σ b = b →
        E (a + u*b) = a ∧ E (v * (a + u*b)) = b := by
  sorry

end OMA.S_mo_345758
