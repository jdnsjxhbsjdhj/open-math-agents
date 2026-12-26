import Mathlib

namespace OMA.S_mo_70727

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

theorem main : (∀ (n m : ℕ) (p q : Fin m → E n),
      (∀ i j, inner ℝ (p i) (p j) = inner ℝ (q i) (q j)) ↔ ∃ g : E n ≃ₗᵢ[ℝ] E n, ∀ i, g (p i) = q i) ∧
    (∀ (n m : ℕ) (G : Matrix (Fin m) (Fin m) ℝ),
      (∃ p : Fin m → E n, (∀ i, ‖p i‖ = 1) ∧ ∀ i j, inner ℝ (p i) (p j) = G i j) ↔
        G.PosSemidef ∧ G.rank ≤ n + 1 ∧ ∀ i, G i i = 1) := by
  sorry

end OMA.S_mo_70727
