import Mathlib

/- The Gordian graph is a connected simple graph with its path metric. Gambaudo and Ghys found quasi isometric embeddings of the integer lattice Z^2 into it. This statement proves the geometric half: a connected graph carrying a quasi isometric embedding of Z^2 (taxicab metric, any constants) violates the Gromov four point condition for every constant, so it is not hyperbolic. -/
namespace OMA.S_mo_255140

theorem main : ∀ (V : Type) (G : SimpleGraph V), G.Connected →
    ∀ (g : ℤ × ℤ → V) (L C : ℝ), 1 ≤ L → 0 ≤ C →
    (∀ p q : ℤ × ℤ, (G.dist (g p) (g q) : ℝ) ≤ L * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) + C) →
    (∀ p q : ℤ × ℤ, ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) ≤ L * (G.dist (g p) (g q) : ℝ) + C) →
    ∀ δ : ℝ, ∃ x y z w : V,
      max ((G.dist x z : ℝ) + G.dist y w) ((G.dist x w : ℝ) + G.dist y z) + 2 * δ <
        (G.dist x y : ℝ) + G.dist z w := by
  sorry

end OMA.S_mo_255140
