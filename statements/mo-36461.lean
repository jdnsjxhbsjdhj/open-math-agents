import Mathlib

/-!
MathOverflow 36461. Discrete model of the reflected walk in the sphere around an obstacle.
V is the finite set of cells accessible to the particle (cells of the ball not inside the
polyhedron), P is a symmetric stochastic step matrix (reflection at walls keeps it symmetric),
irreducible on V, and B is the set of cells where a collision with the sphere is recorded.
Main: every normalized stationary vector is uniform, and from any initial law the expected
fraction of the first N times at which a collision is recorded tends to card B / card V.
Since B does not depend on the obstacle, the long run collision rate determines card V, hence
the volume of the polyhedron.
-/

namespace OMA.S_mo_36461

open Filter Topology

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (P : Matrix V V ℝ)
    (B : Finset V),
    (∀ v u, 0 ≤ P v u) → (∀ v u, P v u = P u v) → (∀ v, ∑ u, P v u = 1) →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∈ S, ∃ u ∉ S, P v u ≠ 0) →
    (∀ π : V → ℝ, ∑ v, π v = 1 → Matrix.vecMul π P = π →
        ∀ v, π v = 1 / (Fintype.card V : ℝ)) ∧
    (∀ μ : V → ℝ, (∀ v, 0 ≤ μ v) → ∑ v, μ v = 1 →
      Tendsto (fun N : ℕ => 1 / (N : ℝ) *
          ∑ k ∈ Finset.range N, ∑ v ∈ B, Matrix.vecMul μ (P ^ k) v)
        atTop (𝓝 ((B.card : ℝ) / (Fintype.card V : ℝ)))) := by
  sorry

end OMA.S_mo_36461
