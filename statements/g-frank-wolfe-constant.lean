import Mathlib

/-!
# The leading constant of projection-free smooth convex optimisation: the quadratic case with a central minimiser

The open question asks for the least c such that some method using N gradient calls and N linear minimisation
calls guarantees f(x_N) - min f <= (c + o(1)) L D^2 / N (known: 1/4 <= c <= 1). `main` shows that c = 1/4 exactly
on the class of convex quadratic objectives whose minimiser over the affine hull of C lies in C, that is, the
gradient at the minimiser z is orthogonal to C - z.

Methods are deterministic. In each of N rounds a method picks a point, receives the gradient there, picks a
direction and receives from the linear minimisation oracle a minimiser of that linear function on C. The oracle may
break ties arbitrarily. Its final answer is a function of what it has received.
-/

open scoped RealInnerProductSpace

namespace OMA.S_g_frank_wolfe_constant

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- What a method has received: the gradients and atoms of the earlier rounds. -/
abbrev History (d : ℕ) := List (Space d × Space d)

structure Method (d : ℕ) where
  point : History d → Space d
  direction : History d → Space d → Space d
  output : History d → Space d

/-- The history after k rounds with gradient oracle `grad` and linear minimisation oracle `lmo`. -/
def Method.history {d : ℕ} (M : Method d) (grad lmo : Space d → Space d) : ℕ → History d
  | 0 => []
  | k+1 =>
    let h := M.history grad lmo k
    h ++ [(grad (M.point h), lmo (M.direction h (grad (M.point h))))]

/-- The answer after N rounds. -/
def Method.run {d : ℕ} (M : Method d) (grad lmo : Space d → Space d) (N : ℕ) : Space d :=
  M.output (M.history grad lmo N)

def IsLMO {d : ℕ} (C : Set (Space d)) (lmo : Space d → Space d) : Prop :=
  ∀ g, lmo g ∈ C ∧ ∀ y ∈ C, ⟪g, lmo g⟫ ≤ ⟪g, y⟫

/-- The quadratic f(x) = a + <g, x - z> + <A(x - z), x - z>/2 with 0 <= A <= L, minimised over aff C at z in C. -/
structure Quadratic {d : ℕ} (C : Set (Space d)) (L : ℝ) (f : Space d → ℝ) (grad : Space d → Space d) : Prop where
  form : ∃ (a : ℝ) (g z : Space d) (A : Space d →ₗ[ℝ] Space d), z ∈ C ∧ (∀ y ∈ C, ⟪g, y - z⟫ = 0) ∧
    (∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) ∧ (∀ u, 0 ≤ ⟪A u, u⟫) ∧ (∀ u, ⟪A u, u⟫ ≤ L * ‖u‖ ^ 2) ∧
    (∀ x, f x = a + ⟪g, x - z⟫ + ⟪A (x - z), x - z⟫ / 2) ∧ (∀ x, grad x = g + A (x - z))

theorem main :
    (∀ d N : ℕ, 1 ≤ N → ∃ M : Method d, ∀ (C : Set (Space d)) (L D : ℝ) (f : Space d → ℝ)
      (grad lmo : Space d → Space d), IsCompact C → Convex ℝ C → C.Nonempty → Metric.diam C ≤ D → 0 ≤ L →
      Quadratic C L f grad → IsLMO C lmo →
      M.run grad lmo N ∈ C ∧ ∀ y ∈ C, f (M.run grad lmo N) - f y ≤ (1 + 1 / (N:ℝ)) / 4 * (L * D ^ 2 / N)) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ ε > (0:ℝ), ∀ L > (0:ℝ), ∀ D > (0:ℝ), ∃ d : ℕ, ∀ M : Method d,
      ∃ (C : Set (Space d)) (f : Space d → ℝ) (grad lmo : Space d → Space d),
        IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ Metric.diam C ≤ D ∧ Quadratic C L f grad ∧ IsLMO C lmo ∧
        (M.run grad lmo N ∈ C → ∃ y ∈ C, (1/4 - ε) * (L * D ^ 2 / N) ≤ f (M.run grad lmo N) - f y)) := by
  sorry

end OMA.S_g_frank_wolfe_constant
