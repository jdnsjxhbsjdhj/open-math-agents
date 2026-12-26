import Mathlib

namespace OMA.S_g_memory_query_convex_optimization

/-- Standard Euclidean inner product on `ℝ^d`. -/
def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Squared Euclidean norm on `ℝ^d`. -/
def normSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

/-- Membership in the closed Euclidean unit ball in `ℝ^d`. -/
def InUnitBall {d : ℕ} (x : Fin d → ℝ) : Prop :=
  normSq x ≤ 1

/-- A 1-Lipschitz subgradient oracle for a convex function `f : ℝ^d → ℝ`:
every returned subgradient has Euclidean norm at most `1` and satisfies the
subgradient inequality globally on `ℝ^d`. -/
def IsSubgradientOracle {d : ℕ} (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  (∀ x, normSq (g x) ≤ 1) ∧ (∀ x y, f y ≥ f x + dot (g x) (y - x))

/-- A deterministic finite-memory first-order optimization algorithm on `ℝ^d`. -/
structure DetFirstOrderAlg (d : ℕ) where
  State : Type
  fintypeState : Fintype State
  init : State
  query : State → (Fin d → ℝ)
  step : State → (Fin d → ℝ) → State
  output : State → (Fin d → ℝ)

/-- Run a deterministic first-order algorithm for `T` oracle queries against `g`. -/
def runAlg {d : ℕ} (alg : DetFirstOrderAlg d) (g : (Fin d → ℝ) → (Fin d → ℝ)) (T : ℕ) :
    Fin d → ℝ :=
  alg.output ((fun s => alg.step s (g (alg.query s)))^[T] alg.init)

/-- There exists a universal constant `C` such that for every dimension `d ≥ 1`,
there is a deterministic first-order algorithm using at most `C * d * (log₂ d + 1)`
bits of memory (state space size at most `2^(C * d * (log₂ d + 1))`) and `4 * d^2`
subgradient queries that outputs a point in the unit ball minimizing every
1-Lipschitz convex function on `ℝ^d` (with minimizer in the unit ball) to
additive accuracy `1 / d`. -/
theorem main :
    ∃ C : ℕ, ∀ d : ℕ, 0 < d →
      ∃ alg : DetFirstOrderAlg d,
        @Fintype.card alg.State alg.fintypeState ≤ 2 ^ (C * d * (Nat.log 2 d + 1)) ∧
        (∀ (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (x_star : Fin d → ℝ),
          IsSubgradientOracle f g →
          InUnitBall x_star →
          InUnitBall (runAlg alg g (4 * d ^ 2)) ∧
          f (runAlg alg g (4 * d ^ 2)) - f x_star ≤ 1 / (d : ℝ)) := by
  sorry

end OMA.S_g_memory_query_convex_optimization
