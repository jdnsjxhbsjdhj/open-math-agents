import Mathlib

namespace OMA.S_mo_321163

open scoped BigOperators

/-- Feasible set for a constrained optimization problem on `ℝ^n` with `m` linear inequality
constraints `⟨a_i, x⟩ ≤ b_i` and `k` nonlinear inequality constraints `g_j(x) ≤ 0`. -/
def IsFeasible {n m k : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) x ≤ b i) ∧
  (∀ j : Fin k, g j x ≤ 0)

/-- Strictly feasible (interior) point for the linear and nonlinear inequality constraints. -/
def IsStrictlyFeasible {n m k : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) x < b i) ∧
  (∀ j : Fin k, g j x < 0)

/-- The Lagrangian `L(x, λ, μ) = f(x) + ∑_i λ_i (⟨a_i, x⟩ - b_i) + ∑_j μ_j g_j(x)`. -/
noncomputable def lagrangian {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (mu : Fin k → ℝ) : ℝ :=
  f x + (∑ i : Fin m, lam i * (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) x - b i)) +
    (∑ j : Fin k, mu j * g j x)

/-- Foundational optimality and convergence certificates for constrained optimization with
arbitrarily many (`m` linear and `k` nonlinear, with no upper bound on `m + k`) constraints:
1. **Lagrangian Saddle-Point Sufficiency (general, nonconvex)**: any saddle point
   `(x*, λ*, μ*)` with `λ*, μ* ≥ 0` automatically satisfies feasibility, complementary
   slackness, and global optimality over the feasible set.
2. **KKT Sufficiency & Saddle-Point Equivalence (convex differentiable)**: for convex
   differentiable `f` and `g_j`, any feasible point `x*` satisfying KKT stationarity and
   complementary slackness with `λ*, μ* ≥ 0` is a global minimizer and forms a Lagrangian
   saddle point with zero duality gap.
3. **Interior-Point Log-Barrier Duality Gap Certificate (IPOPT central path)**: for convex
   differentiable `f` and `g_j` and barrier parameter `t > 0`, any strictly feasible stationary
   point `x_t` of the log-barrier objective `t f(x) - ∑ log(b_i - ⟨a_i, x⟩) - ∑ log(-g_j(x))`
   satisfies `f(x_t) - f(x) ≤ (m + k) / t` for every feasible point `x`. -/
theorem main :
    (∀ {n m k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
      (g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : Fin m → ℝ) (muStar : Fin k → ℝ),
      (∀ i, 0 ≤ lamStar i) → (∀ j, 0 ≤ muStar j) →
      (∀ lam mu, (∀ i, 0 ≤ lam i) → (∀ j, 0 ≤ mu j) →
        lagrangian f a b g xStar lam mu ≤ lagrangian f a b g xStar lamStar muStar) →
      (∀ x, lagrangian f a b g xStar lamStar muStar ≤ lagrangian f a b g x lamStar muStar) →
      IsFeasible a b g xStar ∧
      (∀ i, lamStar i * (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) xStar - b i) = 0) ∧
      (∀ j, muStar j * g j xStar = 0) ∧
      (∀ x, IsFeasible a b g x → f xStar ≤ f x)) ∧
    (∀ {n m k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
      (g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin n))
      (df : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (dg : Fin k → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (lamStar : Fin m → ℝ) (muStar : Fin k → ℝ),
      ConvexOn ℝ Set.univ f → (∀ j, ConvexOn ℝ Set.univ (g j)) →
      HasFDerivAt f df xStar → (∀ j, HasFDerivAt (g j) (dg j) xStar) →
      IsFeasible a b g xStar →
      (∀ i, 0 ≤ lamStar i) → (∀ j, 0 ≤ muStar j) →
      (∀ i, lamStar i * (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) xStar - b i) = 0) →
      (∀ j, muStar j * g j xStar = 0) →
      (∀ v : EuclideanSpace ℝ (Fin n),
        df v + (∑ i : Fin m, lamStar i * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) v) +
          (∑ j : Fin k, muStar j * dg j v) = 0) →
      (∀ x, IsFeasible a b g x → f xStar ≤ f x) ∧
      (∀ x, lagrangian f a b g xStar lamStar muStar ≤ lagrangian f a b g x lamStar muStar) ∧
      lagrangian f a b g xStar lamStar muStar = f xStar) ∧
    (∀ {n m k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
      (g : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
      (xT : EuclideanSpace ℝ (Fin n))
      (df : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (dg : Fin k → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (t : ℝ),
      0 < t →
      ConvexOn ℝ Set.univ f → (∀ j, ConvexOn ℝ Set.univ (g j)) →
      HasFDerivAt f df xT → (∀ j, HasFDerivAt (g j) (dg j) xT) →
      IsStrictlyFeasible a b g xT →
      (∀ v : EuclideanSpace ℝ (Fin n),
        t * df v +
          (∑ i : Fin m, (b i - @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) xT)⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (a i) v) +
          (∑ j : Fin k, (-g j xT)⁻¹ * dg j v) = 0) →
      ∀ x, IsFeasible a b g x → f xT - f x ≤ ((m : ℝ) + (k : ℝ)) / t) := by
  sorry

end OMA.S_mo_321163
