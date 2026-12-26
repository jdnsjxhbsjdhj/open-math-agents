import Mathlib

/-!
# What goes wrong with degenerate Reeb orbits

Source: https://mathoverflow.net/questions/250868

The post asks why nondegeneracy of the closed Reeb orbits is required in contact homology and in embedded contact homology.
These theories count closed orbits, and closed orbits near a given one are the fixed points of the return map F of a
transversal. The orbit, with p = F p, is nondegenerate if 1 is not an eigenvalue of the linearized return map A.

`main` states:
1. Nondegeneracy is equivalent to a stable count. Let F be strictly differentiable at a fixed point p with derivative A, on a
   finite dimensional real space. Then 1 is not an eigenvalue of A if and only if there are δ > 0 and r₀ > 0 such that for
   each radius r ≤ r₀, every map G that is δ-close to F on the closed ball of radius r (G - F is δ-Lipschitz there, and moves
   p by at most δ r) has exactly one fixed point in this ball.
2. For a degenerate fixed point the count depends on the perturbation: x + x² + e has no fixed point, one, or two, for e
   positive, zero, or negative, in each ball around 0 and for small e.
3. The Reeb flow of the ellipsoid with parameters a, b > 0 (up to a linear change of coordinates, the flow
   (z, w) ↦ (exp(2πit/a) z, exp(2πit/b) w) on pairs of complex numbers). If a/b is irrational, the closed orbits are the two
   axes and their iterates, and all of them are nondegenerate: the return map on the normal coordinate is the multiplication
   by a complex number ≠ 1. If a/b is rational, all orbits are closed with a common period T, and the linearized return
   map in time T is the identity, so that every orbit is degenerate as an orbit of period T.
-/

namespace OMA.S_mo_250868

/-- `G` is `δ`-close to `F` on the closed ball of center `p` and radius `r`, for maps with `F p = p`. -/
def Close {E : Type*} [NormedAddCommGroup E] (F G : E → E) (p : E) (r δ : ℝ) : Prop :=
  (∀ x ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r, ‖(G x - F x) - (G y - F y)‖ ≤ δ * ‖x - y‖) ∧ ‖G p - p‖ ≤ δ * r

/-- The rotation with period `a`. -/
noncomputable def rot (a t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t / a : ℝ))

/-- The Reeb flow of the ellipsoid. -/
noncomputable def flow (a b t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := (rot a t * z.1, rot b t * z.2)

theorem main :
    -- 1. nondegenerate means stable count
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) (p : E) (A : E →L[ℝ] E),
      F p = p → HasStrictFDerivAt F A p →
      ((¬ ∃ v : E, v ≠ 0 ∧ A v = v) ↔
        ∃ δ > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ G : E → E, Close F G p r δ →
          ∃! x, x ∈ Metric.closedBall p r ∧ G x = x)) ∧
    -- 2. birth and death of fixed points at a degenerate one
    (∀ r > 0, ∀ e : ℝ, |e| < r ^ 2 →
      {x ∈ Metric.closedBall (0 : ℝ) r | x + x ^ 2 + e = x}.ncard = if 0 < e then 0 else if e = 0 then 1 else 2) ∧
    -- 3. ellipsoids
    (∀ a b : ℝ, 0 < a → 0 < b →
      (Irrational (a / b) →
        (∀ z : ℂ × ℂ, z ≠ 0 → ∀ t : ℝ, 0 < t →
          (flow a b t z = z ↔ (z.2 = 0 ∧ ∃ n : ℕ, t = n * a) ∨ (z.1 = 0 ∧ ∃ n : ℕ, t = n * b))) ∧
        (∀ n : ℕ, 0 < n → rot b (n * a) ≠ 1 ∧ rot a (n * b) ≠ 1)) ∧
      (¬ Irrational (a / b) → ∃ T : ℝ, 0 < T ∧ (∀ z, flow a b T z = z) ∧ rot a T = 1 ∧ rot b T = 1)) := by
  sorry

end OMA.S_mo_250868
