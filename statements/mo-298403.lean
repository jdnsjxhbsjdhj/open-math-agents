import Mathlib

/-!
# Rotations with weights b and 1/b: the closure is the full torus when b^2 is irrational

Source: https://mathoverflow.net/questions/298403
Credit: @Kay0k1

The post has a brane configuration which is preserved by an action that rotates some coordinates by e^(ib) and other coordinates by
e^(i/b), and asks how to localize when these weights are not integers.  main describes the one-parameter group flow b t = (e^(ibt), e^(it/b))
in the torus T = S^1 × S^1, for b ≠ 0.

1. The group is dense in T if and only if b^2 is irrational.
2. If b^2 = m/n is rational, then the group is a circle with the integer weights m and n, after the change of time s = t/(bn).
3. Let b^2 be irrational and let T act continuously on a Hausdorff space X.  A closed subset which is preserved by the flow is preserved
   by T.  A point which is fixed by the flow is fixed by T.  A continuous function which is constant along the flow is constant on the
   orbits of T.
4. The case X = ℂ^3 with weights b, 1/b and -(b + 1/b), which preserve the holomorphic volume form: a closed subset L which is preserved
   by the flow is preserved by all rotations (u, v, (uv)^(-1)), so by two commuting circle actions with integer weights.
-/

namespace OMA.S_mo_298403

/-- The one-parameter group with weights b and 1/b in the torus. -/
noncomputable def flow (b t : ℝ) : Circle × Circle := (Circle.exp (b * t), Circle.exp (t / b))

theorem main :
    ∀ b : ℝ, b ≠ 0 →
      (DenseRange (flow b) ↔ Irrational (b ^ 2)) ∧
      (∀ m n : ℤ, n ≠ 0 → b ^ 2 = m / n → ∀ t : ℝ,
        flow b t = (Circle.exp (t / (b * n)) ^ m, Circle.exp (t / (b * n)) ^ n)) ∧
      (Irrational (b ^ 2) →
        (∀ (X : Type) [TopologicalSpace X] [T2Space X] [MulAction (Circle × Circle) X] [ContinuousSMul (Circle × Circle) X],
          (∀ L : Set X, IsClosed L → (∀ t : ℝ, ∀ x ∈ L, flow b t • x ∈ L) → ∀ g : Circle × Circle, ∀ x ∈ L, g • x ∈ L) ∧
          (∀ x : X, (∀ t : ℝ, flow b t • x = x) → ∀ g : Circle × Circle, g • x = x) ∧
          (∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] (f : X → Z), Continuous f →
            (∀ (t : ℝ) (x : X), f (flow b t • x) = f x) → ∀ (g : Circle × Circle) (x : X), f (g • x) = f x)) ∧
        (∀ L : Set (ℂ × ℂ × ℂ), IsClosed L →
          (∀ t : ℝ, ∀ z ∈ L, ((Circle.exp (b * t) : ℂ) * z.1, (Circle.exp (t / b) : ℂ) * z.2.1,
            (Circle.exp (-(b + 1 / b) * t) : ℂ) * z.2.2) ∈ L) →
          ∀ u v : Circle, ∀ z ∈ L, ((u : ℂ) * z.1, (v : ℂ) * z.2.1, ((u * v)⁻¹ : Circle) * z.2.2) ∈ L)) := by
  sorry

end OMA.S_mo_298403
