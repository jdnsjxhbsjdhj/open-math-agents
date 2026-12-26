import Mathlib

/-!
# Asymptotic expansion of the heat kernel of the Kodaira Laplacian

Source: https://mathoverflow.net/questions/67719
Credit: @Kay0k1

The post asks whether the heat kernel of the Kodaira Laplacian `□ = ∂̄∂̄* + ∂̄*∂̄` of a complex manifold has
an asymptotic expansion for `t → 0`, like the Laplacian of a Riemannian manifold.  The answer is yes.

(1) The reason in general: `□` is an operator of Laplace type.  The principal symbols of `∂̄` and of
    `∂̄*` at a covector are, up to factors `i` and `-i`, the exterior product with its `(0,1)`-part
    `ξ` and the contraction with `ξ`.  Their anticommutator, which is the principal symbol of `□` on
    all forms, is multiplication by the scalar `‖ξ‖²`.  By the theorem of Minakshisundaram and
    Pleijel for operators of Laplace type, a heat kernel of such an operator on a compact manifold has
    an asymptotic expansion `t^(-n) (a₀ + a₁ t + a₂ t² + …)` on the diagonal, `n = dim_ℂ`.
(2)-(5) A complete proof for the flat torus `ℂⁿ / (ℤ + iℤ)ⁿ`, for the metric `Σ dz_j ⊗ dz̄_j`.  In the
    frame of the forms `dz̄_I` the operator `□` acts on each coefficient by `-½ Σ ∂²/∂x_i²`, where
    `x_i`, `i < 2n`, are the real coordinates.  The heat kernel is `heat n t (x - y)`.
  (2) The characters `char m` are eigenfunctions of `□` with eigenvalues `2π² Σ m_i²`.
  (3) The spectral sum `heat n t` is the sum of the Euclidean heat kernels over the lattice.
  (4) On the diagonal the expansion is `(2πt)^(-n) (1 + 0 t + 0 t² + …)`: the difference of the heat
      kernel and `(2πt)^(-n)` is `O(t^N)` for all `N`.
  (5) Off the diagonal the heat kernel is `O(t^N)` for all `N`.

Caveats: the theorem of Minakshisundaram and Pleijel in (1) is cited and not formalized, and the
symbols are given by their formulas.  The convergence of the spectral sum to the heat operator on the
torus is standard and not formalized.
-/

namespace OMA.S_mo_67719

open Complex Filter Topology Asymptotics

/-- The character `x ↦ exp (2πi Σ m_i x_i)` of the torus. -/
noncomputable def char {d : ℕ} (m : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  cexp (2 * Real.pi * I * ∑ i, (m i : ℂ) * (x i : ℂ))

/-- The operator `-½ Σ ∂²/∂x_i²`, which is `□` on the coefficient of each `dz̄_I`. -/
noncomputable def kodaira {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  -(1 / 2) * ∑ i, deriv (deriv fun s : ℝ => f (Function.update x i s)) (x i)

/-- The heat kernel of `□` on `ℂⁿ / (ℤ + iℤ)ⁿ`, as the sum over the spectrum. -/
noncomputable def heat (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) : ℂ :=
  ∑' m : Fin (2 * n) → ℤ, cexp (-(t * (2 * Real.pi ^ 2 * ∑ i, (m i : ℂ) ^ 2))) * char m x

theorem main :
    -- (1) the principal symbol of `□` is scalar
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ξ : V) (ω : ExteriorAlgebra ℂ V),
      ExteriorAlgebra.ι ℂ ξ * CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap ω +
        CliffordAlgebra.contractLeft (innerSL ℂ ξ).toLinearMap (ExteriorAlgebra.ι ℂ ξ * ω) =
          ((‖ξ‖ : ℂ) ^ 2) • ω) ∧
    -- (2) the spectrum on the torus
    (∀ (d : ℕ) (m : Fin d → ℤ) (x : Fin d → ℝ),
      kodaira (char m) x = (2 * Real.pi ^ 2 * ∑ i, (m i : ℂ) ^ 2) * char m x) ∧
    -- (3) the heat kernel as a sum over the lattice
    (∀ (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ), 0 < t →
      heat n t x = (((2 * Real.pi * t) ^ n)⁻¹ *
        ∑' l : Fin (2 * n) → ℤ, Real.exp (-(∑ i, (x i - l i) ^ 2) / (2 * t)) : ℝ)) ∧
    -- (4) the expansion on the diagonal
    (∀ n N : ℕ, (fun t : ℝ => heat n t 0 - (((2 * Real.pi * t) ^ n)⁻¹ : ℝ))
      =O[𝓝[>] 0] fun t : ℝ => t ^ N) ∧
    -- (5) off the diagonal
    (∀ (n N : ℕ) (x : Fin (2 * n) → ℝ), (∃ i, ∀ l : ℤ, x i ≠ l) →
      (fun t : ℝ => heat n t x) =O[𝓝[>] 0] fun t : ℝ => t ^ N) := by
  sorry

end OMA.S_mo_67719
