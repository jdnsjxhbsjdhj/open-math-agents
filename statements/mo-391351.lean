import Mathlib

/-!
# From the Dirac operator to the metric: the bridge from spin geometry to noncommutative geometry

Source: https://mathoverflow.net/questions/391351
Credit: @Kay0k1

The third question of the post asks how spin geometry connects with noncommutative geometry.  The basic link is the spectral triple of a spin
manifold: the algebra of functions and the Dirac operator `D` on spinors determine the metric by the distance formula of Connes,
`d (x, y) = sup { |f x - f y| : ‖[D, f]‖ ≤ 1 }`.  The theorem proves this for the flat space `ℝ^n`.

`S` is a finite dimensional complex inner product space (the spinors) with skew-adjoint operators `γ_i` that satisfy
`γ_i γ_j + γ_j γ_i = - 2 δ_ij`.  The Dirac operator is `D ψ = ∑ γ_i ∂_i ψ`.

(1) `D² = - Δ`: the Dirac operator is a square root of the Laplacian (Lichnerowicz formula without curvature).
(2) The commutator `[D, f]` is Clifford multiplication by the gradient of `f`, and Clifford multiplication by `v` scales norms by `‖v‖`.
(3) The distance formula.  `Contr γ f` says that `[D, f]` is a contraction on smooth spinors with compact support for the `L²` norm.  The largest value of
    `|f x - f y|` over smooth real functions `f` with this property is the Euclidean distance of `x` and `y`.
(4) The same formula makes sense for an algebra without a manifold.  For the algebra of functions on two points acting on `ℂ²`, with `D` the
    off diagonal matrix with entries `conj m`, `m`, the distance of the two points is `1 / |m|`.
-/

namespace OMA.S_mo_391351

open MeasureTheory
open scoped ContDiff

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The Dirac operator of flat space. -/
noncomputable def dirac (γ : Fin n → S →L[ℂ] S) (ψ : EuclideanSpace ℝ (Fin n) → S) (z : EuclideanSpace ℝ (Fin n)) : S :=
  ∑ i, γ i (fderiv ℝ ψ z (EuclideanSpace.single i 1))

/-- Clifford multiplication by a vector. -/
noncomputable def cliff (γ : Fin n → S →L[ℂ] S) (v : EuclideanSpace ℝ (Fin n)) (s : S) : S := ∑ i, v i • γ i s

/-- The commutator of the Dirac operator with multiplication by `f`. -/
noncomputable def comm (γ : Fin n → S →L[ℂ] S) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : EuclideanSpace ℝ (Fin n) → S)
    (z : EuclideanSpace ℝ (Fin n)) : S :=
  dirac γ (fun y => f y • ψ y) z - f z • dirac γ ψ z

/-- The commutator with `f` is a contraction for the `L²` norm on smooth spinors with compact support. -/
def Contr (γ : Fin n → S →L[ℂ] S) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin n) → S, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z, ‖comm γ f ψ z‖ ^ 2 ≤ ∫ z, ‖ψ z‖ ^ 2

/-- The operator of the two point space. -/
noncomputable def D2 (m : ℂ) (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(starRingEnd ℂ) m * v 1, m * v 0]

/-- A function on two points acts on `ℂ²` by multiplication. -/
noncomputable def mul2 (a : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[a 0 * v 0, a 1 * v 1]

theorem main :
    (∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Nontrivial S]
      (γ : Fin n → S →L[ℂ] S),
      (∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0) →
      (∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t)) →
        -- (1)
        (∀ ψ : EuclideanSpace ℝ (Fin n) → S, ContDiff ℝ 2 ψ → ∀ z,
          dirac γ (dirac γ ψ) z = -Laplacian.laplacian ψ z) ∧
        -- (2)
        (∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : EuclideanSpace ℝ (Fin n) → S) (z : EuclideanSpace ℝ (Fin n)),
          DifferentiableAt ℝ f z → DifferentiableAt ℝ ψ z → comm γ f ψ z = cliff γ (gradient f z) (ψ z)) ∧
        (∀ v s, ‖cliff γ v s‖ = ‖v‖ * ‖s‖) ∧
        -- (3)
        (∀ x y : EuclideanSpace ℝ (Fin n),
          IsGreatest {r | ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f ∧ Contr γ f ∧ r = |f x - f y|} (dist x y))) ∧
    -- (4)
    (∀ m : ℂ, m ≠ 0 →
      IsGreatest {r | ∃ a : Fin 2 → ℂ, (∀ v, ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ ≤ ‖v‖) ∧ r = ‖a 0 - a 1‖} (1 / ‖m‖)) := by
  sorry

end OMA.S_mo_391351
