import Mathlib

/-!
# Semigroup domination for bundle heat kernels, discrete model

Source: https://mathoverflow.net/questions/310500
Credit: @Kay0k1

The positivity of the scalar heat kernel has no literal analogue in a
Hermitian bundle, but it survives as domination (Kato, Hess-Schrader-
Uhlenbrock): the bundle heat flow of s is pointwise dominated in norm by the
scalar heat flow of the norm of s. main proves this in a discrete-time model:
sections over finitely many points with fibre a complex inner product space
E, a step operator with nonnegative weights W and isometric parallel
transports U i j, and the scalar step with the same weights. The scalar
semigroup preserves nonnegativity, and for every k the k-th power of the
twisted step is dominated in norm by the k-th power of the scalar step
applied to the pointwise norm. Discrete model only; the continuous heat
kernel on noncompact Riemannian manifolds is not formalized.
-/

namespace OMA.S_mo_310500

/-- One step of the twisted walk on sections of a bundle with fibre E over the
vertices Fin n: weights W and parallel transports U i j (linear isometries). -/
noncomputable def twist {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℂ] E)) (v : Fin n → E) : Fin n → E :=
  fun i => ∑ j, (W i j : ℂ) • U i j (v j)

/-- One step of the scalar walk with the same weights. -/
def scal {n : ℕ} (W : Fin n → Fin n → ℝ) (f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, W i j * f j

theorem main : ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℂ] E)),
    (∀ i j, 0 ≤ W i j) →
    (∀ (k : ℕ) (f : Fin n → ℝ), (∀ i, 0 ≤ f i) → ∀ i, 0 ≤ (scal W)^[k] f i) ∧
    (∀ (k : ℕ) (v : Fin n → E) (i : Fin n),
      ‖(twist W U)^[k] v i‖ ≤ (scal W)^[k] (fun j => ‖v j‖) i) := by
  sorry

end OMA.S_mo_310500
