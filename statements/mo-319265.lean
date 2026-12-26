import Mathlib

/-!
# Self-Adjoint Fredholm Family Index, APS Suspension, and Split K-Theory Sequence

Source: https://mathoverflow.net/q/319265 (question body and comment C0).

The question concerns defining the analytic index `ind(D) ∈ K^{-1}(B)` of a
family of self-adjoint Fredholm operators parameterized by a compact space `B`,
via the Atiyah-Patodi-Singer suspended operator `D_θ` and the split kernel
`ker(i^* : K^0(S^1 × B) → K^0(B)) ≅ K^{-1}(B)`. Comment C0 remarks on the
vanishing of cup products of odd classes.

We formalize the four concrete algebraic building blocks:
1. Split exact sequence decomposition: for any `R`-linear maps `r : M →ₗ[R] N`
   and `s : N →ₗ[R] M` with `r.comp s = id` (the model of `i^*` and `π^*`),
   the map `m ↦ (r m, m - s (r m))` is an `R`-linear equivalence
   `M ≃ₗ[R] N × LinearMap.ker r`.
2. APS suspended Hermitian operator: for any finite Hermitian matrix
   `A : Matrix (Fin n) (Fin n) ℂ` (`Aᴴ = A`) and real parameter `θ : ℝ`, the
   block matrix `D_θ = [[0, A - iθI], [A + iθI, 0]]` on `Fin n ⊕ Fin n` is
   Hermitian, its square is the block-diagonal matrix `[[A^2 + θ^2 I, 0], [0, A^2 + θ^2 I]]`,
   and for every `θ ≠ 0` the vector `v` in `ker(D_θ)` must vanish (invertible
   suspension even when `ker A ≠ 0`).
3. Reality of eigenvalues and zero finite-dimensional Fredholm index for
   Hermitian matrices: if `Aᴴ = A` and `A.mulVec v = μ • v` with `v ≠ 0`, then
   `μ.im = 0`; and `Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
   Module.finrank ℂ (LinearMap.ker Aᴴ.mulVecLin)` (vanishing index difference).
4. Graded-commutative odd-class square vanishing: in any ring `R` where `2` is
   a unit (or cancelled: `∀ x, 2 * x = 0 → x = 0`), any element `u`
   anticommuting with itself (`u * u = -(u * u)`) satisfies `u * u = 0`, and any
   two anticommuting elements satisfy `(u + v) * (u + v) = u * u + v * v`.

Not stated: infinite-dimensional Fredholm operators on Hilbert bundles,
Atiyah-Patodi-Singer spectral flow, topological `K^0`/`K^{-1}`, and spin Dirac
operators on proper submersions, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_319265

universe u v w

/-- APS suspended block operator `[[0, A - iθI], [A + iθI, 0]]` on `Fin n ⊕ Fin n`. -/
def apsSuspend {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 (A - (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (A + (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) 0

theorem main : (∀ (R : Type u) (M : Type v) (N : Type w) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (r : M →ₗ[R] N) (s : N →ₗ[R] M), r.comp s = LinearMap.id → ∃ e : M ≃ₗ[R] N × LinearMap.ker r, ∀ m : M, (e m).1 = r m ∧ ((e m).2 : M) = m - s (r m)) ∧ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ), A.IsHermitian → (apsSuspend A θ).IsHermitian ∧ apsSuspend A θ * apsSuspend A θ = Matrix.fromBlocks (A * A + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 0 (A * A + ((θ : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧ (θ ≠ 0 → ∀ v : Fin n ⊕ Fin n → ℂ, (apsSuspend A θ).mulVec v = 0 → v = 0)) ∧ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.mulVec v = μ • v → μ.im = 0) ∧ Module.finrank ℂ (LinearMap.ker A.mulVecLin) = Module.finrank ℂ (LinearMap.ker A.conjTranspose.mulVecLin)) ∧ (∀ (R : Type u) [Ring R], (∀ x : R, (2 : R) * x = 0 → x = 0) → ∀ u v : R, u * u = -(u * u) → u * v = -(v * u) → u * u = 0 ∧ (u + v) * (u + v) = u * u + v * v) := by sorry

end OMA.S_mo_319265
