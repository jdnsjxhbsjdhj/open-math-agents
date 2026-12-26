import Mathlib

/-!
# Linear Independence and Orthogonality of Joint Hecke Eigenvectors

Source: https://mathoverflow.net/questions/348046 (question body stating the
basic sanity check of geometric Langlands that Hecke eigensheaves with
distinct eigenvalues are orthogonal).

For any field `K` (or `ℝ`/`ℂ` inner product space `E`), index set `ι` of
Hecke operators `T : ι → (V →ₗ[K] V)`, and joint eigenvectors `v_1, ..., v_m`
with pairwise distinct eigenvalue characters `χ : Fin m → (ι → K)`
(`∀ i, v i ≠ 0`, `∀ i a, T a (v i) = χ i a • v i`, and `i ≠ j → χ i ≠ χ j`),
this statement formalizes:
1. **Orthogonality under self-adjoint Hecke operators:** in any real inner
   product space `E` (`[InnerProductSpace ℝ E]`), if `T a : E →ₗ[ℝ] E` is
   symmetric (`∀ x y, inner ℝ (T a x) y = inner ℝ x (T a y)`), then any two
   joint eigenvectors `v₁, v₂` with distinct characters `χ₁ ≠ χ₂` are
   orthogonal (`inner ℝ v₁ v₂ = 0`).
2. **Linear independence of distinct eigencharacters:** over any field `K`,
   nonzero joint eigenvectors `v : Fin m → V` with pairwise distinct
   eigenvalue characters `χ : Fin m → (ι → K)` are `K`-linearly independent
   (so for finite-dimensional `V`, at most `Module.finrank K V` distinct
   eigencharacters occur!).

What is not formalized: the de Rham geometric Langlands conjecture, `D`-modules
on `Bun_G(X)`, `QCoh(Loc_{G^∨}(X))`, or integral kernels between them.

Credit: @yhay81
-/

namespace OMA.S_mo_348046

theorem main : (∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : ι → E →ₗ[ℝ] E), (∀ a x y, inner ℝ (T a x) y = inner ℝ x (T a y)) → ∀ (v₁ v₂ : E) (χ₁ χ₂ : ι → ℝ), (∀ a, T a v₁ = χ₁ a • v₁) → (∀ a, T a v₂ = χ₂ a • v₂) → χ₁ ≠ χ₂ → inner ℝ v₁ v₂ = 0) ∧ (∀ (K V ι : Type) [Field K] [AddCommGroup V] [Module K V] (T : ι → V →ₗ[K] V) (m : ℕ) (v : Fin m → V) (χ : Fin m → ι → K), (∀ i, v i ≠ 0) → (∀ i a, T a (v i) = χ i a • v i) → Function.Injective χ → LinearIndependent K v) := by sorry

end OMA.S_mo_348046
