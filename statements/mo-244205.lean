import Mathlib

/-!
# Simultaneous Eigenspaces of Commuting Operators and Orthogonality

Source: https://mathoverflow.net/questions/244205 (question body on the
spectral decomposition of `L^2_0(τ)` on `SL(n, ℤ) \ SL(n, ℝ)` into simultaneous
eigenspaces of the commuting bi-invariant differential operators `Δ_1, …, Δ_{n-1}`).

For any field `K`, vector space `V`, index type `ι`, and family of linear
operators `Δ : ι → (V →ₗ[K] V)`, define the simultaneous eigenspace for
`λ : ι → K` by `E_λ := ⋂ i, LinearMap.ker (Δ i - λ i • LinearMap.id)`.
This statement formalizes:
1. **Stability under commuting operators:** if `T : V →ₗ[K] V` commutes with
   every `Δ i` (`∀ i, T.comp (Δ i) = (Δ i).comp T`), then `T` preserves `E_λ`
   (`∀ v ∈ E_λ, T v ∈ E_λ`); in particular, if the `Δ i` pairwise commute, then
   every `Δ j` preserves every `E_λ`.
2. **Orthogonality of distinct simultaneous eigenspaces:** for any symmetric
   bilinear form `B : V →ₗ[K] V →ₗ[K] K` under which every `Δ i` is symmetric
   (`∀ i u v, B (Δ i u) v = B u (Δ i v)`), if `u ∈ E_λ` and `v ∈ E_μ` with
   `λ ≠ μ`, then `B u v = 0`.

What is not formalized: Hilbert spaces, `L^2_0(SL(n, ℤ) \ SL(n, ℝ))`, invariant
differential operators, or `SO(n, ℝ)`-isotypic decompositions.

Credit: @yhay81
-/

namespace OMA.S_mo_244205

theorem main : ∀ (K V ι : Type) [Field K] [AddCommGroup V] [Module K V] (Δ : ι → (V →ₗ[K] V)) (ev : ι → K), let E (f : ι → K) : Submodule K V := ⨅ i : ι, LinearMap.ker (Δ i - f i • LinearMap.id); (∀ T : V →ₗ[K] V, (∀ i : ι, T.comp (Δ i) = (Δ i).comp T) → ∀ v : V, v ∈ E ev → T v ∈ E ev) ∧ ((∀ i j : ι, (Δ i).comp (Δ j) = (Δ j).comp (Δ i)) → ∀ j : ι, ∀ v : V, v ∈ E ev → Δ j v ∈ E ev) ∧ (∀ (B : V →ₗ[K] V →ₗ[K] K) (ev' : ι → K), (∀ i u v, B (Δ i u) v = B u (Δ i v)) → ev ≠ ev' → ∀ u v : V, u ∈ E ev → v ∈ E ev' → B u v = 0) := by sorry

end OMA.S_mo_244205
