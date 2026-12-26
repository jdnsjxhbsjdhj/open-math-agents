import Mathlib

/-!
# Simplicial-Complex Chromated Open Stiefel Manifolds V_K(ℝⁿ)

Source: https://mathoverflow.net/q/217925 (question body).

Given an abstract simplicial complex `K` on vertex set `{1, ..., k}` (`Fin k`), the OP
defines the "simplicial complex chromated open Stiefel manifold":
`V_K(ℝⁿ) = {(v₁, ..., v_k) ∈ (ℝⁿ)^k | {v_i : i ∈ σ} is ℝ-linearly independent ∀ σ ∈ K}`.

We formalize (for arbitrary `k, n : ℕ` and arbitrary simplicial complex `K : Set (Finset (Fin k))`):
1. **Monotonicity:** if `K₁ ⊆ K₂`, then `V_{K₂}(ℝⁿ) ⊆ V_{K₁}(ℝⁿ)`.
2. **Exact extreme cases:**
   - Discrete complex `K = { {i} | i ∈ Fin k }`: `V_K(ℝⁿ) = {(v₁, ..., v_k) | ∀ i, v_i ≠ 0}`
     (i.e. `(ℝⁿ \ {0})^k`).
   - Full simplex `K = Set.univ` (all subsets of `Fin k`): `V_K(ℝⁿ)` is the classical
     non-compact Stiefel manifold `V_k(ℝⁿ) = {v | LinearIndependent ℝ v}`, which is
     nonempty if and only if `k ≤ n`!
3. **Exact clique-number nonemptiness theorem (via the moment/Vandermonde curve!):**
   `V_K(ℝⁿ)` is nonempty **if and only if** every simplex `σ ∈ K` satisfies `σ.card ≤ n`!
   (Sufficiency uses the explicit Vandermonde vectors `v_i(j) = (i : ℝ)^j`, whose every
   `≤ n`-element subset is linearly independent!)
4. **Symmetry actions (for the Grassmannian variant in Q3):**
   - Left `GL(n, ℝ)`-equivariance: any `g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)` maps `V_K(ℝⁿ)`
     into `V_K(ℝⁿ)`.
   - Diagonal `(ℝ×)^k`-scaling invariance: scaling each `v_i` by any nonzero `λ_i ∈ ℝ`
     preserves `V_K(ℝⁿ)` (so `V_K(ℝⁿ)` descends to a configuration space in `(ℙ^{n-1}(ℝ))^k`).

Not formalized: the mod-`p` cohomology ring `H*(V_K(ℝⁿ); 𝔽_p)` asked about in Q2 or the
literature survey in Q1.

Credit: @yhay81
-/

namespace OMA.S_mo_217925

/-- The simplicial-complex chromated open Stiefel space `V_K(ℝⁿ)`. -/
def simStiefel {k : ℕ} (n : ℕ) (K : Set (Finset (Fin k))) : Set (Fin k → Fin n → ℝ) :=
  {v | ∀ σ ∈ K, LinearIndependent ℝ (fun i : σ => v i.1)}

theorem main : ∀ (k n : ℕ) (K₁ K₂ : Set (Finset (Fin k))) (v : Fin k → Fin n → ℝ) (g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (c : Fin k → ℝ), (K₁ ⊆ K₂ → simStiefel n K₂ ⊆ simStiefel n K₁) ∧ (simStiefel n {σ : Finset (Fin k) | σ.card = 1} = {w | ∀ i : Fin k, w i ≠ 0}) ∧ (simStiefel (k := k) n Set.univ = {w | LinearIndependent ℝ w}) ∧ ((simStiefel (k := k) n Set.univ).Nonempty ↔ k ≤ n) ∧ ((simStiefel n K₁).Nonempty ↔ ∀ σ ∈ K₁, σ.card ≤ n) ∧ (v ∈ simStiefel n K₁ → (fun i => g (v i)) ∈ simStiefel n K₁) ∧ (v ∈ simStiefel n K₁ → (∀ i, c i ≠ 0) → (fun i => c i • v i) ∈ simStiefel n K₁) := by sorry

end OMA.S_mo_217925
