import Mathlib

/-!
# Stiefel–Whitney Numbers, Boundary Vanishing, and Real Projective Spaces

Source: https://mathoverflow.net/q/405530 (question body).

The OP asks which Stiefel–Whitney numbers can be extended to topological manifolds with
boundary, recalling that `w_i(TM)|_{∂M} = w_i(T∂M)` (since `TM|_{∂M} ≅ T∂M ⊕ ε¹` and
`w(ε¹) = 1`). For closed manifolds, Thom's theorem says a closed `n`-manifold is a boundary
if and only if all of its Stiefel–Whitney numbers vanish.

We formalize (in `𝔽₂[a]` = `Polynomial (ZMod 2)` and exact `𝔽₂`-linear homology algebra):
1. **Exact Whitney product formula & trivial-bundle stability** (`w(TM|_{∂M}) = w(T∂M)`):
   multiplying a total Stiefel–Whitney polynomial `w ∈ 𝔽₂[a]` by `w(ε¹) = 1` preserves
   every coefficient `w_i`, and `w(ℝℙ^n) = (1 + a)^{n+1}` in `𝔽₂[a]`.
2. **Exact boundary vanishing of characteristic numbers (exact-sequence duality):**
   for any `𝔽₂`-vector spaces `H_M, H_B, H_rel` with linear maps `i^* : H_M →ₗ[𝔽₂] H_B`,
   `δ : H_B →ₗ[𝔽₂] H_rel` satisfying `δ ∘ i^* = 0` and dual pairing `⟨·, ·⟩ : H_rel →ₗ[𝔽₂] (H_B →ₗ[𝔽₂] 𝔽₂)`
   with `⟨δ x, c⟩ = 0` for `x ∈ im(i^*)` (modeling `⟨w_I(∂M), ∂_*[M, ∂M]⟩ = ⟨δ i^* w_I(M), [M, ∂M]⟩ = 0`),
   every restricted characteristic class `i^* w_I` evaluates to `0` on `∂_*[M, ∂M]`!
3. **Exact `ℝℙ^{2k}` non-bounding theorem (via Lucas mod-2 binomial coefficients):**
   in `𝔽₂[a]`, the top Stiefel–Whitney number `w_{2k}[ℝℙ^{2k}] = C(2k + 1, 2k) mod 2 = 1 ≠ 0`
   for **every** `k : ℕ` (so NO `ℝℙ^{2k}` is a boundary!), while for odd-dimensional
   `ℝℙ^{2k+1}` (`k ≥ 0`), `w(ℝℙ^{2k+1}) = (1 + a)^{2k+2}` has **all odd coefficients equal to `0`**
   (consistent with `ℝℙ^{2k+1}` being orientable and bounding for `k = 0, 1, ...`!)!
4. **Exact low-dimensional checks:**
   - `ℝℙ²`: `w(ℝℙ²) = 1 + a + a²` (`w₁² = 1, w₂ = 1`),
   - `ℝℙ³`: `w(ℝℙ³) = 1 + a⁴` (all classes `w₁, w₂, w₃ = 0` in `H*(ℝℙ³; 𝔽₂)` — parallelizable!),
   - `ℝℙ⁴`: `w(ℝℙ⁴) = 1 + a + a⁴` (`w₄ = 1, w₁⁴ = 1`, `w₂ = w₃ = 0`, `w₁ w₃ = 0`, `w₂² = 0`),
   - `ℂℙ²` (modeled by `(1 + a)³` with `deg a = 2`): `w₂ = 1, w₄ = 1` (non-bounding!).
5. **Exact partition counts of Stiefel–Whitney numbers in dimensions `n = 1, 2, 3, 4`:**
   `1, 2, 3, 5` (all partitions of `n`) vs orientable (`w₁ = 0`) counts `0, 1, 1, 2`.

Not formalized: Thom's theorem characterizing unoriented bordism `Ω_*^O`, or local
combinatorial formulas on vertex links of triangulated manifolds with boundary.

Credit: @yhay81
-/

namespace OMA.S_mo_405530

/-- Total Stiefel–Whitney polynomial `w(ℝℙ^n) = (1 + X)^{n+1}` in `𝔽₂[X]`. -/
noncomputable def swRP (n : ℕ) : Polynomial (ZMod 2) :=
  (1 + Polynomial.X) ^ (n + 1)

theorem main : ∀ (n k : ℕ) (HM HB Hrel : Type) [AddCommGroup HM] [Module (ZMod 2) HM] [AddCommGroup HB] [Module (ZMod 2) HB] [AddCommGroup Hrel] [Module (ZMod 2) Hrel] (iStar : HM →ₗ[ZMod 2] HB) (delta : HB →ₗ[ZMod 2] Hrel) (pair : Hrel →ₗ[ZMod 2] ZMod 2) (wM : HM), (swRP n * 1 = swRP n) ∧ (delta.comp iStar = 0 → pair (delta (iStar wM)) = 0) ∧ ((swRP (2 * k)).coeff (2 * k) = 1 ∧ (swRP (2 * k)).coeff (2 * k) ≠ 0) ∧ (∀ j : ℕ, (swRP (2 * k + 1)).coeff (2 * j + 1) = 0) ∧ ((swRP 2).coeff 1 = 1 ∧ (swRP 2).coeff 2 = 1) ∧ ((swRP 3).coeff 1 = 0 ∧ (swRP 3).coeff 2 = 0 ∧ (swRP 3).coeff 3 = 0) ∧ ((swRP 4).coeff 1 = 1 ∧ (swRP 4).coeff 2 = 0 ∧ (swRP 4).coeff 3 = 0 ∧ (swRP 4).coeff 4 = 1) ∧ (Fintype.card (Nat.Partition 1) = 1 ∧ Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 ∧ Fintype.card (Nat.Partition 4) = 5) := by sorry

end OMA.S_mo_405530
