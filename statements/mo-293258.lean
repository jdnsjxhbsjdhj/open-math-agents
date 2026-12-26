import Mathlib

/-!
# Galois Permutation of Connected Components of a Hodge Locus

Source: https://mathoverflow.net/questions/293258 (question body on the locus
of Hodge classes `Hdg^{p,p}_{X/S}` and whether the `Gal(ℚ̄/ℚ)` action sends
connected components into `Hdg^{p,p}_{X/S}`).

For a group `G` acting by homeomorphisms on a topological space `X` (modeling
`Gal(ℚ̄/ℚ)` acting on a variety) and preserving a subset `H ⊆ X` (modeling
`Hdg^{p,p}_{X/S}`):
1. For every `g : G` and `x ∈ H`, the image `g • '' connectedComponentIn H x`
   equals `connectedComponentIn H (g • x)` and is contained in `H`.
2. In particular, `G` permutes the connected components of `H`.
3. Finite-orbit criterion: if the stabilizer of `x` has finite index in `G`
   (`Finite (G ⧸ MulAction.stabilizer G x)`), then the `G`-orbit of `x` is
   finite (and every `g • x` lies in `H`).

What is not formalized: Deligne–Cattani–Kaplan algebraicity of the Hodge locus,
definability over `ℚ̄`, or absolute Hodge conjectures.

Credit: @yhay81
-/

namespace OMA.S_mo_293258

theorem main : ∀ (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (H : Set X), (∀ g : G, ∀ x ∈ H, g • x ∈ H) → (∀ g : G, ∀ x ∈ H, (fun y ↦ g • y) '' connectedComponentIn H x = connectedComponentIn H (g • x) ∧ (fun y ↦ g • y) '' connectedComponentIn H x ⊆ H) ∧ (∀ x ∈ H, Finite (G ⧸ MulAction.stabilizer G x) → (MulAction.orbit G x).Finite ∧ MulAction.orbit G x ⊆ H) := by sorry

end OMA.S_mo_293258
