import Mathlib

/-!
# Immersions coming from projecting away from a line

Source: https://mathoverflow.net/questions/264140
Credit: @SirMacke

Let `M` be a compact `n`-manifold embedded in `ℝ^{2n}`, `n ≠ 1`. The Gauss-type map
`F : S(TM) → ℝP^{2n-1}` sends a unit tangent vector to the line it spans; projecting away from a
line `l` is an immersion `M → ℝ^{2n-1}` iff `l ∉ im F`. The first (main) question of the source:

  Does there exist an embedding `M → ℝ^{2n}` so that `F` is not surjective?

i.e. is there a smooth embedding `e : M → ℝ^{2n}` and a line `l` such that the projection
`ℝ^{2n} → ℝ^{2n}/l ≅ ℝ^{2n-1}` composed with `e` is an immersion. We encode "projection away from
a line" as a surjective linear map `P : ℝ^{2n} → ℝ^{2n-1}` (its kernel is then a line, and every
such projection is of this form up to a linear isomorphism of the target, which does not affect
being an immersion).

Conventions: "manifold" = Hausdorff smooth (`C^∞`) manifold without boundary modelled on `ℝ^n`;
"embedding" = smooth embedding (`Manifold.IsSmoothEmbedding`). The source excludes `n = 1`; the
case `n = 0` is degenerate (`ℝ^0` contains no line), so the statement is for `n ≥ 2`.
The hypothesis that `M` embeds in `ℝ^{2n}` is part of the source's setup (it always holds by
Whitney's embedding theorem). The source's second, open-ended question (what can be said about
the topology / degree of `F`) is not formalized here.
-/

namespace OMA.S_mo_264140

open Manifold
open scoped ContDiff

/-- MO 264140 (first question): every compact smooth `n`-manifold (`n ≥ 2`) embedded in
`ℝ^{2n}` admits a smooth embedding into `ℝ^{2n}` whose projection away from some line is an
immersion into `ℝ^{2n-1}`. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      (∃ e₀ : M → EuclideanSpace ℝ (Fin (2 * n)),
          IsSmoothEmbedding (𝓡 n) (𝓡 (2 * n)) ∞ e₀) →
      ∃ e : M → EuclideanSpace ℝ (Fin (2 * n)),
        IsSmoothEmbedding (𝓡 n) (𝓡 (2 * n)) ∞ e ∧
        ∃ P : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n - 1)),
          Function.Surjective P ∧ IsImmersion (𝓡 n) (𝓡 (2 * n - 1)) ∞ (P ∘ e) := by
  sorry

end OMA.S_mo_264140
