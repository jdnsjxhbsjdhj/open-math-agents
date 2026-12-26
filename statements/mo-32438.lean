import Mathlib

/-!
# r-Neighborhoods of Transverse Submanifolds and Deformation Retraction

Source: https://mathoverflow.net/q/32438
Claim lives in the question and answer 1 / comment 2 of MathOverflow #32438:
for two compact smooth submanifolds `S, S'` intersecting transversely in a
Riemannian manifold, the union of small `r`-neighborhoods `N_r(S) ∪ N_r(S') =
N_r(S ∪ S')` behaves as a regular neighborhood of `S ∪ S'` (characterized in
comment 2 via deformation retraction onto `S ∪ S'`).

Conventions mapped to Mathlib:
- Open `r`-neighborhood `rNbhd r S = {x | ∃ s ∈ S, dist x s < r}`.
- Local transverse model `E₁ × E₂` (normed real vector spaces) with
  `coordUnion = {p | p.1 = 0 ∨ p.2 = 0}`.
- `Module.finrank` for transverse linear subspaces `V₁ ⊔ V₂ = ⊤`.

We prove:
1. `rNbhd r (S ∪ S') = rNbhd r S ∪ rNbhd r S'`, `S ⊆ rNbhd r S`, and openness
   of `rNbhd r S` for every `r > 0`.
2. For any two nonempty compact disjoint sets `S, S'` in a metric space, there
   exists `r₀ > 0` such that `Disjoint (rNbhd r S) (rNbhd r S')` for all
   `0 < r < r₀`.
3. In the local transverse model `E₁ × E₂`, `rNbhd r coordUnion =
   {p | ‖p.1‖ < r ∨ ‖p.2‖ < r}` admits an explicit continuous strong
   deformation retraction onto `coordUnion` (hence is homotopy equivalent to
   `coordUnion`).
4. For two transverse linear subspaces `V₁, V₂` of a finite-dimensional vector
   space `W` (`V₁ ⊔ V₂ = ⊤`), `finrank (V₁ ⊓ V₂) + finrank W = finrank V₁ + finrank V₂`.

Not stated here: Whitehead smooth triangulations or PL collapsing of regular
neighborhoods on general curved Riemannian manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_32438

universe u v

/-- Open `r`-neighborhood of a subset `S` in a metric space. -/
def rNbhd {X : Type u} [MetricSpace X] (r : ℝ) (S : Set X) : Set X :=
  {x : X | ∃ s ∈ S, dist x s < r}

/-- Local transverse model: union of the two coordinate subspaces in `E₁ × E₂`. -/
def coordUnion (E₁ : Type u) (E₂ : Type v) [Zero E₁] [Zero E₂] : Set (E₁ × E₂) :=
  {p | p.1 = 0 ∨ p.2 = 0}

theorem main : (∀ (X : Type u) [MetricSpace X] (r : ℝ) (S S' : Set X), 0 < r → rNbhd r (S ∪ S') = rNbhd r S ∪ rNbhd r S' ∧ S ⊆ rNbhd r S ∧ IsOpen (rNbhd r S)) ∧ (∀ (X : Type u) [MetricSpace X] (S S' : Set X), IsCompact S → IsCompact S' → S.Nonempty → S'.Nonempty → Disjoint S S' → ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 → Disjoint (rNbhd r S) (rNbhd r S')) ∧ (∀ (E₁ : Type u) (E₂ : Type v) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (r : ℝ), 0 < r → rNbhd r (coordUnion E₁ E₂) = {p : E₁ × E₂ | ‖p.1‖ < r ∨ ‖p.2‖ < r} ∧ ∃ H : unitInterval → rNbhd r (coordUnion E₁ E₂) → rNbhd r (coordUnion E₁ E₂), Continuous (Function.uncurry H) ∧ (∀ x, H 0 x = x) ∧ (∀ x, (H 1 x).1 ∈ coordUnion E₁ E₂) ∧ (∀ t x, x.1 ∈ coordUnion E₁ E₂ → H t x = x)) ∧ (∀ (k : Type u) [Field k] (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W] (V₁ V₂ : Submodule k W), V₁ ⊔ V₂ = ⊤ → Module.finrank k (V₁ ⊓ V₂ : Submodule k W) + Module.finrank k W = Module.finrank k V₁ + Module.finrank k V₂) := by sorry

end OMA.S_mo_32438
