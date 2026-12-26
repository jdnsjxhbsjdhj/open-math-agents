import Mathlib

/-!
# The conifold `z₁z₂ = z₃z₄`, its two `U(1)` Kähler reductions, Segre `ℙ¹ × ℙ¹`, and Eguchi-Hanson `T*ℙ¹`

Source: https://mathoverflow.net/questions/474316
- Question body: Relates the Eguchi-Hanson metric on `Tot(K_{ℙ¹}) = T*ℙ¹` (from Calabi's
  construction) to the conifold `z₁z₂ = z₃z₄` in `ℂ⁴` via two different `U(1)` Kähler
  reductions: the diagonal action `(e^{iφ}, e^{iφ}, e^{iφ}, e^{iφ})` yields the Segre
  embedding `ℙ¹ × ℙ¹ ⊂ ℙ³`, while the opposite-weight action produces the small resolution
  over `ℙ¹` (and the slice `z₃ = z₄` yields the `A₁` cone `ℂ²/ℤ₂` and `O(-2) → ℙ¹`).

Formalized as exact self-contained theorems over `ℂ`:
1. Both `U(1)` actions `rhoDiag u (z₁,z₂,z₃,z₄) = (u z₁, u z₂, u z₃, u z₄)` and
   `rhoOpp u (z₁,z₂,z₃,z₄) = (u z₁, u⁻¹ z₂, u z₃, u⁻¹ z₄)` (for `u ∈ ℂˣ`, in particular
   `‖u‖ = 1`) preserve the conifold `conifold = {z | z₁ z₂ = z₃ z₄}`, commute with each other,
   and preserve their respective moment maps `muDiag z = ‖z₁‖² + ‖z₂‖² + ‖z₃‖² + ‖z₄‖²`
   and `muOpp z = ‖z₁‖² + ‖z₃‖² - ‖z₂‖² - ‖z₄‖²` when `‖u‖ = 1`.
2. First reduction (Segre embedding `ℙ¹ × ℙ¹ ↪ ℙ³`): the map
   `segre (x₀, x₁) (y₀, y₁) = (x₀ y₀, x₁ y₁, x₀ y₁, x₁ y₀)` maps `ℂ² × ℂ²` onto the entire
   conifold `conifold`, satisfies `muDiag (segre x y) = (‖x₀‖² + ‖x₁‖²)(‖y₀‖² + ‖y₁‖²)`,
   is invariant under `(u • x, u⁻¹ • y)`, and identifies fibers on `(ℂ² \ {0}) × (ℂ² \ {0})`
   precisely up to `(λ • x, μ • y)` (`λ, μ ∈ ℂˣ`).
3. Second reduction (small resolution `Tot(O(-1) ⊕ O(-1) → ℙ¹)`): on any positive level set
   `{z ∈ conifold | muOpp z = r}` (`r > 0`), `(z₁, z₃) ≠ 0` everywhere (no base locus),
   the ratio `[z₁ : z₃]` equals `[z₄ : z₂]` whenever both are nonzero, is invariant under
   `rhoOpp`, and the chart fiber coordinates `(z₁, z₄)` on `z₁ ≠ 0` and `(z₃, z₂)` on `z₃ ≠ 0`
   transform by `(z₃, z₂) = (z₃ / z₁) • (z₁, z₄)` (transition function of `O(-1) ⊕ O(-1) → ℙ¹`).
4. Slice `z₃ = z₄` (`A₁` quadric cone `z₁ z₂ = z₃²` and canonical bundle `K_{ℙ¹} ≅ O(-2)`):
   the Veronese map `veronese (x₀, x₁) = (x₀², x₁², x₀ x₁)` maps `ℂ²` onto
   `{(z₁, z₂, z₃) ∈ ℂ³ | z₁ z₂ = z₃²}` with exact fiber `{±x}`, and on the slice
   `z₃ = z₄` the affine chart transition for the canonical bundle `T*ℙ¹` obeys
   `dw = -(1/t²) dt` (degree `-2`).

Not formalized: Riemannian/Kähler metrics, Ricci-flatness, `SU(n+1)` holonomy, or Calabi's
explicit ODE solution on `Tot(K_{ℂℙ^n})`.

Credit: @yhay81
-/

namespace OMA.S_mo_474316

/-- The conifold hypersurface `{z ∈ ℂ⁴ | z₁ z₂ = z₃ z₄}`. -/
def conifold (z : ℂ × ℂ × ℂ × ℂ) : Prop :=
  z.1 * z.2.1 = z.2.2.1 * z.2.2.2

/-- Diagonal `ℂˣ`-action on `ℂ⁴` (projectivization giving Segre `ℙ¹ × ℙ¹ ⊂ ℙ³`). -/
def rhoDiag (u : ℂ) (z : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (u * z.1, u * z.2.1, u * z.2.2.1, u * z.2.2.2)

/-- Opposite-weight `ℂˣ`-action on `ℂ⁴` (small resolution / Eguchi-Hanson reduction). -/
noncomputable def rhoOpp (u : ℂ) (z : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (u * z.1, u⁻¹ * z.2.1, u * z.2.2.1, u⁻¹ * z.2.2.2)

/-- Moment map for the diagonal `U(1)`-action. -/
noncomputable def muDiag (z : ℂ × ℂ × ℂ × ℂ) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2.1‖ ^ 2 + ‖z.2.2.2‖ ^ 2

/-- Moment map for the opposite-weight `U(1)`-action. -/
noncomputable def muOpp (z : ℂ × ℂ × ℂ × ℂ) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2.2.1‖ ^ 2 - ‖z.2.1‖ ^ 2 - ‖z.2.2.2‖ ^ 2

/-- Segre map `ℂ² × ℂ² → ℂ⁴`, `(x, y) ↦ (x₀ y₀, x₁ y₁, x₀ y₁, x₁ y₀)`. -/
def segre (x y : ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (x.1 * y.1, x.2 * y.2, x.1 * y.2, x.2 * y.1)

/-- Degree-2 Veronese map `ℂ² → ℂ³` onto the `A₁` cone `z₁ z₂ = z₃²`. -/
def veronese (x : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (x.1 ^ 2, x.2 ^ 2, x.1 * x.2)

theorem main : (∀ u : ℂ, u ≠ 0 → ∀ z : ℂ × ℂ × ℂ × ℂ, (conifold z → conifold (rhoDiag u z) ∧ conifold (rhoOpp u z)) ∧ (∀ v : ℂ, rhoDiag u (rhoOpp v z) = rhoOpp v (rhoDiag u z)) ∧ (‖u‖ = 1 → muDiag (rhoDiag u z) = muDiag z ∧ muOpp (rhoOpp u z) = muOpp z)) ∧ (∀ z : ℂ × ℂ × ℂ × ℂ, conifold z ↔ ∃ x y : ℂ × ℂ, segre x y = z) ∧ (∀ x y : ℂ × ℂ, muDiag (segre x y) = (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)) ∧ (∀ x₁ y₁ x₂ y₂ : ℂ × ℂ, x₁ ≠ 0 → y₁ ≠ 0 → x₂ ≠ 0 → y₂ ≠ 0 → ((∃ c : ℂ, c ≠ 0 ∧ segre x₂ y₂ = rhoDiag c (segre x₁ y₁)) ↔ (∃ lam μ : ℂ, lam ≠ 0 ∧ μ ≠ 0 ∧ x₂ = (lam * x₁.1, lam * x₁.2) ∧ y₂ = (μ * y₁.1, μ * y₁.2)))) ∧ (∀ r : ℝ, 0 < r → ∀ z : ℂ × ℂ × ℂ × ℂ, conifold z → muOpp z = r → (z.1 ≠ 0 ∨ z.2.2.1 ≠ 0) ∧ (z.1 ≠ 0 → z.2.1 ≠ 0 → z.2.2.1 / z.1 = z.2.1 / z.2.2.2) ∧ (z.1 ≠ 0 → z.2.2.1 ≠ 0 → (z.2.2.1, z.2.1) = ((z.2.2.1 / z.1) * z.1, (z.2.2.1 / z.1) * z.2.2.2)) ∧ (∀ u : ℂ, u ≠ 0 → z.1 ≠ 0 → (u * z.2.2.1) / (u * z.1) = z.2.2.1 / z.1)) ∧ (∀ w : ℂ × ℂ × ℂ, w.1 * w.2.1 = w.2.2 ^ 2 ↔ ∃ x : ℂ × ℂ, veronese x = w) ∧ (∀ x y : ℂ × ℂ, veronese x = veronese y ↔ y = x ∨ y = (-x.1, -x.2)) ∧ (∀ t : ℂ, t ≠ 0 → HasDerivAt (fun s : ℂ => s⁻¹) (-(1 / t ^ 2)) t) := by sorry

end OMA.S_mo_474316
