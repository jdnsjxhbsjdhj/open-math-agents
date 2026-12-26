import OMAStatements.S_regular_octahedra_densest_packing_18_19
import Mathlib

/-!
Reduction of `regular-octahedra-densest-packing-18-19` by proving that the
regular octahedron `|x| + |y| + |z| ≤ 1` is centrally symmetric and convex,
and splitting congruent packings `F : Set (E3 ≃ᵢ E3)` into:
* `H1`: translative packings (every `f ∈ F` is a pure translation `p ↦ p + v`);
* `H2`: packings containing at least one non-translative isometry.
-/

namespace OMA.R_regular_octahedra_densest_packing_18_19_R1

open OMA.S_regular_octahedra_densest_packing_18_19

/-- The regular octahedron is centrally symmetric (`p ∈ O ↔ -p ∈ O`). -/
theorem octahedron_symm (p : E3) : p ∈ octahedron ↔ -p ∈ octahedron := by
  simp [octahedron, abs_neg]

/-- The regular octahedron is convex. -/
theorem octahedron_convex : Convex ℝ octahedron := by
  intro p hp q hq a b ha hb hab
  change |a * p 0 + b * q 0| + |a * p 1 + b * q 1| + |a * p 2 + b * q 2| ≤ 1
  have h0 : |a * p 0 + b * q 0| ≤ a * |p 0| + b * |q 0| := by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * p 0) (b * q 0)
  have h1 : |a * p 1 + b * q 1| ≤ a * |p 1| + b * |q 1| := by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * p 1) (b * q 1)
  have h2 : |a * p 2 + b * q 2| ≤ a * |p 2| + b * |q 2| := by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * p 2) (b * q 2)
  change |p 0| + |p 1| + |p 2| ≤ 1 at hp
  change |q 0| + |q 1| + |q 2| ≤ 1 at hq
  nlinarith

/-- Translative packings: every copy is a pure translate of the regular octahedron. -/
def H1 : Prop :=
  ∀ F : Set (E3 ≃ᵢ E3), IsPacking F →
    (∀ f ∈ F, ∃ v : E3, ∀ p : E3, f p = p + v) →
    density (⋃ f ∈ F, f '' octahedron) ≤ ENNReal.ofReal (18 / 19)

/-- Non-translative packings: at least one copy differs from the reference orientation. -/
def H2 : Prop :=
  ∀ F : Set (E3 ≃ᵢ E3), IsPacking F →
    (∃ f ∈ F, ∀ v : E3, ∃ p : E3, f p ≠ p + v) →
    density (⋃ f ∈ F, f '' octahedron) ≤ ENNReal.ofReal (18 / 19)

theorem main : H1 → H2 → type_of% @OMA.S_regular_octahedra_densest_packing_18_19.main := by
  intro h1 h2 F hF
  by_cases ht : ∀ f ∈ F, ∃ v : E3, ∀ p : E3, f p = p + v
  · exact h1 F hF ht
  · push Not at ht
    exact h2 F hF ht

end OMA.R_regular_octahedra_densest_packing_18_19_R1
