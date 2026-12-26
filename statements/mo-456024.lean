import Mathlib

/-!
# A wellordering of the reals lies outside every Lebesgue measurable pointclass, and a good one needs CH

Source: https://mathoverflow.net/questions/456024
Credit: @Kay0k1

The post asks at which level of the hierarchy Delta^2_0, Delta^2_1, Delta^2_2, ... a good
wellordering of the reals can appear in inner models, and where the wellordering stops in strong
theories. The theorem gives two general constraints in ZFC on the place of such a wellordering.
1. (Sierpinski) No wellordering of the real line is Lebesgue measurable as a subset of the plane.
   So if every set in a class G of subsets of the plane is Lebesgue measurable, then G contains no
   wellordering of the reals. If large cardinals make all projective sets, or all sets of reals in
   L(R), measurable, then a wellordering can only appear beyond these classes.
2. A wellordering of the reals with all proper initial segments countable, as is the case for a good
   wellordering of length omega_1, exists if and only if CH holds.
-/

namespace OMA.S_mo_456024

open MeasureTheory Cardinal

/-- The graph of a binary relation on the reals, as a subset of the plane. -/
def graph (r : ℝ → ℝ → Prop) : Set (ℝ × ℝ) := {p | r p.1 p.2}

theorem main :
    (∀ r : ℝ → ℝ → Prop, IsWellOrder ℝ r → ¬ NullMeasurableSet (graph r) volume) ∧
    (∀ G : Set (Set (ℝ × ℝ)), (∀ A ∈ G, NullMeasurableSet A volume) →
      ¬ ∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r ∧ graph r ∈ G) ∧
    ((∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r ∧ ∀ a, {x | r x a}.Countable) ↔ (𝔠 : Cardinal.{0}) = ℵ₁) := by
  sorry

end OMA.S_mo_456024
