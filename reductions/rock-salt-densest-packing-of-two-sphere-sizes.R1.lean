import OMAStatements.S_rock_salt_densest_packing_of_two_sphere_sizes
import Mathlib

/-!
Reduction of `rock-salt-densest-packing-of-two-sphere-sizes` by proving the
radius bounds `0 < smallRadius < 1` and that the Kepler density `π / (3 √2)`
lies strictly below the rock-salt density `(5 / 3 - √2) π`, then splitting
every binary sphere packing `P` into its three composition classes:
* `H1`: pure large spheres (every radius equals `1`);
* `H2`: pure small spheres (every radius equals `√2 - 1`);
* `H3`: genuinely binary mixtures (both radii occur in `P`).
-/

namespace OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1

open OMA.S_rock_salt_densest_packing_of_two_sphere_sizes

/-- The small radius `√2 - 1` lies strictly in `(0, 1)`. -/
theorem smallRadius_bounds : 0 < smallRadius ∧ smallRadius < 1 := by
  unfold smallRadius
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- The monodisperse Kepler packing density `π / (3 √2)` is strictly less than
the rock-salt density `(5 / 3 - √2) π` (equivalently `98 < 100`). -/
theorem kepler_lt_rock_salt :
    Real.pi / (3 * Real.sqrt 2) < (5 / 3 - Real.sqrt 2) * Real.pi := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcoeff : 1 / (3 * Real.sqrt 2) < 5 / 3 - Real.sqrt 2 := by
    have h98 : 7 * Real.sqrt 2 < 10 := by
      have : (7 * Real.sqrt 2) ^ 2 < 10 ^ 2 := by nlinarith
      nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  calc Real.pi / (3 * Real.sqrt 2)
      = (1 / (3 * Real.sqrt 2)) * Real.pi := by ring
    _ < (5 / 3 - Real.sqrt 2) * Real.pi := mul_lt_mul_of_pos_right hcoeff Real.pi_pos

/-- Pure packings of unit spheres (`r = 1`). -/
def H1 : Prop :=
  ∀ P : Set (E3 × ℝ), IsPacking P → (∀ b ∈ P, b.2 = 1) →
    density (⋃ b ∈ P, Metric.closedBall b.1 b.2) ≤ ENNReal.ofReal ((5 / 3 - Real.sqrt 2) * Real.pi)

/-- Pure packings of small spheres (`r = √2 - 1`). -/
def H2 : Prop :=
  ∀ P : Set (E3 × ℝ), IsPacking P → (∀ b ∈ P, b.2 = smallRadius) →
    density (⋃ b ∈ P, Metric.closedBall b.1 b.2) ≤ ENNReal.ofReal ((5 / 3 - Real.sqrt 2) * Real.pi)

/-- Genuinely binary packings containing at least one sphere of each radius. -/
def H3 : Prop :=
  ∀ P : Set (E3 × ℝ), IsPacking P →
    (∃ b ∈ P, b.2 = 1) → (∃ b ∈ P, b.2 = smallRadius) →
    density (⋃ b ∈ P, Metric.closedBall b.1 b.2) ≤ ENNReal.ofReal ((5 / 3 - Real.sqrt 2) * Real.pi)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_rock_salt_densest_packing_of_two_sphere_sizes.main := by
  intro h1 h2 h3 P hP
  by_cases hL : ∃ b ∈ P, b.2 = 1
  · by_cases hS : ∃ b ∈ P, b.2 = smallRadius
    · exact h3 P hP hL hS
    · push Not at hS
      exact h1 P hP (fun b hb => (hP.1 b hb).resolve_right (hS b hb))
  · push Not at hL
    exact h2 P hP (fun b hb => (hP.1 b hb).resolve_left (hL b hb))

end OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1
