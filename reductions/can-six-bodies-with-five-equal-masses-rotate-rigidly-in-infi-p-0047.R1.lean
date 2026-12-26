import OMAStatements.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
import Mathlib

/-!
Reduction of `can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047`
by proving positivity and a uniform upper bound on every squared-distance vector
in `distanceSet μ`, then splitting the mass parameter `μ > 0` into the three
physical regimes:
* `H1`: equal-mass symmetric 6-body problem (`μ = 1`);
* `H2`: light sixth body (`0 < μ < 1`);
* `H3`: heavy sixth body (`1 < μ`).
-/

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open scoped BigOperators

private lemma mass_pos {μ : ℝ} (hμ : 0 < μ) (i : Fin 6) : 0 < mass μ i := by
  unfold mass; split_ifs <;> linarith

private lemma distance_mem_bounds {μ : ℝ} (hμ : 0 < μ) {d : PairIdx → ℝ}
    (hd : d ∈ distanceSet μ) (p : PairIdx) :
    0 < d p ∧ d p ≤ 4 / min 1 μ := by
  obtain ⟨q, ⟨hinj, _, hmom, _⟩, rfl⟩ := hd
  unfold squaredDistanceVector
  have hne : q p.1.1 ≠ q p.1.2 := fun h => ne_of_lt p.2 (hinj h)
  have hpos : 0 < ‖q p.1.1 - q p.1.2‖ ^ 2 := by
    have : 0 < ‖q p.1.1 - q p.1.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hmin_pos : 0 < min 1 μ := lt_min zero_lt_one hμ
  have hbd : ∀ i : Fin 6, ‖q i‖ ^ 2 ≤ 1 / min 1 μ := by
    intro i
    have hmi : min 1 μ ≤ mass μ i := by
      unfold mass; split_ifs
      · exact min_le_left 1 μ
      · exact min_le_right 1 μ
    have hsingle : mass μ i * ‖q i‖ ^ 2 ≤ 1 := by
      rw [← hmom]
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (mass_pos hμ j).le (sq_nonneg ‖q j‖))
        (Finset.mem_univ i)
    have hmul : min 1 μ * ‖q i‖ ^ 2 ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hmi (sq_nonneg ‖q i‖)) hsingle
    rw [le_div_iff₀' hmin_pos]
    exact hmul
  have htri : ‖q p.1.1 - q p.1.2‖ ^ 2 ≤ 2 * (‖q p.1.1‖ ^ 2 + ‖q p.1.2‖ ^ 2) := by
    have h1 : ‖q p.1.1 - q p.1.2‖ ≤ ‖q p.1.1‖ + ‖q p.1.2‖ := norm_sub_le _ _
    have h2 : (‖q p.1.1‖ + ‖q p.1.2‖) ^ 2 ≤ 2 * (‖q p.1.1‖ ^ 2 + ‖q p.1.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖q p.1.1‖ - ‖q p.1.2‖)]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  refine ⟨hpos, ?_⟩
  have ha := hbd p.1.1
  have hb := hbd p.1.2
  have h4 : 2 * (1 / min 1 μ + 1 / min 1 μ) = 4 / min 1 μ := by ring
  linarith

/-- Equal-mass 6-body problem (`μ = 1`). -/
def H1 : Prop := (distanceSet 1).Finite

/-- Light sixth body regime (`0 < μ < 1`). -/
def H2 : Prop := ∀ μ : ℝ, 0 < μ → μ < 1 → (distanceSet μ).Finite

/-- Heavy sixth body regime (`1 < μ`). -/
def H3 : Prop := ∀ μ : ℝ, 1 < μ → (distanceSet μ).Finite

theorem main :
    H1 → H2 → H3 →
      type_of% @OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047.main := by
  intro h1 h2 h3 μ hμ
  have _ := @distance_mem_bounds μ hμ
  rcases lt_trichotomy μ 1 with hlt | rfl | hgt
  · exact h2 μ hμ hlt
  · exact h1
  · exact h3 μ hgt

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1
