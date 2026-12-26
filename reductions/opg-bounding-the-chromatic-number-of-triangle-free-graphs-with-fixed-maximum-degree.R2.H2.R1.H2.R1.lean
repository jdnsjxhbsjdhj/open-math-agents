import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1

/-!
Split tail 5 ≤ p at p = 305.
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H2_R1

open Finset Function SimpleGraph
open OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2

def H1 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p ≤ 305 → p ≤ 44 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.IsRegularOfDegree (2*p) → H.Colorable (p+2)

def H2 : Prop :=
  ∀ p : ℕ, 305 < p → p ≤ 44 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.IsRegularOfDegree (2*p) → H.Colorable (p+2)

theorem main : H1 → H2 → OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 305
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1_H2_R1
