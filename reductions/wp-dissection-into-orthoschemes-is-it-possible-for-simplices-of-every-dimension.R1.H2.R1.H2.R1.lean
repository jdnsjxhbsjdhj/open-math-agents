import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1_H2_R1

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 300 → 6 ≤ d →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
        inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) →
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

def H2 : Prop :=
  ∀ (d : ℕ), 300 < d → 6 ≤ d →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
        inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) →
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

theorem main : H1 → H2 → OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1_H2_R1
