import OMAReductions.R_opg_generalised_empty_hexagon_conjecture_R1

/-!
Split tail 4 ≤ ℓ at ℓ = 304.
-/

namespace OMA.R_opg_generalised_empty_hexagon_conjecture_R1_H2_R1

open scoped Classical BigOperators
open OMA.S_opg_generalised_empty_hexagon_conjecture

def H1 : Prop :=
  ∀ ℓ : ℕ, 4 ≤ ℓ → ℓ ≤ 304 → ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, OMA.S_opg_generalised_empty_hexagon_conjecture.IsEmptyHexagon P S

def H2 : Prop :=
  ∀ ℓ : ℕ, 304 < ℓ → ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, OMA.S_opg_generalised_empty_hexagon_conjecture.IsEmptyHexagon P S

theorem main : H1 → H2 → OMA.R_opg_generalised_empty_hexagon_conjecture_R1.H2 := by
  intro h1 h2 ℓ hlo
  by_cases hle : ℓ ≤ 304
  · exact h1 ℓ hlo hle
  · exact h2 ℓ (by omega)

end OMA.R_opg_generalised_empty_hexagon_conjecture_R1_H2_R1
