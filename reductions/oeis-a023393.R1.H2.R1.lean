import OMAReductions.R_oeis_a023393_R1
import Mathlib

open OMA.S_oeis_a023393

namespace OMA.R_oeis_a023393_R1_H2_R1

/-- Metric pigeonhole constraint: in any `2`-separated configuration in `ℝ²`, at most one
    center lies inside the open unit disk `‖c i‖ < 1`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin 2)),
    (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) →
    ∀ i j, ‖c i‖ < 1 → ‖c j‖ < 1 → i = j

/-- Packing non-existence for the seven target `(r, k + 1)` configurations equipped with
    the inner unit-disk uniqueness constraint. -/
def H2 : Prop :=
  ∀ r k : ℕ,
    (r, k) ∈ ([(6, 27), (7, 38), (8, 50), (9, 64), (10, 80), (11, 98), (12, 118)] :
      List (ℕ × ℕ)) →
    ∀ c : Fin (k + 1) → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ + 1 ≤ (r : ℝ)) →
      (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) →
      (∀ i j, ‖c i‖ < 1 → ‖c j‖ < 1 → i = j) → False

theorem main : H1 → H2 → OMA.R_oeis_a023393_R1.H2 := by
  intro h1 h2 r k hmem ⟨c, hrad, hsep⟩
  exact h2 r k hmem c hrad hsep (h1 (k + 1) c hsep)

end OMA.R_oeis_a023393_R1_H2_R1
