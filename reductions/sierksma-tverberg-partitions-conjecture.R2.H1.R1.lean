import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2

/-!
Split H1 at r = 300.
-/

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1

open scoped BigOperators
open OMA.S_sierksma_tverberg_partitions_conjecture

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → 3 ≤ r →
    ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → 3 ≤ r →
    ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

theorem main : H1 → H2 → OMA.R_sierksma_tverberg_partitions_conjecture_R2.H1 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1
