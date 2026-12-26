import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1

/-!
Split H3 interval 5 ≤ r at r = 305.
-/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H3_R1

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 5 ≤ r → r ≤ 305 → Odd r → ∀ k : ℕ, 0 < k → r * (r + 1) ≤ 2 * k →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
        extremalNumber n H ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r)

def H2 : Prop :=
  ∀ r : ℕ, 305 < r → Odd r → ∀ k : ℕ, 0 < k → r * (r + 1) ≤ 2 * k →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), 0 < q ∧ H.IsRegularOfDegree r ∧
      ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
        extremalNumber n H ^ (r * k) * n ^ (2 * k) ≤ C ^ (r * k) * n ^ (2 * r * k + r)

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1.H3 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 305
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1_H3_R1
