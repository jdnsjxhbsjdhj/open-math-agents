import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q % 9450 ∈ ([1536, 2796, 3004, 4894, 5316, 6576, 6784, 8466, 8674,
   9096] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240*q+2801)),
      OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose k) = true

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q % 9450 ∈ ([1536, 2796, 3004, 4894, 5316, 6576, 6784, 8466, 8674,
   9096] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240*q+2801)),
      OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
