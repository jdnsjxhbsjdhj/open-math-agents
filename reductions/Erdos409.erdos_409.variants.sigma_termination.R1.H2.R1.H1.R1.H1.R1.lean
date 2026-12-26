import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1

/-!
Split H1 interval 512 < n at n = 812.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H1_R1

open Finset Function

def H1 : Prop :=
  ∀ n : ℕ, 512 < n → n ≤ 812 → Odd n → ¬ IsSquare n → ∃ B : ℕ, ∀ i : ℕ,
    (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 812 < n → Odd n → ¬ IsSquare n → ∃ B : ℕ, ∀ i : ℕ,
    (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 812
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H1_R1
