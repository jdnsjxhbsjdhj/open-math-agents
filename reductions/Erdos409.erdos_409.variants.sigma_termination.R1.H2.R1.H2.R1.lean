import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1

open Finset Function

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1
