import OMAReductions.R_oeis_a263267_R1_H2_R4

/-!
Split H1 at K = 300.
-/

namespace OMA.R_oeis_a263267_R1_H2_R4_H1_R1

open OMA.S_oeis_a263267

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ z B : ℕ, K < z ∧
    ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ z B : ℕ, K < z ∧
    ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z

theorem main : H1 → H2 → OMA.R_oeis_a263267_R1_H2_R4.H1 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_oeis_a263267_R1_H2_R4_H1_R1
