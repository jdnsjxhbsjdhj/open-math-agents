import OMAReductions.R_oeis_a263267_R1_H2_R1

/-!
Split H4 at z = 300.
-/

namespace OMA.R_oeis_a263267_R1_H2_R1_H4_R1

open OMA.S_oeis_a263267

def H1 : Prop :=
  ∀ z B : ℕ, z ≤ 300 → (∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z) →
    ∃ z' B' : ℕ, z < z' ∧ ∀ m : ℕ, B' < m → ∃ j ≤ m, A049820^[j] m = z'

def H2 : Prop :=
  ∀ z B : ℕ, 300 < z → (∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z) →
    ∃ z' B' : ℕ, z < z' ∧ ∀ m : ℕ, B' < m → ∃ j ≤ m, A049820^[j] m = z'

theorem main : H1 → H2 → OMA.R_oeis_a263267_R1_H2_R1.H4 := by
  intro h1 h2 z B
  by_cases hle : z ≤ 300
  · exact h1 z B hle
  · exact h2 z B (by omega)

end OMA.R_oeis_a263267_R1_H2_R1_H4_R1
