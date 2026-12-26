import OMAReductions.R_oeis_a345877_R1

/-!
Split tail 2 ≤ i at i = 302.
-/

namespace OMA.R_oeis_a345877_R1_H2_R1

def H1 : Prop :=
  ∀ i : ℕ, 2 ≤ i → i ≤ 302 → ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}

def H2 : Prop :=
  ∀ i : ℕ, 302 < i → ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}

theorem main : H1 → H2 → OMA.R_oeis_a345877_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 302
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a345877_R1_H2_R1
