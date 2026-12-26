import OMAReductions.R_oeis_a375262_R1

/-!
Split H2 at P = 300.
-/

namespace OMA.R_oeis_a375262_R1_H2_R1

def H1 : Prop :=
  ∀ (P : ℕ), P ≤ 300 → P.Prime → ∀ r : ℚ, 1 < r → r < ((P : ℚ) + 1) / ((P : ℚ) - 1) →
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ P ≤ q) ∧
      r = ∏ q ∈ s, (((q : ℚ) + 1) / ((q : ℚ) - 1))

def H2 : Prop :=
  ∀ (P : ℕ), 300 < P → P.Prime → ∀ r : ℚ, 1 < r → r < ((P : ℚ) + 1) / ((P : ℚ) - 1) →
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ P ≤ q) ∧
      r = ∏ q ∈ s, (((q : ℚ) + 1) / ((q : ℚ) - 1))

theorem main : H1 → H2 → OMA.R_oeis_a375262_R1.H2 := by
  intro h1 h2 P
  by_cases hle : P ≤ 300
  · exact h1 P hle
  · exact h2 P (by omega)

end OMA.R_oeis_a375262_R1_H2_R1
