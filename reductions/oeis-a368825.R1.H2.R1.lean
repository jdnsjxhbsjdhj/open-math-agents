import OMAReductions.R_oeis_a368825_R1

/-!
Split tail 300 < m at m = 600.
-/

namespace OMA.R_oeis_a368825_R1_H2_R1

open OMA.S_oeis_a368825

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → Squarefree m →
    ∃ n b : ℕ, 1 ≤ n ∧ a n + (n + 1) = m * b ∧
      m.Coprime b ∧ (∀ p : ℕ, b.factorization p ≠ 1)

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → Squarefree m →
    ∃ n b : ℕ, 1 ≤ n ∧ a n + (n + 1) = m * b ∧
      m.Coprime b ∧ (∀ p : ℕ, b.factorization p ≠ 1)

theorem main : H1 → H2 → OMA.R_oeis_a368825_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 600
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a368825_R1_H2_R1
