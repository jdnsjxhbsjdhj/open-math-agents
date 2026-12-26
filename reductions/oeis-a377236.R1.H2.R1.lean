import OMAReductions.R_oeis_a377236_R1

namespace OMA.R_oeis_a377236_R1_H2_R1

open OMA.S_oeis_a377236

/-- Initial remainder target `1 < m ≤ 2` (`m = 2`), always attained at index `i = 0`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Valid a →
    (∀ b, Valid b → a = b ∨ Earlier a b) →
      ∀ m : ℕ, 1 < m → m ≤ 2 → ∃ i : ℕ, remainder a i = m

/-- Remaining remainder targets `2 < m`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a →
    (∀ b, Valid b → a = b ∨ Earlier a b) →
      ∀ m : ℕ, 2 < m → ∃ i : ℕ, remainder a i = m

theorem main : H1 → H2 → OMA.R_oeis_a377236_R1.H2 := by
  intro h1 h2 a ha hlex m hm1
  by_cases hle : m ≤ 2
  · exact h1 a ha hlex m hm1 hle
  · exact h2 a ha hlex m (by omega)

end OMA.R_oeis_a377236_R1_H2_R1
