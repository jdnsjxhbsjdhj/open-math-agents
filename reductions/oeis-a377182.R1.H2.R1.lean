import OMAReductions.R_oeis_a377182_R1

namespace OMA.R_oeis_a377182_R1_H2_R1

open OMA.S_oeis_a377182

/-- First composite target `1 < m ≤ 4` (`m = 4`), attained at `a 2 = 4` by every lexicographically least valid sequence. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → (∀ b, Valid b → a = b ∨ Earlier a b) →
    ∀ m : ℕ, 1 < m → m ≤ 4 → ¬ m.Prime → ∃ i : ℕ, a i = m

/-- Remaining composite targets `4 < m`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → (∀ b, Valid b → a = b ∨ Earlier a b) →
    ∀ m : ℕ, 4 < m → ¬ m.Prime → ∃ i : ℕ, a i = m

theorem main : H1 → H2 → OMA.R_oeis_a377182_R1.H2 := by
  intro h1 h2 a ha hlex m hm1 hnp
  by_cases hle : m ≤ 4
  · exact h1 a ha hlex m hm1 hle hnp
  · exact h2 a ha hlex m (by omega) hnp

end OMA.R_oeis_a377182_R1_H2_R1
