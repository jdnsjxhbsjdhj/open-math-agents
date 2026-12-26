import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1

open OMA.S_oeis_a348429

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 300 → 60 < m → m ≤ 100 → 40 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

def H2 : Prop :=
  ∀ m k : ℕ, 300 < m → 60 < m → m ≤ 100 → 40 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 m k
  by_cases hle : m ≤ 300
  · exact h1 m k hle
  · exact h2 m k (by omega)

end OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1
