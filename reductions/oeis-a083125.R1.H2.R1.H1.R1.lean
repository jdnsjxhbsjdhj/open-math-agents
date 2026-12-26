import OMAReductions.R_oeis_a083125_R1_H2_R1

/-!
Split H1 interval 0 < k at k = 300.
-/

namespace OMA.R_oeis_a083125_R1_H2_R1_H1_R1

open OMA.S_oeis_a083125

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ¬ 10 ∣ k → ∀ d : ℕ, 0 < d →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ S : Finset ℕ, N ≤ S.card ∧
      ∀ x ∈ S, 0 < x ∧ x ≤ C * N^2 ∧ x % (10^d) = 1 ∧ IsPalindrome (x*k)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ¬ 10 ∣ k → ∀ d : ℕ, 0 < d →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ S : Finset ℕ, N ≤ S.card ∧
      ∀ x ∈ S, 0 < x ∧ x ≤ C * N^2 ∧ x % (10^d) = 1 ∧ IsPalindrome (x*k)

theorem main : H1 → H2 → OMA.R_oeis_a083125_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083125_R1_H2_R1_H1_R1
