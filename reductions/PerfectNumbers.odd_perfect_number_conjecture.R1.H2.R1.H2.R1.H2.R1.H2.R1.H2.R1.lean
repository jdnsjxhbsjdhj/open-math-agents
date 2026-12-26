import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Nat.Perfect n → Odd n → 7 ≤ n.primeFactors.card →
    15 ≤ n.primeFactors.card → Nat.minFac n ∉ ({7, 11, 13, 17} : Set ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Nat.Perfect n → Odd n → 7 ≤ n.primeFactors.card →
    15 ≤ n.primeFactors.card → Nat.minFac n ∉ ({7, 11, 13, 17} : Set ℕ)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
