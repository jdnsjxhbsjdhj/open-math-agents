import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n e m : ℕ, n ≤ 300 → Odd n → n.Perfect → n ≤ 10 ^ 1500 → n = 5 ^ e * m → 1 ≤ e → ¬ 5 ∣ m →
    (∑ i ∈ Finset.range (e + 1), 5 ^ i) * (∑ d ∈ m.divisors, d) = 2 * n →
    5 ^ e ∣ ∑ d ∈ m.divisors, d → False

def H2 : Prop :=
  ∀ n e m : ℕ, 300 < n → Odd n → n.Perfect → n ≤ 10 ^ 1500 → n = 5 ^ e * m → 1 ≤ e → ¬ 5 ∣ m →
    (∑ i ∈ Finset.range (e + 1), 5 ^ i) * (∑ d ∈ m.divisors, d) = 2 * n →
    5 ^ e ∣ ∑ d ∈ m.divisors, d → False

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n e m
  by_cases h : n ≤ 300
  · exact h1 n e m h
  · exact h2 n e m (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1
