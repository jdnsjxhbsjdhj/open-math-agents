import OMAReductions.R_oeis_a233654_R1_H2_R1

/-!
Split tail 312 < n at n = 612.
-/

namespace OMA.R_oeis_a233654_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 312 < n → n ≤ 612 → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ¬ (2 * n - 7).Prime → ¬ (2 * n - 13).Prime →
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

def H2 : Prop :=
  ∀ n : ℕ, 612 < n → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ¬ (2 * n - 7).Prime → ¬ (2 * n - 13).Prime →
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

theorem main : H1 → H2 → OMA.R_oeis_a233654_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 612
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a233654_R1_H2_R1_H2_R1
