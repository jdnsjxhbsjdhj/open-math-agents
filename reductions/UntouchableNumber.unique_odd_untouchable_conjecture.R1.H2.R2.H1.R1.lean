import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2

/-!
Split H1 interval 129 ≤ m at m = 429.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 129 ≤ m → m ≤ 429 → m % 4 = 1 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

def H2 : Prop :=
  ∀ m : ℕ, 429 < m → m % 4 = 1 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 429
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H1_R1
