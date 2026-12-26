import OMAReductions.R_oeis_a232504_R1

namespace OMA.R_oeis_a232504_R1_H2_R1

/-- Boundary partition reduction using `p(1) = 1` and `q(1) = 1`: discharges every `n > 1000` for which `p(n - 1) + 1` or `1 + q(n - 1)` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ((Fintype.card (Nat.Partition (n - 1)) + 1).Prime ∨
      (1 + (Nat.Partition.distincts (n - 1)).card).Prime) →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      (Fintype.card (Nat.Partition k) + (Nat.Partition.distincts m).card).Prime

/-- Remaining `n > 1000` where both `p(n - 1) + 1` and `1 + q(n - 1)` are composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ¬ (Fintype.card (Nat.Partition (n - 1)) + 1).Prime →
    ¬ (1 + (Nat.Partition.distincts (n - 1)).card).Prime →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      (Fintype.card (Nat.Partition k) + (Nat.Partition.distincts m).card).Prime

theorem main : H1 → H2 → OMA.R_oeis_a232504_R1.H2 := by
  intro h1 h2 n hn
  by_cases hp1 : (Fintype.card (Nat.Partition (n - 1)) + 1).Prime
  · exact h1 n hn (Or.inl hp1)
  · by_cases hq1 : (1 + (Nat.Partition.distincts (n - 1)).card).Prime
    · exact h1 n hn (Or.inr hq1)
    · exact h2 n hn hp1 hq1

end OMA.R_oeis_a232504_R1_H2_R1
