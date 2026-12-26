import OMAReductions.R_oeis_a055023_R1

namespace OMA.R_oeis_a055023_R1_H2_R1

/-- Finite verification of Giuga's conjecture across `1 < n ≤ 10`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 10 →
    n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 → n.Prime

/-- Squarefree Giuga tail for `n > 10`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → Squarefree n →
    n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a055023_R1.H2 := by
  intro h1 h2 n hn1 hsq hdvd
  by_cases h10 : n ≤ 10
  · exact h1 n hn1 h10 hdvd
  · exact h2 n (by omega) hsq hdvd

end OMA.R_oeis_a055023_R1_H2_R1
