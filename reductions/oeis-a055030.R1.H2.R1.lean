import OMAReductions.R_oeis_a055030_R1

namespace OMA.R_oeis_a055030_R1_H2_R1

/-- Unconditional exclusion of the infinite family of even semiprimes `n = 2 * q` (`q` odd prime)
    from Giuga's divisibility condition. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 3 ≤ q →
    ¬ (2 * q) ∣ (∑ m ∈ Finset.Icc 1 (2 * q - 1), m ^ (2 * q - 1) + 1)

/-- Giuga's conjecture for squarefree composites outside the even semiprime family `2 * q`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → Squarefree n →
    (¬ ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ n = 2 * q) →
    ¬ n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a055030_R1.H2 := by
  intro h1 h2 n hn2 hnp hsq
  by_cases hsemi : ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ n = 2 * q
  · rintro hdvd
    obtain ⟨q, hqp, hq3, rfl⟩ := hsemi
    exact h1 q hqp hq3 hdvd
  · exact h2 n hn2 hnp hsq hsemi

end OMA.R_oeis_a055030_R1_H2_R1
