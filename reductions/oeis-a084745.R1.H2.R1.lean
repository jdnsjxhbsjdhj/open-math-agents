import OMAReductions.R_oeis_a084745_R1

namespace OMA.R_oeis_a084745_R1_H2_R1

/-- Equivalence restricting prime witnesses `n ^ k - k` (`n > 21`, `k ∉ {1,2,3,4}`) to `5 ≤ k` with `Odd (n + k)` and `n.Coprime k`. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 < n → ¬ (n - 1).Prime → ¬ (n ^ 2 - 2).Prime → ¬ (n ^ 3 - 3).Prime →
    ¬ (n ^ 4 - 4).Prime →
    ((∃ k : ℕ, 1 ≤ k ∧ (n ^ k - k).Prime) ↔
     (∃ k : ℕ, 5 ≤ k ∧ Odd (n + k) ∧ n.Coprime k ∧ (n ^ k - k).Prime))

/-- Parity-and-coprimality-restricted open tail `n > 21` with `5 ≤ k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 < n → ¬ (n - 1).Prime → ¬ (n ^ 2 - 2).Prime → ¬ (n ^ 3 - 3).Prime →
    ¬ (n ^ 4 - 4).Prime →
    ∃ k : ℕ, 5 ≤ k ∧ Odd (n + k) ∧ n.Coprime k ∧ (n ^ k - k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a084745_R1.H2 := by
  intro h1 h2 n hn hp1 hp2 hp3 hp4
  exact (h1 n hn hp1 hp2 hp3 hp4).mpr (h2 n hn hp1 hp2 hp3 hp4)

end OMA.R_oeis_a084745_R1_H2_R1
