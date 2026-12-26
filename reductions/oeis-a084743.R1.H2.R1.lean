import OMAReductions.R_oeis_a084743_R1

namespace OMA.R_oeis_a084743_R1_H2_R1

/-- Discharges parity and coprimality for exponents `k = 3` and `k = 4` whenever `n ^ k + k` is prime (`n > 4`). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n →
    ((n ^ 3 + 3).Prime → Odd (n + 3) ∧ n.Coprime 3) ∧
    ((n ^ 4 + 4).Prime → Odd (n + 4) ∧ n.Coprime 4)

/-- Strengthened tail for `n > 4` excluding `k ∈ {1, 2, 3, 4}` and starting at `5 ≤ k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n →
    ¬ (n + 1).Prime → ¬ (n ^ 2 + 2).Prime → ¬ (n ^ 3 + 3).Prime → ¬ (n ^ 4 + 4).Prime →
    ∃ k : ℕ, 5 ≤ k ∧ Odd (n + k) ∧ n.Coprime k ∧ (n ^ k + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a084743_R1.H2 := by
  intro h1 h2 n hn hp1 hp2
  by_cases hp3 : (n ^ 3 + 3).Prime
  · obtain ⟨hodd, hcop⟩ := (h1 n hn).1 hp3
    exact ⟨3, le_rfl, hodd, hcop, hp3⟩
  · by_cases hp4 : (n ^ 4 + 4).Prime
    · obtain ⟨hodd, hcop⟩ := (h1 n hn).2 hp4
      exact ⟨4, by decide, hodd, hcop, hp4⟩
    · obtain ⟨k, hk5, hodd, hcop, hp⟩ := h2 n hn hp1 hp2 hp3 hp4
      exact ⟨k, by omega, hodd, hcop, hp⟩

end OMA.R_oeis_a084743_R1_H2_R1
