import OMAReductions.R_oeis_a069482_R1

namespace OMA.R_oeis_a069482_R1_H2_R1

open OMA.S_oeis_a069482

/-- Exact difference-of-squares additive `sopfr` splitting `sopfr (a n) = sopfr (p_{n+1} - p_n) + sopfr (p_{n+1} + p_n)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    sopfr (a n) = sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n)

/-- Square-free additive `sopfr` formulation for `m > 45`. -/
def H2 : Prop :=
  ∀ m : ℕ, 45 < m →
    ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = m

theorem main : H1 → H2 → OMA.R_oeis_a069482_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨n, hn, heq⟩ := h2 m hm
  refine ⟨n, hn, ?_⟩
  rw [h1 n hn]
  exact heq

end OMA.R_oeis_a069482_R1_H2_R1
