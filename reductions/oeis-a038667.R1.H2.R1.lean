import OMAReductions.R_oeis_a038667_R1

namespace OMA.R_oeis_a038667_R1_H2_R1

open OMA.S_oeis_a038667

/-- Unconditional divisor lower bound `b(n) ≤ a(n)` for every `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → b n ≤ a n

/-- Pure natural-number formulation of Peterson's cluster-point conjecture without integer casts or `abs`. -/
def H2 : Prop :=
  ∀ k N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ (k + 1) * (a n - b n) < a n

theorem main : H1 → H2 → OMA.R_oeis_a038667_R1.H2 := by
  intro h1 h2 k N
  obtain ⟨n, hN, hn2, hlt⟩ := h2 k N
  have hle : b n ≤ a n := h1 n hn2
  refine ⟨n, hN, hn2, ?_⟩
  have habs : |1 * ((b n : ℕ) : ℤ) - 1 * ((a n : ℕ) : ℤ)| = ((a n - b n : ℕ) : ℤ) := by
    rw [one_mul, one_mul, abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  rw [habs, one_mul]
  exact_mod_cast hlt

end OMA.R_oeis_a038667_R1_H2_R1
