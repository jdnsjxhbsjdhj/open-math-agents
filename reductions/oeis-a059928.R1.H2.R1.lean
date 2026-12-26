import OMAReductions.R_oeis_a059928_R1

namespace OMA.R_oeis_a059928_R1_H2_R1

open OMA.S_oeis_a059928

/-- Exact prime-square characterization eliminating `Nat.sqrt`. -/
def H1 : Prop :=
  ∀ m : ℕ, (∃ q : ℕ, q.Prime ∧ m = q * q) → (Nat.sqrt m).Prime

/-- Unbounded prime-square determinant formulation for Lehmer's companion matrix `A`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, max 1 (B + 1) ≤ n ∧ ∃ q : ℕ, q.Prime ∧ a n = q * q

theorem main : H1 → H2 → OMA.R_oeis_a059928_R1.H2 := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, hsq⟩ := h2 B
  exact ⟨n, ⟨(le_max_left 1 (B + 1)).trans hn, h1 (a n) hsq⟩,
    lt_of_lt_of_le (Nat.lt_succ_self B) ((le_max_right 1 (B + 1)).trans hn)⟩

end OMA.R_oeis_a059928_R1_H2_R1
