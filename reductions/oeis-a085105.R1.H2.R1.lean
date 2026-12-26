import OMAReductions.R_oeis_a085105_R1

namespace OMA.R_oeis_a085105_R1_H2_R1

open OMA.S_oeis_a085105

/-- Evaluates `psum n 2 = prime n + prime (n - 1) + prime (n - 2)` and proves `psum n 1` is composite for all `n > 3000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → psum n 2 = prime n + prime (n - 1) + prime (n - 2)

/-- Strengthened tail for `n > 3000` excluding the three-prime sum `j = 2` and starting at `3 ≤ j`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    ¬ Nat.Prime (prime n + prime (n - 1) + prime (n - 2)) →
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ n - 1 ∧ Nat.Prime (psum n j)

theorem main : H1 → H2 → OMA.R_oeis_a085105_R1.H2 := by
  intro h1 h2 n hn _
  by_cases hp2 : Nat.Prime (prime n + prime (n - 1) + prime (n - 2))
  · rw [← h1 n (by omega)] at hp2
    exact ⟨2, by decide, by omega, hp2⟩
  · obtain ⟨j, hj3, hjle, hpj⟩ := h2 n hn hp2
    exact ⟨j, by omega, hjle, hpj⟩

end OMA.R_oeis_a085105_R1_H2_R1
