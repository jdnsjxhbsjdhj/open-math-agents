import OMAReductions.R_mse_4632595_R2

/-!
Split tail 30 ≤ m at m = 330.
-/

namespace OMA.R_mse_4632595_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → m ≤ 330 → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- Each admissible index lies in the finite part or in the unbounded remainder. -/

def H2 : Prop :=
  ∀ m : ℕ, 330 < m → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- Each admissible index lies in the finite part or in the unbounded remainder. -/

theorem main : H1 → H2 → OMA.R_mse_4632595_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 330
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_mse_4632595_R2_H2_R1
