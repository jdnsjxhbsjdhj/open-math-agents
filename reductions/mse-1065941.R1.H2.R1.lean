import OMAReductions.R_mse_1065941_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mse_1065941_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 1 < n → Squarefree n → ¬ 3 ∣ n →
    n.totient ∣ n - 1 → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 1 < n → Squarefree n → ¬ 3 ∣ n →
    n.totient ∣ n - 1 → n.Prime

theorem main : H1 → H2 → OMA.R_mse_1065941_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mse_1065941_R1_H2_R1
