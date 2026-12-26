import OMAReductions.R_oeis_a215486_R2

/-!
Split H1 interval 400 < n at n = 700.
-/

namespace OMA.R_oeis_a215486_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 700 → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 0 →
    (n - 1) % Nat.totient n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 700 < n → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 0 →
    (n - 1) % Nat.totient n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a215486_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 700
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a215486_R2_H1_R1
