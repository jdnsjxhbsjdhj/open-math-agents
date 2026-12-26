import OMAReductions.R_oeis_a217496_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a217496_R1_H1_R1

open OMA.S_oeis_a217496

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (f n).Prime → f n % 5 = 1 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (f n).Prime → f n % 5 = 1 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a217496_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a217496_R1_H1_R1
