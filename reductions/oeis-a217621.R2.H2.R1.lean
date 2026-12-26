import OMAReductions.R_oeis_a217621_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a217621_R2_H2_R1

open OMA.S_oeis_a217621

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 3 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 3 = 0 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a217621_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a217621_R2_H2_R1
