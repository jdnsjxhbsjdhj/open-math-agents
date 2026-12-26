import OMAReductions.R_oeis_a177356_R5

/-!
Split H1 interval 3 ≤ n at n = 303.
-/

namespace OMA.R_oeis_a177356_R5_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → n % 2 = 1 →
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 n 1 m = 0

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → n % 2 = 1 →
    ∃ m : ℕ, OMA.S_oeis_a177356.rumorSeq 2 n 1 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a177356_R5_H1_R1
