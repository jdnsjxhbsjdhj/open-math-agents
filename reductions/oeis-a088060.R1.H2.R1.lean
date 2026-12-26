import OMAReductions.R_oeis_a088060_R1

/-!
Split H2 at c = 300.
-/

namespace OMA.R_oeis_a088060_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → Set.Finite {m : ℕ | 1 ≤ m ∧ ∃ d : ℕ, 0 < d ∧ m ≤ c*(d+5) ∧
    IsSquare (Nat.fib m + Nat.fib (m+d))}

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → Set.Finite {m : ℕ | 1 ≤ m ∧ ∃ d : ℕ, 0 < d ∧ m ≤ c*(d+5) ∧
    IsSquare (Nat.fib m + Nat.fib (m+d))}

theorem main : H1 → H2 → OMA.R_oeis_a088060_R1.H2 := by
  intro h1 h2 c
  by_cases hle : c ≤ 300
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_oeis_a088060_R1_H2_R1
