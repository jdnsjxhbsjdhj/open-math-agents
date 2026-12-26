import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1

open JugglerConjecture

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 1 < n → Odd n → 3 ≤ k → Even k → jugglerStep^[k] n ≠ n

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 1 < n → Odd n → 3 ≤ k → Even k → jugglerStep^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1
