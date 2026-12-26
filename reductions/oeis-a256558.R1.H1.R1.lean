import OMAReductions.R_oeis_a256558_R1

/-!
Split H1 interval 1000 < n at n = 2000.
-/

namespace OMA.R_oeis_a256558_R1_H1_R1

open Nat
open PrimeGapSquares

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → ¬ n.Prime → ¬ (n-1).Prime →
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k*(k+1)/4

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ¬ n.Prime → ¬ (n-1).Prime →
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k*(k+1)/4

theorem main : H1 → H2 → OMA.R_oeis_a256558_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256558_R1_H1_R1
