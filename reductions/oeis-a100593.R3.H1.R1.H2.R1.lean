import OMAReductions.R_oeis_a100593_R3_H1_R1
import Mathlib

/-!
Split tail 167 < n at n = 467.
-/

namespace OMA.R_oeis_a100593_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 167 < n → n ≤ 467 → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 467 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a100593_R3_H1_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 467
  · exact h1 n hn hle he
  · exact h2 n (by omega) he

end OMA.R_oeis_a100593_R3_H1_R1_H2_R1
