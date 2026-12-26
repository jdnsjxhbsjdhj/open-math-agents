import OMAReductions.R_oeis_a331807_R1_H1_R1
import Mathlib

/-!
Split tail 173 < n at n = 473.
-/

namespace OMA.R_oeis_a331807_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 173 < n → n ≤ 473 → n.Prime → ∃ b < n, (n * (n + b) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 473 < n → n.Prime → ∃ b < n, (n * (n + b) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a331807_R1_H1_R1.H2 := by
  intro h1 h2 n hn hp
  by_cases hle : n ≤ 473
  · exact h1 n hn hle hp
  · exact h2 n (by omega) hp

end OMA.R_oeis_a331807_R1_H1_R1_H2_R1
