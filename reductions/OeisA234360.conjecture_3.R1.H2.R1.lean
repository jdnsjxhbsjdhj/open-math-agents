import OMAReductions.R_OeisA234360_conjecture_3_R1
import Mathlib

/-!
Split tail 60 < n at n = 360.
-/

namespace OMA.R_OeisA234360_conjecture_3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 360 → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)

def H2 : Prop :=
  ∀ n : ℕ, 360 < n → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)

theorem main : H1 → H2 → OMA.R_OeisA234360_conjecture_3_R1.H2 := by
  intro h1 h2 n hy0
  by_cases hle : n ≤ 360
  · exact h1 n hy0 hle
  · exact h2 n (by omega)

end OMA.R_OeisA234360_conjecture_3_R1_H2_R1
