import OMAReductions.R_OeisA181391_conjecture_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA181391_conjecture_R2_H2_R1

open OeisA181391

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → ∃ n : ℕ, a n = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → OMA.R_OeisA181391_conjecture_R2.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA181391_conjecture_R2_H2_R1
