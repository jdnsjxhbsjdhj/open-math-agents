import OMAReductions.R_OeisA181391_conjecture_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA181391_conjecture_R2_H1_R1

open OeisA181391

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Even m → ∃ n : ℕ, a n = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Even m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → OMA.R_OeisA181391_conjecture_R2.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA181391_conjecture_R2_H1_R1
