import OMAReductions.R_OeisA109908_conjecture_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA109908_conjecture_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 128 < 2*m → ¬ (8*m-5).Prime → ¬ (16*m-17).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m →
      ((2*s)^2+1) % q ≠ (2*m)^2 % q

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 128 < 2*m → ¬ (8*m-5).Prime → ¬ (16*m-17).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m →
      ((2*s)^2+1) % q ≠ (2*m)^2 % q

theorem main : H1 → H2 → OMA.R_OeisA109908_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA109908_conjecture_R1_H2_R1_H1_R1
