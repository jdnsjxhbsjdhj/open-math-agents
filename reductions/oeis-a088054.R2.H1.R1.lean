import OMAReductions.R_oeis_a088054_R2

/-!
Split H1 interval 40 ≤ n at n = 340.
-/

namespace OMA.R_oeis_a088054_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 40 ≤ n → n ≤ 340 → Even n → ¬ (n + 1).Prime →
    (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 340 < n → Even n → ¬ (n + 1).Prime →
    (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a088054_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 340
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a088054_R2_H1_R1
