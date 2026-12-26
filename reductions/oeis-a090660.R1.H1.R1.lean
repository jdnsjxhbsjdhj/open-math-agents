import OMAReductions.R_oeis_a090660_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_oeis_a090660_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → Even n → ¬ (n + 1).Prime →
    (n.factorial + 1).Prime → ¬ ((n + 1).factorial + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → Even n → ¬ (n + 1).Prime →
    (n.factorial + 1).Prime → ¬ ((n + 1).factorial + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090660_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a090660_R1_H1_R1
