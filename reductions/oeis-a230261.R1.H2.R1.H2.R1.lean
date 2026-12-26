import OMAReductions.R_oeis_a230261_R1_H2_R1

/-!
Split tail 3 < n at n = 303.
-/

namespace OMA.R_oeis_a230261_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 303 → 80 < n →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → 80 < n →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1

theorem main : H1 → H2 → OMA.R_oeis_a230261_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230261_R1_H2_R1_H2_R1
