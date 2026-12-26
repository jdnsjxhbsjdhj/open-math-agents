import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → 4000000 < 6*k + 4 → ¬ (3*k + 2).Prime →
    (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 4 - p).Prime) →
    ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 5).Prime ∧ (6*b + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → 4000000 < 6*k + 4 → ¬ (3*k + 2).Prime →
    (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 4 - p).Prime) →
    ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 5).Prime ∧ (6*b + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1
