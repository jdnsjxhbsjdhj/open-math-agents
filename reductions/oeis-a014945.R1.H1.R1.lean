import OMAReductions.R_oeis_a014945_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a014945_R1_H1_R1

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 300 → 0 < k → k ∣ 4 ^ k - 1 → p.Prime → p ≠ 1093 → p ≠ 3511 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ∣ k → ¬ p ^ 2 ∣ (4 ^ k - 1) / k

def H2 : Prop :=
  ∀ k p : ℕ, 300 < k → 0 < k → k ∣ 4 ^ k - 1 → p.Prime → p ≠ 1093 → p ≠ 3511 →
    p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ∣ k → ¬ p ^ 2 ∣ (4 ^ k - 1) / k

theorem main : H1 → H2 → OMA.R_oeis_a014945_R1.H1 := by
  intro h1 h2 k p
  by_cases hle : k ≤ 300
  · exact h1 k p hle
  · exact h2 k p (by omega)

end OMA.R_oeis_a014945_R1_H1_R1
