import OMAReductions.R_oeis_a033919_R1_H1_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a033919_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 4 = 1 → 30000 ≤ k → k < 55000 → ∃ m : ℕ, (k + 2 ^ m).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 4 = 1 → 30000 ≤ k → k < 55000 → ∃ m : ℕ, (k + 2 ^ m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a033919_R1_H1_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a033919_R1_H1_R2_H2_R1
