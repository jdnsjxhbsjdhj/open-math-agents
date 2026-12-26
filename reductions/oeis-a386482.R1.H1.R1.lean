import OMAReductions.R_oeis_a386482_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a386482_R1_H1_R1

open OMA.S_oeis_a386482

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Odd k → 1 < k → ¬ k.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Odd k → 1 < k → ¬ k.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → OMA.R_oeis_a386482_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a386482_R1_H1_R1
