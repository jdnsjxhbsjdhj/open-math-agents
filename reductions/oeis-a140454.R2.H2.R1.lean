import OMAReductions.R_oeis_a140454_R2

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_oeis_a140454_R2_H2_R1

open OMA.S_oeis_a140454

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → k ≤ 9 →
    a k ≤ ([4, 13, 52, 259, 1595, 10548, 74914, 563533, 4387106] : List ℕ).getD (k - 1) 0

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 9 →
    a k ≤ ([4, 13, 52, 259, 1595, 10548, 74914, 563533, 4387106] : List ℕ).getD (k - 1) 0

theorem main : H1 → H2 → OMA.R_oeis_a140454_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a140454_R2_H2_R1
