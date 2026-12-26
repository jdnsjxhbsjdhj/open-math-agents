import OMAReductions.R_mo_487119_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_mo_487119_R2_H2_R1

open OMA.S_mo_487119 (finalB)

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k →
    k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k →
    k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime

theorem main : H1 → H2 → OMA.R_mo_487119_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_mo_487119_R2_H2_R1
