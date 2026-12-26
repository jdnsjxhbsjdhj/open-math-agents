import OMAReductions.R_oeis_a083339_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 158 < k at k = 458.
-/

namespace OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 158 < k → k ≤ 458 → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 458 < k → k % 6 = 3 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hk hm
  by_cases hle : k ≤ 458
  · exact h1 k hk hle hm
  · exact h2 k (by omega) hm

end OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1
