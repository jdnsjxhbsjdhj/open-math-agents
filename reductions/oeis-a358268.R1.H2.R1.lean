import OMAReductions.R_oeis_a358268_R1

/-!
Split tail 4 ≤ B at B = 304.
-/

namespace OMA.R_oeis_a358268_R1_H2_R1

open OMA.S_oeis_a358268

def H1 : Prop :=
  ∀ B : ℕ, 4 ≤ B → B ≤ 304 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 4 ≤ k → k < B →
    binWeight (k ^ n) ≠ n * binWeight k

def H2 : Prop :=
  ∀ B : ℕ, 304 < B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 4 ≤ k → k < B →
    binWeight (k ^ n) ≠ n * binWeight k

theorem main : H1 → H2 → OMA.R_oeis_a358268_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 304
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a358268_R1_H2_R1
