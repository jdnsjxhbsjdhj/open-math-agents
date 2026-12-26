import OMAReductions.R_oeis_a131394_R2

/-!
Split H1 interval 0 < k at k = 300.
-/

namespace OMA.R_oeis_a131394_R2_H1_R1

open OMA.S_oeis_a131394
open scoped Classical
open Finset

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ n : ℕ, a n + k < a (n+1) ∧
    ∀ i ≤ n, a i ≤ a n ∨ a n + k < a i

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, a n + k < a (n+1) ∧
    ∀ i ≤ n, a i ≤ a n ∨ a n + k < a i

theorem main : H1 → H2 → OMA.R_oeis_a131394_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a131394_R2_H1_R1
