import OMAReductions.R_oeis_a131394_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a131394_R2_H2_R1

open OMA.S_oeis_a131394
open scoped Classical
open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, ∀ i ≤ n, a i + k < a (n+1)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, ∀ i ≤ n, a i + k < a (n+1)

theorem main : H1 → H2 → OMA.R_oeis_a131394_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a131394_R2_H2_R1
