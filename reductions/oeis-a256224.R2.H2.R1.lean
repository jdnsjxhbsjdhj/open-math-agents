import OMAReductions.R_oeis_a256224_R2

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_oeis_a256224_R2_H2_R1

open OMA.S_oeis_a256224
open OMA.S_oeis_a256224 ParallelA256224

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → 4 ≤ m.primeFactors.card → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 4 ≤ m.primeFactors.card → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a256224_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a256224_R2_H2_R1
