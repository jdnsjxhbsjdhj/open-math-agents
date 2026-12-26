import OMAReductions.R_oeis_a330005_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_oeis_a330005_R1_H2_R1

open OMA.S_oeis_a330005

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → ∃ n : ℕ, ∃ S : Finset ℕ, b ≤ S.card ∧
    ∀ L ∈ S, EndsWithSquare (terms (n + 1)) L

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∃ n : ℕ, ∃ S : Finset ℕ, b ≤ S.card ∧
    ∀ L ∈ S, EndsWithSquare (terms (n + 1)) L

theorem main : H1 → H2 → OMA.R_oeis_a330005_R1.H2 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_oeis_a330005_R1_H2_R1
