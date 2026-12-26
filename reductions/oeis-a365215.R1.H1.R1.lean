import OMAReductions.R_oeis_a365215_R1

/-!
Split H1 at i = 300.
-/

namespace OMA.R_oeis_a365215_R1_H1_R1

open OMA.S_oeis_a365215

def H1 : Prop :=
  ∀ i : ℕ, i ≤ 300 → i < 28 → L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i

def H2 : Prop :=
  ∀ i : ℕ, 300 < i → i < 28 → L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i

theorem main : H1 → H2 → OMA.R_oeis_a365215_R1.H1 := by
  intro h1 h2 i
  by_cases hle : i ≤ 300
  · exact h1 i hle
  · exact h2 i (by omega)

end OMA.R_oeis_a365215_R1_H1_R1
