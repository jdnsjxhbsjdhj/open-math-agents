import OMAReductions.R_oeis_a060318_R1_H1_R2

/-!
Split H2 at v = 300.
-/

namespace OMA.R_oeis_a060318_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ v u : ℕ, v ≤ 300 → u % 9 = 8 → 8 < u →
    2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

def H2 : Prop :=
  ∀ v u : ℕ, 300 < v → u % 9 = 8 → 8 < u →
    2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

theorem main : H1 → H2 → OMA.R_oeis_a060318_R1_H1_R2.H2 := by
  intro h1 h2 v u
  by_cases hle : v ≤ 300
  · exact h1 v u hle
  · exact h2 v u (by omega)

end OMA.R_oeis_a060318_R1_H1_R2_H2_R1
