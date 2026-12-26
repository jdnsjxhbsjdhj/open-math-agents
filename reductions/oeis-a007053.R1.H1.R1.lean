import OMAReductions.R_oeis_a007053_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a007053_R1_H1_R1

def H1 : Prop :=
  ∀ n y : ℕ, n ≤ 300 → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

def H2 : Prop :=
  ∀ n y : ℕ, 300 < n → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a007053_R1.H1 := by
  intro h1 h2 n y
  by_cases hle : n ≤ 300
  · exact h1 n y hle
  · exact h2 n y (by omega)

end OMA.R_oeis_a007053_R1_H1_R1
