import OMAReductions.R_oeis_a007053_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a007053_R1_H2_R1

def H1 : Prop :=
  ∀ n y q : ℕ, n ≤ 300 → 3 < n → 1 < y → q.Prime → q ≠ 2 → Nat.primeCounting (2 ^ n) ≠ y ^ q

def H2 : Prop :=
  ∀ n y q : ℕ, 300 < n → 3 < n → 1 < y → q.Prime → q ≠ 2 → Nat.primeCounting (2 ^ n) ≠ y ^ q

theorem main : H1 → H2 → OMA.R_oeis_a007053_R1.H2 := by
  intro h1 h2 n y q
  by_cases h : n ≤ 300
  · exact h1 n y q h
  · exact h2 n y q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007053_R1_H2_R1
