import OMAReductions.R_oeis_a282410_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a282410_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 1000 < p → p % 4 = 3 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 1000 < p → p % 4 = 3 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a282410_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a282410_R1_H2_R1_H2_R1
