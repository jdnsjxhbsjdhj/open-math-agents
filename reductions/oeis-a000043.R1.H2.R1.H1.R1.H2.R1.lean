import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 31 < p → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    Nat.Coprime (p - 1) (2 ^ p - 1) →
    (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] → (2 ^ p - 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 31 < p → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    Nat.Coprime (p - 1) (2 ^ p - 1) →
    (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] → (2 ^ p - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1
