import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 101 ≤ p → p % 4 = 3 → Squarefree (2 ^ p - 1) →
    ((p - 1) / 2) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7)) →
    (2 ^ p - 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 101 ≤ p → p % 4 = 3 → Squarefree (2 ^ p - 1) →
    ((p - 1) / 2) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → 2 * p ∣ q - 1 ∧ (q % 8 = 1 ∨ q % 8 = 7)) →
    (2 ^ p - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1
