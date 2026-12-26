import OMAReductions.R_oeis_a217621_R1_H1_R1

/-!
Split tail 435 ≤ p at p = 735.
-/

namespace OMA.R_oeis_a217621_R1_H1_R1_H2_R1

open OMA.S_oeis_a217621

def H1 : Prop :=
  ∀ p : ℕ, 435 ≤ p → p ≤ 735 → p.Prime → p % 3 = 1 →
    (∃ y : ℕ, y ^ 2 = 2 * p + 1939) →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 735 < p → p.Prime → p % 3 = 1 →
    (∃ y : ℕ, y ^ 2 = 2 * p + 1939) →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a217621_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 735
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a217621_R1_H1_R1_H2_R1
