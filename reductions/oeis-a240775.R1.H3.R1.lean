import OMAReductions.R_oeis_a240775_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a240775_R1_H3_R1

open OMA.S_oeis_a240775

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime →
    (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨
      p % 840 = 529) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime →
    (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨
      p % 840 = 529) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a240775_R1.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a240775_R1_H3_R1
