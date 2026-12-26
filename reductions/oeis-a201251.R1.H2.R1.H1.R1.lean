import OMAReductions.R_oeis_a201251_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a201251_R1_H2_R1_H1_R1

open OMA.S_oeis_a201251

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) → 88799 ≤ q →
    50 * (q - p) < Nat.log 3 q ^ 8

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) → 88799 ≤ q →
    50 * (q - p) < Nat.log 3 q ^ 8

theorem main : H1 → H2 → OMA.R_oeis_a201251_R1_H2_R1.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a201251_R1_H2_R1_H1_R1
