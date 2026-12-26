import OMAReductions.R_oeis_a260947_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a260947_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 37 ≤ p → p % 4 = 3 → ¬ 3 ∣ p - 1 →
    ¬ ((p - 1) / 2).Prime → ¬ 5 ∣ p - 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b < p ∧
      IsPrimitiveRoot (a : ZMod p) (p - 1) ∧
      IsPrimitiveRoot (b : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a + b : ℕ) : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a * b * (a + b) : ℕ) : ZMod p) (p - 1)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 37 ≤ p → p % 4 = 3 → ¬ 3 ∣ p - 1 →
    ¬ ((p - 1) / 2).Prime → ¬ 5 ∣ p - 1 → ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b < p ∧
      IsPrimitiveRoot (a : ZMod p) (p - 1) ∧
      IsPrimitiveRoot (b : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a + b : ℕ) : ZMod p) (p - 1) ∧
      IsPrimitiveRoot ((a * b * (a + b) : ℕ) : ZMod p) (p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a260947_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a260947_R1_H2_R1_H2_R1
