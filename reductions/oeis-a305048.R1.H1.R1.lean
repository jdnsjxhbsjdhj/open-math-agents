import OMAReductions.R_oeis_a305048_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a305048_R1_H1_R1

open OMA.S_oeis_a305048

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ k m : ℕ, 5 ^ k + 10 ^ m < p ∧ OMA.S_oeis_a305048.IsPrimitiveRootMod (5 ^ k + 10 ^ m) p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ k m : ℕ, 5 ^ k + 10 ^ m < p ∧ OMA.S_oeis_a305048.IsPrimitiveRootMod (5 ^ k + 10 ^ m) p

theorem main : H1 → H2 → OMA.R_oeis_a305048_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a305048_R1_H1_R1
