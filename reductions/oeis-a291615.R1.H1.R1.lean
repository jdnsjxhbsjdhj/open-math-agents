import OMAReductions.R_oeis_a291615_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a291615_R1_H1_R1

open OMA.S_oeis_a291615

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ OMA.S_oeis_a291615.IsPrimitiveRootMod q p ∧
      OMA.S_oeis_a291615.IsPrimitiveRootMod q (OMA.S_oeis_a291615.nthPrime q)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ OMA.S_oeis_a291615.IsPrimitiveRootMod q p ∧
      OMA.S_oeis_a291615.IsPrimitiveRootMod q (OMA.S_oeis_a291615.nthPrime q)

theorem main : H1 → H2 → OMA.R_oeis_a291615_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a291615_R1_H1_R1
