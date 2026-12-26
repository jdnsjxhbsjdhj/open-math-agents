import OMAReductions.R_oeis_a241504_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a241504_R1_H1_R1

open OMA.S_oeis_a241504

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧ IsPartitionNumber g

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧ IsPartitionNumber g

theorem main : H1 → H2 → OMA.R_oeis_a241504_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a241504_R1_H1_R1
