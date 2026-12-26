import OMAReductions.R_oeis_a067126_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a067126_R1_H2_R1_H2_R1

open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 OMA.R_oeis_a067126_R1
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 A067126Gap A067126Deficit

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 70500000000000^2 ≤ a → a.Prime → b.Prime → a < b →
    (∀ r : ℕ, a < r → r < b → ¬r.Prime) → 4*a < (b-a-1)^2 → (b-a)^19 ≤ a^10

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 70500000000000^2 ≤ a → a.Prime → b.Prime → a < b →
    (∀ r : ℕ, a < r → r < b → ¬r.Prime) → 4*a < (b-a-1)^2 → (b-a)^19 ≤ a^10

theorem main : H1 → H2 → OMA.R_oeis_a067126_R1_H2_R1.H2 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a067126_R1_H2_R1_H2_R1
