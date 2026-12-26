import OMAReductions.R_oeis_a327975_R1

/-!
Split tail 5 ≤ B at B = 305.
-/

namespace OMA.R_oeis_a327975_R1_H2_R1

open Finset OMA.S_oeis_a327975

def H1 : Prop :=
  ∀ B : ℕ, 5 ≤ B → B ≤ 305 → ∃ m ≤ B^2 / 4, B < m ∧
    (∀ p ≤ m, p.Prime → ¬ p^p ∣ m) ∧
    ∃ k ≤ B+1, arithDeriv^[k] m = 5 ∧ ∀ i < k, arithDeriv^[i+1] m ≤ B

def H2 : Prop :=
  ∀ B : ℕ, 305 < B → ∃ m ≤ B^2 / 4, B < m ∧
    (∀ p ≤ m, p.Prime → ¬ p^p ∣ m) ∧
    ∃ k ≤ B+1, arithDeriv^[k] m = 5 ∧ ∀ i < k, arithDeriv^[i+1] m ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a327975_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 305
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a327975_R1_H2_R1
