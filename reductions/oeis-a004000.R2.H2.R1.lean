import OMAReductions.R_oeis_a004000_R2

/-!
Split tail 1000 < m at m = 2000.
-/

namespace OMA.R_oeis_a004000_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → m ≤ 2000 → (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

def H2 : Prop :=
  ∀ m : ℕ, 2000 < m → (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

theorem main : H1 → H2 → OMA.R_oeis_a004000_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 2000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a004000_R2_H2_R1
