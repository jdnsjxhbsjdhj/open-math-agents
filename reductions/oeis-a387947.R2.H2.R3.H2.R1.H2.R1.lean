import OMAReductions.R_oeis_a387947_R2_H2_R3_H2_R1
import Mathlib

/-!
Split tail 200 < m at m = 500.
-/

namespace OMA.R_oeis_a387947_R2_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 200 < m → m ≤ 500 → Even m → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2

def H2 : Prop :=
  ∀ m : ℕ, 500 < m → Even m → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 m hm he
  by_cases hle : m ≤ 500
  · exact h1 m hm hle he
  · exact h2 m (by omega) he

end OMA.R_oeis_a387947_R2_H2_R3_H2_R1_H2_R1
