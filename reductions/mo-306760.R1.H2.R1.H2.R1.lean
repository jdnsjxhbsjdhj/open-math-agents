import OMAReductions.R_mo_306760_R1_H2_R1

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_mo_306760_R1_H2_R1_H2_R1

open Finset OMA.S_mo_306760

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → Odd m → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ m) →
    3 * nonunitaryDivisorSum m ≠ 2 * m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ m) →
    3 * nonunitaryDivisorSum m ≠ 2 * m

theorem main : H1 → H2 → OMA.R_mo_306760_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_mo_306760_R1_H2_R1_H2_R1
