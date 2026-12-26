import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2

/-!
Split H2 at core = 300.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1

open CarmichaelTotient Nat

def H1 : Prop :=
  ∀ core : ℕ, core ≤ 300 → ¬ 2 ∣ core → 14243325497163 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∀ preimage : ℕ, preimage.totient = core.totient → preimage = core ∨ preimage = 2 * core) →
    (∃ preimage : ℕ, ¬ 2 ∣ preimage ∧ preimage.totient = 2 * core.totient) →
    (∀ preimage : ℕ, ¬ 2 ∣ preimage → preimage.totient = 2 * core.totient → ¬ 3 ∣ preimage) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 6 * core.totient) ∨
    (∃ third : ℕ, third ≠ 3 * core ∧ third ≠ 6 * core ∧ third.totient = 3 * core.totient)

def H2 : Prop :=
  ∀ core : ℕ, 300 < core → ¬ 2 ∣ core → 14243325497163 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∀ preimage : ℕ, preimage.totient = core.totient → preimage = core ∨ preimage = 2 * core) →
    (∃ preimage : ℕ, ¬ 2 ∣ preimage ∧ preimage.totient = 2 * core.totient) →
    (∀ preimage : ℕ, ¬ 2 ∣ preimage → preimage.totient = 2 * core.totient → ¬ 3 ∣ preimage) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 6 * core.totient) ∨
    (∃ third : ℕ, third ≠ 3 * core ∧ third ≠ 6 * core ∧ third.totient = 3 * core.totient)

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2.H2 := by
  intro h1 h2 core
  by_cases hle : core ≤ 300
  · exact h1 core hle
  · exact h2 core (by omega)

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H2_R1
