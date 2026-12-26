import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2

/-!
Split H1 at core = 300.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1

open CarmichaelTotient Nat

def H1 : Prop :=
  ∀ core : ℕ, core ≤ 300 → ¬ 2 ∣ core → 14243325497163 ∣ core → ¬ 81 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 2 * core.totient) ∨
    (∃ third : ℕ, third ≠ core ∧ third ≠ 2 * core ∧ third.totient = core.totient)

def H2 : Prop :=
  ∀ core : ℕ, 300 < core → ¬ 2 ∣ core → 14243325497163 ∣ core → ¬ 81 ∣ core →
    (343 ∣ core ∨ 757 ∣ core) →
    (∃ oddPartner : ℕ, ¬ 2 ∣ oddPartner ∧ oddPartner.totient = 2 * core.totient) ∨
    (∃ third : ℕ, third ≠ core ∧ third ≠ 2 * core ∧ third.totient = core.totient)

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2.H1 := by
  intro h1 h2 core
  by_cases hle : core ≤ 300
  · exact h1 core hle
  · exact h2 core (by omega)

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R2_H1_R1
