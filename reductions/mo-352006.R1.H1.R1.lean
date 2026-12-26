import OMAReductions.R_mo_352006_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_mo_352006_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → q % 12 = 7 → ∃ u : ℕ, (q ^ 2 - 4 * u).Prime ∧ (16 * u ^ 2 - q).Prime

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → q % 12 = 7 → ∃ u : ℕ, (q ^ 2 - 4 * u).Prime ∧ (16 * u ^ 2 - q).Prime

theorem main : H1 → H2 → OMA.R_mo_352006_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_mo_352006_R1_H1_R1
