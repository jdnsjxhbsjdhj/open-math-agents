import OMAReductions.R_mo_417511_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_mo_417511_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → q.Prime → r.Prime → Odd q → q < r → r < q ^ 2 →
    ∃ p : ℕ, p.Prime ∧ (q - 1) * r < p ∧ p < q * r

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → q.Prime → r.Prime → Odd q → q < r → r < q ^ 2 →
    ∃ p : ℕ, p.Prime ∧ (q - 1) * r < p ∧ p < q * r

theorem main : H1 → H2 → OMA.R_mo_417511_R1_H2_R1.H2 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_mo_417511_R1_H2_R1_H2_R1
