import OMAReductions.R_oeis_a343376_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a343376_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 13 ≤ p → p % 4 = 1 →
    ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
      p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 13 ≤ p → p % 4 = 1 →
    ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ OMA.S_oeis_a343376.a r ∧
      p ∣ s ∧ s ∣ OMA.S_oeis_a343376.a s

theorem main : H1 → H2 → OMA.R_oeis_a343376_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a343376_R1_H1_R1
