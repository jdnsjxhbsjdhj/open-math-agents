import OMAReductions.R_oeis_a227908_R1_H2_R1

/-!
Split tail 1000000 < n at n = 1001000.
-/

namespace OMA.R_oeis_a227908_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 1001000 → n ∉ ({1, 16, 292} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1001000 < n → n ∉ ({1, 16, 292} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227908_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a227908_R1_H2_R1_H2_R1
