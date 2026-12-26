import OMAReductions.R_oeis_a238645_R1_H2_R1

/-!
Split H1 interval 40 < n at n = 340.
-/

namespace OMA.R_oeis_a238645_R1_H2_R1_H1_R1

open OMA.S_oeis_a238645

def H1 : Prop :=
  ∀ n : ℕ, 40 < n → n ≤ 340 → Odd n →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 340 < n → Odd n →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238645_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 340
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a238645_R1_H2_R1_H1_R1
