import OMAReductions.R_oeis_a237453_R1

/-!
Split H3 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a237453_R1_H3_R1

open OMA.S_oeis_a237453

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ∃ p : ℕ, p.Prime ∧
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (p * n + Nat.primeCounting p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ p : ℕ, p.Prime ∧
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
      (p * n + Nat.primeCounting p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237453_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237453_R1_H3_R1
