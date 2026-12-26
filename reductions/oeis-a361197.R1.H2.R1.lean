import OMAReductions.R_oeis_a361197_R1

namespace OMA.R_oeis_a361197_R1_H2_R1

/-- Initial thresholds `B < 42`, certified by `Q = 10` (for `B < 10`) and `Q = 42` (for `10 ≤ B < 42`). -/
def H1 : Prop :=
  ∀ B : ℕ, B < 42 → ∃ Q : ℕ, sInf {n : ℕ | B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧
    ∀ x y : ℕ, 0 < x → 0 < y → x ^ 2 + y ^ 2 ≤ Q → n % (x ^ 2 + y ^ 2) ≠ y ^ 2} ≤ Q

/-- Remaining thresholds `42 ≤ B`. -/
def H2 : Prop :=
  ∀ B : ℕ, 42 ≤ B → ∃ Q : ℕ, sInf {n : ℕ | B < n ∧ 3 ≤ n ∧ 2 ∣ n ∧ Squarefree n ∧
    ∀ x y : ℕ, 0 < x → 0 < y → x ^ 2 + y ^ 2 ≤ Q → n % (x ^ 2 + y ^ 2) ≠ y ^ 2} ≤ Q

theorem main : H1 → H2 → OMA.R_oeis_a361197_R1.H2 := by
  intro h1 h2 B
  by_cases hlt : B < 42
  · exact h1 B hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a361197_R1_H2_R1
