import OMAReductions.R_oeis_a225078_R1

namespace OMA.R_oeis_a225078_R1_H2_R1

/-- Discharges all thresholds `1000 ≤ M < 4990` via the Legendre-endpoint prime pair at `n = 4990` (`24900101` and `24910079`). -/
def H1 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → M < 4990 →
    ∃ n : ℕ, M < n ∧ ((n ^ 2 + 1).Prime ∧ ((n + 1) ^ 2 - 2).Prime)

/-- Remaining unbounded thresholds `4990 ≤ M`. -/
def H2 : Prop :=
  ∀ M : ℕ, 4990 ≤ M →
    ∃ n : ℕ, M < n ∧ ((n ^ 2 + 1).Prime ∧ ((n + 1) ^ 2 - 2).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a225078_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 4990
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a225078_R1_H2_R1
