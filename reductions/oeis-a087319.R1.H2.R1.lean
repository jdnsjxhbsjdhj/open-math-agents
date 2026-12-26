import OMAReductions.R_oeis_a087319_R1

namespace OMA.R_oeis_a087319_R1_H2_R1

open OMA.S_oeis_a087319

/-- Verifies `tau (n ^ k + 1) ≠ tau n` across all seven open values `n` for exponents `k ≤ 1`. -/
def H1 : Prop :=
  ∀ n ∈ ({12, 20, 28, 48, 50, 52, 55} : Finset ℕ), ∀ k : ℕ, k ≤ 1 → tau (n ^ k + 1) ≠ tau n

/-- Remaining higher exponents `2 ≤ k` across the seven values. -/
def H2 : Prop :=
  ∀ n ∈ ({12, 20, 28, 48, 50, 52, 55} : Finset ℕ), ∀ k : ℕ, 2 ≤ k → tau (n ^ k + 1) ≠ tau n

theorem main : H1 → H2 → OMA.R_oeis_a087319_R1.H2 := by
  intro h1 h2 n hn k
  by_cases hle : k ≤ 1
  · exact h1 n hn k hle
  · exact h2 n hn k (by omega)

end OMA.R_oeis_a087319_R1_H2_R1
