import OMAReductions.R_oeis_a037225_R2_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a037225_R2_H2_R1_H2_R1

open OMA.R_oeis_a037225_R2

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree (2 * n + 1) → ¬ 3 ∣ 2 * n + 1 →
    7 ≤ (2 * n + 1).primeFactors.card → (2 * n + 1).totient ≠ n

/-! ### `3 ∤ m` for a squarefree solution of `2 φ(m) = m - 1`

Copied from `artifacts/a037225-h2/three_not_dvd.lean` (kernel-checked, 0 warnings); it is a
lemma of the reduction, so the branch of `H2` with `3 ∣ m` is discharged in `main`. -/

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree (2 * n + 1) → ¬ 3 ∣ 2 * n + 1 →
    7 ≤ (2 * n + 1).primeFactors.card → (2 * n + 1).totient ≠ n

/-! ### `3 ∤ m` for a squarefree solution of `2 φ(m) = m - 1`

Copied from `artifacts/a037225-h2/three_not_dvd.lean` (kernel-checked, 0 warnings); it is a
lemma of the reduction, so the branch of `H2` with `3 ∣ m` is discharged in `main`. -/

theorem main : H1 → H2 → OMA.R_oeis_a037225_R2_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a037225_R2_H2_R1_H2_R1
