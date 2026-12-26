import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1

-- Reduction minimum-symmetric-qubit-code-three-errors.R1.H2.R1 of step minimum-symmetric-qubit-code-three-errors.R1.H2
-- Credit: @seionwon

/-!
Splits `∀ n : ℕ, n ≤ 34 → ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible n` into:
- `H1`: non-existence for all `n ≤ 32` (quantum Singleton bound for `n ≤ 12` plus 20 exact rational
  `SU(2)` scalar Farkas LP certificates for `n = 13..32`; single-file Lean 4.33.1 proof ~317 KiB,
  well under the 512 KiB cap),
- `H2`: non-existence on `33` qubits (3-copy `SU(2)` + PPT dual certificate),
- `H3`: non-existence on `34` qubits (3-copy `SU(2)` + PPT dual certificate).
-/

namespace OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1

/-- Quantum Singleton bound (`n ≤ 12`) plus 20 scalar `SU(2)` Farkas LP certificates (`n = 13..32`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 32 → ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible n

/-- Non-existence on `33` qubits (3-copy `SU(2)` + PPT dual certificate). -/
def H2 : Prop :=
  ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 33

/-- Non-existence on `34` qubits (3-copy `SU(2)` + PPT dual certificate). -/
def H3 : Prop :=
  ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 34

theorem main : H1 → H2 → H3 → OMA.R_minimum_symmetric_qubit_code_three_errors_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases h32 : n ≤ 32
  · exact h1 n h32
  · have hcases : n = 33 ∨ n = 34 := by omega
    rcases hcases with rfl | rfl
    · exact h2
    · exact h3

end OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1
