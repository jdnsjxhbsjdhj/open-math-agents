import OMAStatements.S_minimum_symmetric_qubit_code_three_errors

/-!
# Reduction R1 for `minimum-symmetric-qubit-code-three-errors` (OQP A41)

Splits the minimum-length theorem `Admissible 37 ∧ ∀ n : ℕ, Admissible n → 37 ≤ n` into:
- `H1`: existence of an admissible 37-qubit permutation-invariant code (`n_min ≤ 37`),
- `H2`: non-existence for all `n ≤ 34` (quantum Singleton + 2-copy scalar LP + 3-copy SU(2)/PPT ceiling),
- `H3`: non-existence at `n = 35` and `n = 36` (4-copy `(2, 2)` pure-state SDP frontier).
-/

namespace OMA.R_minimum_symmetric_qubit_code_three_errors_R1

/-- Upper bound: an admissible 3-error-correcting permutation-invariant code exists on 37 qubits. -/
def H1 : Prop :=
  OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 37

/-- Lower bound through the 3-copy SU(2)+PPT ceiling: no admissible code exists for `n ≤ 34`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 34 → ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible n

/-- Remaining lengths below 37: no admissible code exists on 35 or 36 qubits. -/
def H3 : Prop :=
  ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 35 ∧
    ¬ OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible 36

theorem main : H1 → H2 → H3 → type_of% @OMA.S_minimum_symmetric_qubit_code_three_errors.main := by
  intro h1 h2 h3
  refine ⟨h1, fun n hn => ?_⟩
  by_contra hlt
  have hle : n ≤ 36 := by omega
  rcases Nat.lt_or_eq_of_le hle with hlt36 | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt36) with hlt35 | rfl
    · exact h2 n (Nat.lt_succ_iff.mp hlt35) hn
    · exact h3.1 hn
  · exact h3.2 hn

end OMA.R_minimum_symmetric_qubit_code_three_errors_R1
