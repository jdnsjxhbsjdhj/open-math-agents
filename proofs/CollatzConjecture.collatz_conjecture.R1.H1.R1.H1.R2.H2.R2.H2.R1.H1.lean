import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1

/-!
Proof of `OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1`.

Since `N ≤ 300`, no natural number `n` satisfies both `n ≤ N` and `10000 ≤ n`, so the universal
claim holds vacuously.
-/

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro N hN
  exact ⟨0, fun n hn1 hn2 => by omega⟩
