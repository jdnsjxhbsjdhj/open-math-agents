import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H1_R1

/-!
Proof of `CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R2.H2.R2.H1.R1.H1`.

The hypothesis `H1` quantifies over `N ≤ 300` and asks for a `k : ℕ` such that for all `n : ℕ`
satisfying `n ≤ N` and `10000 ≤ n` (along with additional conditions), the Collatz trajectory of
`n` drops below `n` within `k` steps. Since `n ≤ N ≤ 300` contradicts `10000 ≤ n`, the inner
universal statement holds vacuously for `k = 0`.
-/

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro N hN
  exact ⟨0, fun n hn hge _ _ _ => by omega⟩
