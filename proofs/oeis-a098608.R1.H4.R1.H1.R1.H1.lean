import OMAReductions.R_oeis_a098608_R1_H4_R1_H1_R1
import Mathlib

-- Infer the residue list from the hypothesis, so only the imported list is checked.
private theorem above_cutoff {m : ℕ} {xs : List ℕ}
    (hm : m ∈ xs) (hall : ∀ x ∈ xs, 300 < x) : 300 < m :=
  hall m hm

theorem OMA.solution : OMA.R_oeis_a098608_R1_H4_R1_H1_R1.H1 := by
  intro m _ hmax _ hmem _
  rw [Nat.mod_eq_of_lt (by omega : m < 10000000000)] at hmem
  exact (Nat.not_lt_of_ge hmax (above_cutoff hmem (by decide +kernel))).elim
