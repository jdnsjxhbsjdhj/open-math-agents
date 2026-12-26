import OMAReductions.R_oeis_a098608_R1_H1_R1_H1_R1
import Mathlib

-- For this branch the list begins with 1. Every other entry exceeds 300.
private theorem only_one {m : ℕ} {xs : List ℕ}
    (hm : m ∈ xs) (hall : ∀ x ∈ xs, x ≤ 300 → x = 1) (hmax : m ≤ 300) : m = 1 :=
  hall m hm hmax

theorem OMA.solution : OMA.R_oeis_a098608_R1_H1_R1_H1_R1.H1 := by
  intro m _ hmax _ hmem _
  rw [Nat.mod_eq_of_lt (by omega : m < 10000000000)] at hmem
  have hm := only_one hmem (by decide +kernel) hmax
  subst m
  exact ⟨0, by decide⟩
