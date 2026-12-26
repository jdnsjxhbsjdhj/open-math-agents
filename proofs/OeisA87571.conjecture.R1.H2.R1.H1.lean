import OMAReductions.R_OeisA87571_conjecture_R1_H2_R1

open OeisA87571

private lemma nonzero_of_prime_concat {n k : ℕ} (hk : k < n)
    (hp : (concatNum n k).Prime) : a n ≠ 0 := by
  unfold a
  split
  · rename_i p h
    have hp' := List.find?_some h
    exact (of_decide_eq_true hp' : p.Prime).ne_zero
  · rename_i h
    exact False.elim (List.find?_eq_none.mp h _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) (decide_eq_true hp))

theorem OMA.solution : OMA.R_OeisA87571_conjecture_R1_H2_R1.H1 := by
  intro M _ hM
  refine ⟨684, by omega, by decide, by norm_num, nonzero_of_prime_concat (k := 1) (by decide) ?_⟩
  rw [show concatNum 684 1 = 684683 by decide +kernel]
  norm_num
