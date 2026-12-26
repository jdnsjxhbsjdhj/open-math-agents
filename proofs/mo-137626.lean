import OMAStatements.S_mo_137626

open OMA.S_mo_137626

theorem OMA.solution : type_of% @OMA.S_mo_137626.main := by
  intro I _ _ g w hg hw
  rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), mul_two, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  let F := fun i => if i ≤ g b i then w b i else 0
  have eq : (∑ i, F (g b i)) = ∑ i, F i := Equiv.sum_comp (g b) F
  change _ = (∑ i, F i) + ∑ i, F i
  conv_rhs => rhs; rw [← eq]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [F, hg, hw]
  rcases lt_trichotomy i (g b i) with h | h | h
  · simp [h.le, h.not_ge, h.ne']
  · simp [← h]
  · simp [h.le, h.not_ge, h.ne]
