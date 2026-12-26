import OMAStatements.S_mo_87990
open Real MeasureTheory OMA.S_mo_87990

-- Three equal observations with q = 2: translating both integrals compares the values at 5 and at 0 without computing any integral.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87990.main) := fun H => by
  obtain ⟨c, p, h⟩ := H 2 (by simp) [(0,2),(0,2),(0,2)] (by simp) (by simp)
  have K := (h 5).symm.trans (.trans ?_ congr(exp (-10) * $(h 0)))
  · norm_num [proposed, kernel, p.ne', ← exp_add, mul_comm c] at K
  simp only [marginal, kernel, ← integral_const_mul, ← exp_add]
  rw [← integral_add_right_eq_self _ 2]
  congr 1 with
  rw [← integral_add_right_eq_self _ 1]
  ring_nf
