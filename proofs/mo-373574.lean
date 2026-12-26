import OMAStatements.S_mo_373574

open OMA.S_mo_373574
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_373574.main := by
  intro C _ down up dc uc de ue fac unique X e he
  obtain ⟨M, p, i, hp, hi, h⟩ := fac e
  obtain ⟨N, q, j, hq, hj, k⟩ := fac (i ≫ p)
  have eq : (p ≫ q) ≫ (j ≫ i) = p ≫ i := by
    calc
      _ = p ≫ (q ≫ j) ≫ i := by simp only [Category.assoc]
      _ = (p ≫ i) ≫ (p ≫ i) := by rw [k]; simp only [Category.assoc]
      _ = _ := by rw [h, he]
  have mn := unique _ _ _ _ hp hi (dc p q hp hq) (uc j i hj hi) eq.symm
  subst N
  refine ⟨M, p, i, h, ?_⟩
  rw [← k, de q hq, ue j hj, Category.id_comp]
