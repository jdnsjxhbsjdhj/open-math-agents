import OMAStatements.S_mo_472727

open OMA.S_mo_472727 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_472727.main := by
  classical
  intro C _ _ I _ X Y A B ι π κ q f d hx hy ho hd
  have H (i : I) : ι i ≫ f = d i ≫ κ i := by
    calc
      _ = ι i ≫ f ≫ (∑ j, q j ≫ κ j) := by rw [hy, Category.comp_id]
      _ = _ := by
        rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single i]
        · rw [← Category.assoc f, ← Category.assoc, hd]
        · intro j _ hj
          rw [← Category.assoc f, ← Category.assoc, ho i j (Ne.symm hj) (ι i ≫ f ≫ q j)]
          simp
        · simp
  refine ⟨H, ?_⟩
  calc
    f = (∑ i, π i ≫ ι i) ≫ f := by rw [hx, Category.id_comp]
    _ = _ := by simp only [Preadditive.sum_comp, Category.assoc, H]
