import OMAStatements.S_mo_393722

/- Finite real triangle-count model with coproduct transpose to product in orthonormal bases. The composite has quadratic form equal to a sum of squares and kernel equal to that of the coproduct. No geometric adjointness or Floer transversality is asserted. -/
open OMA.S_mo_393722

theorem OMA.solution : type_of% @OMA.S_mo_393722.main := by
  intro X Y _ _ m v d w
  have e : (∑ x, v x * w x) = ∑ y, (d y)^2 := by
    unfold w
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [sq, show d y * d y = (∑ x, m x y * v x) * d y from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  refine ⟨e, ?_, ?_⟩
  · intro h y
    have z : (∑ j, (d j)^2) = 0 := by rw [← e]; simp [h]
    have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d j))).mp z y (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp b
  · intro h x
    simp [w,h]
