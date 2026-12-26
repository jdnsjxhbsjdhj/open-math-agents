import OMAStatements.S_mo_73379

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_73379.main := by
  intro K _ n m V W _ _ _ _ _ _ f g
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_73379.lef
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.trace_id]
  · unfold OMA.S_mo_73379.lef
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.trace_tensorProduct', pow_add]
    ring
  · intro a b
    unfold OMA.S_mo_73379.lef
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.trace_comp_comm']
