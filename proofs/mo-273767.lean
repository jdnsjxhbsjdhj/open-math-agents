import OMAStatements.S_mo_273767

open OMA.S_mo_273767

theorem OMA.solution : type_of% @OMA.S_mo_273767.main := by
  constructor
  · intro A B _ _ f g hgf
    constructor
    · intro a ha
      have := hgf a
      rw [ha, map_zero] at this
      exact this.symm
    · intro ι v hv
      rw [linearIndependent_iff'] at hv ⊢
      intro s c hc i hi
      have hmap : g (∑ j ∈ s, c j • f (v j)) = 0 := by rw [hc, map_zero]
      simp only [map_sum, map_zsmul, hgf] at hmap
      have h2 : ∑ j ∈ s, (2 * c j) • v j = 0 := by
        convert hmap using 2 with j
        rw [smul_smul, mul_comm]
      have hzero := hv s (fun j => 2 * c j) h2 i hi
      omega
  · intro rMW_R r_fib k_ram hST hk
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
