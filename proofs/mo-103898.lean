import OMAStatements.S_mo_103898

open OMA.S_mo_103898

theorem OMA.solution : type_of% @OMA.S_mo_103898.main := by
  intro k
  constructor
  · intro u hm hp
    have h : 1 - k^2*u^2 ≠ 0 := by
      rw [show 1 - k^2*u^2 = (1-k*u)*(1+k*u) by ring]
      exact mul_ne_zero hm hp
    unfold mean
    field_simp
    <;> ring
  · unfold mean
    have hd := hasDerivAt_id' (0 : ℝ)
    have h := (((hd.const_add k).div ((hd.const_mul k).const_sub 1) (by norm_num)).add
      ((hd.sub_const k).div ((hd.const_mul k).const_add 1) (by norm_num))).div_const 2
    convert h using 1 <;> first | rfl | (norm_num; ring)
