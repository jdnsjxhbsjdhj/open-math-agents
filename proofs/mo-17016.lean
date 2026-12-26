import OMAStatements.S_mo_17016

open OMA.S_mo_17016

theorem OMA.solution : type_of% @OMA.S_mo_17016.main := by
  intro K _ A B C D _ _ _ _ _ _ _ _ _ _ _ _ q c ha hb hc hd hq
  have eq := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top] at eq
  have ec := c.finrank_range_add_finrank_ker
  have he := (LinearMap.range c).finrank_le
  constructor
  · apply Submodule.finrank_eq_zero.mp
    omega
  · omega
