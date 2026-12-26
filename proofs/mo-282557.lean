import OMAStatements.S_mo_282557

-- Control: feed the constant-in-time input built from v and the transported u, so the integrand is constant.
open OMA.S_mo_282557 in
theorem OMA.solution : type_of% @OMA.S_mo_282557.main :=
  ⟨⟨fun u t _ x => by simpa [sol, abs_mul] using mul_le_mul_of_nonneg_left (u.norm_coe_le_norm (x - t)) (Real.exp_pos (-t)).le,
    fun T _ h => by simpa [sol] using (h (.const _ 1) 1 one_pos).choose_spec 0,
    fun T _ h => by simpa [sol] using (h (.const _ 1)).choose_spec 0⟩, fun T hT u v => ⟨⟨fun p =>
    (v (p.2 + ((T - p.1 : ℝ) : X)) - u (p.2 + ((T - p.1 : ℝ) : X) - T)) / T, by fun_prop⟩, fun x => by
    simp [sol]; field_simp; ring⟩, fun h => by simpa [sol] using h (.const _ 1)⟩
