import OMAStatements.S_mo_487031
open Filter MeasureTheory Set OMA.S_mo_487031
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_487031.main := by
  intro Y _ K ν H δ C hd hc mass semigroup fixed smooth t ht y
  have pos := sub_pos.mpr ht
  let μ := ν (t-δ) y
  have finite : IsFiniteMeasure μ := (mass _ pos y).1
  have le : μ.real univ ≤ 1 := (mass _ pos y).2
  have int (s) : Integrable (K δ s) μ := (semigroup _ pos s y).1
  have eq (s) : K t s y = ∫ z, K δ s z ∂μ := by
    simpa [μ,add_sub_cancel] using (semigroup _ pos s y).2
  apply le_of_tendsto' (smooth t (hd.trans ht) y).abs
  intro s
  change |OMA.S_mo_487031.diff (fun b => K t b y) s| ≤ C
  have bound : ‖∫ z, OMA.S_mo_487031.diff (fun b => K δ b z) s ∂μ‖ ≤ ∫ _ : Y, C ∂μ := by
    apply norm_integral_le_of_norm_le (integrable_const C)
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact fixed s z
  unfold OMA.S_mo_487031.diff at bound ⊢
  dsimp only at bound ⊢
  have hadd : Integrable (fun z => K δ s z + K δ (-s) z) μ := (int s).add (int (-s))
  rw [integral_div, integral_sub hadd ((int 0).const_mul 2),
    integral_add (int s) (int (-s)), integral_const_mul, integral_const, smul_eq_mul,
    Real.norm_eq_abs] at bound
  rw [eq s,eq (-s),eq 0]
  exact bound.trans (mul_le_of_le_one_left hc le)
