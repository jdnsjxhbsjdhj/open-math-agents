import OMAStatements.S_mo_296256

open OMA.S_mo_296256

theorem OMA.solution : type_of% @OMA.S_mo_296256.main := by
  intro K _ x y h P Q
  constructor
  · rintro ⟨T, rfl⟩
    rfl
  · intro e
    obtain ⟨a,b,c,d⟩ := P
    obtain ⟨u,v,w,z⟩ := Q
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨⟨0, (v-b)/(y-x), (w-c)/(x-y), 0⟩, ?_⟩
    simp [frobGauge, mul_div_cancel₀ _ (sub_ne_zero.mpr h),
      mul_div_cancel₀ _ (sub_ne_zero.mpr h.symm)]
