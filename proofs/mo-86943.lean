import OMAStatements.S_mo_86943

open OMA.S_mo_86943 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_86943.main := by
  intro α _ μ D
  constructor
  · intro t ht harea
    have hcovered : μ (D.covered t) = μ Set.univ := by
      rw [D.volume t ht, min_eq_right harea, ENNReal.ofReal_toReal D.area_ne_top]
    rw [measure_compl (D.covered_measurable t) (hcovered.trans_ne D.area_ne_top),
      hcovered, tsub_self]
  · intro V0 hV0 _
    have harea : 0 < (μ Set.univ).toReal :=
      ENNReal.toReal_pos (ne_of_gt D.area_pos) D.area_ne_top
    refine ⟨fun _ => V0 / (μ Set.univ).toReal, D.lap_const _,
      fun _ => div_nonneg hV0 harea.le, ?_⟩
    rw [integral_const]
    change (μ Set.univ).toReal * (V0 / (μ Set.univ).toReal) = V0
    rw [mul_comm, div_mul_cancel₀ _ harea.ne']
