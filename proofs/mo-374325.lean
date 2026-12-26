import OMAStatements.S_mo_374325
import Mathlib

open Filter OMA.S_mo_374325 in
theorem OMA.solution : type_of% @OMA.S_mo_374325.main := by
  intro G R _ _ _ _ _ _ ρ T h2 hT
  have hdet : ∀ g : G, Tendsto (fun n => ((ρ n g : Matrix (Fin 2) (Fin 2) R)).det)
      atTop (nhds (detOf T g)) := by
    intro g
    have h := (((hT g).pow 2).sub (hT (g * g))).mul_const (2 : R)⁻¹
    unfold detOf
    rw [div_eq_mul_inv]
    refine h.congr fun n => ?_
    rw [← div_eq_mul_inv, div_eq_iff h2]
    simp only [map_mul, Units.val_mul, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, hdet, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (hT 1) (tendsto_const_nhds.congr fun n => ?_)
    simp [Matrix.trace_fin_two, one_add_one_eq_two]
  · intro g h
    refine tendsto_nhds_unique (hT (g * h)) ((hT (h * g)).congr fun n => ?_)
    simp only [map_mul, Units.val_mul]
    exact Matrix.trace_mul_comm _ _
  · intro g h k
    have H := (((((((hT g).mul (hT h)).mul (hT k)).sub ((hT g).mul (hT (h * k)))).sub
      ((hT h).mul (hT (g * k)))).sub ((hT k).mul (hT (g * h)))).add
      (hT (g * h * k))).add (hT (g * k * h))
    refine tendsto_nhds_unique H (tendsto_const_nhds.congr fun n => ?_)
    simp only [map_mul, Units.val_mul, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · refine tendsto_nhds_unique (hdet 1) (tendsto_const_nhds.congr fun n => ?_)
    simp
  · intro g h
    refine tendsto_nhds_unique (hdet (g * h)) (((hdet g).mul (hdet h)).congr fun n => ?_)
    simp only [map_mul, Units.val_mul, Matrix.det_mul]
  · intro hc hu
    refine hu.continuous (Frequently.of_forall fun n => ?_)
    exact (Units.continuous_val.comp (hc n)).matrix_trace
