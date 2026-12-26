import OMAStatements.S_mo_220960

open OMA.S_mo_220960

theorem OMA.solution : type_of% @OMA.S_mo_220960.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ α β
    constructor <;> ring
  · intro F _ α β hα hβ
    field_simp
    <;> ring
  · intro F _ A
    constructor
    · rw [Matrix.trace_kronecker A A⁻¹]
    · let tr := Matrix.traceLinearMap (Fin 3) F F
      have hs : Function.Surjective tr := by
        intro x
        refine ⟨Matrix.single 0 0 x, ?_⟩
        change Matrix.trace (Matrix.single 0 0 x : Matrix (Fin 3) (Fin 3) F) = x
        simp [Matrix.trace, Fin.sum_univ_three, Matrix.single_apply]
      have hd := LinearMap.finrank_range_add_finrank_ker tr
      rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at hd
      have hm : Module.finrank F (Matrix (Fin 3) (Fin 3) F) = 9 := by simp [Module.finrank_matrix]
      rw [hm] at hd
      change Module.finrank F tr.ker = 8
      omega
  · intro G _ _ H d
    rw [← H.index_mul_card, Nat.mul_div_cancel _ Finite.card_pos]
