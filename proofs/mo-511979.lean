import OMAStatements.S_mo_511979
open Matrix Module LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_511979.main := by
  refine ⟨fun _ _ _ _ _ h F hF _ => h F hF, ⟨?_, by norm_num, by norm_num⟩, fun r g hr hg => ?_, fun K _ r hr => ?_⟩
  · rintro lam ⟨v, hv, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have h3 : v 1 = 0 := (mul_eq_zero.1 (by rw [h1] at h0; linear_combination -h0 : v 1 * (1 + lam ^ 2) = 0)).resolve_right (by positivity)
    exact hv (by ext i; fin_cases i <;> simp [h1, h3])
  · have : 4 ≤ r ^ 2 := by nlinarith
    refine ⟨Nat.mul_pos (by omega) (by omega), (mul_assoc ..).symm, ?_⟩
    rintro rfl
    constructor <;> norm_num <;> omega
  · have h := finrank_range_add_finrank_ker (traceLinearMap (Fin r) K K)
    rw [range_eq_top.2 fun c => ⟨diagonal (Pi.single ⟨0, hr⟩ c), by simp [trace_diagonal]⟩, finrank_top, finrank_self, finrank_matrix] at h
    simp only [Fintype.card_fin, finrank_self, mul_one] at h
    show finrank K (ker _) = _
    rw [pow_two]
    omega
