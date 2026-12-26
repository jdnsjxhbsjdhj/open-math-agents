import OMAStatements.S_mo_487128
open OMA.S_mo_487128 Matrix Fin
-- The matrix identities are checked entrywise by simp with decided index conditions;
-- vertices 0 and 2 lie on no common edge, yet adjointness forces the Gram entry Q 0 2 = 1.
theorem OMA.solution : type_of% @OMA.S_mo_487128.main := by
  and_intros <;> try ext v e <;> fin_cases v, e <;> simp +decide [mul_apply, sum_univ_five, sum_univ_three, boundary, i0, i1, p0, p1, homotopy]
  intro ⟨Q, h, k⟩
  simpa +decide [mul_apply, i0, p0, h 0 2 (show ¬∃ _, _ by decide), oldVertex] using congr($k 0 2)
