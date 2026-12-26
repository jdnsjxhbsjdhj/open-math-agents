import OMAStatements.S_arxiv_2611_00997

open OMA.S_arxiv_2611_00997

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_00997.main := by
  intro h a b f
  constructor
  · intro x
    simp only [shift, mulExp, Int.cast_one, one_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2 <;> ring
  · intro x
    simp only [shift, mulExp, ← mul_assoc, ← Complex.exp_add]
    congr 2 <;> ring
