import OMAStatements.S_arxiv_2005_08253
import Mathlib

open OMA.S_arxiv_2005_08253 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08253.main := by
  intro K _ P Q h
  have c := crossProduct_ne_zero_iff_linearIndependent.2 h
  let M := Matrix.fromRows (A P) (A Q)
  have l : LinearIndependent K M.row := Fintype.linearIndependent_iff.2 fun v w ↦ by
    simp [M, A, crossProduct, funext_iff, Fin.forall_fin_succ, Fin.sum_univ_three, Sum.forall] at c w ⊢
    grind
  have : M.rank + _ = _ := M.mulVecLin.finrank_range_add_finrank_ker
  simp [l.rank_matrix] at this
  open LinearMap in rw [show ker (A P).mulVecLin ⊓ ker (A Q).mulVecLin = ker M.mulVecLin by
    ext; simp [M, funext_iff, Sum.forall]]
  omega
