import OMAStatements.S_mo_230608
import Mathlib

/- Folding a weighted symmetric adjacency matrix across two finite equitable blocks gives a symmetrizable valuation. The symmetrizers are sums of vertex weights. This proves pairwise balance only, without Lie algebra embeddings or a literature survey. -/
theorem OMA.solution : type_of% @OMA.S_mo_230608.main := by
  intro V S T w a b c bal hb hc
  rw [Finset.sum_mul, Finset.sum_mul]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ T, w j * a j i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hb i hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => bal i hi j hj
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_sum, hc j hj]
