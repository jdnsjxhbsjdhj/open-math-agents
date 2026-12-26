import OMAStatements.S_arxiv_2007_12119
import Mathlib

namespace OMA_Helpers

open OMA.S_arxiv_2007_12119

lemma pairSum_neg_rev {m p : ℕ} (n : ℕ) (c : Fin m → ℤ) (d : Fin p → ℤ) :
    pairSum n (fun i => -c i.rev) (fun j => -d j.rev) = pairSum n d c := by
  unfold pairSum
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Fin.revPerm_apply]
  congr 1
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_12119.main := by
  intro n m p a b
  unfold OMA.S_arxiv_2007_12119.dimensionInvariant
  simp only [OMA_Helpers.pairSum_neg_rev]
  ring
