import OMAStatements.S_mo_509742
import Mathlib

namespace OMA.P_mo_509742

open OMA.S_mo_509742

end OMA.P_mo_509742

open OMA.P_mo_509742 OMA.S_mo_509742 in
theorem OMA.solution : type_of% @OMA.S_mo_509742.main := by
  intro p v s
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, by decide, ⟨by decide, by decide⟩,
    ?_, ⟨by decide, ?_⟩, ⟨by decide, by decide, ?_⟩, fun hs h => hs (by omega), ?_⟩
  · unfold bipyramidChi; ring
  · exact (Matrix.det_fin_three eqReflect).trans (by decide)
  · decide
  · decide
  · decide
  · ext i; fin_cases i <;>
      simp [eqReflect, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
  · intro hp hp2
    haveI : Fact p.Prime := ⟨hp⟩
    have hiff : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff
    have hsq : (∃ q : ZMod p, q ^ 2 = -1) ↔ IsSquare (-1 : ZMod p) := by
      simp only [IsSquare, sq, eq_comm]
    rw [hsq, hiff]
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  · unfold hirzebruchL1 pontryaginCP; norm_num [Nat.choose]
  · unfold hirzebruchL2 pontryaginCP; norm_num [Nat.choose]
  · refine ⟨by unfold hirzebruchL1; norm_num, by unfold hirzebruchL1; norm_num,
      by unfold hirzebruchL2; norm_num⟩
