import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @MonMothma1ABY

-- Credit: @bigdegenenergy
-- If all elements of S lie in one block, pairing the least element i0 with every other
-- element j gives |S| - 1 distinct same-block pairs i0 < j, so 1 + (pairs) is at least |S|.

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro k col S hlt
  by_contra hc
  push_neg at hc
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp at hlt
  · have hmem : S.min' hS ∈ S := S.min'_mem hS
    have hle : (S.erase (S.min' hS)).card ≤
        ((S ×ˢ S).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card := by
      apply Finset.card_le_card_of_injOn (fun j => (S.min' hS, j))
      · intro j hj
        have hj' := Finset.mem_erase.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem, hj'.2⟩,
          lt_of_le_of_ne (S.min'_le j hj'.2) (Ne.symm hj'.1), hc _ hmem j hj'.2⟩
      · intro a _ b _ hab
        simpa using hab
    have hcard := Finset.card_erase_of_mem hmem
    omega
