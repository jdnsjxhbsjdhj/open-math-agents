import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R1

/-!
# Two orientations of a partial cut

Each boundary edge is monochromatic once across the two cuts. An internal
edge contributes twice precisely when its endpoints agree on membership in T.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287157
-- Adapted from bennybuoy's original proof.
open Finset

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R1.H1 := by
  classical
  intro G _ W A T dis sub proper
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    specialize proper x y (by simpa using he)
    simp only [Sym2.forall_mem_pair, mem_union, mem_sdiff]
    grind [Finset.disjoint_left]
