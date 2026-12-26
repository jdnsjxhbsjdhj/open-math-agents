import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1
import Mathlib
-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H2.R1
-- Credit: @weed1231
-- The line lemma follows the upstream Erdos211 lemma line_pair_eq (as reproduced in our merged
-- proof of Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1).

open EuclideanGeometry

namespace OMA.WeedTwoLines

/-- Two distinct points of a line spanned by two distinct points span the same line. -/
theorem pair_eq {a b p q : ℝ²} (hab : a ≠ b) (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b])
    (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, a, b] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

end OMA.WeedTwoLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1.H1 := by
  intro T B hW
  classical
  let P : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun ⟨a, b, c, d⟩ =>
    (T \ B).filter fun p => a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]
  have hsub : T \ B ⊆ (B ×ˢ B ×ˢ B ×ˢ B).biUnion P := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := hW p hp
    exact Finset.mem_biUnion.mpr ⟨(a, b, c, d), by simp [ha, hb, hc, hd],
      Finset.mem_filter.mpr ⟨hp, h⟩⟩
  have hone : ∀ q, (P q).card ≤ 1 := by
    rintro ⟨a, b, c, d⟩
    rw [Finset.card_le_one]
    intro p hp q hq
    obtain ⟨-, hab, hcd, hne, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, -, -, -, h3, h4⟩ := Finset.mem_filter.mp hq
    by_contra h
    exact hne ((OMA.WeedTwoLines.pair_eq hab h1 h3 h).symm.trans
      (OMA.WeedTwoLines.pair_eq hcd h2 h4 h))
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun q _ => hone q).trans ?_))
  simp [Finset.card_product, pow_succ, mul_assoc]
