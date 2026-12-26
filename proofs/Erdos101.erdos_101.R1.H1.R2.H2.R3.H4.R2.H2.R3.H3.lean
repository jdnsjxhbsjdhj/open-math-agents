import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3
import Mathlib

/-! Heavy vertices: the degree sum is `4 |A|`, vertices of degree below `2δn` contribute at most
`2δn · |S| ≤ 2δn²`, so heavy vertices carry at least `2δn²`; each degree is at most `n`, so there
are at least `2δn` heavy vertices. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H3 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H3
  intro δ hδ n S A hSn hsum hdeg hA H
  let d : _ → ℝ := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ)
  have hsumR : ∑ p ∈ S, d p = 4 * (A.card : ℝ) := by
    simp only [d]
    exact_mod_cast hsum
  have hSn' : (S.card : ℝ) ≤ n := by exact_mod_cast hSn
  have hsplit : ∑ p ∈ H, d p + ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p = ∑ p ∈ S, d p :=
    Finset.sum_filter_add_sum_filter_not S _ _
  have hlow : ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p ≤
      (S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p)).card * (2 * δ * n) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    exact le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2)
  have hlow2 : ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ d p), d p ≤ n * (2 * δ * n) := by
    exact le_trans hlow (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_filter_le _ _).trans hSn) (by positivity))
  have hsumH : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, d p := by
    nlinarith [hsumR, hsplit, hlow2, hA]
  refine ⟨?_, hsumH⟩
  have hup : ∑ p ∈ H, d p ≤ (H.card : ℝ) * n := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    exact le_trans (by simp only [d]; exact_mod_cast hdeg p (Finset.mem_filter.mp hp).1) hSn'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · apply le_of_mul_le_mul_right _ hpos
    nlinarith [hsumH, hup]
