import OMAReductions.R_Erdos234_erdos_234_R1_H2_R2

/-!
# Proof of `Erdos234.erdos_234.R1.H2.R2.H3`

For `a ≤ b` and `b - a ≤ d`, the filter `B = {n < N | x n < a}` is a subset of
`A = {n < N | x n < b}`, so `|A| - |B| = |A \ B|`. Every pair `(m, n) ∈ (A \ B) ×ˢ (A \ B)`
satisfies `a ≤ x m, x n < b`, hence `|x m - x n| ≤ b - a ≤ d`, so `(A \ B) ×ˢ (A \ B)` embeds
into `{(m, n) ∈ range N ×ˢ range N | |x m - x n| ≤ d}`, giving `(|A| - |B|)^2 ≤ |P|`.
Dividing by `N^2 ≥ 0` yields the desired inequality.
-/

namespace OMA.P_Erdos234_erdos_234_R1_H2_R2_H3

open scoped Classical

theorem prove_H3 : OMA.R_Erdos234_erdos_234_R1_H2_R2.H3 := by
  intro x N a b d hab hd
  rw [← sub_div, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg (N : ℝ))
  set A := (Finset.range N).filter (fun n => x n < b)
  set B := (Finset.range N).filter (fun n => x n < a)
  set P := (Finset.range N ×ˢ Finset.range N).filter (fun p => |x p.1 - x p.2| ≤ d)
  have hBA : B ⊆ A := fun n hn => by
    obtain ⟨hnr, hna⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnr, lt_of_lt_of_le hna hab⟩
  have hcard : (A \ B).card + B.card = A.card := Finset.card_sdiff_add_card_eq_card hBA
  have hdiff : (A.card : ℝ) - (B.card : ℝ) = ((A \ B).card : ℝ) := by
    have hR : ((A \ B).card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hsub : (A \ B) ×ˢ (A \ B) ⊆ P := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1A, hp1nB⟩ := Finset.mem_sdiff.mp hp1
    obtain ⟨hp2A, hp2nB⟩ := Finset.mem_sdiff.mp hp2
    obtain ⟨hp1r, hp1lt⟩ := Finset.mem_filter.mp hp1A
    obtain ⟨hp2r, hp2lt⟩ := Finset.mem_filter.mp hp2A
    have hp1ge : a ≤ x p.1 := by
      by_contra h
      exact hp1nB (Finset.mem_filter.mpr ⟨hp1r, not_le.mp h⟩)
    have hp2ge : a ≤ x p.2 := by
      by_contra h
      exact hp2nB (Finset.mem_filter.mpr ⟨hp2r, not_le.mp h⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1r, hp2r⟩, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  have hle : (A \ B).card ^ 2 ≤ P.card := by
    simpa [sq, Finset.card_product] using Finset.card_le_card hsub
  rw [hdiff]
  exact_mod_cast hle

end OMA.P_Erdos234_erdos_234_R1_H2_R2_H3

theorem OMA.solution : OMA.R_Erdos234_erdos_234_R1_H2_R2.H3 :=
  OMA.P_Erdos234_erdos_234_R1_H2_R2_H3.prove_H3
