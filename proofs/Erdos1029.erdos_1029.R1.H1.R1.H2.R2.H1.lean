import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2
open Finset

-- Step Erdos1029.erdos_1029.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R1.H1.R1.H2.R2
-- Markov: swap the sums to get Σ w(ω)|B ω|; the weight of {|B ω| > m} is then below the total, so p = that weight / total.

open SimpleGraph Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2.H1 := by
  intro N k m M w B hw hW hcard hT
  set W := ∑ ω, w ω
  set X := ∑ ω ∈ univ.filter (fun ω => m < (B ω).card), w ω with hX
  have hswap : (∑ S ∈ (univ : Finset (Fin N)).powersetCard k,
       ∑ ω ∈ univ.filter (fun ω => S ∈ B ω), w ω) = ∑ ω, ((B ω).card : ℝ) * w ω := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : ((univ : Finset (Fin N)).powersetCard k).filter (fun S => S ∈ B ω) = B ω := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨And.right, fun h => ⟨hcard ω S h, h⟩⟩
    rw [this]
  rw [hswap] at hT
  have hmarkov : ((m + 1 : ℕ) : ℝ) * X ≤ ∑ ω, ((B ω).card : ℝ) * w ω := by
    rw [hX, mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun ω _ _ => mul_nonneg (Nat.cast_nonneg _) (hw ω)))
    intro ω hω
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_filter.mp hω).2) (hw ω)
  have hXW : X < W :=
    lt_of_mul_lt_mul_left (hmarkov.trans_lt hT) (Nat.cast_nonneg _)
  refine ⟨X / W, div_nonneg (sum_nonneg fun ω _ => hw ω) hW.le,
    (div_lt_one hW).mpr hXW, ?_⟩
  rw [div_mul_cancel₀ _ hW.ne']
