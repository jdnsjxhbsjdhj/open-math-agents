import OMAReductions.R_Erdos1083_erdos_1083_R2_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R2_H2_R1_H2_R1.H1 := by
  classical
  intro X _ A m hm hd hn
  let D := A.offDiag.image (fun b => dist b.1 b.2)
  change D.card ≤ m at hd
  have pin (x : X) (hx : x ∈ A) :
      A.card ^ 2 ≤ 4 * m * (A.offDiag.filter fun b => dist x b.1 = dist x b.2).card := by
    let S := fun r : ℝ => A.filter fun y => dist x y = r
    let C := (A ×ˢ A).filter fun b => dist x b.1 = dist x b.2
    have lower : A.card - 1 ≤ ∑ r ∈ D, (S r).card := by
      unfold S
      rw [sum_card_fiberwise_eq_card_filter, ← card_erase_of_mem hx]
      apply card_le_card
      intro y hy
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨hy, mem_image.mpr
        ⟨(x,y), mem_offDiag.mpr ⟨hx, hy, Ne.symm hne⟩, rfl⟩⟩
    have upper : ∑ r ∈ D, (S r).card ^ 2 ≤ C.card := by
      calc
        _ = ∑ r ∈ D, (C.filter fun b => dist x b.1 = r).card := by
          apply sum_congr rfl
          intro r _
          rw [sq, ← card_product]
          congr 1
          ext b
          simp only [C, S, mem_product, mem_filter]
          grind
        _ ≤ _ := by
          rw [sum_card_fiberwise_eq_card_filter]
          exact card_filter_le _ _
    have hc : C.card ≤ A.card + (A.offDiag.filter fun b => dist x b.1 = dist x b.2).card := by
      unfold C
      rw [← diag_union_offDiag, filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_filter_le _ _).trans_eq (diag_card A)) _)
    have cs : (A.card - 1) ^ 2 ≤ m * (A.card +
        (A.offDiag.filter fun b => dist x b.1 = dist x b.2).card) := by
      refine (Nat.pow_le_pow_left lower 2).trans ?_
      refine le_trans sq_sum_le_card_mul_sum_sq ?_
      exact Nat.mul_le_mul hd (upper.trans hc)
    have h4 : 4 ≤ A.card := by omega
    have hsub : A.card - 1 + 1 = A.card := by omega
    have half : A.card ^ 2 ≤ 2 * (A.card - 1) ^ 2 := by
      nlinarith [congrArg (fun t : ℕ => t ^ 2) hsub, Nat.mul_le_mul_right (A.card - 1)
        (show 3 ≤ A.card - 1 by omega)]
    nlinarith [Nat.mul_le_mul_right A.card hn]
  have total := sum_le_sum pin
  simp only [sum_const, smul_eq_mul, ← mul_sum] at total
  simp_rw [card_eq_sum_ones (s := A.offDiag.filter _), sum_filter] at total
  rw [sum_comm] at total
  simpa only [pow_succ', card_eq_sum_ones (s := A.filter _), sum_filter] using total
