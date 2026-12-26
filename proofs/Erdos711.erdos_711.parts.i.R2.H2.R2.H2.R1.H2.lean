import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2_H2_R1.H2 := by
  intro Y r w b hb
  let B (i : ℕ) := Y ∩ Icc (r + w*i + 1) (r + w*i + w)
  have sep (i j : ℕ) (h : i < j) : Disjoint (B i) (B j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hu := (mem_Icc.mp (mem_inter.mp hx).2).2
    have hl := (mem_Icc.mp (mem_inter.mp hy).2).1
    have hw := Nat.mul_le_mul_left w (show i + 1 ≤ j from h)
    rw [Nat.mul_succ] at hw
    omega
  have hd : Set.PairwiseDisjoint (↑(range b) : Set ℕ) B := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact sep i j h
    · exact (sep j i h).symm
  obtain ⟨i, hi, hmin⟩ := exists_min_image (range b) (fun j => (B j).card)
    ⟨0, mem_range.mpr hb⟩
  refine ⟨i, mem_range.mp hi, ?_⟩
  calc
    (B i).card * b = ∑ _j ∈ range b, (B i).card := by simp [mul_comm]
    _ ≤ ∑ j ∈ range b, (B j).card := sum_le_sum hmin
    _ = ((range b).biUnion B).card := (card_biUnion hd).symm
    _ ≤ Y.card := card_le_card (by
      intro x hx
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hj).1)
