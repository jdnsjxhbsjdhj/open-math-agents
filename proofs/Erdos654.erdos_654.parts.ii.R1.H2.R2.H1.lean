import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R2

-- Step Erdos654.erdos_654.parts.ii.R1.H2.R2.H1: hypothesis H1 of reduction Erdos654.erdos_654.parts.ii.R1.H2.R2
-- Credit: @wholien
-- H1 := ∀ (n : ℕ) (i : Fin n) (f : Fin n → ℝ),     4 * (n - 1) ≤       (∑ j : Fin n, ∑ k : Fin n,         if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f j = f k then 1 else 0) +       6 * ((univ.erase i).image f).card

open Finset

theorem OMA.solution : OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R2.H1 := by
  classical
  intro n i f
  let s := univ.erase i
  let row (j : Fin n) := ∑ k : Fin n,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f j = f k then 1 else 0
  have maps : ∀ j ∈ s, f j ∈ s.image f := fun _ => mem_image_of_mem f
  have localBound (v : ℝ) :
      (∑ _j ∈ s.filter (fun j => f j = v), 4) ≤
      (∑ j ∈ s.filter (fun j => f j = v), row j) + 6 := by
    let t := s.filter fun j => f j = v
    have count (j : Fin n) (hj : j ∈ t) : row j = t.card - 1 := by
      obtain ⟨hj', hv⟩ := mem_filter.mp hj
      have hij := (mem_erase.mp hj').1.symm
      rw [← card_erase_of_mem hj]
      unfold row
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext k
      simp only [t, s, mem_erase, mem_filter, mem_univ, true_and, and_true, hij, hv]
      tauto
    rw [sum_congr (rfl : t = t) count, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    change t.card * 4 ≤ t.card * (t.card - 1) + 6
    by_cases h : t.card ≤ 2
    · interval_cases t.card <;> decide
    · nlinarith [Nat.sub_add_cancel (show 1 ≤ t.card by omega), show 3 ≤ t.card by omega]
  have h := sum_le_sum (s := s.image f) (fun v _ => localBound v)
  rw [sum_add_distrib, sum_fiberwise_of_maps_to maps, sum_fiberwise_of_maps_to maps,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  have hs : s.card = n - 1 := by simp [s]
  rw [hs, mul_comm _ 4, mul_comm _ 6] at h
  exact h.trans (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ s)) _)
