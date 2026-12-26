import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1

open Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R1_H1_R1.H1 := by
  intro n i f
  let s := univ.erase i
  let row (j : Fin n) : ℕ := ∑ k : Fin n, if f j = f k then 1 else 0
  have maps : ∀ j ∈ s, f j ∈ s.image f := fun j hj => mem_image_of_mem f hj
  have count : 5 * (n - 1) = ∑ _j ∈ s, (5 : ℕ) := by
    simp [s, card_erase_of_mem, mul_comm]
  rw [count]
  refine le_trans (b := 6 * (s.image f).card + ∑ j ∈ s, row j) ?_
    (Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ s)) _)
  have six : 6 * (s.image f).card = ∑ _v ∈ s.image f, (6 : ℕ) := by
    simp [mul_comm]
  rw [six, ← sum_fiberwise_of_maps_to maps (fun _ => (5 : ℕ)),
    ← sum_fiberwise_of_maps_to maps row, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  let t := s.filter fun j => f j = v
  have lower : (∑ _j ∈ t, t.card) ≤ ∑ j ∈ t, row j := by
    apply sum_le_sum
    intro j hj
    unfold row
    rw [← card_filter]
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm⟩
  refine le_trans ?_ (Nat.add_le_add_left lower 6)
  simp only [sum_const, smul_eq_mul]
  change t.card * 5 ≤ 6 + t.card * t.card
  by_cases h : t.card ≤ 2
  · nlinarith
  · nlinarith
