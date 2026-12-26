import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1.H1 := by
  intro c M I w hc hM hIcard hw hsum
  set H := I.filter (fun i => c / 2 * M ≤ (w i : ℝ))
  set L := I.filter (fun i => ¬ c / 2 * M ≤ (w i : ℝ))
  have hsplit : ∑ i ∈ I, (w i : ℝ) = ∑ i ∈ H, (w i : ℝ) + ∑ i ∈ L, (w i : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not I (fun i => c / 2 * M ≤ (w i : ℝ))
      (fun i => (w i : ℝ))).symm
  have hH : ∑ i ∈ H, (w i : ℝ) ≤ (H.card : ℝ) * M := by
    simpa using Finset.sum_le_sum (s := H) (f := fun i => (w i : ℝ))
      (g := fun _ => (M : ℝ)) (fun i hi => by exact_mod_cast hw i (Finset.mem_filter.mp hi).1)
  have hL : ∑ i ∈ L, (w i : ℝ) ≤ (L.card : ℝ) * (c / 2 * M) := by
    simpa using Finset.sum_le_sum (s := L) (f := fun i => (w i : ℝ))
      (g := fun _ => c / 2 * M) (fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le)
  have hcard : (L.card : ℝ) ≤ (M : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hIcard
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < M by positivity)
  linarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ c / 2 * M by positivity)]
