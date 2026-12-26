import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R1_H2_R2

-- Step Erdos241.erdos_241.variants.generalization.R1.H2.R2.H1: hypothesis H1 of reduction Erdos241.erdos_241.variants.generalization.R1.H2.R2
-- Credit: @derek1403
-- Each a in A lies in exactly L windows j in [1, N + L], so the window counts sum to |A| L.
-- Cauchy-Schwarz over the N + L windows gives (|A| L)^2 <= (N + L) * sum of squares.

open Finset in
theorem OMA.solution : OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R2.H1
  intro N L A hN hL hA
  set c : ℕ → ℕ := fun j => (A.filter fun a => a ≤ j ∧ j < a + L).card with hc
  have hsum : ∑ j ∈ Icc 1 (N + L), c j = A.card * L := by
    simp only [hc, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ a ∈ A, (∑ j ∈ Icc 1 (N + L), if a ≤ j ∧ j < a + L then 1 else 0) = L := by
      intro a ha
      have ha' := Finset.mem_Icc.mp (hA ha)
      rw [← Finset.card_filter]
      have hset : (Icc 1 (N + L)).filter (fun j => a ≤ j ∧ j < a + L) = Ico a (a + L) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hset, Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 (N + L)) (f := fun j => (c j : ℝ))
  rw [Nat.card_Icc, show N + L + 1 - 1 = N + L by omega] at hcs
  have hs' : (∑ j ∈ Icc 1 (N + L), (c j : ℝ)) = (A.card : ℝ) * L := by
    rw [← Nat.cast_sum, hsum]; push_cast; ring
  rw [hs'] at hcs
  change (A.card : ℝ) ^ 2 ≤ (1 + (L : ℝ) / N) * ((N : ℝ) / (L : ℝ) ^ 2 * ∑ j ∈ Icc 1 (N + L), (c j : ℝ) ^ 2)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have key : (1 + (L : ℝ) / N) * ((N : ℝ) / (L : ℝ) ^ 2 * ∑ j ∈ Icc 1 (N + L), (c j : ℝ) ^ 2)
      = ((N : ℝ) + L) * (∑ j ∈ Icc 1 (N + L), (c j : ℝ) ^ 2) / (L : ℝ) ^ 2 := by
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  push_cast at hcs
  nlinarith [hcs]
