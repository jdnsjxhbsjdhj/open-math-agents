import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R1
open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1.H1 := by
  intro δ hδ V A f hf hle hA
  set n : ℝ := (V.card : ℝ)
  let c := fun p => ((A.filter (fun L => f L = p)).card : ℝ)
  let P := fun p => δ / 2 * n ≤ c p
  change δ / 2 * n ≤ ((V.filter P).card : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rcases hn.eq_or_lt with h | h
  · conv_lhs => rw [← h, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ h
  have hsum : (A.card : ℝ) = ∑ p ∈ V, c p := by
    rw [Finset.card_eq_sum_card_fiberwise hf]
    push_cast
    rfl
  have h1 : ∑ p ∈ V.filter P, c p ≤ ((V.filter P).card : ℝ) * n := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    exact Nat.cast_le.mpr (hle p (Finset.mem_filter.1 hp).1)
  have h3 : ((V.filter (fun p => ¬ P p)).card : ℝ) ≤ n :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have h2 : ∑ p ∈ V.filter (fun p => ¬ P p), c p ≤ n * (δ / 2 * n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h3 (by positivity))
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    exact le_of_lt (not_le.mp (Finset.mem_filter.1 hp).2)
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not V P c] at hA
  linarith
