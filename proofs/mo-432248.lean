import OMAStatements.S_mo_432248

theorem OMA.solution : type_of% @OMA.S_mo_432248.main := by
  intro E _ _ a b s t A B hst ha hb
  have hr0 : 0 < (2 : ℝ) ^ (-(s + t)) := Real.rpow_pos_of_pos two_pos _
  have hr1 : (2 : ℝ) ^ (-(s + t)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have key : ∀ p : ℕ, ‖a p * b p‖ ≤ A * B * ((2 : ℝ) ^ (-(s + t))) ^ p := by
    intro p
    have h1 : (2 : ℝ) ^ (-(s * (p : ℝ))) * (2 : ℝ) ^ (-(t * (p : ℝ))) =
        ((2 : ℝ) ^ (-(s + t))) ^ p := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1
      ring
    calc ‖a p * b p‖ ≤ ‖a p‖ * ‖b p‖ := norm_mul_le _ _
      _ ≤ (A * (2 : ℝ) ^ (-(s * (p : ℝ)))) * (B * (2 : ℝ) ^ (-(t * (p : ℝ)))) :=
          mul_le_mul (ha p) (hb p) (norm_nonneg _) ((norm_nonneg _).trans (ha p))
      _ = A * B * ((2 : ℝ) ^ (-(s + t))) ^ p := by rw [← h1]; ring
  have hs : Summable (fun p : ℕ => A * B * ((2 : ℝ) ^ (-(s + t))) ^ p) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  have hn : Summable (fun p => ‖a p * b p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) key hs
  refine ⟨hn.of_norm, ?_⟩
  calc ‖∑' p, a p * b p‖ ≤ ∑' p, ‖a p * b p‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' p : ℕ, A * B * ((2 : ℝ) ^ (-(s + t))) ^ p := hn.tsum_le_tsum key hs
    _ = A * B / (1 - (2 : ℝ) ^ (-(s + t))) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
