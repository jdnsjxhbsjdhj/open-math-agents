import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1_H2_R1

open Filter Finset

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1_H2_R1.H1 := by
  intro d
  let D := 16 * (d + 1)
  let A := 4 * ((d : ℚ) + 1)
  let f (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)
  have ht : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun k : ℕ =>
      show (k : ℝ) ≤ (k : ℝ) + 1 by linarith) tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop (↑(A * D) : ℝ))] with k hk
  let n := k / D
  change (A - 1) * (∑ i ∈ range k, f i) ≤ A * (∑ i ∈ range n, f i)
  have hlarge : A * D ≤ ∑ i ∈ range k, f i := by
    have h := log_add_one_le_harmonic k
    push_cast at h
    have h' : (↑(A * D) : ℝ) ≤ ↑(harmonic k) := le_trans hk h
    have hq : A * D ≤ harmonic k := by exact_mod_cast h'
    simpa [harmonic, f, one_div] using hq
  have htail : (∑ i ∈ Ico n k, f i) ≤ (D : ℚ) := by
    calc
      _ ≤ ∑ _i ∈ Ico n k, 1 / ((n : ℚ) + 1) := by
        apply sum_le_sum
        intro i hi
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (mem_Ico.mp hi).1 1)
      _ = ((k - n : ℕ) : ℚ) / (n + 1) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ ≤ D := by
        apply (div_le_iff₀ (by positivity)).2
        have h : k - n ≤ D * (n + 1) :=
          (Nat.sub_le k n).trans (Nat.lt_mul_div_succ k (show 0 < D by unfold D; positivity)).le
        exact_mod_cast h
  have he := sum_range_add_sum_Ico f (show n ≤ k from Nat.div_le_self _ _)
  linarith only [hlarge, mul_le_mul_of_nonneg_left htail (show 0 ≤ A by unfold A; positivity),
    congrArg (fun x : ℚ => A * x) he]
