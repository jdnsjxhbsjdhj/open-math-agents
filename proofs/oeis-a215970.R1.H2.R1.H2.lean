import OMAReductions.R_oeis_a215970_R1_H2_R1

open Finset Real

-- Apply log t ≤ t to the fourth root so that the resulting power is summable at zero.
private lemma log_bound {x : ℝ} (hx : 1 ≤ x) : (log x)^2 ≤ 16 * √x := by
  have h := log_le_sub_one_of_pos (show 0 < √(√x) by positivity)
  rw [log_sqrt (by positivity), log_sqrt (by positivity)] at h
  calc
    _ ≤ (4 * √(√x))^2 := pow_le_pow_left₀ (log_nonneg hx) (by linarith) _
    _ = _ := by rw [mul_pow, sq_sqrt (by positivity)]; ring

theorem OMA.solution : OMA.R_oeis_a215970_R1_H2_R1.H2 := by
  have hl : 0 < log 10 := log_pos (by norm_num)
  refine ⟨32 / (log 10)^2, by positivity, fun n => ?_⟩
  let X : ℕ := 10^n
  have hX : (X : ℝ) = 10^n := by simp [X]
  have hp : (0 : ℝ) < X := by rw [hX]; positivity
  let f (b : ℕ) := ((n : ℝ) - log b / log 10)^2
  change ∑ b ∈ Ioo 1 X, f b ≤ _
  calc
    _ ≤ ∑ b ∈ Ico 1 (1 + X), f b := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb; simp only [mem_Ioo, mem_Ico] at *; omega
      · exact fun b _ _ => sq_nonneg _
    _ = ∑ i ∈ range X, f (1 + i) := by rw [sum_Ico_eq_sum_range]; simp
    _ ≤ ∑ i ∈ range X, (32 * √(X : ℝ) / (log 10)^2) *
        (√((i + 1 : ℕ) : ℝ) - √(i : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i + 1 ≤ X := mem_range.mp hi
      have hb : (0 : ℝ) < ↑(i + 1 : ℕ) := by positivity
      have h := log_bound ((one_le_div hb).mpr (show (↑(i + 1 : ℕ) : ℝ) ≤ X by exact_mod_cast hi'))
      rw [sqrt_div hp.le] at h
      have hd : 1 / √((i + 1 : ℕ) : ℝ) ≤ 2 * (√((i + 1 : ℕ) : ℝ) - √(i : ℝ)) := by
        apply (div_le_iff₀ (by positivity)).mpr
        push_cast
        nlinarith [sq_sqrt (show 0 ≤ (i : ℝ) + 1 by positivity), sq_sqrt (Nat.cast_nonneg (α := ℝ) i),
          sq_nonneg (√((i : ℝ) + 1) - √(i : ℝ))]
      have he : f (1 + i) = (log ((X : ℝ) / ↑(i + 1 : ℕ)))^2 / (log 10)^2 := by
        unfold f
        rw [Nat.add_comm 1, log_div hp.ne' hb.ne', hX, log_pow, ← div_pow]
        congr 1
        field_simp
      rw [he]
      refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
      convert mul_le_mul_of_nonneg_left hd (show 0 ≤ 16 * √(X : ℝ) / (log 10)^2 by positivity) using 1 <;> ring
    _ = _ := by
      rw [← mul_sum, sum_range_sub (fun i : ℕ => √(i : ℝ)), Nat.cast_zero, sqrt_zero, sub_zero]
      rw [← hX, ← sq_sqrt hp.le] -- normalize both factors
      simp only [sqrt_sq (sqrt_nonneg _)]
      ring
