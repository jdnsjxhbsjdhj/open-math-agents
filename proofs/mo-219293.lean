import OMAStatements.S_mo_219293

theorem OMA.solution : type_of% @OMA.S_mo_219293.main := by
  classical
  intro N h a b
  let s := Finset.range N
  let A : ℕ → ℝ := fun n => ‖a n‖
  let B : ℕ → ℝ := fun n => ‖b (n + h)‖
  let x := ‖∑ n ∈ s, a n * star (b (n + h))‖
  let p := ∑ n ∈ s, A n ^ 2
  let q := ∑ n ∈ s, B n ^ 2
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ ∑ n ∈ s, A n * B n :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hxy : x ≤ ∑ n ∈ s, A n * B n := by
    change ‖∑ n ∈ s, a n * star (b (n + h))‖ ≤
      ∑ n ∈ s, ‖a n‖ * ‖b (n + h)‖
    simpa only [norm_mul, norm_star] using
      (norm_sum_le s (fun n => a n * star (b (n + h))))
  have hc : x ^ 2 ≤ p * q := by
    calc
      x ^ 2 ≤ (∑ n ∈ s, A n * B n) ^ 2 := by gcongr
      _ ≤ p * q := Finset.sum_mul_sq_le_sq_mul_sq s A B
  have hA : p ≤ ∑ n ∈ Finset.range (N + h), ‖a n‖ ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_right N h)) (fun _ _ _ => sq_nonneg _)
  have hB : q ≤ ∑ n ∈ Finset.range (N + h), ‖b n‖ ^ 2 := by
    rw [Nat.add_comm N h, Finset.sum_range_add]
    have he : q = ∑ n ∈ Finset.range N, ‖b (h + n)‖ ^ 2 := by
      simp only [q, s, B, Nat.add_comm h]
    rw [← he]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ham : x ≤ (1 / 2 : ℝ) * (p + q) := by
    by_contra! H
    have H₁ : 0 < 2 * x - (p + q) := by linarith
    have H₂ : 0 < 2 * x + (p + q) := by linarith
    nlinarith [mul_pos H₁ H₂, sq_nonneg (p - q)]
  have hdiag (n : ℕ) : a n * star (a n) = (‖a n‖ ^ 2 : ℝ) := by
    change a n * (starRingEnd ℂ) (a n) = _
    rw [Complex.mul_conj, Complex.sq_norm]
  refine ⟨hc, hc.trans (mul_le_mul hA hB hq (hp.trans hA)), ham, ?_⟩
  simp only [hdiag, Complex.im_sum, Complex.re_sum, Complex.ofReal_im,
    Complex.ofReal_re, Finset.sum_const_zero, true_and]
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [Finset.mem_range]
