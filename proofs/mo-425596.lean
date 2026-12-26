import OMAStatements.S_mo_425596
import Mathlib

private lemma summable_prod_exp {n : ℕ} (g : Fin n → ℤ → ℝ)
    (h : ∀ i, Summable fun m ↦ Real.exp (g i m)) :
    Summable fun v : Fin n → ℤ ↦ Real.exp (∑ i, g i (v i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ ↦ ℤ).summable_iff]
    exact ((h 0).mul_of_nonneg (ih _ fun i ↦ h i.succ) (fun _ ↦ (Real.exp_pos _).le)
      fun _ ↦ (Real.exp_pos _).le).congr fun p ↦ by simp [Fin.sum_univ_succ, Real.exp_add]

open scoped MatrixOrder in
private lemma posDef_coercive {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : Fin n → ℝ,
      α * ∑ i : Fin n, (x i) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j := by
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨r, hr, h⟩ := (CFC.exists_pos_algebraMap_le_iff hB.1.isSelfAdjoint).2
    fun _ ↦ hB.isStrictlyPositive.spectrum_pos
  refine ⟨r, hr, fun x ↦ ?_⟩
  have := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg x
  simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, star_trivial] at this
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, sq] using this

theorem OMA.solution : type_of% @OMA.S_mo_425596.main := by
  intro n B hB μ τ z qform term
  refine ⟨?_, fun v₀ ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · obtain ⟨α, hα, h⟩ := posDef_coercive hB
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
      (summable_prod_exp (fun i m ↦ -Real.pi * (τ.im * α) * ((m : ℝ) + μ i) ^ 2 -
        2 * Real.pi * (((m : ℝ) + μ i) * (z i).im)) fun i ↦ ?_)
    · have hq : α * ∑ i, ((v i : ℝ) + μ i) ^ 2 ≤ qform fun i ↦ (v i : ℝ) + μ i := h _
      simp [term, Complex.norm_exp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      nlinarith [mul_pos Real.pi_pos τ.im_pos, τ.im_pos]
    · refine (((summable_jacobiTheta₂_term_iff
        (((τ.im * α * μ i + (z i).im : ℝ) : ℂ) * Complex.I) (((τ.im * α : ℝ) : ℂ) * Complex.I)).2
        ?_).norm.mul_left
        (Real.exp (-Real.pi * (τ.im * α) * μ i ^ 2 - 2 * Real.pi * (μ i * (z i).im)))).congr
        fun m ↦ ?_
      · simpa using mul_pos τ.im_pos hα
      · rw [norm_jacobiTheta₂_term, ← Real.exp_add]
        simp
        ring
  · rw [← (Equiv.addRight v₀).tsum_eq (term μ z)]
    refine tsum_congr fun v ↦ ?_
    simp only [term, Equiv.coe_addRight, Pi.add_apply, show ∀ i, (v i : ℝ) + (μ i + v₀ i) =
      ((v i + v₀ i : ℤ) : ℝ) + μ i from fun i ↦ by push_cast; ring]
  · choose k hk using hu
    rw [← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    simp only [term, ← Complex.exp_add, hk]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨∑ i, v i * k i, ?_⟩
    push_cast
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  · rw [← (Equiv.neg _).tsum_eq (term μ z)]
    refine tsum_congr fun v ↦ ?_
    simp only [term, qform, Equiv.neg_apply, Pi.neg_apply, Complex.ofReal_neg, neg_mul, mul_neg,
      neg_neg, show ∀ i, (v i : ℝ) + -μ i = -(((-v i : ℤ) : ℝ) + μ i) from fun i ↦ by
        push_cast; ring]
