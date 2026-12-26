import OMAReductions.R_oeis_a006883_R1_H2_R1_H2_R1

/-!
Credit: @ihor-sokoliuk. Absolute convergence of the corrections in
the product for the decimal-period density and positivity of the limit.
-/

namespace OMA.DecimalProduct

lemma bounds (q : Nat.Primes) :
    0 < 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) ∧
    1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) ≤ 2 * (1 / ((q : ℕ) : ℝ)^2) ∧
    2 * (1 / ((q : ℕ) : ℝ)^2) < 1 := by
  have low : (2 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.property.two_le
  have pos : 0 < ((q : ℕ) : ℝ) := by linarith
  have diff : 0 < ((q : ℕ) : ℝ) - 1 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith

lemma corrections :
    Summable (fun q : Nat.Primes => 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) := by
  have series := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have rest : Summable (fun q : Nat.Primes => 1 / ((q : ℕ) : ℝ)^2) :=
    series.comp_injective (i := fun q : Nat.Primes => (q : ℕ)) Subtype.val_injective
  exact Summable.of_nonneg_of_le (fun q => (bounds q).1.le)
    (fun q => (bounds q).2.1) (rest.mul_left 2)

lemma positive :
    0 < ∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) := by
  have pos (q : Nat.Primes) :
      0 < 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) :=
    sub_pos.mpr ((bounds q).2.1.trans_lt (bounds q).2.2)
  have logs := Real.summable_log_one_add_of_summable corrections.neg
  simp only [← sub_eq_add_neg] at logs
  rw [← Real.rexp_tsum_eq_tprod pos logs]
  exact Real.exp_pos _

end OMA.DecimalProduct

theorem OMA.solution : OMA.R_oeis_a006883_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a006883_R1_H2_R1_H2_R1.H2
  simpa only [sub_eq_add_neg] using
    Real.multipliable_one_add_of_summable OMA.DecimalProduct.corrections.neg
