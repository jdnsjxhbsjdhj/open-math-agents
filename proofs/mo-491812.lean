import OMAStatements.S_mo_491812
import Mathlib

namespace OMA_Helpers

lemma norm_nome (τ : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = Real.exp (-(2 * Real.pi * τ.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_491812.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm v hnonneg hpos hne M
    obtain ⟨i, hi⟩ := hpos
    have hle : ∀ j, v j ≤ M := fun j => Finset.le_sup' v (Finset.mem_univ j)
    have hM : 0 < M := lt_of_lt_of_le hi (hle i)
    have h1 : M ≤ ∑ i, v i :=
      Finset.sup'_le hne v fun j hj =>
        Finset.single_le_sum (fun k _ => hnonneg k) hj
    have h2 : ∑ i, v i ≤ m * M := by
      have := Finset.sum_le_card_nsmul Finset.univ v M (fun j _ => hle j)
      simpa using this
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have l1 := Real.log_le_log hM h1
    have l2 := Real.log_le_log (lt_of_lt_of_le hM h1) h2
    rw [Real.log_mul hm'.ne' hM.ne'] at l2
    constructor <;> linarith
  · intro τ
    refine ⟨OMA_Helpers.norm_nome τ, ?_⟩
    rw [OMA_Helpers.norm_nome, Real.log_exp, neg_neg]
  · intro g hg τ hne q
    have hq : ∀ k, ‖q k‖ = Real.exp (-(2 * Real.pi * (τ k).im)) :=
      fun k => OMA_Helpers.norm_nome (τ k)
    have hpi := Real.pi_pos
    constructor
    · have key : Finset.univ.sup' hne (fun k => ‖q k‖) =
          Real.exp (-(2 * Real.pi * Finset.univ.inf' hne (fun k => (τ k).im))) := by
        apply le_antisymm
        · refine Finset.sup'_le hne _ fun k hk => ?_
          rw [hq k]
          have := Finset.inf'_le (fun k => (τ k).im) hk
          gcongr
        · obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_inf' hne (fun k => (τ k).im)
          rw [h, ← hq k]
          exact Finset.le_sup' (fun k => ‖q k‖) hk
      rw [key, Real.log_exp, neg_neg]
    · simp only [hq]
      rw [← Real.exp_sum, Real.log_exp, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  · intro τ c C₁ C₂ h0 h1 h2 q
    have hc : 0 < c := lt_of_lt_of_le h0 h1
    have hq : q = Real.exp (-(2 * Real.pi * τ.im)) := OMA_Helpers.norm_nome τ
    rw [hq, Real.log_mul (Real.exp_pos _).ne' hc.ne', Real.log_exp]
    have e : -(-(2 * Real.pi * τ.im) + Real.log c) - 2 * Real.pi * τ.im = -Real.log c := by ring
    rw [e, abs_neg]
    exact abs_le_max_abs_abs (Real.log_le_log h0 h1) (Real.log_le_log hc h2)
