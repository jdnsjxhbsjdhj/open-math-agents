import OMAStatements.S_arxiv_2312_05064

open OMA.S_arxiv_2312_05064
open Set

namespace OMA.P_arxiv_2312_05064

lemma profile_hasDerivAt (n : ℕ) (A t : ℝ) (ht : 0 < t) :
    HasDerivAt (heightProfile n A)
      ((A - (Real.log (t ^ n) + 1)) * ((n : ℝ) * t ^ (n - 1))) t := by
  have hp := hasDerivAt_pow n t
  have hl := (Real.hasDerivAt_mul_log (pow_pos ht n).ne').comp t hp
  have h : HasDerivAt (heightProfile n A)
      (((n : ℝ) * t ^ (n - 1)) * A -
        (Real.log (t ^ n) + 1) * ((n : ℝ) * t ^ (n - 1))) t :=
    (hp.mul_const A).sub hl
  convert h using 1 <;> ring

end OMA.P_arxiv_2312_05064

open OMA.P_arxiv_2312_05064

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05064.main := by
  intro n A hn
  constructor
  · intro h
    have hmem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hend := (profile_hasDerivAt n A 1 zero_lt_one).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one 1 hmem)
    have hderiv := h.monotoneOn.derivWithin_nonneg (x := (1 : ℝ))
    rw [hend, one_pow, one_pow, Real.log_one, zero_add, mul_one] at hderiv
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hderiv hnR)
  · intro hA
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · have hp : Continuous (fun t : ℝ => t ^ n) := by fun_prop
      exact ((hp.mul continuous_const).sub (Real.continuous_mul_log.comp hp)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(profile_hasDerivAt n A t ht.1).deriv]
      have hlog := Real.log_neg (pow_pos ht.1 n)
        (pow_lt_one₀ ht.1.le ht.2 hn.ne')
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      exact mul_pos (by linarith) (mul_pos hnR (pow_pos ht.1 _))
