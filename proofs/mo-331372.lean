import OMAStatements.S_mo_331372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331372.main := by
  intro p a α β hp hsum hprod
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    calc (1 - α * X) * (1 - β * X) = 1 - (α + β) * X + (α * β) * X ^ 2 := by ring
      _ = 1 - (a : ℂ) * X + (p : ℂ) * X ^ 2 := by rw [hsum, hprod]
  · dsimp only
    refine ⟨by norm_num, by simpa using hsum, fun n ↦ ?_, by simp [hsum]⟩
    rw [← hsum, ← hprod]
    ring
  · constructor
    · intro h
      have hsq : |a| ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by nlinarith [abs_nonneg a]
      rw [sq_abs, mul_pow, Real.sq_sqrt hp.le] at hsq
      linarith
    · intro h
      have hsq : |a| ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hp.le]; linarith
      nlinarith [abs_nonneg a, Real.sqrt_nonneg p]
  · intro hle
    have hre : α.re + β.re = a := by
      have := congrArg Complex.re hsum; simpa using this
    have him : α.im + β.im = 0 := by
      have := congrArg Complex.im hsum; simpa using this
    have hβim : β.im = -α.im := by linarith
    have hpre : α.re * β.re - α.im * β.im = p := by
      have := congrArg Complex.re hprod; simpa [Complex.mul_re] using this
    have hpim : α.re * β.im + α.im * β.re = 0 := by
      have := congrArg Complex.im hprod; simpa [Complex.mul_im] using this
    have hfac : α.im * (β.re - α.re) = 0 := by
      rw [hβim] at hpim; linarith
    have hαim_eq : α.im ≠ 0 → β.re = α.re := fun h ↦ by
      have := (mul_eq_zero.mp hfac).resolve_left h; linarith
    have hβre : β.re = α.re := by
      by_cases h : α.im = 0
      · have hβ0 : β.im = 0 := by linarith
        rw [h, hβ0] at hpre
        have hpre' : α.re * β.re = p := by linarith
        have hdisc : (α.re - β.re) ^ 2 = a ^ 2 - 4 * p := by rw [← hre, ← hpre']; ring
        have hsq0 : (α.re - β.re) ^ 2 ≤ 0 := by linarith
        nlinarith [sq_nonneg (α.re - β.re)]
      · exact hαim_eq h
    have hconj : β = star α := by
      apply Complex.ext
      · simp [RCLike.star_def, hβre]
      · simp [RCLike.star_def, hβim]
    have hns : ‖α‖ ^ 2 = p := by
      have h1 : α * star α = (p : ℂ) := by rwa [← hconj]
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      exact_mod_cast h1
    have hna : ‖α‖ = Real.sqrt p := by
      rw [← Real.sqrt_sq (norm_nonneg α), hns]
    refine ⟨hconj, hna, ?_⟩
    rw [hconj, norm_star, hna]
