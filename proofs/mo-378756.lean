import OMAStatements.S_mo_378756
import Mathlib

open OMA.S_mo_378756

theorem OMA.solution : type_of% @OMA.S_mo_378756.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Cech 3-cocycle identity (delta c = 0)
    intro I f i j k l hanti
    dsimp only
    linarith [hanti j l, hanti i k]
  · -- (2) Triple overlap derivative vanishes
    intro fij fjk fki wi wj wk x h1 h2 h3
    have h := (h1.fun_add h2).fun_add h3
    have hv : wi x - wj x + (wj x - wk x) + (wk x - wi x) = 0 := by ring
    rwa [hv] at h
  · -- (3) S^1 transition cocycle properties and integrality characterization
    intro f1 f2 f3
    have hnorm : ‖transFn f1‖ = 1 := by
      unfold transFn
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (f1 : ℂ) = ((2 * Real.pi * f1 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hinv : transFn (-f1) = (transFn f1)⁻¹ := by
      unfold transFn
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg]
    have hcoc : transFn f1 * transFn f2 * transFn f3 = 1 ↔ ∃ m : ℤ, f1 + f2 + f3 = (m : ℝ) := by
      unfold transFn
      rw [← Complex.exp_add, ← Complex.exp_add,
        show 2 * (Real.pi : ℂ) * Complex.I * (f1 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (f2 : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (f3 : ℂ) =
          (((f1 + f2 + f3 : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_eq_one_iff]
      have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hc : ((f1 + f2 + f3 : ℝ) : ℂ) = (m : ℂ) := mul_right_cancel₀ hne hm
        exact_mod_cast hc
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [hm]; push_cast; rfl
    exact ⟨hnorm, hinv, hcoc⟩
  · -- (4) Logarithmic derivative connection gluing law
    intro f t hf
    have hcoef_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hexp_ne : transFn (f t) ≠ 0 := Complex.exp_ne_zero _
    have hlin : HasDerivAt (fun s : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (f s : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * ((deriv f t : ℝ) : ℂ)) t :=
      (hf.hasDerivAt.ofReal_comp).const_mul (2 * (Real.pi : ℂ) * Complex.I)
    have hd : HasDerivAt (fun s : ℝ => transFn (f s))
        (transFn (f t) * (2 * (Real.pi : ℂ) * Complex.I * ((deriv f t : ℝ) : ℂ))) t :=
      hlin.cexp
    rw [hd.deriv]
    calc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (transFn (f t))⁻¹ *
            (transFn (f t) * (2 * (Real.pi : ℂ) * Complex.I * ((deriv f t : ℝ) : ℂ)))
        = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)) *
            ((transFn (f t))⁻¹ * transFn (f t)) * ((deriv f t : ℝ) : ℂ) := by ring
      _ = ((deriv f t : ℝ) : ℂ) := by rw [inv_mul_cancel₀ hcoef_ne, inv_mul_cancel₀ hexp_ne, one_mul, one_mul]
  · -- (5) First Chern number integral quantization on S^2
    intro k
    have hinner : (∫ θ in (0 : ℝ)..Real.pi, (k / (4 * Real.pi)) * Real.sin θ) = k / (2 * Real.pi) := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
      field_simp [Real.pi_ne_zero]; ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [Real.pi_ne_zero]
