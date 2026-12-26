import OMAStatements.S_mo_413865
import Mathlib

open OMA.S_mo_413865

theorem OMA.solution : type_of% @OMA.S_mo_413865.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Coupled YM-CS energy dissipation vs YM derivative
    intro n gYM gCS κ
    let g : Fin n → ℝ := fun i => gYM i + κ * gCS i
    have hnn : 0 ≤ rDot n g g := Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
    have hzero : -rDot n g g = 0 ↔ ∀ i, g i = 0 := by
      constructor
      · intro h i
        have h0 : rDot n g g = 0 := by linarith
        have hle : g i * g i ≤ rDot n g g :=
          Finset.single_le_sum (f := fun j : Fin n => g j * g j)
            (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
        exact mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg _))
      · intro h; unfold rDot; simp [h]
    have hsplit : -rDot n gYM g = -rDot n gYM gYM - κ * rDot n gYM gCS := by
      unfold rDot; dsimp only [g]
      have hs : (∑ i : Fin n, gYM i * (gYM i + κ * gCS i)) =
          (∑ i : Fin n, gYM i * gYM i) + κ * ∑ i : Fin n, gYM i * gCS i := by
        have ht : ∀ i : Fin n, gYM i * (gYM i + κ * gCS i) =
            gYM i * gYM i + κ * (gYM i * gCS i) := fun i => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs]; ring
    exact ⟨by linarith, hzero, hsplit⟩
  · -- (2) Witness where YM strictly increases while E_κ strictly decreases
    refine ⟨![1], ![-2], 1, ?_, ?_⟩ <;> (unfold rDot; simp; try norm_num)
  · -- (3) 1D linear YM-CS ODE model
    intro lam μ κ a0 a hd ha0
    set γ : ℝ := lam + κ * μ
    have hsol : ∀ t : ℝ, a t = a0 * Real.exp (-γ * t) := fun t => by
      have hconst : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => a τ * Real.exp (γ * τ)) 0 s := fun s => by
        have he : HasDerivAt (fun τ : ℝ => Real.exp (γ * τ)) (γ * Real.exp (γ * s)) s := by
          have hin : HasDerivAt (fun τ : ℝ => γ * τ) γ s := by
            simpa using (hasDerivAt_id' s).const_mul γ
          have hr := hin.exp
          have hv : Real.exp (γ * s) * γ = γ * Real.exp (γ * s) := mul_comm _ _
          rwa [hv] at hr
        have hm := (hd s).fun_mul he
        have hv : (-γ * a s) * Real.exp (γ * s) + a s * (γ * Real.exp (γ * s)) = 0 := by ring
        rwa [hv] at hm
      have hc := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt)
        (fun s => (hconst s).deriv) t 0
      simp only [mul_zero, Real.exp_zero, mul_one, ha0] at hc
      have hmul := congr_arg (fun z => z * Real.exp (-γ * t)) hc
      rw [mul_assoc, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, mul_one] at hmul
      exact hmul
    refine ⟨hsol, fun hpos => ?_, fun h0 t => ?_, fun hneg hne => ?_⟩
    · have hfn : a = fun t : ℝ => a0 * Real.exp (-γ * t) := funext hsol
      rw [hfn]
      have hl : Filter.Tendsto (fun t : ℝ => Real.exp (-γ * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
      have hm := hl.const_mul a0
      rwa [mul_zero] at hm
    · rw [hsol t, h0]; simp
    · have hfn : (fun t : ℝ => |a t|) = fun t : ℝ => |a0| * Real.exp (-γ * t) :=
        funext fun t => by rw [hsol t, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hfn]
      exact Filter.Tendsto.const_mul_atTop (abs_pos.mpr hne)
        (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id))
  · -- (4) Complex skew-symmetric CS phase shift preserves decay rate
    intro lam κ z0 z hd hz0 t
    set ω : ℂ := ((-lam : ℝ) : ℂ) + Complex.I * (κ : ℂ)
    have hconst : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => z τ * Complex.exp (-ω * (τ : ℂ))) 0 s := fun s => by
      have he : HasDerivAt (fun τ : ℝ => Complex.exp (-ω * (τ : ℂ)))
          (-ω * Complex.exp (-ω * (s : ℂ))) s := by
        have hin : HasDerivAt (fun τ : ℝ => -ω * (τ : ℂ)) (-ω) s := by
          have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
          have h2 := h1.const_mul (-ω)
          simpa using h2
        have hr := hin.cexp
        have hv : Complex.exp (-ω * (s : ℂ)) * -ω = -ω * Complex.exp (-ω * (s : ℂ)) := mul_comm _ _
        rwa [hv] at hr
      have hm := (hd s).fun_mul he
      have hv : (ω * z s) * Complex.exp (-ω * (s : ℂ)) +
          z s * (-ω * Complex.exp (-ω * (s : ℂ))) = 0 := by ring
      rwa [hv] at hm
    have hc := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt)
      (fun s => (hconst s).deriv) t 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hz0] at hc
    have hsol : z t = z0 * Complex.exp (ω * (t : ℂ)) := by
      have hmul := congr_arg (fun w => w * Complex.exp (ω * (t : ℂ))) hc
      rw [mul_assoc, ← Complex.exp_add, show -ω * (t : ℂ) + ω * (t : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one] at hmul
      exact hmul
    have hmod : ‖z t‖ = ‖z0‖ * Real.exp (-lam * t) := by
      rw [hsol, norm_mul, Complex.norm_exp]
      congr 2; dsimp only [ω]
      simp [Complex.mul_re, Complex.add_re]
    exact ⟨hsol, hmod⟩
