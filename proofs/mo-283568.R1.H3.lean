import OMAReductions.R_mo_283568_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of `OMA.R_mo_283568_R1.H3`: every `C²`, `g`-self-adjoint endomorphism field `B`
on `TS²` has at least one umbilic point.

Proof outline:
1. Define two smooth stereographic parameterizations `Φ_S, Φ_N : ℂ → S²` satisfying
   `Φ_S z = Φ_N z⁻¹` for `z ≠ 0`.
2. Pull back the metric `g` and symmetric bilinear form `h(u, v) = ⟨u, B v⟩_g` along each chart
   to get `C¹` `2 × 2` symmetric matrix fields `G_Φ, H_Φ : ℂ → Matrix (Fin 2) (Fin 2) ℝ` with
   `G_Φ` positive definite.
3. Form the symmetrized shape operator `M_Φ = G_Φ^{-1/2} H_Φ G_Φ^{-1/2}` via the explicit
   `2 × 2` SPD square-root formula, and define the complex traceless invariant
   `f_Φ z = ((M_Φ z 0 0 - M_Φ z 1 1) / 2 : ℂ) + (M_Φ z 0 1 : ℂ) * I`.
4. Assuming `umbilicSet B = ∅`, both `f_S` and `f_N` are `C¹` and nowhere vanishing on `ℂ`.
5. Along the unit circle `z = exp (I * t)`, the transition Jacobian is a pure rotation
   corresponding to `-exp (-2 * I * t)`, giving `f_S (exp (I * t)) = exp (4 * I * t) * f_N (exp (-I * t))`.
6. Computing the logarithmic winding integral `W(g) = ∫ t in 0..2π, deriv g t / g t`:
   by `C¹` homotopy to a constant on the unit disk in each chart, `W(f_S ∘ exp(I·)) = 0`
   and `W(f_N ∘ exp(-I·)) = 0`, whereas `W(exp(4·I·)) = 8 * π * I ≠ 0`. Contradiction.
-/

namespace OMA.P_mo_283568_R1_H3

open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology Complex
open scoped Bundle ContDiff Manifold

section WindingNumber

/-- Logarithmic winding integral of a loop `g : ℝ → ℂ` on `[0, 2π]`. -/
noncomputable def windInt (g : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), deriv g t / g t

/-- A `C¹` `2π`-periodic nowhere-vanishing loop has `exp (windInt g) = 1`. -/
private lemma exp_windInt_eq_one {g : ℝ → ℂ}
    (hg_diff : ∀ t : ℝ, DifferentiableAt ℝ g t)
    (hg_cont : Continuous (deriv g))
    (hg_ne : ∀ t : ℝ, g t ≠ 0)
    (hg_per : g (2 * Real.pi) = g 0) :
    Complex.exp (windInt g) = 1 := by
  let q : ℝ → ℂ := fun t => deriv g t / g t
  have hq_cont : Continuous q :=
    hg_cont.div (continuous_iff_continuousAt.mpr fun t => (hg_diff t).continuousAt) hg_ne
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, q s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (q t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 t)
      (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt
  let h : ℝ → ℂ := fun t => g t * Complex.exp (-F t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h 0 t := by
    intro t
    have h1 : HasDerivAt g (deriv g t) t := (hg_diff t).hasDerivAt
    have h2 : HasDerivAt (fun s => Complex.exp (-F s)) (Complex.exp (-F t) * (-q t)) t := by
      have hneg : HasDerivAt (fun s => -F s) (-q t) t := (hF_deriv t).neg
      exact hneg.cexp
    have hprod : HasDerivAt h (deriv g t * Complex.exp (-F t) + g t * (Complex.exp (-F t) * -q t)) t :=
      h1.mul h2
    have hzero : deriv g t * Complex.exp (-F t) + g t * (Complex.exp (-F t) * -q t) = 0 := by
      dsimp only [q]
      have hne := hg_ne t
      field_simp [hne]
      ring
    rwa [hzero] at hprod
  have hh_const : h (2 * Real.pi) = h 0 := by
    have hconst := is_const_of_deriv_eq_zero (fun t => (hh_deriv t).differentiableAt)
      (fun t => (hh_deriv t).deriv) (2 * Real.pi) 0
    exact hconst
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF2pi : F (2 * Real.pi) = windInt g := rfl
  simp only [h, hF0, neg_zero, Complex.exp_zero, mul_one, hF2pi, hg_per] at hh_const
  have hexp_neg : Complex.exp (-windInt g) = 1 := by
    have hne := hg_ne 0
    have hmul : g 0 * Complex.exp (-windInt g) = g 0 * 1 := by simpa using hh_const
    exact mul_left_cancel₀ hne hmul
  rw [Complex.exp_neg] at hexp_neg
  exact inv_eq_one.mp hexp_neg

/-- Any continuous function `φ : ℝ → ℝ` on `[0, 1]` whose values are integers is constant on `[0, 1]`. -/
private lemma eq_of_continuousOn_int_values {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hint : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, φ r = (k : ℝ)) :
    φ 1 = φ 0 := by
  by_contra hne
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨k0, hk0⟩ := hint 0 h0
  obtain ⟨k1, hk1⟩ := hint 1 h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : k1 < k0 := by
      rw [hk0, hk1] at hlt
      exact_mod_cast hlt
    let m : ℝ := (k1 : ℝ) + (1 / 2 : ℝ)
    have hm_mem : m ∈ Set.Icc (φ 1) (φ 0) := by
      rw [hk0, hk1]
      have hk' : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk
      dsimp only [m]
      constructor <;> linarith
    have hsub := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont hm_mem
    obtain ⟨r, hr, hφr⟩ := hsub
    obtain ⟨kr, hkr⟩ := hint r hr
    have hhalf : (kr : ℝ) = (k1 : ℝ) + (1 / 2 : ℝ) := by dsimp only [m] at hφr; linarith
    have h2 : ((2 * kr : ℤ) : ℝ) = ((2 * k1 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hint2 : 2 * kr = 2 * k1 + 1 := by exact_mod_cast h2
    omega
  · have hk : k0 < k1 := by
      rw [hk0, hk1] at hgt
      exact_mod_cast hgt
    let m : ℝ := (k0 : ℝ) + (1 / 2 : ℝ)
    have hm_mem : m ∈ Set.Icc (φ 0) (φ 1) := by
      rw [hk0, hk1]
      have hk' : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk
      dsimp only [m]
      constructor <;> linarith
    have hsub := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont hm_mem
    obtain ⟨r, hr, hφr⟩ := hsub
    obtain ⟨kr, hkr⟩ := hint r hr
    have hhalf : (kr : ℝ) = (k0 : ℝ) + (1 / 2 : ℝ) := by dsimp only [m] at hφr; linarith
    have h2 : ((2 * kr : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hint2 : 2 * kr = 2 * k0 + 1 := by exact_mod_cast h2
    omega

/-- For any `C¹` nowhere-vanishing `f : ℂ → ℂ` and `s : ℝ` (e.g. `1` or `-1`),
the winding integral of `t ↦ f (exp (s * I * t))` is `0`. -/
private lemma windInt_circle_eq_zero {f : ℂ → ℂ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_ne : ∀ z : ℂ, f z ≠ 0) (s : ℝ) (hs_int : ∃ m : ℤ, s = (m : ℝ)) :
    windInt (fun t => f (Complex.exp ((s : ℂ) * I * (t : ℂ)))) = 0 := by
  let γ : ℝ → ℝ → ℂ := fun r t => f ((r : ℂ) * Complex.exp ((s : ℂ) * I * (t : ℂ)))
  have hderiv_γ : ∀ r t : ℝ,
      HasDerivAt (γ r)
        (fderiv ℝ f ((r : ℂ) * Complex.exp ((s : ℂ) * I * (t : ℂ)))
          ((r : ℂ) * ((s : ℂ) * I * Complex.exp ((s : ℂ) * I * (t : ℂ))))) t := by
    intro r t
    have h1 : HasDerivAt (fun u : ℝ => (s : ℂ) * I * (u : ℂ)) ((s : ℂ) * I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((s : ℂ) * I)
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp ((s : ℂ) * I * (u : ℂ)))
        (Complex.exp ((s : ℂ) * I * (t : ℂ)) * ((s : ℂ) * I)) t := h1.cexp
    have h3 : HasDerivAt (fun u : ℝ => (r : ℂ) * Complex.exp ((s : ℂ) * I * (u : ℂ)))
        ((r : ℂ) * ((s : ℂ) * I * Complex.exp ((s : ℂ) * I * (t : ℂ)))) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (r : ℂ)
    have hf_diff : HasFDerivAt f (fderiv ℝ f ((r : ℂ) * Complex.exp ((s : ℂ) * I * (t : ℂ))))
        ((r : ℂ) * Complex.exp ((s : ℂ) * I * (t : ℂ))) :=
      (hf_c1.differentiable one_ne_zero _).hasFDerivAt
    exact hf_diff.comp_hasDerivAt t h3
  let integrand : ℝ → ℝ → ℂ := fun r t =>
    fderiv ℝ f ((r : ℂ) * Complex.exp ((s : ℂ) * I * (t : ℂ)))
      ((r : ℂ) * ((s : ℂ) * I * Complex.exp ((s : ℂ) * I * (t : ℂ)))) / γ r t
  have hwind_eq : ∀ r : ℝ, windInt (γ r) = ∫ t in (0 : ℝ)..(2 * Real.pi), integrand r t := by
    intro r
    unfold windInt
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [(hderiv_γ r t).deriv]
  have hcont_int : Continuous integrand.uncurry := by
    have harg : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((s : ℂ) * I * (p.2 : ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
    have hvec : Continuous (fun p : ℝ × ℝ =>
        (p.1 : ℂ) * ((s : ℂ) * I * Complex.exp ((s : ℂ) * I * (p.2 : ℂ)))) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
    have hfderiv_cont : Continuous (fderiv ℝ f) := hf_c1.continuous_fderiv one_ne_zero
    have hnum : Continuous (fun p : ℝ × ℝ =>
        fderiv ℝ f ((p.1 : ℂ) * Complex.exp ((s : ℂ) * I * (p.2 : ℂ)))
          ((p.1 : ℂ) * ((s : ℂ) * I * Complex.exp ((s : ℂ) * I * (p.2 : ℂ))))) :=
      (hfderiv_cont.comp harg).clm_apply hvec
    have hden : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) :=
      hf_c1.continuous.comp harg
    exact hnum.div hden (fun p => hf_ne _)
  have hW_cont : Continuous (fun r : ℝ => windInt (γ r)) := by
    have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hcont_int 0 (2 * Real.pi)
    simpa only [← hwind_eq] using hc
  have hW_int : ∀ r : ℝ, ∃ k : ℤ, windInt (γ r) = (k : ℂ) * (2 * Real.pi * I) := by
    intro r
    have hexp : Complex.exp (windInt (γ r)) = 1 := by
      refine exp_windInt_eq_one
        (fun t => (hderiv_γ r t).differentiableAt) ?_ (fun t => hf_ne _) ?_
      · have heq : deriv (γ r) = fun t : ℝ =>
            fderiv ℝ f ((r : ℂ) * Complex.exp ((s : ℂ) * I * (t : ℂ)))
              ((r : ℂ) * ((s : ℂ) * I * Complex.exp ((s : ℂ) * I * (t : ℂ)))) := by
          ext t; exact (hderiv_γ r t).deriv
        rw [heq]
        have harg : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp ((s : ℂ) * I * (t : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hvec : Continuous (fun t : ℝ =>
            (r : ℂ) * ((s : ℂ) * I * Complex.exp ((s : ℂ) * I * (t : ℂ)))) :=
          continuous_const.mul (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
        exact ((hf_c1.continuous_fderiv one_ne_zero).comp harg).clm_apply hvec
      · dsimp only [γ]
        obtain ⟨m, rfl⟩ := hs_int
        have hexp_per : Complex.exp (((m : ℝ) : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) =
            Complex.exp (((m : ℝ) : ℂ) * I * ((0 : ℝ) : ℂ)) := by
          simp only [Complex.ofReal_intCast, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            Complex.ofReal_mul, Complex.ofReal_ofNat]
          rw [show (m : ℂ) * I * (2 * (Real.pi : ℂ)) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
          exact Complex.exp_int_mul_two_pi_mul_I m
        rw [hexp_per]
    exact Complex.exp_eq_one_iff.mp hexp
  let φ : ℝ → ℝ := fun r => (windInt (γ r) / (2 * Real.pi * I)).re
  have hφ_cont : Continuous φ :=
    Complex.continuous_re.comp (hW_cont.div_const _)
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hφ_int : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, φ r = (k : ℝ) := by
    intro r _
    obtain ⟨k, hk⟩ := hW_int r
    refine ⟨k, ?_⟩
    simp only [φ, hk, mul_div_cancel_right₀ _ h2piI_ne, Complex.intCast_re]
  have hφ_eq : φ 1 = φ 0 := eq_of_continuousOn_int_values hφ_cont.continuousOn hφ_int
  have hW0 : windInt (γ 0) = 0 := by
    rw [hwind_eq 0]
    simp [integrand]
  have hφ0 : φ 0 = 0 := by simp [φ, hW0]
  obtain ⟨k1, hk1⟩ := hW_int 1
  have hφ1 : φ 1 = (k1 : ℝ) := by
    simp only [φ, hk1, mul_div_cancel_right₀ _ h2piI_ne, Complex.intCast_re]
  have hk1_zero : k1 = 0 := by
    have : (k1 : ℝ) = 0 := by linarith
    exact_mod_cast this
  have hW1 : windInt (γ 1) = 0 := by rw [hk1, hk1_zero]; simp
  simpa [γ] using hW1

private lemma windInt_mul {g₁ g₂ : ℝ → ℂ}
    (h1_diff : ∀ t : ℝ, DifferentiableAt ℝ g₁ t) (h1_cont : Continuous (deriv g₁)) (h1_ne : ∀ t, g₁ t ≠ 0)
    (h2_diff : ∀ t : ℝ, DifferentiableAt ℝ g₂ t) (h2_cont : Continuous (deriv g₂)) (h2_ne : ∀ t, g₂ t ≠ 0) :
    windInt (fun t => g₁ t * g₂ t) = windInt g₁ + windInt g₂ := by
  have hcont1 : Continuous g₁ := continuous_iff_continuousAt.mpr fun t => (h1_diff t).continuousAt
  have hcont2 : Continuous g₂ := continuous_iff_continuousAt.mpr fun t => (h2_diff t).continuousAt
  have hq1 : IntervalIntegrable (fun t => deriv g₁ t / g₁ t) volume 0 (2 * Real.pi) :=
    (h1_cont.div hcont1 h1_ne).intervalIntegrable _ _
  have hq2 : IntervalIntegrable (fun t => deriv g₂ t / g₂ t) volume 0 (2 * Real.pi) :=
    (h2_cont.div hcont2 h2_ne).intervalIntegrable _ _
  unfold windInt
  rw [← intervalIntegral.integral_add hq1 hq2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd : deriv (fun s => g₁ s * g₂ s) t = deriv g₁ t * g₂ t + g₁ t * deriv g₂ t :=
    ((h1_diff t).hasDerivAt.mul (h2_diff t).hasDerivAt).deriv
  rw [hd]
  have hn1 := h1_ne t
  have hn2 := h2_ne t
  field_simp [hn1, hn2]

private lemma windInt_exp_four :
    windInt (fun t : ℝ => Complex.exp (4 * I * (t : ℂ))) = 8 * (Real.pi : ℂ) * I := by
  unfold windInt
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      deriv (fun u : ℝ => Complex.exp (4 * I * (u : ℂ))) t / Complex.exp (4 * I * (t : ℂ)) = 4 * I := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => 4 * I * (u : ℂ)) (4 * I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (4 * I)
    have hd : deriv (fun u : ℝ => Complex.exp (4 * I * (u : ℂ))) t =
        Complex.exp (4 * I * (t : ℂ)) * (4 * I) := h1.cexp.deriv
    rw [hd, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end WindingNumber

section StereographicMaps

/-- Ambient stereographic map from South chart `ℂ → ℝ³`. -/
noncomputable def stereoSAmb (z : ℂ) : E3 :=
  let r2 := z.re ^ 2 + z.im ^ 2
  WithLp.toLp 2 ![2 * z.re / (1 + r2), 2 * z.im / (1 + r2), (1 - r2) / (1 + r2)]

/-- Ambient stereographic map from North chart `ℂ → ℝ³` with holomorphic transition `z ↦ z⁻¹`. -/
noncomputable def stereoNAmb (w : ℂ) : E3 :=
  let r2 := w.re ^ 2 + w.im ^ 2
  WithLp.toLp 2 ![2 * w.re / (1 + r2), -(2 * w.im) / (1 + r2), -(1 - r2) / (1 + r2)]

private lemma stereoSAmb_mem_sphere (z : ℂ) : stereoSAmb z ∈ S2 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hden : (0 : ℝ) < 1 + (z.re ^ 2 + z.im ^ 2) := by positivity
  have hsq : ‖stereoSAmb z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [stereoSAmb, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (2 * z.re / (1 + (z.re ^ 2 + z.im ^ 2))) ^ 2 +
      (2 * z.im / (1 + (z.re ^ 2 + z.im ^ 2))) ^ 2 +
      ((1 - (z.re ^ 2 + z.im ^ 2)) / (1 + (z.re ^ 2 + z.im ^ 2))) ^ 2 = 1
    field_simp [hden.ne']
    ring
  nlinarith [norm_nonneg (stereoSAmb z)]

private lemma stereoNAmb_mem_sphere (w : ℂ) : stereoNAmb w ∈ S2 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hden : (0 : ℝ) < 1 + (w.re ^ 2 + w.im ^ 2) := by positivity
  have hsq : ‖stereoNAmb w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [stereoNAmb, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (2 * w.re / (1 + (w.re ^ 2 + w.im ^ 2))) ^ 2 +
      (-(2 * w.im) / (1 + (w.re ^ 2 + w.im ^ 2))) ^ 2 +
      (-(1 - (w.re ^ 2 + w.im ^ 2)) / (1 + (w.re ^ 2 + w.im ^ 2))) ^ 2 = 1
    field_simp [hden.ne']
    ring
  nlinarith [norm_nonneg (stereoNAmb w)]

/-- Smooth South stereographic parameterization `ℂ → S²`. -/
noncomputable def phiS (z : ℂ) : S2 := ⟨stereoSAmb z, stereoSAmb_mem_sphere z⟩

/-- Smooth North stereographic parameterization `ℂ → S²`. -/
noncomputable def phiN (w : ℂ) : S2 := ⟨stereoNAmb w, stereoNAmb_mem_sphere w⟩

private lemma phiS_eq_phiN_inv {z : ℂ} (hz : z ≠ 0) : phiS z = phiN z⁻¹ := by
  apply Subtype.ext
  ext i
  have hns : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_eq : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hre : (z⁻¹).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
    rw [Complex.inv_re, hns_eq]
  have him : (z⁻¹).im = -z.im / (z.re ^ 2 + z.im ^ 2) := by
    rw [Complex.inv_im, hns_eq]
  have hden1 : (0 : ℝ) < 1 + (z.re ^ 2 + z.im ^ 2) := by positivity
  have hden2 : (0 : ℝ) < z.re ^ 2 + z.im ^ 2 := by linarith
  have hden3 : (0 : ℝ) < 1 + ((z⁻¹).re ^ 2 + (z⁻¹).im ^ 2) := by positivity
  fin_cases i
  · change 2 * z.re / (1 + (z.re ^ 2 + z.im ^ 2)) =
      2 * (z⁻¹).re / (1 + ((z⁻¹).re ^ 2 + (z⁻¹).im ^ 2))
    rw [hre, him]; field_simp [hden1.ne', hden2.ne']; ring
  · change 2 * z.im / (1 + (z.re ^ 2 + z.im ^ 2)) =
      -(2 * (z⁻¹).im) / (1 + ((z⁻¹).re ^ 2 + (z⁻¹).im ^ 2))
    rw [hre, him]; field_simp [hden1.ne', hden2.ne']; ring
  · change (1 - (z.re ^ 2 + z.im ^ 2)) / (1 + (z.re ^ 2 + z.im ^ 2)) =
      -(1 - ((z⁻¹).re ^ 2 + (z⁻¹).im ^ 2)) / (1 + ((z⁻¹).re ^ 2 + (z⁻¹).im ^ 2))
    rw [hre, him]; field_simp [hden1.ne', hden2.ne']; ring

private lemma contDiff_stereoSAmb : ContDiff ℝ ∞ stereoSAmb := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hr2 : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) := (hre.pow 2).add (him.pow 2)
  have hden : ContDiff ℝ ∞ (fun z : ℂ => 1 + (z.re ^ 2 + z.im ^ 2)) := contDiff_const.add hr2
  have hne : ∀ z : ℂ, 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := fun z => by positivity
  have hc0 : ContDiff ℝ ∞ (fun z : ℂ => 2 * z.re / (1 + (z.re ^ 2 + z.im ^ 2))) :=
    (contDiff_const.mul hre).div hden hne
  have hc1 : ContDiff ℝ ∞ (fun z : ℂ => 2 * z.im / (1 + (z.re ^ 2 + z.im ^ 2))) :=
    (contDiff_const.mul him).div hden hne
  have hc2 : ContDiff ℝ ∞ (fun z : ℂ => (1 - (z.re ^ 2 + z.im ^ 2)) / (1 + (z.re ^ 2 + z.im ^ 2))) :=
    (contDiff_const.sub hr2).div hden hne
  have hpi : ContDiff ℝ ∞ (fun z : ℂ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![2 * z.re / (1 + (z.re ^ 2 + z.im ^ 2)),
        2 * z.im / (1 + (z.re ^ 2 + z.im ^ 2)),
        (1 - (z.re ^ 2 + z.im ^ 2)) / (1 + (z.re ^ 2 + z.im ^ 2))]) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using hc0
    · simpa using hc1
    · simpa using hc2
  exact hpi

private lemma contDiff_stereoNAmb : ContDiff ℝ ∞ stereoNAmb := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hr2 : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) := (hre.pow 2).add (him.pow 2)
  have hden : ContDiff ℝ ∞ (fun z : ℂ => 1 + (z.re ^ 2 + z.im ^ 2)) := contDiff_const.add hr2
  have hne : ∀ z : ℂ, 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := fun z => by positivity
  have hc0 : ContDiff ℝ ∞ (fun z : ℂ => 2 * z.re / (1 + (z.re ^ 2 + z.im ^ 2))) :=
    (contDiff_const.mul hre).div hden hne
  have hc1 : ContDiff ℝ ∞ (fun z : ℂ => -(2 * z.im) / (1 + (z.re ^ 2 + z.im ^ 2))) :=
    (contDiff_const.mul him).neg.div hden hne
  have hc2 : ContDiff ℝ ∞ (fun z : ℂ => -(1 - (z.re ^ 2 + z.im ^ 2)) / (1 + (z.re ^ 2 + z.im ^ 2))) :=
    (contDiff_const.sub hr2).neg.div hden hne
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simpa using hc0
  · simpa using hc1
  · simpa using hc2

private lemma fact_finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨by simp [E3]⟩

private lemma contMDiff_phiS : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ phiS := by
  haveI := fact_finrank_E3
  exact contDiff_stereoSAmb.contMDiff.codRestrict_sphere stereoSAmb_mem_sphere

private lemma contMDiff_phiN : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ phiN := by
  haveI := fact_finrank_E3
  exact contDiff_stereoNAmb.contMDiff.codRestrict_sphere stereoNAmb_mem_sphere

private lemma stereoSAmb_fderiv_inj (z : ℂ) :
    Function.Injective (fderiv ℝ stereoSAmb z) := by
  have hdiff : DifferentiableAt ℝ stereoSAmb z := contDiff_stereoSAmb.differentiable (by simp) z
  have hcoord : ∀ (v : ℂ) (i : Fin 3),
      (fderiv ℝ stereoSAmb z v) i = fderiv ℝ (fun w => stereoSAmb w i) z v := by
    intro v i
    let proj_i : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcomp : fderiv ℝ (proj_i ∘ stereoSAmb) z = proj_i.comp (fderiv ℝ stereoSAmb z) := by
      have h := fderiv_comp z proj_i.differentiableAt hdiff
      rwa [proj_i.fderiv] at h
    have hval := congr_arg (fun L => L v) hcomp
    exact hval.symm
  let r2 := z.re ^ 2 + z.im ^ 2
  have hden : (0 : ℝ) < 1 + r2 := by positivity
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hr2_f : HasFDerivAt (fun w : ℂ => w.re ^ 2 + w.im ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have h1 : HasFDerivAt (fun w : ℂ => w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
      simpa [nsmul_eq_mul] using hre.pow 2
    have h2 : HasFDerivAt (fun w : ℂ => w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
      simpa [nsmul_eq_mul] using him.pow 2
    exact h1.fun_add h2
  have hden_f : HasFDerivAt (fun w : ℂ => 1 + (w.re ^ 2 + w.im ^ 2))
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    simpa [zero_add] using (hasFDerivAt_const (1 : ℝ) z).fun_add hr2_f
  have hinv_f : HasFDerivAt (fun w : ℂ => (1 + (w.re ^ 2 + w.im ^ 2))⁻¹)
      (-((1 + r2) ^ 2)⁻¹ • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
    (hasDerivAt_inv hden.ne').comp_hasFDerivAt z hden_f
  have hd0 : ∀ v : ℂ, fderiv ℝ (fun w => stereoSAmb w 0) z v =
      (2 * v.re * (1 + r2) - 2 * z.re * (2 * z.re * v.re + 2 * z.im * v.im)) / (1 + r2) ^ 2 := by
    intro v
    have hnum : HasFDerivAt (fun w : ℂ => 2 * w.re) ((2 : ℝ) • Complex.reCLM) z := hre.const_mul 2
    have hq := hnum.fun_mul hinv_f
    have heq : (fun w : ℂ => stereoSAmb w 0) =
        (fun w : ℂ => 2 * w.re * (1 + (w.re ^ 2 + w.im ^ 2))⁻¹) := by
      ext w; simp [stereoSAmb, div_eq_mul_inv]
    rw [heq, hq.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    field_simp [hden.ne']
    ring
  have hd1 : ∀ v : ℂ, fderiv ℝ (fun w => stereoSAmb w 1) z v =
      (2 * v.im * (1 + r2) - 2 * z.im * (2 * z.re * v.re + 2 * z.im * v.im)) / (1 + r2) ^ 2 := by
    intro v
    have hnum : HasFDerivAt (fun w : ℂ => 2 * w.im) ((2 : ℝ) • Complex.imCLM) z := him.const_mul 2
    have hq := hnum.fun_mul hinv_f
    have heq : (fun w : ℂ => stereoSAmb w 1) =
        (fun w : ℂ => 2 * w.im * (1 + (w.re ^ 2 + w.im ^ 2))⁻¹) := by
      ext w; simp [stereoSAmb, div_eq_mul_inv]
    rw [heq, hq.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    field_simp [hden.ne']
    ring
  have hd2 : ∀ v : ℂ, fderiv ℝ (fun w => stereoSAmb w 2) z v =
      (-2 * (2 * z.re * v.re + 2 * z.im * v.im)) / (1 + r2) ^ 2 := by
    intro v
    have hnum : HasFDerivAt (fun w : ℂ => 1 - (w.re ^ 2 + w.im ^ 2))
        (-((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
      simpa [zero_sub] using (hasFDerivAt_const (1 : ℝ) z).fun_sub hr2_f
    have hq := hnum.fun_mul hinv_f
    have heq : (fun w : ℂ => stereoSAmb w 2) =
        (fun w : ℂ => (1 - (w.re ^ 2 + w.im ^ 2)) * (1 + (w.re ^ 2 + w.im ^ 2))⁻¹) := by
      ext w; simp [stereoSAmb, div_eq_mul_inv]
    rw [heq, hq.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    field_simp [hden.ne']
    ring
  intro v1 v2 hv
  have hsub : fderiv ℝ stereoSAmb z (v1 - v2) = 0 := by rw [map_sub, hv, sub_self]
  set v := v1 - v2
  have e0 : fderiv ℝ (fun w => stereoSAmb w 0) z v = 0 := by
    rw [← hcoord v 0, hsub]; rfl
  have e1 : fderiv ℝ (fun w => stereoSAmb w 1) z v = 0 := by
    rw [← hcoord v 1, hsub]; rfl
  have e2 : fderiv ℝ (fun w => stereoSAmb w 2) z v = 0 := by
    rw [← hcoord v 2, hsub]; rfl
  rw [hd0 v] at e0; rw [hd1 v] at e1; rw [hd2 v] at e2
  have hden2 : (1 + r2) ^ 2 ≠ 0 := pow_ne_zero 2 hden.ne'
  have n2 : 2 * z.re * v.re + 2 * z.im * v.im = 0 := by
    have := (div_eq_zero_iff.mp e2).resolve_right hden2
    linarith
  have n0 : v.re = 0 := by
    have := (div_eq_zero_iff.mp e0).resolve_right hden2
    rw [n2] at this
    nlinarith
  have n1 : v.im = 0 := by
    have := (div_eq_zero_iff.mp e1).resolve_right hden2
    rw [n2] at this
    nlinarith
  have hv0 : v = 0 := Complex.ext n0 n1
  exact sub_eq_zero.mp hv0

private lemma stereoNAmb_fderiv_inj (w : ℂ) :
    Function.Injective (fderiv ℝ stereoNAmb w) := by
  let R : E3 ≃ₗ[ℝ] E3 :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, -x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> (simp [PiLp.add_apply]; try ring)
      map_smul' := fun c x => by ext i; fin_cases i <;> (simp [PiLp.smul_apply]; try ring)
      invFun := fun x => WithLp.toLp 2 ![x 0, -x 1, -x 2]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }
  let Rc : E3 →L[ℝ] E3 := R.toLinearMap.toContinuousLinearMap
  have hEq : stereoNAmb = Rc ∘ stereoSAmb := by
    ext z i
    fin_cases i <;> (simp [stereoNAmb, stereoSAmb, Rc, R]; try ring)
  rw [hEq]
  have hcomp : fderiv ℝ (Rc ∘ stereoSAmb) w = Rc.comp (fderiv ℝ stereoSAmb w) := by
    have h := fderiv_comp w Rc.differentiableAt (contDiff_stereoSAmb.differentiable (by simp) w)
    rwa [Rc.fderiv] at h
  rw [hcomp]
  exact R.injective.comp (stereoSAmb_fderiv_inj w)

private lemma mfderiv_phiS_inj (z : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiS z) := by
  haveI := fact_finrank_E3
  have hval : ∀ v : ℂ, fderiv ℝ stereoSAmb z v =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (phiS z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiS z v) := by
    intro v
    have h := mfderiv_comp z ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) (phiS z))
      (contMDiff_phiS.mdifferentiable (by simp) z)
    rw [show ((Subtype.val : S2 → E3) ∘ phiS) = stereoSAmb from rfl, mfderiv_eq_fderiv] at h
    exact congr_arg (fun L => L v) h
  intro v1 v2 hv
  apply stereoSAmb_fderiv_inj z
  rw [hval v1, hval v2, hv]

private lemma mfderiv_phiN_inj (w : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN w) := by
  haveI := fact_finrank_E3
  have hval : ∀ v : ℂ, fderiv ℝ stereoNAmb w v =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (phiN w)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN w v) := by
    intro v
    have h := mfderiv_comp w ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) (phiN w))
      (contMDiff_phiN.mdifferentiable (by simp) w)
    rw [show ((Subtype.val : S2 → E3) ∘ phiN) = stereoNAmb from rfl, mfderiv_eq_fderiv] at h
    exact congr_arg (fun L => L v) h
  intro v1 v2 hv
  apply stereoNAmb_fderiv_inj w
  rw [hval v1, hval v2, hv]

end StereographicMaps

section MatrixAlgebra

/-- Standard basis of `ℂ` over `ℝ`: `0 ↦ 1`, `1 ↦ I`. -/
def cBasis (i : Fin 2) : ℂ := if i = 0 then 1 else I

/-- Explicit inverse square root `G^{-1/2}` of a `2 × 2` symmetric positive definite matrix. -/
noncomputable def spdInvSqrt (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 1 0)
  let t := Real.sqrt (G 0 0 + G 1 1 + 2 * d)
  let s := (d * t)⁻¹
  Matrix.of ![![s * (G 1 1 + d), -s * G 0 1], ![-s * G 0 1, s * (G 0 0 + d)]]

/-- Complex traceless invariant `f(G, H) = ((M 0 0 - M 1 1) / 2) + i * M 0 1` where
`M = G^{-1/2} H G^{-1/2}`. -/
noncomputable def complexDefect (G H : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  let S := spdInvSqrt G
  let M := S * H * S
  (((M 0 0 - M 1 1) / 2 : ℝ) : ℂ) + ((M 0 1 : ℝ) : ℂ) * I

/-- Rotation matrix `[[c, -s], [s, c]]`. -/
def rotMat (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -s], ![s, c]]

private lemma spdInvSqrt_sq_mul (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : G 0 1 = G 1 0) (h0 : 0 < G 0 0) (hdet : 0 < G 0 0 * G 1 1 - G 0 1 * G 1 0) :
    spdInvSqrt G * G * spdInvSqrt G = 1 := by
  set d := Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 1 0)
  set t := Real.sqrt (G 0 0 + G 1 1 + 2 * d)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdet
  have h11_pos : 0 < G 1 1 := by
    have : 0 ≤ G 0 1 * G 1 0 := by rw [hsymm]; exact mul_self_nonneg _
    nlinarith
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = G 0 0 * G 1 1 - G 0 1 * G 1 0 := Real.sq_sqrt hdet.le
  have ht_sq : t ^ 2 = G 0 0 + G 1 1 + 2 * d := Real.sq_sqrt (by linarith)
  have h01_sq : G 0 1 ^ 2 = G 0 0 * G 1 1 - d ^ 2 := by rw [← hsymm] at hd_sq; linarith
  have hS_def : spdInvSqrt G =
      Matrix.of ![![(d * t)⁻¹ * (G 1 1 + d), -(d * t)⁻¹ * G 0 1],
                  ![-(d * t)⁻¹ * G 0 1, (d * t)⁻¹ * (G 0 0 + d)]] := rfl
  rw [hS_def]
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    rw [← hsymm]
    field_simp [hd_pos.ne', ht_pos.ne']
    rw [ht_sq]
    linear_combination (-(G 1 1 + 2 * d)) * h01_sq
  | 0, 1 =>
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [← hsymm]
    field_simp [hd_pos.ne', ht_pos.ne']
    linear_combination G 0 1 * h01_sq
  | 1, 0 =>
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [← hsymm]
    field_simp [hd_pos.ne', ht_pos.ne']
    linear_combination G 0 1 * h01_sq
  | 1, 1 =>
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    rw [← hsymm]
    field_simp [hd_pos.ne', ht_pos.ne']
    rw [ht_sq]
    linear_combination (-(G 0 0 + 2 * d)) * h01_sq

private lemma complexDefect_rot_conj (G H : Matrix (Fin 2) (Fin 2) ℝ) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hG_symm : G 0 1 = G 1 0) (hH_symm : H 0 1 = H 1 0) :
    complexDefect ((rotMat c s).transpose * G * rotMat c s)
      ((rotMat c s).transpose * H * rotMat c s) =
      (((c : ℂ) - (s : ℂ) * I) ^ 2) * complexDefect G H := by
  let J := rotMat c s
  set G' := J.transpose * G * J
  set H' := J.transpose * H * J
  have htr : G' 0 0 + G' 1 1 = G 0 0 + G 1 1 := by
    simp only [G', J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hG_symm]
    linear_combination (G 0 0 + G 1 1) * hcs
  have hdet : G' 0 0 * G' 1 1 - G' 0 1 * G' 1 0 = G 0 0 * G 1 1 - G 0 1 * G 1 0 := by
    simp only [G', J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hG_symm]
    linear_combination (G 0 0 * G 1 1 - G 0 1 ^ 2) * (c ^ 2 + s ^ 2 + 1) * hcs
  have hS_conj : spdInvSqrt G' = J.transpose * spdInvSqrt G * J := by
    ext i j
    simp only [spdInvSqrt, htr, hdet]
    match i, j with
    | 0, 0 =>
      simp only [G', J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hG_symm]
      linear_combination (-(Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 0 1) *
        Real.sqrt (G 0 0 + G 1 1 + 2 * Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 0 1)))⁻¹ *
        Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 0 1)) * hcs
    | 0, 1 =>
      simp only [G', J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hG_symm]
      ring
    | 1, 0 =>
      simp only [G', J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hG_symm]
      ring
    | 1, 1 =>
      simp only [G', J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hG_symm]
      linear_combination (-(Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 0 1) *
        Real.sqrt (G 0 0 + G 1 1 + 2 * Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 0 1)))⁻¹ *
        Real.sqrt (G 0 0 * G 1 1 - G 0 1 * G 0 1)) * hcs
  have hJJt : J * J.transpose = 1 := by
    ext i j
    match i, j with
    | 0, 0 =>
      simp [J, rotMat, Matrix.mul_apply, Fin.sum_univ_two]; linarith
    | 0, 1 =>
      simp [J, rotMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    | 1, 0 =>
      simp [J, rotMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    | 1, 1 =>
      simp [J, rotMat, Matrix.mul_apply, Fin.sum_univ_two]; linarith
  set M := spdInvSqrt G * H * spdInvSqrt G
  have hM' : spdInvSqrt G' * H' * spdInvSqrt G' = J.transpose * M * J := by
    rw [hS_conj]
    simp only [H', M, Matrix.mul_assoc]
    calc J.transpose * (spdInvSqrt G * (J * (J.transpose * (H * (J * (J.transpose * (spdInvSqrt G * J)))))))
        = J.transpose * (spdInvSqrt G * ((J * J.transpose) * (H * ((J * J.transpose) * (spdInvSqrt G * J))))) := by
          simp only [Matrix.mul_assoc]
      _ = J.transpose * (spdInvSqrt G * (H * (spdInvSqrt G * J))) := by
          rw [hJJt, Matrix.one_mul, Matrix.one_mul]
  have hM_symm : M 0 1 = M 1 0 := by
    simp only [M, spdInvSqrt, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hH_symm]
    ring
  unfold complexDefect
  dsimp only
  rw [hM']
  change ((((J.transpose * M * J) 0 0 - (J.transpose * M * J) 1 1) / 2 : ℝ) : ℂ) +
      (((J.transpose * M * J) 0 1 : ℝ) : ℂ) * I =
    (((c : ℂ) - (s : ℂ) * I) ^ 2) *
      ((((M 0 0 - M 1 1) / 2 : ℝ) : ℂ) + ((M 0 1 : ℝ) : ℂ) * I)
  apply Complex.ext
  · simp [J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, sq]
    rw [← hM_symm]
    ring
  · simp [J, rotMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, sq]
    rw [← hM_symm]
    ring

private lemma complexDefect_ne_zero_of_not_scalar
    (G H : Matrix (Fin 2) (Fin 2) ℝ)
    (hG_symm : G 0 1 = G 1 0) (hG0 : 0 < G 0 0) (hG_det : 0 < G 0 0 * G 1 1 - G 0 1 * G 1 0)
    (hH_symm : H 0 1 = H 1 0)
    (hnot : ∀ lam : ℝ, H ≠ lam • G) :
    complexDefect G H ≠ 0 := by
  intro hzero
  set S := spdInvSqrt G
  set M := S * H * S
  have hM_symm : M 0 1 = M 1 0 := by
    simp only [M, S, spdInvSqrt, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hH_symm]
    ring
  have hre : (M 0 0 - M 1 1) / 2 = 0 := by
    have := congr_arg Complex.re hzero
    simpa [complexDefect, M, S] using this
  have him : M 0 1 = 0 := by
    have := congr_arg Complex.im hzero
    simpa [complexDefect, M, S] using this
  have hdiag : M 0 0 = M 1 1 := by linarith
  have hM_eq : M = (M 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    match i, j with
    | 0, 0 => simp
    | 0, 1 => simp [him]
    | 1, 0 => simp [← hM_symm, him]
    | 1, 1 => simp [hdiag]
  have hSGS : S * G * S = 1 := spdInvSqrt_sq_mul G hG_symm hG0 hG_det
  have hS_det_ne : S.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hSGS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one, h0] at h1
    norm_num at h1
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det_ne)
  have hinv_mul_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det_ne)
  have hH_eq : H = (M 0 0) • G := by
    have h1 : S * H * S = S * ((M 0 0) • G) * S := by
      calc S * H * S = M := rfl
        _ = (M 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := hM_eq
        _ = (M 0 0) • (S * G * S) := by rw [hSGS]
        _ = S * ((M 0 0) • G) * S := by simp [Matrix.mul_smul, Matrix.smul_mul]
    calc H = (S⁻¹ * S) * H * (S * S⁻¹) := by rw [hinv_mul_S, hS_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = S⁻¹ * (S * H * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * ((M 0 0) • G) * S) * S⁻¹ := by rw [h1]
      _ = (S⁻¹ * S) * ((M 0 0) • G) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (M 0 0) • G := by rw [hinv_mul_S, hS_mul_inv, Matrix.one_mul, Matrix.mul_one]
  exact hnot (M 0 0) hH_eq

end MatrixAlgebra

section PullbackFields

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma inner_congr_pt {p q : S2} (hpq : p = q)
    {u : TangentSpace (𝓡 2) p} {u' : TangentSpace (𝓡 2) q}
    {v : TangentSpace (𝓡 2) p} {v' : TangentSpace (𝓡 2) q}
    (hu : (u : E2) = (u' : E2)) (hv : (v : E2) = (v' : E2)) :
    inner ℝ u v = inner ℝ u' v' := by
  subst hpq
  have hu' : u = u' := hu
  have hv' : v = v' := hv
  rw [hu', hv']

private lemma inner_B_congr_pt
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {p q : S2} (hpq : p = q)
    {u : TangentSpace (𝓡 2) p} {u' : TangentSpace (𝓡 2) q}
    {v : TangentSpace (𝓡 2) p} {v' : TangentSpace (𝓡 2) q}
    (hu : (u : E2) = (u' : E2)) (hv : (v : E2) = (v' : E2)) :
    inner ℝ u (B p v) = inner ℝ u' (B q v') := by
  subst hpq
  have hu' : u = u' := hu
  have hv' : v = v' := hv
  rw [hu', hv']

/-- Pullback metric matrix `G_Φ(z)_{i,j} = ⟨dΦ(z) cBasis_i, dΦ(z) cBasis_j⟩_g`. -/
noncomputable def pullbackG (Φ : ℂ → S2) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    inner ℝ (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z (cBasis i)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z (cBasis j))

/-- Pullback symmetric bilinear form `H_Φ(z)_{i,j} = ⟨dΦ(z) cBasis_i, B(Φ z)(dΦ(z) cBasis_j)⟩_g`. -/
noncomputable def pullbackH
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (Φ : ℂ → S2) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    inner ℝ (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z (cBasis i))
      (B (Φ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z (cBasis j)))

private lemma pullbackG_posDef {Φ : ℂ → S2} {z : ℂ}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z)) :
    pullbackG Φ z 0 1 = pullbackG Φ z 1 0 ∧
    0 < pullbackG Φ z 0 0 ∧
    0 < pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0 := by
  set d := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z
  set v0 := d (cBasis 0)
  set v1 := d (cBasis 1)
  have hsymm : pullbackG Φ z 0 1 = pullbackG Φ z 1 0 := by
    simp only [pullbackG, Matrix.of_apply]
    exact real_inner_comm _ _
  have hv0_ne : v0 ≠ 0 := by
    intro h
    have h0 : (cBasis 0 : ℂ) = 0 := hinj (h.trans (map_zero d).symm)
    simp [cBasis] at h0
  have h0 : 0 < pullbackG Φ z 0 0 := by
    simp only [pullbackG, Matrix.of_apply]
    exact real_inner_self_pos.mpr hv0_ne
  have hdet : 0 < pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0 := by
    have hlin : ∀ c : ℝ, v1 - c • v0 ≠ 0 := by
      intro c hc
      let e0 : TangentSpace 𝓘(ℝ, ℂ) z := cBasis 0
      let e1 : TangentSpace 𝓘(ℝ, ℂ) z := cBasis 1
      have hsub : d (e1 - c • e0) = 0 := by rw [map_sub, map_smul]; exact hc
      have hzero : (cBasis 1 - c • cBasis 0 : ℂ) = 0 := hinj (hsub.trans (map_zero d).symm)
      have him := congr_arg Complex.im hzero
      simp [cBasis] at him
    let c : ℝ := inner ℝ v1 v0 / inner ℝ v0 v0
    have h0' : 0 < inner ℝ v0 v0 := h0
    have hpos : 0 < inner ℝ (v1 - c • v0) (v1 - c • v0) := real_inner_self_pos.mpr (hlin c)
    have hexp : inner ℝ (v1 - c • v0) (v1 - c • v0) =
        (inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v1 v0) / inner ℝ v0 v0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_comm v1 v0]
      simp only [conj_trivial, c]
      have hne : inner ℝ v0 v0 ≠ 0 := h0'.ne'
      field_simp [hne]
      ring
    rw [hexp] at hpos
    exact (div_pos_iff_of_pos_right h0').mp hpos
  exact ⟨hsymm, h0, hdet⟩

private lemma pullbackH_symm
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hSA : IsSelfAdjointEndom B) (Φ : ℂ → S2) (z : ℂ) :
    pullbackH B Φ z 0 1 = pullbackH B Φ z 1 0 := by
  simp only [pullbackH, Matrix.of_apply]
  exact (hSA (Φ z) _ _).symm.trans (real_inner_comm _ _)

private lemma pullbackH_ne_smul_pullbackG
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {Φ : ℂ → S2} {z : ℂ}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z))
    (hno : Φ z ∉ umbilicSet B) :
    ∀ lam : ℝ, pullbackH B Φ z ≠ lam • pullbackG Φ z := by
  intro lam hEq
  apply hno
  refine ⟨lam, ?_⟩
  set d := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z
  have hfin_c : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) z) = 2 := by
    show Module.finrank ℝ ℂ = 2
    exact Complex.finrank_real_complex
  have hfin_s : Module.finrank ℝ (TangentSpace (𝓡 2) (Φ z)) = 2 := by
    show Module.finrank ℝ E2 = 2
    simp [E2]
  have hsurj : Function.Surjective d := by
    haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) z) :=
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    haveI : FiniteDimensional ℝ (TangentSpace (𝓡 2) (Φ z)) :=
      inferInstanceAs (FiniteDimensional ℝ E2)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := d.toLinearMap) (hfin_c.trans hfin_s.symm)).mp hinj
  have hinner_basis : ∀ i j : Fin 2,
      inner ℝ (d (cBasis i)) (B (Φ z) (d (cBasis j)) - lam • d (cBasis j)) = 0 := by
    intro i j
    have hij := congr_fun (congr_fun hEq i) j
    simp only [pullbackH, pullbackG, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hij
    rw [inner_sub_right, inner_smul_right, hij, sub_self]
  have hspan : ∀ u : TangentSpace (𝓡 2) (Φ z),
      ∃ a b : ℝ, u = a • d (cBasis 0) + b • d (cBasis 1) := by
    intro u
    obtain ⟨w, rfl⟩ := hsurj u
    let wC : ℂ := w
    let e0 : TangentSpace 𝓘(ℝ, ℂ) z := cBasis 0
    let e1 : TangentSpace 𝓘(ℝ, ℂ) z := cBasis 1
    refine ⟨wC.re, wC.im, ?_⟩
    have hw : w = wC.re • e0 + wC.im • e1 := by
      show wC = wC.re • cBasis 0 + wC.im • cBasis 1
      simp only [cBasis, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        Complex.real_smul, mul_one]
      exact (Complex.re_add_im wC).symm
    have hmap : d w = wC.re • d e0 + wC.im • d e1 := by
      rw [hw, map_add, map_smul, map_smul]
    exact hmap
  ext v
  obtain ⟨a, b, rfl⟩ := hspan v
  set w := B (Φ z) (a • d (cBasis 0) + b • d (cBasis 1)) - lam • (a • d (cBasis 0) + b • d (cBasis 1))
  have hw_orth : ∀ i : Fin 2, inner ℝ (d (cBasis i)) w = 0 := by
    intro i
    have h1 := hinner_basis i 0
    have h2 := hinner_basis i 1
    have hw_eq : w = a • (B (Φ z) (d (cBasis 0)) - lam • d (cBasis 0)) +
        b • (B (Φ z) (d (cBasis 1)) - lam • d (cBasis 1)) := by
      simp only [w, map_add, map_smul, smul_add, smul_sub, smul_comm lam a, smul_comm lam b]
      abel
    rw [hw_eq, inner_add_right, inner_smul_right, inner_smul_right, h1, h2]
    ring
  have hw_self : inner ℝ w w = 0 := by
    obtain ⟨x, y, hxy⟩ := hspan w
    calc inner ℝ w w
        = inner ℝ (x • d (cBasis 0) + y • d (cBasis 1)) w := congrArg (fun u => inner ℝ u w) hxy
      _ = x * inner ℝ (d (cBasis 0)) w + y * inner ℝ (d (cBasis 1)) w := by
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = 0 := by rw [hw_orth 0, hw_orth 1]; ring
  have hw0 : w = 0 := inner_self_eq_zero.mp hw_self
  simpa [w, sub_eq_zero] using hw0

private lemma contMDiff_const_tangentSection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent 1
      (fun x : V => (TotalSpace.mk' V x (v : TangentSpace 𝓘(ℝ, V) x) :
        TangentBundle 𝓘(ℝ, V) V)) := by
  intro x₀
  let s : (x : V) → TangentSpace 𝓘(ℝ, V) x := fun _ => v
  change ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 1
    (fun x : V => TotalSpace.mk' V x (s x)) x₀
  rw [contMDiffAt_section]
  have hfun : (fun x : V => (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x, s x⟩).2) = fun _ => v := by
    ext x
    simp [s, TangentBundle.trivializationAt_apply, mfld_simps]
  rw [hfun]
  exact contMDiffAt_const

private lemma contDiff_pullbackG {Φ : ℂ → S2} (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ Φ)
    (i j : Fin 2) : ContDiff ℝ 1 (fun z : ℂ => pullbackG Φ z i j) := by
  haveI : IsContMDiffRiemannianBundle (𝓡 2) 1 E2 (fun x : S2 => TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  have htm := hΦ.contMDiff_tangentMap (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hsec : ∀ k : Fin 2, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2).tangent 1
      (fun z : ℂ => (TotalSpace.mk' E2 (Φ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z (cBasis k)) :
        TangentBundle (𝓡 2) S2)) := by
    intro k
    exact htm.comp (contMDiff_const_tangentSection (cBasis k))
  have hinn : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (fun z : ℂ => pullbackG Φ z i j) :=
    (hsec i).inner_bundle (hsec j)
  exact contMDiff_iff_contDiff.mp hinn

private lemma contDiffOn_metricInChart (p₀ : S2) (a b : Fin 2) :
    ContDiffOn ℝ 1 (fun y : E2 => metricInChart p₀ y a b) (extChartAt (𝓡 2) p₀).target := by
  haveI : IsContMDiffRiemannianBundle (𝓡 2) 1 E2 (fun x : S2 => TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let e := extChartAt (𝓡 2) p₀
  have he_open : IsOpen e.target := isOpen_extChartAt_target p₀
  have hsymm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm (I := 𝓡 2) (x := p₀)
  have htm := hsymm.contMDiffOn_tangentMapWithin (m := 1) (WithTop.coe_le_coe.mpr le_top) he_open.uniqueMDiffOn
  have hsec : ∀ k : Fin 2, ContMDiffOn (𝓡 2) (𝓡 2).tangent 1
      (fun y : E2 => (TotalSpace.mk' E2 (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 k)) :
        TangentBundle (𝓡 2) S2)) e.target := by
    intro k
    have hconst : ContMDiffOn (𝓡 2) (𝓡 2).tangent 1
        (fun y : E2 => (TotalSpace.mk' E2 y (basisVec2 k : TangentSpace (𝓡 2) y) :
          TangentBundle (𝓡 2) E2)) e.target :=
      (contMDiff_const_tangentSection (basisVec2 k)).contMDiffOn
    have hcomp := htm.comp hconst (fun y hy => hy)
    refine hcomp.congr fun y hy => ?_
    simp only [Function.comp_def, tangentMapWithin, TotalSpace.mk']
    have huniq : UniqueMDiffWithinAt (𝓡 2) e.target y := he_open.uniqueMDiffOn y hy
    have hdiff : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm y := by
      have h1 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 2) (x := p₀) hy
      rw [modelWithCornersSelf_coe, Set.range_id, mdifferentiableWithinAt_univ] at h1
      exact h1
    rw [mfderivWithin_eq_mfderiv huniq hdiff]
  have hinn : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) 1 (fun y : E2 => metricInChart p₀ y a b) e.target :=
    (hsec a).inner_bundle (hsec b)
  exact contMDiffOn_iff_contDiffOn.mp hinn

private lemma tangent_e2_eq_add (y : E2) (w : E2) :
    (w : TangentSpace (𝓡 2) y) =
      w 0 • (basisVec2 0 : TangentSpace (𝓡 2) y) + w 1 • (basisVec2 1 : TangentSpace (𝓡 2) y) := by
  show w = w 0 • basisVec2 0 + w 1 • basisVec2 1
  ext k
  fin_cases k <;> simp [basisVec2, PiLp.add_apply, PiLp.smul_apply]

private lemma contDiff_pullbackH
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hC2 : IsC2Endom B) {Φ : ℂ → S2} (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ Φ)
    (i j : Fin 2) : ContDiff ℝ 1 (fun z : ℂ => pullbackH B Φ z i j) := by
  rw [contDiff_iff_contDiffAt]
  intro z₀
  let p₀ := Φ z₀
  let e := extChartAt (𝓡 2) p₀
  let ψ : ℂ → E2 := fun z => e (Φ z)
  have hU_open : IsOpen (Φ ⁻¹' e.source) := (isOpen_extChartAt_source p₀).preimage hΦ.continuous
  have hz₀_mem : z₀ ∈ Φ ⁻¹' e.source := mem_extChartAt_source p₀
  have hψ_smooth : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ (Φ ⁻¹' e.source) :=
    (contMDiffOn_extChartAt (I := 𝓡 2) (x := p₀)).comp hΦ.contMDiffOn
      (fun z hz => by rwa [← extChartAt_source (I := 𝓡 2) p₀])
  have hψ_cinf : ContDiffAt ℝ ∞ ψ z₀ :=
    (contMDiffOn_iff_contDiffOn.mp hψ_smooth).contDiffAt (hU_open.mem_nhds hz₀_mem)
  have hloc : ∀ z ∈ Φ ⁻¹' e.source,
      pullbackH B Φ z i j =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
          metricInChart p₀ (ψ z) a b * endomInChart B p₀ (ψ z) b c *
            (fderiv ℝ ψ z (cBasis i) a) * (fderiv ℝ ψ z (cBasis j) c) := by
    intro z hz
    have hy : ψ z ∈ e.target := e.map_source hz
    have hsymm_eq : e.symm (ψ z) = Φ z := e.left_inv hz
    set dInv := mfderiv (𝓡 2) (𝓡 2) e.symm (ψ z)
    set dFwd := mfderiv (𝓡 2) (𝓡 2) e (e.symm (ψ z))
    have hcomp_id : dInv.comp dFwd = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) (e.symm (ψ z))) := by
      have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p₀) hy
      rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
      exact h
    have hdiff_esymm : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm (ψ z) := by
      have h1 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 2) (x := p₀) hy
      rw [modelWithCornersSelf_coe, Set.range_id, mdifferentiableWithinAt_univ] at h1
      exact h1
    have hdiff_ψ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) ψ z :=
      (hψ_smooth.mdifferentiableOn (by simp) z hz).mdifferentiableAt (hU_open.mem_nhds hz)
    have hΦ_eq_near : Φ =ᶠ[𝓝 z] e.symm ∘ ψ := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact (e.left_inv hw).symm
    have hdΦ : ∀ u : ℂ,
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z u : E2) =
          (dInv (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ z u) : E2) := by
      intro u
      have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e.symm ∘ ψ) z :=
        hΦ_eq_near.mfderiv_eq
      have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e.symm ∘ ψ) z =
          dInv.comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ z) :=
        mfderiv_comp z hdiff_esymm hdiff_ψ
      exact congr_arg (fun L => (L u : E2)) (h1.trans h2)
    have hψ_mf : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ z = fderiv ℝ ψ z := mfderiv_eq_fderiv
    have hv_decomp : ∀ u : ℂ,
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z u : E2) =
          (((∑ a : Fin 2, (fderiv ℝ ψ z u a) • dInv (basisVec2 a)) :
            TangentSpace (𝓡 2) (e.symm (ψ z))) : E2) := by
      intro u
      rw [hdΦ u, hψ_mf]
      set w : E2 := fderiv ℝ ψ z u
      let b0 : TangentSpace (𝓡 2) (ψ z) := basisVec2 0
      let b1 : TangentSpace (𝓡 2) (ψ z) := basisVec2 1
      have hw : (w : TangentSpace (𝓡 2) (ψ z)) = w 0 • b0 + w 1 • b1 :=
        tangent_e2_eq_add (ψ z) w
      have hsum : dInv w = ∑ a : Fin 2, (w a) • dInv (basisVec2 a) := by
        rw [Fin.sum_univ_two]
        calc dInv w = dInv (w 0 • b0 + w 1 • b1) := congrArg dInv hw
          _ = w 0 • dInv b0 + w 1 • dInv b1 := by rw [map_add, map_smul, map_smul]
      exact hsum
    have hB_decomp : ∀ c : Fin 2,
        B (e.symm (ψ z)) (dInv (basisVec2 c)) =
          ∑ b : Fin 2, (endomInChart B p₀ (ψ z) b c) • dInv (basisVec2 b) := by
      intro c
      set w : E2 := dFwd (B (e.symm (ψ z)) (dInv (basisVec2 c)))
      let b0 : TangentSpace (𝓡 2) (ψ z) := basisVec2 0
      let b1 : TangentSpace (𝓡 2) (ψ z) := basisVec2 1
      have hw : (w : TangentSpace (𝓡 2) (ψ z)) = w 0 • b0 + w 1 • b1 :=
        tangent_e2_eq_add (ψ z) w
      have hback : dInv w = B (e.symm (ψ z)) (dInv (basisVec2 c)) :=
        congr_arg (fun f => f (B (e.symm (ψ z)) (dInv (basisVec2 c)))) hcomp_id
      rw [← hback, Fin.sum_univ_two]
      calc dInv w = dInv (w 0 • b0 + w 1 • b1) := congrArg dInv hw
        _ = w 0 • dInv b0 + w 1 • dInv b1 := by rw [map_add, map_smul, map_smul]
    simp only [pullbackH, Matrix.of_apply]
    have hstep1 : inner ℝ (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z (cBasis i))
        (B (Φ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z (cBasis j))) =
        inner ℝ (∑ a : Fin 2, (fderiv ℝ ψ z (cBasis i) a) • dInv (basisVec2 a))
          (B (e.symm (ψ z)) (∑ c : Fin 2, (fderiv ℝ ψ z (cBasis j) c) • dInv (basisVec2 c))) :=
      inner_B_congr_pt B hsymm_eq.symm (hv_decomp (cBasis i)) (hv_decomp (cBasis j))
    rw [hstep1]
    simp only [Fin.sum_univ_two, map_add, map_smul, hB_decomp, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, metricInChart, Matrix.of_apply, dInv, e]
    ring
  have hrhs : ContDiffAt ℝ 1
      (fun z => ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        metricInChart p₀ (ψ z) a b * endomInChart B p₀ (ψ z) b c *
          (fderiv ℝ ψ z (cBasis i) a) * (fderiv ℝ ψ z (cBasis j) c)) z₀ := by
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun c _ => ?_
    have hy₀ : ψ z₀ ∈ e.target := e.map_source hz₀_mem
    have hm_at : ContDiffAt ℝ 1 (fun y => metricInChart p₀ y a b) (ψ z₀) :=
      (contDiffOn_metricInChart p₀ a b).contDiffAt ((isOpen_extChartAt_target p₀).mem_nhds hy₀)
    have hB_at : ContDiffAt ℝ 1 (fun y => endomInChart B p₀ y b c) (ψ z₀) :=
      ((hC2 p₀ b c).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        ((isOpen_extChartAt_target p₀).mem_nhds hy₀)
    have hψ_1 : ContDiffAt ℝ 1 ψ z₀ := hψ_cinf.of_le (WithTop.coe_le_coe.mpr le_top)
    have hfderiv_1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) z₀ :=
      (hψ_cinf.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top))
    let proj_a : E2 →L[ℝ] ℝ := EuclideanSpace.proj a
    let proj_c : E2 →L[ℝ] ℝ := EuclideanSpace.proj c
    have hd_i : ContDiffAt ℝ 1 (fun z => fderiv ℝ ψ z (cBasis i) a) z₀ :=
      proj_a.contDiff.contDiffAt.comp z₀
        ((ContinuousLinearMap.apply ℝ E2 (cBasis i)).contDiff.contDiffAt.comp z₀ hfderiv_1)
    have hd_j : ContDiffAt ℝ 1 (fun z => fderiv ℝ ψ z (cBasis j) c) z₀ :=
      proj_c.contDiff.contDiffAt.comp z₀
        ((ContinuousLinearMap.apply ℝ E2 (cBasis j)).contDiff.contDiffAt.comp z₀ hfderiv_1)
    exact (((hm_at.comp z₀ hψ_1).mul (hB_at.comp z₀ hψ_1)).mul hd_i).mul hd_j
  exact hrhs.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hz₀_mem) hloc)

private lemma contDiff_complexDefect_pullback
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hC2 : IsC2Endom B) {Φ : ℂ → S2}
    (hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ Φ)
    (hinj : ∀ z : ℂ, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ z)) :
    ContDiff ℝ 1 (fun z : ℂ => complexDefect (pullbackG Φ z) (pullbackH B Φ z)) := by
  have hG : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => pullbackG Φ z i j) :=
    fun i j => contDiff_pullbackG hΦ i j
  have hH : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => pullbackH B Φ z i j) :=
    fun i j => contDiff_pullbackH hC2 hΦ i j
  have hdet_pos : ∀ z : ℂ,
      0 < pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0 :=
    fun z => (pullbackG_posDef (hinj z)).2.2
  have hd_c1 : ContDiff ℝ 1 (fun z : ℂ =>
      Real.sqrt (pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0)) :=
    (((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))).sqrt (fun z => (hdet_pos z).ne')
  have htrd_pos : ∀ z : ℂ,
      0 < pullbackG Φ z 0 0 + pullbackG Φ z 1 1 +
        2 * Real.sqrt (pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0) := by
    intro z
    obtain ⟨hsymm, h0, hdet⟩ := pullbackG_posDef (hinj z)
    have h11 : 0 < pullbackG Φ z 1 1 := by
      have : 0 ≤ pullbackG Φ z 0 1 * pullbackG Φ z 1 0 := by rw [hsymm]; exact mul_self_nonneg _
      nlinarith
    have hd : 0 < Real.sqrt (pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0) :=
      Real.sqrt_pos.mpr hdet
    linarith
  have ht_c1 : ContDiff ℝ 1 (fun z : ℂ =>
      Real.sqrt (pullbackG Φ z 0 0 + pullbackG Φ z 1 1 +
        2 * Real.sqrt (pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0))) :=
    (((hG 0 0).add (hG 1 1)).add (contDiff_const.mul hd_c1)).sqrt (fun z => (htrd_pos z).ne')
  have hs_c1 : ContDiff ℝ 1 (fun z : ℂ =>
      (Real.sqrt (pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0) *
       Real.sqrt (pullbackG Φ z 0 0 + pullbackG Φ z 1 1 +
         2 * Real.sqrt (pullbackG Φ z 0 0 * pullbackG Φ z 1 1 - pullbackG Φ z 0 1 * pullbackG Φ z 1 0)))⁻¹) :=
    (hd_c1.mul ht_c1).inv (fun z => mul_ne_zero (Real.sqrt_pos.mpr (hdet_pos z)).ne'
      (Real.sqrt_pos.mpr (htrd_pos z)).ne')
  have hS_c1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => spdInvSqrt (pullbackG Φ z) i j) := by
    intro i j
    match i, j with
    | 0, 0 =>
      simpa only [spdInvSqrt, Matrix.of_apply, Matrix.cons_val_zero] using hs_c1.mul ((hG 1 1).add hd_c1)
    | 0, 1 =>
      simpa only [spdInvSqrt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
        hs_c1.neg.mul (hG 0 1)
    | 1, 0 =>
      simpa only [spdInvSqrt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
        hs_c1.neg.mul (hG 0 1)
    | 1, 1 =>
      simpa only [spdInvSqrt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
        hs_c1.mul ((hG 0 0).add hd_c1)
  have hM_c1 : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z =>
      (spdInvSqrt (pullbackG Φ z) * pullbackH B Φ z * spdInvSqrt (pullbackG Φ z)) i j) := by
    intro i j
    have heq : (fun z => (spdInvSqrt (pullbackG Φ z) * pullbackH B Φ z * spdInvSqrt (pullbackG Φ z)) i j) =
        (fun z => ∑ k : Fin 2, ∑ l : Fin 2,
          spdInvSqrt (pullbackG Φ z) i k * pullbackH B Φ z k l * spdInvSqrt (pullbackG Φ z) l j) := by
      ext z
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [heq]
    exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
      ((hS_c1 i k).mul (hH k l)).mul (hS_c1 l j)
  unfold complexDefect
  have hre_c1 : ContDiff ℝ 1 (fun z =>
      ((spdInvSqrt (pullbackG Φ z) * pullbackH B Φ z * spdInvSqrt (pullbackG Φ z)) 0 0 -
       (spdInvSqrt (pullbackG Φ z) * pullbackH B Φ z * spdInvSqrt (pullbackG Φ z)) 1 1) / 2) :=
    ((hM_c1 0 0).sub (hM_c1 1 1)).div_const 2
  exact (Complex.ofRealCLM.contDiff.comp hre_c1).add
    ((Complex.ofRealCLM.contDiff.comp (hM_c1 0 1)).mul contDiff_const)

private lemma complexDefect_equator_transition
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hSA : IsSelfAdjointEndom B) (t : ℝ) :
    complexDefect (pullbackG phiS (Complex.exp (I * (t : ℂ))))
        (pullbackH B phiS (Complex.exp (I * (t : ℂ)))) =
      Complex.exp (4 * I * (t : ℂ)) *
        complexDefect (pullbackG phiN (Complex.exp (-(1 : ℝ) * I * (t : ℂ))))
          (pullbackH B phiN (Complex.exp (-(1 : ℝ) * I * (t : ℂ)))) := by
  set z : ℂ := Complex.exp (I * (t : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_inv : z⁻¹ = Complex.exp (-(1 : ℝ) * I * (t : ℂ)) := by
    rw [← Complex.exp_neg]
    congr 1; push_cast; ring
  have hinv_diff : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz_ne
  set α : ℂ := -(z ^ 2)⁻¹
  set c : ℝ := α.re
  set s : ℝ := α.im
  have hα_eq : α = -Complex.exp (-2 * I * (t : ℂ)) := by
    simp only [α, z, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 2; ring
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hns : Complex.normSq α = c ^ 2 + s ^ 2 := by simp [Complex.normSq_apply, c, s, sq]
    have hnorm : ‖α‖ = 1 := by
      rw [hα_eq, norm_neg]
      have : (-2 : ℂ) * I * (t : ℂ) = (((-2 * t : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hsq : Complex.normSq α = ‖α‖ ^ 2 := Complex.normSq_eq_norm_sq α
    rw [hnorm] at hsq
    linarith
  have hcs_sq : ((c : ℂ) - (s : ℂ) * I) ^ 2 = Complex.exp (4 * I * (t : ℂ)) := by
    have hconj : ((c : ℂ) - (s : ℂ) * I) = starRingEnd ℂ α := by
      apply Complex.ext <;> simp [c, s]
    rw [hconj, hα_eq, map_neg, neg_sq, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hphi_near : phiS =ᶠ[𝓝 z] phiN ∘ (fun w : ℂ => w⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
    exact phiS_eq_phiN_inv hw
  have hd_comp : ∀ u : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiS z u : E2) =
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w⁻¹) z) u) : E2) := by
    intro u
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiS z = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (phiN ∘ (fun w : ℂ => w⁻¹)) z :=
      hphi_near.mfderiv_eq
    have h2 : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (phiN ∘ (fun w : ℂ => w⁻¹)) z =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w⁻¹) z) :=
      mfderiv_comp z (contMDiff_phiN.mdifferentiable (by simp) z⁻¹)
        (hinv_diff.differentiableAt.restrictScalars ℝ).mdifferentiableAt
    exact congr_arg (fun L => (L u : E2)) (h1.trans h2)
  have hinv_fderiv : ∀ u : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w⁻¹) z u = α * u := by
    intro u
    have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w⁻¹) z = fderiv ℝ (fun w : ℂ => w⁻¹) z :=
      mfderiv_eq_fderiv
    have h1 := (hinv_diff.hasFDerivAt.restrictScalars ℝ).fderiv
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w⁻¹) z u : ℂ) =
        fderiv ℝ (fun w : ℂ => w⁻¹) z u := congr_arg (fun L => (L u : ℂ)) hmf
    have h3 : fderiv ℝ (fun w : ℂ => w⁻¹) z u = α * u := by
      rw [h1]
      exact mul_comm u α
    exact h2.trans h3
  have hbasis_map : ∀ j : Fin 2,
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiS z (cBasis j) : E2) =
        (((rotMat c s 0 j • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ (cBasis 0) +
           rotMat c s 1 j • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ (cBasis 1)) :
            TangentSpace (𝓡 2) (phiN z⁻¹)) : E2) := by
    intro j
    rw [hd_comp (cBasis j), hinv_fderiv]
    let u0 : TangentSpace 𝓘(ℝ, ℂ) z⁻¹ := cBasis 0
    let u1 : TangentSpace 𝓘(ℝ, ℂ) z⁻¹ := cBasis 1
    match j with
    | 0 =>
      have hα0 : (α * cBasis 0 : TangentSpace 𝓘(ℝ, ℂ) z⁻¹) = c • u0 + s • u1 := by
        show α * cBasis 0 = c • cBasis 0 + s • cBasis 1
        simp only [cBasis, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_one,
          Complex.real_smul, c, s]
        exact (Complex.re_add_im α).symm
      have hm : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ (α * cBasis 0) =
          rotMat c s 0 0 • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ u0 +
          rotMat c s 1 0 • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ u1 := by
        rw [hα0, map_add, map_smul, map_smul]
        simp [rotMat]
      exact hm
    | 1 =>
      have hα1 : (α * cBasis 1 : TangentSpace 𝓘(ℝ, ℂ) z⁻¹) = (-s) • u0 + c • u1 := by
        show α * cBasis 1 = (-s) • cBasis 0 + c • cBasis 1
        apply Complex.ext <;> simp [cBasis, c, s]
      have hm : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ (α * cBasis 1) =
          rotMat c s 0 1 • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ u0 +
          rotMat c s 1 1 • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) phiN z⁻¹ u1 := by
        rw [hα1, map_add, map_smul, map_smul]
        simp [rotMat]
      exact hm
  have hp : phiS z = phiN z⁻¹ := phiS_eq_phiN_inv hz_ne
  have hG_eq : pullbackG phiS z = (rotMat c s).transpose * pullbackG phiN z⁻¹ * rotMat c s := by
    ext i j
    simp only [pullbackG, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [inner_congr_pt hp (hbasis_map i) (hbasis_map j)]
    simp only [Fin.sum_univ_two, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hH_eq : pullbackH B phiS z = (rotMat c s).transpose * pullbackH B phiN z⁻¹ * rotMat c s := by
    ext i j
    simp only [pullbackH, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [inner_B_congr_pt B hp (hbasis_map i) (hbasis_map j)]
    simp only [Fin.sum_univ_two, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [← hz_inv, hG_eq, hH_eq,
    complexDefect_rot_conj _ _ c s hcs (pullbackG_posDef (mfderiv_phiN_inj z⁻¹)).1
      (pullbackH_symm hSA phiN z⁻¹), hcs_sq]

end PullbackFields

theorem h3_solution : OMA.R_mo_283568_R1.H3 := by
  intro _ _ B hC2 hSA
  by_contra hno
  have hnot_mem : ∀ p : S2, p ∉ umbilicSet B := fun p hp => hno ⟨p, hp⟩
  let fS : ℂ → ℂ := fun z => complexDefect (pullbackG phiS z) (pullbackH B phiS z)
  let fN : ℂ → ℂ := fun w => complexDefect (pullbackG phiN w) (pullbackH B phiN w)
  have hfS_c1 : ContDiff ℝ 1 fS := contDiff_complexDefect_pullback hC2 contMDiff_phiS mfderiv_phiS_inj
  have hfN_c1 : ContDiff ℝ 1 fN := contDiff_complexDefect_pullback hC2 contMDiff_phiN mfderiv_phiN_inj
  have hfS_ne : ∀ z : ℂ, fS z ≠ 0 := by
    intro z
    obtain ⟨h1, h2, h3⟩ := pullbackG_posDef (mfderiv_phiS_inj z)
    exact complexDefect_ne_zero_of_not_scalar _ _ h1 h2 h3 (pullbackH_symm hSA phiS z)
      (pullbackH_ne_smul_pullbackG (mfderiv_phiS_inj z) (hnot_mem (phiS z)))
  have hfN_ne : ∀ w : ℂ, fN w ≠ 0 := by
    intro w
    obtain ⟨h1, h2, h3⟩ := pullbackG_posDef (mfderiv_phiN_inj w)
    exact complexDefect_ne_zero_of_not_scalar _ _ h1 h2 h3 (pullbackH_symm hSA phiN w)
      (pullbackH_ne_smul_pullbackG (mfderiv_phiN_inj w) (hnot_mem (phiN w)))
  have hWS : windInt (fun t : ℝ => fS (Complex.exp (I * (t : ℂ)))) = 0 := by
    simpa using windInt_circle_eq_zero hfS_c1 hfS_ne 1 ⟨1, by norm_num⟩
  have hWN : windInt (fun t : ℝ => fN (Complex.exp (-(1 : ℝ) * I * (t : ℂ)))) = 0 := by
    simpa using windInt_circle_eq_zero hfN_c1 hfN_ne (-1) ⟨-1, by norm_num⟩
  have htrans : (fun t : ℝ => fS (Complex.exp (I * (t : ℂ)))) =
      (fun t : ℝ => Complex.exp (4 * I * (t : ℂ)) *
        fN (Complex.exp (-(1 : ℝ) * I * (t : ℂ)))) := by
    ext t
    exact complexDefect_equator_transition hSA t
  have h1_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun u : ℝ => Complex.exp (4 * I * (u : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => 4 * I * (u : ℂ)) (4 * I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (4 * I)
    exact h1.cexp.differentiableAt
  have h1_cont : Continuous (deriv (fun u : ℝ => Complex.exp (4 * I * (u : ℂ)))) := by
    have heq : deriv (fun u : ℝ => Complex.exp (4 * I * (u : ℂ))) =
        fun t : ℝ => Complex.exp (4 * I * (t : ℂ)) * (4 * I) := by
      ext t
      have h1 : HasDerivAt (fun u : ℝ => 4 * I * (u : ℂ)) (4 * I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (4 * I)
      exact h1.cexp.deriv
    rw [heq]
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
  have h2_c1 : ContDiff ℝ 1 (fun u : ℝ => fN (Complex.exp (-(1 : ℝ) * I * (u : ℂ)))) :=
    hfN_c1.comp (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have h2_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun u : ℝ => fN (Complex.exp (-(1 : ℝ) * I * (u : ℂ)))) t :=
    fun t => h2_c1.differentiable one_ne_zero t
  have h2_cont : Continuous (deriv (fun u : ℝ => fN (Complex.exp (-(1 : ℝ) * I * (u : ℂ))))) :=
    h2_c1.continuous_deriv_one
  have hcalc : (0 : ℂ) = 8 * (Real.pi : ℂ) * I := by
    calc (0 : ℂ) = windInt (fun t : ℝ => fS (Complex.exp (I * (t : ℂ)))) := hWS.symm
      _ = windInt (fun t : ℝ => Complex.exp (4 * I * (t : ℂ)) *
            fN (Complex.exp (-(1 : ℝ) * I * (t : ℂ)))) := by rw [htrans]
      _ = windInt (fun t : ℝ => Complex.exp (4 * I * (t : ℂ))) +
            windInt (fun t : ℝ => fN (Complex.exp (-(1 : ℝ) * I * (t : ℂ)))) :=
          windInt_mul h1_diff h1_cont (fun _ => Complex.exp_ne_zero _)
            h2_diff h2_cont (fun _ => hfN_ne _)
      _ = 8 * (Real.pi : ℂ) * I + 0 := by rw [windInt_exp_four, hWN]
      _ = 8 * (Real.pi : ℂ) * I := add_zero _
  have hne : (8 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact hne hcalc.symm

end OMA.P_mo_283568_R1_H3

theorem OMA.solution : OMA.R_mo_283568_R1.H3 := OMA.P_mo_283568_R1_H3.h3_solution
