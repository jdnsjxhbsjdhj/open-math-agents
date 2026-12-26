import OMAStatements.S_mo_141959

open Complex

open OMA.S_mo_141959

theorem hess_nonneg {n : ℕ} (u : (Fin n → ℂ) → ℝ) (hu : ContDiff ℝ 2 u)
    (hc : ConvexOn ℝ Set.univ u) (p v : Fin n → ℂ) :
    0 ≤ fderiv ℝ (fderiv ℝ u) p v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  let g : ℝ → ℝ := fun t => u (p + t • v)
  have hg : ∀ t, HasDerivAt g (fderiv ℝ u (p + t • v) v) t := fun t =>
    (hu1 _).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hg' : deriv g = fun t => fderiv ℝ u (p + t • v) v := funext fun t => (hg t).deriv
  have hconv : ConvexOn ℝ Set.univ g := by
    have h := hc.comp_affineMap (AffineMap.lineMap p (p + v) : ℝ →ᵃ[ℝ] (Fin n → ℂ))
    have e : u ∘ (AffineMap.lineMap p (p + v) : ℝ →ᵃ[ℝ] (Fin n → ℂ)) = g := by
      funext t
      simp [g, AffineMap.lineMap_apply_module', add_comm]
    rw [e] at h
    simpa using h
  have hmono : Monotone (deriv g) := by
    have := hconv.monotoneOn_deriv (fun t _ => (hg t).differentiableAt)
    exact monotoneOn_univ.mp this
  have h2 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) p v v) 0 := by
    rw [hg']
    have h3 := (hu2 (p + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hline 0)
    have h4 := h3.clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa using h4
  have := hmono.deriv_nonneg (x := 0)
  rwa [h2.deriv] at this

theorem OMA.solution : type_of% @OMA.S_mo_141959.main := by
  constructor
  · intro n u hu hc p v
    exact add_nonneg (hess_nonneg u hu hc p v) (hess_nonneg u hu hc p _)
  · let e : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj 0
    let a : (Fin 1 → ℂ) →L[ℝ] ℝ := reCLM.comp e
    let b : (Fin 1 → ℂ) →L[ℝ] ℝ := imCLM.comp e
    let u : (Fin 1 → ℂ) → ℝ := fun z => 3 * (b z * b z) - a z * a z
    have hu : ContDiff ℝ 2 u :=
      (contDiff_const.mul (b.contDiff.mul b.contDiff)).sub (a.contDiff.mul a.contDiff)
    let B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] ℝ :=
      (6 : ℝ) • b.smulRight b - (2 : ℝ) • a.smulRight a
    have h1 : fderiv ℝ u = fun z => B z := by
      funext z
      have hb := (b.hasFDerivAt (x := z)).mul (b.hasFDerivAt (x := z))
      have ha := (a.hasFDerivAt (x := z)).mul (a.hasFDerivAt (x := z))
      have := (hb.const_mul 3).sub ha
      refine (this.fderiv).trans ?_
      ext w
      simp [B, smul_eq_mul]
      ring
    have h2 : ∀ p, fderiv ℝ (fderiv ℝ u) p = B := by
      intro p
      rw [h1]
      exact B.fderiv
    refine ⟨u, hu, ?_, ?_⟩
    · intro p v hv
      have hv0 : v 0 ≠ 0 := by
        intro h
        apply hv
        funext i
        rw [Fin.fin_one_eq_zero i, h]
        rfl
      have hpos : 0 < (v 0).re * (v 0).re + (v 0).im * (v 0).im := by
        have := normSq_pos.mpr hv0
        rwa [normSq_apply] at this
      have : levi u p v = 4 * ((v 0).re * (v 0).re + (v 0).im * (v 0).im) := by
        simp [levi, h2, B, a, b, e, smul_eq_mul]
        ring
      rw [this]
      linarith
    · intro hc
      have := hc.2 (Set.mem_univ (fun _ => (1:ℂ))) (Set.mem_univ (fun _ => (-1:ℂ)))
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      simp [u, a, b, e] at this
      linarith
