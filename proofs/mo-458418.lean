import OMAStatements.S_mo_458418

open OMA.S_mo_458418
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_458418.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X T t
    have harg (u : ℝ) : HasDerivAt (fun v : ℝ => T - v) (-1) u := by
      simpa only [Pi.sub_def, id_eq, sub_zero, zero_sub] using
        (hasDerivAt_const u T).sub (hasDerivAt_id u)
    have rev (f : ℝ → ℝ) (u : ℝ) (hf : DifferentiableAt ℝ f (T - u)) :
        deriv (fun v => f (T - v)) u = -deriv f (T - u) := by
      simpa [Function.comp_def] using (hf.hasDerivAt.comp u (harg u)).deriv
    refine ⟨by simp, rev X t, ?_⟩
    intro hX hX'
    have hev : deriv (fun v => X (T - v)) =ᶠ[nhds t]
        (fun u => -deriv X (T - u)) :=
      ((harg t).continuousAt.tendsto.eventually hX).mono (fun u hu => rev X u hu)
    calc
      deriv (deriv (fun v => X (T - v))) t =
          deriv (fun u => -deriv X (T - u)) t := hev.deriv_eq
      _ = deriv (deriv X) (T - t) := by
        simpa [Function.comp_def] using ((hX'.hasDerivAt.comp t (harg t)).neg).deriv
  · intro s x hs
    have hc : 0 < (Real.sqrt (2 * Real.pi) * s)⁻¹ :=
      inv_pos.mpr (mul_pos (Real.sqrt_pos.2 (by positivity)) hs)
    have hp : 0 < gaussPdf s x := mul_pos hc (Real.exp_pos _)
    have he : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * s ^ 2)) (-x / s ^ 2) x := by
      have h := (((hasDerivAt_id x).pow 2).neg.div_const (2 * s ^ 2))
      change HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * s ^ 2))
        (-(2 * x ^ 1 * 1) / (2 * s ^ 2)) x at h
      have hslope : -(2 * x ^ 1 * 1) / (2 * s ^ 2) = -x / s ^ 2 := by
        field_simp [hs.ne']
        <;> ring
      rwa [hslope] at h
    have hd : HasDerivAt (gaussPdf s) ((-x / s ^ 2) * gaussPdf s x) x := by
      let c : ℝ := (Real.sqrt (2 * Real.pi) * s)⁻¹
      let e : ℝ := Real.exp (-(x ^ 2) / (2 * s ^ 2))
      have h := he.exp.const_mul c
      change HasDerivAt (gaussPdf s) (c * (e * (-x / s ^ 2))) x at h
      change HasDerivAt (gaussPdf s) ((-x / s ^ 2) * (c * e)) x
      rw [mul_comm (-x / s ^ 2), mul_assoc]
      exact h
    refine ⟨hp, ?_, hd⟩
    convert hd.log hp.ne' using 1
    field_simp [hp.ne']
  · intro θ D x hθ hD
    dsimp
    rw [Real.sq_sqrt (div_nonneg hD.le hθ.le)]
    have hscore : D * (-x / (D / θ)) = -θ * x := by
      field_simp [hD.ne', hθ.ne']
      <;> ring
    constructor
    · rw [← mul_assoc, hscore, sub_self]
    · rw [show 2 * D * (-x / (D / θ)) = 2 * (D * (-x / (D / θ))) by ring, hscore]
      ring
  · intro V H _ _ _ _ ι C _ hι v h
    calc
      |inner ℝ (ι v) h| ≤ ‖ι v‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ (C * ‖v‖) * ‖h‖ := mul_le_mul_of_nonneg_right (hι v) (norm_nonneg _)
      _ = C * ‖h‖ * ‖v‖ := by ring
