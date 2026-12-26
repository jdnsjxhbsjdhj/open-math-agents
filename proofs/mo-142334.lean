import OMAStatements.S_mo_142334
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

open OMA.S_mo_142334

theorem OMA.solution : type_of% @OMA.S_mo_142334.main := by
  let g : AnnulusForm :=
    { normal := fun _ => 1
      mixed := fun _ => 1
      tangent := fun _ => 2
      normal_smooth := contDiff_const
      mixed_smooth := contDiff_const
      tangent_smooth := contDiff_const
      normal_periodic := fun _ _ => rfl
      mixed_periodic := fun _ _ => rfl
      tangent_periodic := fun _ _ => rfl }
  refine ⟨g, ?_, ?_, ?_⟩
  · intro r hr t v hv
    rcases v with ⟨a, b⟩
    change 0 < 1 * a ^ 2 + 2 * 1 * a * b + 2 * b ^ 2
    have heq : 1 * a ^ 2 + 2 * 1 * a * b + 2 * b ^ 2 = (a + b) ^ 2 + b ^ 2 := by ring
    rw [heq]
    by_cases hb : b = 0
    · subst b
      have ha : a ≠ 0 := by
        intro ha
        subst a
        exact hv rfl
      simpa using sq_pos_of_ne_zero ha
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  · intro r hr
    refine ⟨fun _ => rfl, ?_⟩
    intro U V hUs hUp hVs hVp hU hV t
    have hU' : (fun s => (U s).1) = fun s => -(U s).2 := by
      funext s
      have hh := hU s
      change 1 * (U s).1 + 1 * (U s).2 = 0 at hh
      linarith
    have hV' : (fun s => (V s).1) = fun s => -(V s).2 := by
      funext s
      have hh := hV s
      change 1 * (V s).1 + 1 * (V s).2 = 0 at hh
      linarith
    change 1 * (boundaryBracket U V t).1 + 1 * (boundaryBracket U V t).2 = 0
    simp only [boundaryBracket, hU', hV', deriv.fun_neg]
    ring
  · rintro ⟨u, hus, hup, hu, h, he⟩
    have hr : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hF (t : ℝ) : fderiv ℝ (fun p => Real.log (u p)) (0, t) (0, 1) = 1 := by
      have hp := he 0 hr t (1, 1)
      have hm := he 0 hr t (-1, 1)
      simp [AnnulusForm.eval, anchor, g] at hp hm
      nlinarith only [hp, hm]
    have hD (t : ℝ) : HasDerivAt (fun s => Real.log (u (0, s))) 1 t := by
      have hd : DifferentiableAt ℝ (fun p => Real.log (u p)) (0, t) :=
        (hus.differentiable (by simp) (0, t)).log (ne_of_gt (hu 0 hr t))
      have hs : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (0, 1) t :=
        (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t)
      simpa only [Function.comp_def, hF t] using hd.hasFDerivAt.comp_hasDerivAt t hs
    have hsub (t : ℝ) : HasDerivAt (fun s => Real.log (u (0, s)) - s) 0 t := by
      simpa only [sub_self] using (hD t).fun_sub (hasDerivAt_id' t)
    have heq := is_const_of_deriv_eq_zero (fun t => (hsub t).differentiableAt)
      (fun t => (hsub t).deriv) 0 1
    have hp : Real.log (u (0, 1)) = Real.log (u (0, 0)) := by
      simpa only [zero_add] using congrArg Real.log (hup 0 0)
    linarith
