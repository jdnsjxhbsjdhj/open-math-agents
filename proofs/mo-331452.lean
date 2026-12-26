import OMAStatements.S_mo_331452

open ContinuousLinearMap OMA.S_mo_331452

theorem OMA.solution : type_of% @OMA.S_mo_331452.main := by
  intro E V _ _ _ _
  have cov : ∀ (L Li : E → V →L[ℝ] V) (ω : E → E → V →L[ℝ] V) (A : E → E → V) (a y : E → V)
      (x u : E), DifferentiableAt ℝ L x → DifferentiableAt ℝ a x → DifferentiableAt ℝ y x →
      (∀ w, Li x (L x w) = w) →
      D (ω' L Li ω) (A' L Li ω A a) (fun z => L z (y z) + a z) x u = L x (D ω A y x u) := by
    intro L Li ω A a y x u hL ha hy hinv
    have h1 : HasFDerivAt (fun z => L z (y z) + a z)
        ((L x).comp (fderiv ℝ y x) + (fderiv ℝ L x).flip (y x) + fderiv ℝ a x) x :=
      (hL.hasFDerivAt.clm_apply hy.hasFDerivAt).add ha.hasFDerivAt
    unfold D A'
    rw [h1.fderiv]
    simp only [ω', add_apply, sub_apply, comp_apply, flip_apply, map_add, hinv]
    abel
  refine ⟨cov, ?_, ?_⟩
  · intro L Li ω A y x u hL hy hinv
    have ha : DifferentiableAt ℝ (fun z => -(L z (y z))) x := (hL.clm_apply hy).neg
    have h := cov L Li ω A (fun z => -(L z (y z))) y x u hL ha hy hinv
    have h0 : (fun z => L z (y z) + -(L z (y z))) = fun _ => (0 : V) := by
      funext z; simp
    rw [h0] at h
    simpa [D] using h
  · intro ω A y x u v hy hω hA e
    have hy1 : Differentiable ℝ y := hy.differentiable (by norm_num)
    have hdy : DifferentiableAt ℝ (fderiv ℝ y) x :=
      ((hy.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    have hsym : IsSymmSndFDerivAt ℝ y x :=
      hy.contDiffAt.isSymmSndFDerivAt (by simp)
    have hωv : ∀ w, DifferentiableAt ℝ (fun z => ω z w) x := fun w =>
      (hω x).clm_apply (differentiableAt_const w)
    have hAv : ∀ w, DifferentiableAt ℝ (fun z => A z w) x := fun w =>
      (hA x).clm_apply (differentiableAt_const w)
    have key : ∀ w t : E, fderiv ℝ (fun z => e z w) x t =
        fderiv ℝ (fderiv ℝ y) x t w + (ω x w (fderiv ℝ y x t)
          + fderiv ℝ (fun z => ω z w) x t (y x)) + fderiv ℝ (fun z => A z w) x t := by
      intro w t
      have h1 : HasFDerivAt (fun z => fderiv ℝ y z w)
          ((apply ℝ V w).comp (fderiv ℝ (fderiv ℝ y) x)) x :=
        (apply ℝ V w).hasFDerivAt.comp x hdy.hasFDerivAt
      have h2 := (hωv w).hasFDerivAt.clm_apply (hy1 x).hasFDerivAt
      have h3 := (h1.add h2).add (hAv w).hasFDerivAt
      have h4 : HasFDerivAt (fun z => e z w) _ x := h3
      rw [h4.fderiv]
      simp [add_apply, comp_apply, flip_apply]
    rw [key v u, key u v, hsym.eq u v]
    simp only [e, D, add_apply, sub_apply, comp_apply, map_add]
    abel
