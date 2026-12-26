import OMAStatements.S_mo_20835
import Mathlib
-- ID: mo-20835
-- UTC: 2026-12-25T08:04:12.678Z
-- SHA: b00fed7bc98ae7fb4f5f964524c1b400d64e9ca2
-- Model: GPT-6
open OMA.S_mo_20835
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_20835.main := by
  have rot (x : ℝ) (hc : Real.cos x = 1) : rotMat x = 1 := by
    have hs : Real.sin x = 0 := by nlinarith [Real.sin_sq_add_cos_sq x]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMat, hc, hs]
  refine ⟨?_,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro A f γ a b h hd hi
    have e : holAngle A γ a b = 0 := by
      unfold holAngle
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,h,sub_self]
    exact ⟨e,rot _ (by rw [e,Real.cos_zero])⟩
  · rintro ⟨x,y⟩
    have d : 0 < x^2+y^2+1 := by positivity
    have e : 1 - (x^2+y^2-1)/(x^2+y^2+1) = 2/(x^2+y^2+1) := by
      field_simp
      ring
    refine ⟨?_,?_,?_⟩
    · simp only [unitSphere,Set.mem_setOf_eq,stereoInv]
      field_simp
      ring
    · intro h
      have z : (x^2+y^2-1)/(x^2+y^2+1) = 1 := congrArg (fun p => p.2.2) h
      field_simp at z
      linarith
    · simp only [stereo,stereoInv,e,Prod.mk.injEq]
      constructor <;> field_simp
  · rintro ⟨x,y,z⟩ h hn
    change x^2+y^2+z^2 = 1 at h
    have d : 1-z ≠ 0 := by
      intro he
      apply hn
      have hz : z = 1 := by linarith
      subst z
      simp only [northPole,Prod.mk.injEq]
      exact ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg x],trivial⟩
    have e : (x/(1-z))^2+(y/(1-z))^2+1 = 2/(1-z) := by
      field_simp
      nlinarith
    have e' : (x/(1-z))^2+(y/(1-z))^2-1 = 2*z/(1-z) := by
      field_simp
      nlinarith
    simp only [stereoInv,stereo,e,e',Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> field_simp
  · intro γ a b
    simp [holonomy,holAngle,rot 0 Real.cos_zero]
  · intro pts q h
    suffices ∃ d : ℝ, HasDerivAt (fun x => (multiVortexConn pts (x,q.2)).2) d q.1 ∧
        HasDerivAt (fun y => (multiVortexConn pts (q.1,y)).1) d q.2 by
      obtain ⟨d,hx,hy⟩ := this
      exact sub_eq_zero.mpr (hx.deriv.trans hy.deriv.symm)
    induction pts with
    | nil => exact ⟨0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
    | cons pc ps ih =>
      obtain ⟨p,c⟩ := pc
      obtain ⟨d,dx,dy⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have ne : (q.1-p.1)^2+(q.2-p.2)^2 ≠ 0 := by
        intro he
        apply h (p,c) (by simp)
        exact Prod.ext (by nlinarith [sq_nonneg (q.2-p.2)]) (by nlinarith [sq_nonneg (q.1-p.1)])
      have u := (hasDerivAt_id' q.1).sub_const p.1
      have v := (hasDerivAt_id' q.2).sub_const p.2
      have hx := (u.const_mul c).div ((u.pow 2).add_const ((q.2-p.2)^2)) ne
      have hy := (v.const_mul (-c)).div ((v.pow 2).const_add ((q.1-p.1)^2)) ne
      refine ⟨_,hx.add dx,?_⟩
      convert hy.add dy using 1
      all_goals first | rfl | (simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply] <;> ring)
  · intro p c r hr
    have angle : holAngle (vortexConn p c) (circleLoop p r) 0 (2 * Real.pi) = 2 * Real.pi * c := by
      unfold holAngle
      calc
        _ = ∫ _t in (0:ℝ)..(2 * Real.pi), c := by
          apply intervalIntegral.integral_congr
          intro t _
          have x := ((Real.hasDerivAt_cos t).const_mul r).const_add p.1
          have y := ((Real.hasDerivAt_sin t).const_mul r).const_add p.2
          have e : (r * Real.cos t)^2 + (r * Real.sin t)^2 = r^2 := by
            linear_combination r^2 * Real.sin_sq_add_cos_sq t
          simp only [circleLoop,vortexConn,x.deriv,y.deriv,add_sub_cancel_left,e]
          field_simp
          ring_nf
          <;> nlinarith [congrArg (fun a => c*a) (Real.sin_sq_add_cos_sq t)]
        _ = _ := by simp
    refine ⟨angle,?_⟩
    rw [holonomy,angle]
    constructor
    · intro h
      have hc : Real.cos (2 * Real.pi * c) = 1 := by
        simpa [rotMat] using congrArg (fun M => M 0 0) h
      obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hc
      exact ⟨k,mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (hk.symm.trans (mul_comm _ _))⟩
    · rintro ⟨k,rfl⟩
      exact rot _ ((Real.cos_eq_one_iff _).mpr ⟨k,mul_comm _ _⟩)
  · intro G _ r
    have bij : Function.Bijective (fun (ρ : FreeGroup (Fin r) →* G) (i : Fin r) => ρ (FreeGroup.of i)) :=
      (FreeGroup.lift (α := Fin r) (β := G)).symm.bijective
    refine ⟨bij,fun ρ => ⟨fun h i => h _,fun h w => ?_⟩⟩
    have e : ρ = 1 := bij.1 (funext h)
    rw [e]
    rfl
