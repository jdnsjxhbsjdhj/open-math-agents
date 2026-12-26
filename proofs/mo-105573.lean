import OMAStatements.S_mo_105573
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_mo_105573 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_105573.main := by
  have d (l t : ℝ) : HasDerivAt (einsteinScale l) (-2 * l) t :=
    (((hasDerivAt_id t).const_mul (2 * l)).const_sub 1).congr_deriv (by ring)
  have z (l : ℝ) (_ : 0 < l) : einsteinScale l (1 / (2 * l)) = 0 := by
    rw [einsteinScale]; field_simp; ring
  refine ⟨?_, fun l v hl hv => ?_, by simp [einsteinScale, einsteinVol, einsteinScal],
    fun l v hl hv => ?_, fun l t => ⟨(d l t).prodMk (hasDerivAt_const t 1), z l⟩⟩
  · intro l v t hp
    refine ⟨d l t, (((d l t).rpow_const (.inl hp.ne')).mul_const v).congr_deriv ?_,
      ((hasDerivAt_const t _).div (d l t) hp.ne').congr_deriv ?_⟩ <;>
    simp only [einsteinScal, einsteinVol, Real.rpow_sub_one hp.ne'] <;> ring
  · have hp : ∀ t < 1 / (2 * l), 0 < einsteinScale l t := fun t ht =>
      sub_pos.2 ((lt_div_iff₀' (by positivity)).1 ht)
    have hs : Tendsto (einsteinScale l) (𝓝[<] (1 / (2 * l))) (𝓝 0) :=
      z l hl ▸ (d l _).continuousAt.continuousWithinAt
    exact ⟨fun t _ => hp t, zero_mul v ▸ (hs.rpow_const_nhds_zero (by norm_num)).mul_const v,
      (tendsto_nhdsWithin_iff.2 ⟨hs, eventually_nhdsWithin_of_forall hp⟩).inv_tendsto_nhdsGT_zero.const_mul_atTop
        (by positivity)⟩
  · have hs : Tendsto (einsteinScale l) atTop atTop := tendsto_atTop_mono
      (fun t => by dsimp [einsteinScale]; linarith) (tendsto_id.const_mul_atTop (by linarith : 0 < -2 * l))
    exact ⟨fun t ht => by unfold einsteinScale; nlinarith,
      ((tendsto_rpow_atTop (by norm_num)).comp hs).atTop_mul_const hv, hs.const_div_atTop _⟩
