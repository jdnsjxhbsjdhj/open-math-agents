import OMAStatements.S_mo_260400

-- Credit: @Aryan-Poonacha, original counterexample and Lean proof in #85345.
-- Source: https://mathoverflow.net/questions/260400

open scoped InnerProductSpace
open Filter Topology OMA.S_mo_260400

noncomputable section
namespace RowCounterexample

open InnerProductSpace ContinuousLinearMap

abbrev H := lp (fun _ : ℕ => ℂ) 2
abbrev Op := H →L[ℂ] H

def e (n : ℕ) : H := lp.single 2 n (1 : ℂ)

theorem l2_inner_star (y w : H) : ⟪y, star w⟫_ℂ = ⟪w, star y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  simp only [lp.star_apply, RCLike.inner_apply]
  simp [mul_comm]

-- Put the zeroth row of T into the zeroth column. The two conjugations
-- (adjoint and coordinatewise star) make this map complex linear.
def rowMap : Op →ₗ[ℂ] Op where
  toFun T := (innerSL ℂ (e 0)).smulRight (star (adjoint T (e 0)))
  map_add' S T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [map_add, star_add, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_add]
  map_smul' c T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [map_smulₛₗ, star_smul, ContinuousLinearMap.smulRight_apply,
      smul_apply, RingHom.id_apply]
    rw [smul_comm]
    simp

theorem rowMap_apply (T : Op) (x : H) :
    rowMap T x = ⟪e 0, x⟫_ℂ • star (adjoint T (e 0)) := rfl

-- Every output coefficient is a fixed scalar times a single input coefficient.
theorem rowMap_wot : @Continuous Op Op (wot H) (wot H) rowMap := by
  let F (T : Op) (p : H × H) := ⟪p.1, T p.2⟫_ℂ
  let : TopologicalSpace Op := TopologicalSpace.induced F Pi.topologicalSpace
  have hF : Continuous F := continuous_induced_dom
  unfold wot
  refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
  change Continuous (fun T : Op => ⟪p.1, rowMap T p.2⟫_ℂ)
  have coeff : (fun T : Op => ⟪p.1, rowMap T p.2⟫_ℂ) =
      fun T : Op => ⟪e 0, p.2⟫_ℂ * F T (e 0, star p.1) := by
    funext T
    rw [rowMap_apply, inner_smul_right, l2_inner_star, adjoint_inner_left]
  rw [coeff]
  exact continuous_const.mul ((continuous_apply (e 0, star p.1)).comp hF)

theorem sot_limit (u : ℕ → Op) (a : Op) :
    Tendsto u atTop (@nhds Op (sot H) a) ↔
      ∀ x : H, Tendsto (fun n => u n x) atTop (𝓝 (a x)) := by
  unfold sot
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

theorem rowMap_not_sot : ¬ @Continuous Op Op (sot H) (sot H) rowMap := by
  intro hc
  -- T n extracts coordinate n. Each square-summable vector has vanishing coordinates.
  let T (n : ℕ) : Op := rankOne ℂ (e 0) (e n)
  have hT : Tendsto T atTop (@nhds Op (sot H) 0) := by
    apply (sot_limit T 0).2
    intro x
    have hx : Tendsto (fun n : ℕ => x n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hs := ((lp.memℓp x).summable (by norm_num)).tendsto_atTop_zero.sqrt
      rw [Real.sqrt_zero] at hs
      refine hs.congr fun n => ?_
      simp [Real.sqrt_sq (norm_nonneg _)]
    simpa [T, e, lp.inner_single_left] using hx.smul_const (e 0)
  -- The images cannot converge strongly to zero since their values at e 0 have norm one.
  have h := (@Continuous.tendsto Op Op (sot H) (sot H) rowMap hc 0).comp hT
  have hn := ((sot_limit (rowMap ∘ T) (rowMap 0)).mp h (e 0)).norm
  have unit (n : ℕ) : ‖rowMap (T n) (e 0)‖ = 1 := by
    have he : ⟪e 0, e 0⟫_ℂ = 1 := by
      unfold e
      rw [lp.inner_single_left, lp.single_apply]
      simp
    rw [rowMap_apply, he, one_smul, norm_star]
    unfold T
    rw [adjoint_rankOne, rankOne_apply, he, one_smul]
    unfold e
    rw [lp.norm_single (by norm_num), norm_one]
  simp only [Function.comp_apply, unit, map_zero] at hn
  have := tendsto_nhds_unique hn tendsto_const_nhds
  simp at this

end RowCounterexample

open RowCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_260400.main := by
  intro h
  exact rowMap_not_sot (h H rowMap rowMap_wot)
