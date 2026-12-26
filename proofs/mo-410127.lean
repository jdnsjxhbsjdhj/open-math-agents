import OMAStatements.S_mo_410127
import Mathlib.Tactic.FieldSimp

open Filter Topology Set OMA.S_mo_410127

theorem OMA.solution : type_of% @OMA.S_mo_410127.main := by
  intro E _ D U x z G g H hU hg hgx hp he hy
  let l := 𝓝[D ×ˢ D] (x,z)
  have fx : Tendsto Prod.fst l (𝓝 x) := by
    unfold l
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst.mono_right nhdsWithin_le_nhds
  have fy : Tendsto Prod.snd l (𝓝[D] z) := by
    unfold l
    rw [nhdsWithin_prod_eq]
    exact tendsto_snd
  let d := fun p : E × E =>
    Real.log (G p.1 p.2 / g p.1) - Real.log (G x p.2 / g x)
  have hd : Tendsto d l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [fx.eventually (Metric.equicontinuousAt_iff_right.mp he ε hε),
      fy.eventually hy] with p hu hcol
    have h := hu ⟨fun u => G u p.2, hcol⟩
    rw [dist_comm, Real.dist_eq] at h
    simpa only [Real.dist_eq, d, sub_zero] using h
  have hpos : ∀ᶠ p : E × E in l, 0 < G x p.2 ∧ 0 < G p.1 p.2 ∧ 0 < g p.1 := by
    filter_upwards [fy.eventually hy, fx.eventually (show ∀ᶠ u in 𝓝 x, u ∈ U from hU),
      (hg.tendsto.comp fx).eventually (lt_mem_nhds hgx)] with p hcol hu hgp
    exact ⟨hp _ hcol _ (mem_of_mem_nhds hU), hp _ hcol _ hu, hgp⟩
  have ratio : Tendsto (fun p : E × E => G p.1 p.2 / G x p.2) l (𝓝 1) := by
    have bound := hd.rexp.mul ((hg.tendsto.comp fx).div_const (g x))
    rw [Real.exp_zero, div_self hgx.ne', one_mul] at bound
    apply bound.congr'
    filter_upwards [hpos] with p h
    change Real.exp (d p) * (g p.1 / g x) = _
    unfold d
    rw [Real.exp_sub, Real.exp_log (div_pos h.2.1 h.2.2),
      Real.exp_log (div_pos h.1 hgx)]
    have hx := h.1.ne'
    have hgp := h.2.2.ne'
    have hg0 := hgx.ne'
    field_simp
  refine ⟨ratio, ?_⟩
  intro w L hw
  have lim := ratio.mul (hw.comp fy)
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [hpos] with p h
  change G p.1 p.2 / G x p.2 * (G x p.2 * w p.2) = _
  rw [← mul_assoc, div_mul_cancel₀ _ h.1.ne']
