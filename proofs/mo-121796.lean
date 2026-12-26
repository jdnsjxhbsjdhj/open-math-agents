import OMAStatements.S_mo_121796

open Set Filter Topology Metric

theorem OMA.solution : type_of% @OMA.S_mo_121796.main := by
  intro E G V _ _ _ _ _ _ _ _ _ ρ σ D hD ha hp
  refine MonoidHom.ext fun g => ContinuousLinearEquiv.ext (hD.denseRange_val.equalizer (ρ g).continuous (σ g).continuous (funext fun v => ?_))
  obtain ⟨p, hρ, hσ⟩ := hp v v.2
  let S : Set G := {x | ∀ᶠ y in 𝓝 x, ρ y v = σ y v}
  have hs : IsClosed S := by
    refine closure_subset_iff_isClosed.mp fun x hx => ?_
    let e := chartAt E x
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (chart_target_mem_nhds E x)
    have hU := (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨mem_chart_source E x, mem_ball_self hr⟩
    obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.mp hx _ hU
    filter_upwards [hU] with z hz
    have : ρ (e.symm (e z)) v = σ (e.symm (e z)) v := ((ha v v.2 x).1.mono hb).eqOn_of_preconnected_of_eventuallyEq ((ha v v.2 x).2.mono hb) (convex_ball (e x) r).isPreconnected hy.2 ((e.eventually_nhds' (fun g => ρ g v = σ g v) hy.1).mpr hyS) hz.2
    rwa [e.left_inv hz.1] at this
  have : g ∈ S := IsClopen.eq_univ ⟨hs, isOpen_setOfPred_eventually_nhds⟩ ⟨1, ((chartAt E (1 : G)).eventually_nhds' (fun y => ρ y v = σ y v) (mem_chart_source E 1)).mp (by filter_upwards [hρ.eventually_hasSum_sub, hσ.eventually_hasSum_sub] with z a b using a.unique b)⟩ ▸ mem_univ g
  exact this.self_of_nhds
