import OMAReductions.R_mo_313319_R1

/-!
# Realizing an address table by continuous prefix maps
Credit: @qixingyiguan

The table may name a point more than once. The prefix modulus ensures
that all its names give the same image, even before taking the extension.
-/

open OMA.S_mo_313319 Set Filter Topology in
theorem OMA.solution : OMA.R_mo_313319_R1.H2 := by
  rintro X _ _ _ ⟨n, _, δ, τ, p, hδ, hτ, net, cyl, step⟩
  have hδ := hδ.comp (tendsto_add_atTop_nat 1)
  have hd : Dense (range p) := Metric.denseRange_iff.2 fun x ε hε =>
    let ⟨m, hm⟩ := (hδ.eventually_lt_const hε).exists
    let ⟨v, hv⟩ := net (m+1) x
    ⟨_, hv.trans_lt hm⟩
  let q i x := p (i :: rangeSplitting p x)
  have uq i : UniformContinuous (q i) := Metric.uniformContinuous_iff.2 fun ε hε =>
    let ⟨k, hk⟩ := exists_nat_one_div_lt hε
    ⟨τ k, hτ k, fun a b h => ((step k i _ _).resolve_left
      (by simpa [apply_rangeSplitting p, Subtype.dist_eq] using h)).trans_lt hk⟩
  let f i := hd.extend (q i)
  have cf i : Continuous (f i) := (hd.uniformContinuous_extend (uq i)).continuous
  have act i w : f i (p w) = p (i :: w) :=
    (hd.extend_eq (uq i).continuous ⟨_, w, rfl⟩).trans <| eq_of_forall_dist_le fun ε hε =>
      let ⟨k, hk⟩ := exists_nat_one_div_lt hε
      ((step k i _ w).resolve_left (by simp [apply_rangeSplitting p, hτ])).trans hk.le
  refine ⟨n, f, cf, eq_univ_of_forall fun x => (isCompact_iUnion
    (isCompact_range <| cf ·)).isClosed.closure_subset <| Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨m, hm⟩ := (hδ.eventually_lt_const hε).exists
    let ⟨v, hv⟩ := net (m+1) x
    ⟨_, mem_iUnion.2 ⟨_, _, act _ _⟩, (List.ofFn_succ ▸ hv).trans_lt hm⟩, fun g => ?_⟩
  have cont m : Continuous (comp f g m) := m.rec (cf _) fun m h => h.comp (cf _)
  have word m v : comp f g m (p v) = p ((List.range (m+1)).map g ++ v) := by
    induction m generalizing v <;> simp [comp, List.range_succ, *]
  exact exists_eq_singleton_iff_nonempty_subsingleton.2
    ⟨(isCompact_range (cf _)).nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun m => range_comp_subset_range _ _) (fun _ => range_nonempty _)
      fun m => (isCompact_range (cont m)).isClosed, fun a ha b hb =>
      dist_le_zero.1 <| ge_of_tendsto' hδ fun m =>
        let ⟨c, hc⟩ := mem_iInter.1 ha m
        let ⟨d, e⟩ := mem_iInter.1 hb m
        hc ▸ e ▸ DenseRange.induction_on₂ hd (isClosed_le (by fun_prop) continuous_const)
          (fun v w => by simpa [word] using cyl ((List.range (m+1)).map g) v w) c d⟩
