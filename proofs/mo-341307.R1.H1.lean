import OMAReductions.R_mo_341307_R1

-- Credit: @bigdegenenergy

section
open Set Filter OMA.S_mo_341307 Metric
open scoped Topology

private theorem mo341307Gen {n c : ℕ} {Y V : Set (Fin n → ℂ)} {g : (Fin n → ℂ) → ℂ}
    (hg : IsSymbolicPowerSection Y c V g)
    (fac : ∀ x m W, IsOpen W → x ∈ W → W ⊆ V → ∀ f, IsSymbolicPowerSection Y (c * m) W f →
      ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] fun z => h z * g z ^ m) :
    ReesAlgebraFGOn Y c V := by
  refine ⟨1, fun _ => 1, fun _ => g, fun _ => by simpa using hg, fun x _ m W hW hx hWV f hf => ?_⟩
  obtain ⟨h, ha, he⟩ := fac x m W hW hx hWV f hf
  obtain ⟨A, hA, hAo, hxA⟩ :=
    _root_.eventually_nhds_iff.1 ((he.and ha.eventually_analyticAt).and (hW.mem_nhds hx))
  refine ⟨A, hAo, hxA, fun z hz => (hA z hz).2, {fun _ => m}, fun _ => h, ?_,
    fun z hz => by simp [(hA z hz).1.1]⟩
  simp
  exact fun z hz => (hA z hz).1.2

private theorem mo341307Full {n c : ℕ} {Y V : Set (Fin n → ℂ)} (h : V ⊆ Y) : ReesAlgebraFGOn Y c V := by
  refine mo341307Gen (g := fun _ => 0 ^ c)
    ⟨fun _ _ => analyticAt_const, fun _ _ k hk => by cases c <;> simp_all⟩
    fun x m W hW hx hWV f hf => ⟨f, hf.1 x hx, ?_⟩
  filter_upwards [hW.mem_nhds hx] with z hz
  obtain h0 | h0 := (c * m).eq_zero_or_pos
  · simp [← pow_mul, h0]
  · simp [show f z = 0 by simpa using congr($(hf.2 z ⟨h (hWV hz), hz⟩ 0 h0) 0)]

theorem OMA.solution : OMA.R_mo_341307_R1.H1 := by
  intro n c U Y hn hU hU0 hY
  have e := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have ht := e.continuous.tendsto' 0 0 (map_zero _)
  have hs : (∀ᶠ z in 𝓝 0, z ∈ Y) ∨ ∀ᶠ z in 𝓝 0, z ∈ Y → z = 0 := by
    interval_cases n
    · exact .inr (.of_forall fun z _ => Subsingleton.elim z 0)
    obtain ⟨W, hW, hW0, -, k, f, hf, hEq⟩ := hY.2 0 hU0
    by_cases hall : ∀ j, ∀ᶠ z in 𝓝 0, f j (e.symm z) = 0
    · refine .inl ?_
      filter_upwards [hW.mem_nhds hW0, eventually_all.2 fun j => ht.eventually (hall j)]
        with z hz h
      exact (hEq.ge ⟨hz, by simpa using h⟩).1
    obtain ⟨j, hj⟩ := not_forall.1 hall
    refine .inr ?_
    filter_upwards [hW.mem_nhds hW0, ht.eventually (eventually_nhdsWithin_iff.1 (((hf j 0 hW0).comp_of_eq
      (e.symm.analyticAt 0) (map_zero _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left hj))]
      with z hz h hzY
    simpa using mt h (by simpa using (hEq.le ⟨hzY, hz⟩).2 j)
  rcases hs with hs | hs <;>
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hU.mem_nhds hU0) hs) <;>
  refine ⟨ball 0 r, isOpen_ball, mem_ball_self hr, isBounded_ball.isCompact_closure,
    closure_ball_subset_closedBall.trans fun z hz => (hB hz).1, ?_⟩ <;>
  have h := fun z (hz : z ∈ ball 0 r) => (hB (ball_subset_closedBall hz)).2
  · exact mo341307Full h
  by_cases h0 : 0 ∈ Y
  · interval_cases n
    · exact mo341307Full fun z _ => Subsingleton.elim 0 z ▸ h0
    refine mo341307Gen (g := fun z => e z ^ c)
      ⟨fun z _ => (e.analyticAt z).pow c, fun y hy k hk => ?_⟩ fun x m W hW hx hWV f hf => ?_
    · obtain rfl := h y hy.2 hy.1
      ext v
      simpa [Function.comp_def, iteratedFDerivWithin_univ, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        Nat.sub_ne_zero_of_lt hk] using
        congr($(e.iteratedFDerivWithin_comp_right (· ^ c) uniqueDiffOn_univ (x := 0) (mem_univ _) k) v)
    by_cases hx0 : x = 0
    · subst x
      have ha := (hf.1 0 hx).comp_of_eq (e.symm.analyticAt 0) (map_zero _)
      obtain ⟨b, hb, he⟩ := (natCast_le_analyticOrderAt ha).1
        ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := c * m) ha).2 fun k hk => by
          simpa [iteratedFDerivWithin_univ, iteratedDeriv_eq_iteratedFDeriv, hf.2 0 ⟨h0, hx⟩ k hk] using congr($(e.symm.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := 0) (mem_univ _) k) fun _ => 1))
      refine ⟨b ∘ e, hb.comp_of_eq (e.analyticAt 0) (map_zero _), ?_⟩
      filter_upwards [ht.eventually he] with z hz
      simpa [pow_mul, mul_comm] using hz
    have hg := ((e.analyticAt x).pow c).pow m
    have hne : (e x ^ c) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by simpa using hx0))
    refine ⟨fun z => f z / (e z ^ c) ^ m, (hf.1 x hx).div hg hne, ?_⟩
    filter_upwards [hg.continuousAt.eventually_ne hne] with z hz
    exact (div_mul_cancel₀ _ hz).symm
  exact mo341307Gen (g := fun _ => 1)
    ⟨fun _ _ => analyticAt_const, fun y hy => (h0 (h y hy.2 hy.1 ▸ hy.1)).elim⟩
    fun x _ _ _ hx _ f hf => ⟨f, hf.1 x hx, by simp⟩

end
