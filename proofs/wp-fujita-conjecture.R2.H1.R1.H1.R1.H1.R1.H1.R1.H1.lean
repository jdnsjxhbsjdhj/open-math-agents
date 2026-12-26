import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1
/- Coordinate chart helpers adapted from the earlier Antigravity curve formalization. -/
noncomputable section
open OMA.S_wp_fujita_conjecture Filter Metric Classical Topology

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates 1) M]
  (L : HolomorphicLineBundle 1 M) (m : ℕ) (p : M) (B : ContDiffBump (L.chart p p)) {d : ℕ}
  (c : Fin (min d 2) → ℂ)

def fsp_set : Set M :=
  (L.chart p).symm '' closedBall (L.chart p p) B.rOut

/-- A compact coordinate disk at one marked point excludes the other marked points. -/
lemma fsp_disk (S : Finset M) (p : S) :
    ∃ B : ContDiffBump (L.chart p p), closedBall (L.chart p p) B.rOut ⊆ (L.chart p).target ∧
      ∀ q : S, q ≠ p → (q : M) ∉ fsp_set L p B := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (((L.chart p).isOpen_inter_preimage_symm
    (S.erase p.1).isClosed.isOpen_compl).mem_nhds
    ⟨(L.chart p).map_source (L.mem_source p), by simp [(L.chart p).left_inv (L.mem_source p)]⟩)
  refine ⟨⟨r/2, r, by positivity, by linarith⟩, fun z hz => (hsub hz).1,
    fun q hq ⟨z, hz, he⟩ => (hsub hz).2 ?_⟩
  simp [he, hq]

def fsp_term (i x : M) : ℂ :=
  if x ∈ (L.chart p).source then L.transition i p x ^ m * (B (L.chart p x) : ℂ) *
    ∑ j, c j / (L.chart p x 0 - L.chart p p 0) ^ (j.val+1)
  else 0

lemma fsp_zero (hB : closedBall (L.chart p p) B.rOut ⊆ (L.chart p).target) (i x : M)
    (hx : x ∉ fsp_set L p B) : ∀ᶠ y in 𝓝 x, fsp_term L m p B c i y = 0 := by
  filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
    ((L.chart p).continuousOn_symm.mono hB)).isClosed.isOpen_compl.mem_nhds hx] with y hy
  unfold fsp_term
  split_ifs with hs
  · simp [B.zero_of_le_dist (not_lt.1 fun h => hy ⟨_, h.le, (L.chart p).left_inv hs⟩)]
  · rfl

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro M _ _ _ _ _ L m D c
  choose B hB hdis using fsp_disk L D.support
  refine ⟨fun i z => ∑ p : D.support, fsp_term L m p (B p) (fun j => c ⟨p,j⟩) i ((L.chart i).symm z),
    fun i j x hi hj => ?_, fun i x hi hz => ?_, fun p => ?_⟩
  · simp only [(L.chart i).left_inv hi, (L.chart j).left_inv hj, Finset.mul_sum]
    congr 1
    funext p
    unfold fsp_term
    split_ifs with hp
    · rw [eq_div_of_mul_eq (L.transition_ne i j x hi hj) (L.transition_comp i j p x hi hj hp), div_pow]
      ring
    · simp
  · refine ContDiffAt.sum fun p _ => ?_
    have hcont := (L.chart i).tendsto_symm hi
    by_cases hxin : x ∈ fsp_set L p (B p)
    · obtain ⟨w, hw, rfl⟩ := hxin
      have hp := (L.chart p).map_target (hB p hw)
      have hc := ((contMDiffAt_of_mem_maximalAtlas (L.compatible p) hp).comp_of_eq
        (contMDiffAt_symm_of_mem_maximalAtlas (L.compatible i) ((L.chart i).map_source hi))
        ((L.chart i).left_inv hi)).contDiffAt.analyticAt
      exact ContDiffAt.congr_of_eventuallyEq
        (((((L.transition_holomorphic i p _ ((L.chart i).mem_symm_trans_source hi hp)).pow
          m).contDiffAt.restrict_scalars ℝ).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
          ((B p).contDiffAt.comp _ (hc.contDiffAt.restrict_scalars ℝ)))).mul
          (((show AnalyticAt ℂ (fun y : Coordinates 1 => ∑ j, c ⟨p,j⟩ / (y 0 - L.chart p p 0) ^
            (j.val+1)) _ from Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.div
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _).sub
            analyticAt_const).pow _) (pow_ne_zero _ (sub_ne_zero.2 fun he =>
            Finsupp.mem_support_iff.1 p.2 ((L.chart p).injOn hp (L.mem_source p)
            (funext (Fin.forall_fin_one.2 he)) ▸ hz)))).comp_of_eq hc
            (congrArg (L.chart p) ((L.chart i).left_inv hi))).contDiffAt.restrict_scalars ℝ))
        ((hcont.eventually ((L.chart p).open_source.mem_nhds hp)).mono fun z hz => if_pos hz)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hcont.eventually (fsp_zero L m p (B p) _ (hB p) i x hxin))
  · filter_upwards [eventually_all.2 fun q : D.support => eventually_imp_distrib_left.2
        fun hqp : q ≠ p => ((L.chart p).tendsto_symm (L.mem_source p)).eventually
          (fsp_zero L m q (B q) (fun j => c ⟨q,j⟩) (hB q) p _ (hdis q p hqp.symm)),
      (L.chart p).open_target.mem_nhds ((L.chart p).map_source (L.mem_source p)),
      (B p).eventuallyEq_one] with z hq hzt hfix
    have hs := (L.chart p).map_target hzt
    refine (Fintype.sum_eq_single p hq).trans ?_
    simp [fsp_term, hs, (L.chart p).right_inv hzt, hfix,
      (mul_eq_left₀ (L.transition_ne p p _ hs hs)).mp (L.transition_comp p p p _ hs hs hs)]

end
