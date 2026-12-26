import OMAStatements.S_mo_417305

open MeasureTheory Metric Set OMA.S_mo_417305

namespace Work417305

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def D (p : ℝ) (y x : E) : E →L[ℝ] ℝ :=
  ((-p / 2) * (‖x - y‖ ^ 2) ^ (-p / 2 - 1)) • ((2 : ℕ) • innerSL ℝ (x - y))

theorem rew (p : ℝ) (z : E) : ‖z‖ ^ (-p) = (‖z‖ ^ 2) ^ (-p / 2) := by
  rw [← Real.rpow_natCast_mul (norm_nonneg z)]
  congr 1
  push_cast; ring

theorem deriv (p : ℝ) (y x : E) (h : x ≠ y) :
    HasFDerivAt (fun z : E => ‖z - y‖ ^ (-p)) (D p y x) x := by
  have e : (fun z : E => ‖z - y‖ ^ (-p)) = fun z => (‖z - y‖ ^ 2) ^ (-p / 2) :=
    funext fun z => rew p _
  rw [e]
  have h1 : HasFDerivAt (fun z : E => ‖z - y‖ ^ 2) ((2 : ℕ) • innerSL ℝ (x - y)) x := by
    have := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    simpa only [Function.comp_def, id, ContinuousLinearMap.comp_id] using this
  exact h1.rpow_const (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h))))

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [FiniteDimensional ℝ E]

theorem regular (μ : Measure T) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (γ : T → E) (hγ : Continuous γ)
    (p : ℝ) (hp : 0 < p) (x : E) (hx : x ∉ closure (convexHull ℝ (range γ))) :
    DifferentiableAt ℝ (Phi μ γ p) x ∧ fderiv ℝ (Phi μ γ p) x ≠ 0 := by
  have hsub : ∀ t, γ t ∈ closure (convexHull ℝ (range γ)) := fun t =>
    subset_closure (subset_convexHull ℝ _ (mem_range_self t))
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hx
  have far : ∀ z ∈ closedBall x (d / 2), ∀ t, z ≠ γ t := by
    intro z hz t e
    exact hball (closedBall_subset_ball (by linarith) hz) (e ▸ hsub t)
  have contF : ∀ z ∈ closedBall x (d / 2), Continuous (fun t => ‖z - γ t‖ ^ (-p)) := by
    intro z hz
    exact (continuous_const.sub hγ).norm.rpow_const
      (fun t => Or.inl (norm_ne_zero_iff.2 (sub_ne_zero.2 (far z hz t))))
  have contD : ContinuousOn (fun q : E × T => D p (γ q.2) q.1)
      (closedBall x (d / 2) ×ˢ univ) := by
    have c1 : Continuous (fun q : E × T => q.1 - γ q.2) :=
      continuous_fst.sub (hγ.comp continuous_snd)
    have c2 : ContinuousOn (fun q : E × T => (‖q.1 - γ q.2‖ ^ 2) ^ (-p / 2 - 1))
        (closedBall x (d / 2) ×ˢ univ) := by
      refine ContinuousOn.rpow_const (c1.norm.pow 2).continuousOn (fun q hq => Or.inl ?_)
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (far q.1 hq.1 q.2)))
    exact (continuousOn_const.mul c2).smul
      (((innerSL ℝ).continuous.comp c1).const_smul (2 : ℕ)).continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (d / 2)).prod isCompact_univ).exists_bound_of_continuousOn
    contD
  have xmem : x ∈ closedBall x (d / 2) := mem_closedBall_self (by linarith)
  have contDx : Continuous (fun t => D p (γ t) x) := by
    have := contD.comp_continuous (f := fun t : T => (x, t)) (continuous_const.prodMk continuous_id)
      (fun t => ⟨xmem, mem_univ _⟩)
    exact this
  have key : HasFDerivAt (Phi μ γ p) (∫ t, D p (γ t) x ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z t => ‖z - γ t‖ ^ (-p))
      (F' := fun z t => D p (γ t) z) (bound := fun _ => C)
      (s := closedBall x (d / 2)) (closedBall_mem_nhds x (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [closedBall_mem_nhds x (show (0 : ℝ) < d / 2 by linarith)] with z hz
      exact (contF z hz).aestronglyMeasurable
    · exact (contF x xmem).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact contDx.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t z hz => hC (z, t) ⟨hz, mem_univ _⟩)
    · exact integrable_const C
    · exact Filter.Eventually.of_forall (fun t z hz => deriv p (γ t) z (far z hz t))
  refine ⟨key.differentiableAt, ?_⟩
  rw [key.fderiv]
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed
    ((convex_convexHull ℝ (range γ)).closure) isClosed_closure hx
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv : ∀ z : E, inner ℝ v z = f z := fun z => InnerProductSpace.toDual_symm_apply
  have int : Integrable (fun t => D p (γ t) x) μ :=
    contDx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos : ∀ t, 0 < D p (γ t) x v := by
    intro t
    have ne : x ≠ γ t := far x xmem t
    have hi : inner ℝ (x - γ t) v < 0 := by
      rw [real_inner_comm, hv, map_sub]
      linarith [h2 _ (hsub t)]
    have hr : 0 < (‖x - γ t‖ ^ 2) ^ (-p / 2 - 1) :=
      Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ne)) 2) _
    have e : D p (γ t) x v = ((-p / 2) * (‖x - γ t‖ ^ 2) ^ (-p / 2 - 1)) *
        (2 * inner ℝ (x - γ t) v) := by
      change ((-p / 2) * (‖x - γ t‖ ^ 2) ^ (-p / 2 - 1)) * (2 • inner ℝ (x - γ t) v) = _
      rw [nsmul_eq_mul, Nat.cast_ofNat]
    rw [e]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) hr) (by linarith)
  have cont : Continuous (fun t => D p (γ t) x v) := contDx.clm_apply continuous_const
  have ipos : 0 < ∫ t, D p (γ t) x v ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun t => (pos t).le)
      (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have : Function.support (fun t => D p (γ t) x v) = univ :=
      eq_univ_of_forall (fun t => (pos t).ne')
    rw [this]
    exact Measure.measure_univ_pos.2 hμ
  intro h0
  rw [← ContinuousLinearMap.integral_apply int, h0] at ipos
  simp at ipos

end Work417305

theorem OMA.solution : type_of% @OMA.S_mo_417305.main := by
  intro T E _ _ _ _ _ _ _ μ _ hμ γ hγ p hp
  refine ⟨fun x hx => Work417305.regular μ hμ γ hγ p hp x hx, fun n h hs x hx => ?_⟩
  apply Work417305.regular μ hμ γ hγ p hp
  intro hc
  have hsl : closure (convexHull ℝ (range γ)) ⊆ {y : E | |inner ℝ n y| ≤ h} := by
    refine closure_minimal (convexHull_min ?_ ?_) ?_
    · rintro y ⟨t, rfl⟩
      exact hs t
    · have e : {y : E | |inner ℝ n y| ≤ h} = (innerSL ℝ n) ⁻¹' Icc (-h) h := by
        ext y
        change |(inner ℝ n y : ℝ)| ≤ h ↔ -h ≤ (inner ℝ n y : ℝ) ∧ (inner ℝ n y : ℝ) ≤ h
        exact abs_le
      rw [e]
      exact (convex_Icc (𝕜 := ℝ) (-h) h).linear_preimage (innerSL ℝ n).toLinearMap
    · exact isClosed_le (continuous_const.inner continuous_id).abs continuous_const
  exact absurd (hsl hc) (not_le.2 hx)
