import OMAStatements.S_mo_430154

open OMA.S_mo_430154 intervalIntegral MeasureTheory Set
open scoped ContDiff

namespace Work430154

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem partialD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : P × ℝ → F)
    (hG : ContDiff ℝ 1 G) (x : P) (s : ℝ) :
    HasFDerivAt (fun z => G (z, s)) ((fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)) x :=
  ((hG.differentiable one_ne_zero) (x, s)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)

theorem diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : P × ℝ → F)
    (hG : ContDiff ℝ 1 G) (x : P) :
    HasFDerivAt (fun z => ∫ s in (0 : ℝ)..1, G (z, s))
      (∫ s in (0 : ℝ)..1, (fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)) x := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have cD : Continuous (fun q : P × ℝ => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ P ℝ)) :=
    (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn cD.continuousOn
  have cG : ∀ z : P, Continuous (fun s => G (z, s)) := fun z =>
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z s => G (z, s))
    (F' := fun z s => (fderiv ℝ G (z, s)).comp (ContinuousLinearMap.inl ℝ P ℝ))
    (bound := fun _ => C) (s := Metric.closedBall x 1)
    (Metric.closedBall_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun z => (cG z).aestronglyMeasurable)
  · exact (cG x).intervalIntegrable _ _
  · exact (cD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun s hs z hz => hC (z, s) ⟨hz, ?_⟩)
    exact uIoc_subset_uIcc hs
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun s _ z _ => partialD G hG z s)

theorem smoothN (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : P × ℝ → F), ContDiff ℝ ∞ G → ContDiff ℝ n (fun z => ∫ s in (0 : ℝ)..1, G (z, s)) := by
  induction n with
  | zero =>
    intro F _ _ _ G hG
    apply contDiff_zero.2
    have h1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
    exact continuous_iff_continuousAt.2 (fun x => (diff G h1 x).continuousAt)
  | succ n ih =>
    intro F _ _ _ G hG
    have h1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ s in (0 : ℝ)..1, (fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ P ℝ),
      ?_, fun x => diff G h1 x⟩
    exact ih (P →L[ℝ] F) (fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ P ℝ))
      ((hG.fderiv_right (by exact_mod_cast le_refl _)).clm_comp contDiff_const)

theorem smooth (G : P × ℝ → ℝ) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z => ∫ s in (0 : ℝ)..1, G (z, s)) :=
  contDiff_infty.2 (fun n => smoothN n ℝ G hG)

theorem sectionY (f : ℝ → ℝ → ℝ) (hf : Sm f) (x : ℝ) : Continuous (f x) :=
  hf.1.continuous.comp (continuous_const.prodMk continuous_id)

theorem const_of (k : ℝ → ℝ) (h : ∀ y, HasDerivAt k 0 y) (y : ℝ) : k y = k 0 :=
  is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt) (fun z => (h z).deriv) y 0

theorem vert0 (f : ℝ → ℝ → ℝ) : (∀ x y, HasDerivAt (f x) 0 y) ↔ ∀ x y, f x y = f x 0 := by
  constructor
  · intro h x y
    exact const_of (f x) (h x) y
  · intro h x y
    have e : f x = fun _ => f x 0 := funext (h x)
    rw [e]
    exact hasDerivAt_const _ _

theorem vert1 (g : ℝ → ℝ → ℝ) (hg : Sm g) :
    (∃ f, Sm f ∧ ∀ x y, HasDerivAt (f x) (g x y) y) ↔ ∀ x, (∫ y in (0 : ℝ)..1, g x y) = 0 := by
  constructor
  · rintro ⟨f, hf, hd⟩ x
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd x y)
      ((sectionY g hg x).intervalIntegrable _ _)]
    have := hf.2.2 x 0
    rw [zero_add] at this
    rw [this, sub_self]
  · intro h0
    refine ⟨fun x y => ∫ t in (0 : ℝ)..y, g x t, ⟨?_, ?_, ?_⟩, ?_⟩
    · have e : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.2, g p.1 t)
          = fun p => p.2 * ∫ s in (0 : ℝ)..1, g p.1 (s * p.2) := by
        funext p
        have := smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (g p.1) p.2
        rw [zero_mul, one_mul, smul_eq_mul] at this
        exact this.symm
      rw [e]
      refine contDiff_snd.mul (smooth (fun q : (ℝ × ℝ) × ℝ => g q.1.1 (q.2 * q.1.2)) ?_)
      exact hg.1.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
    · intro x y
      exact integral_congr (fun t _ => hg.2.1 x t)
    · intro x y
      have hc := sectionY g hg x
      change (∫ t in (0 : ℝ)..(y + 1), g x t) = ∫ t in (0 : ℝ)..y, g x t
      rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
        (hc.intervalIntegrable y (y + 1))]
      have per : Function.Periodic (g x) 1 := hg.2.2 x
      rw [per.intervalIntegral_add_eq y 0, zero_add, h0 x, add_zero]
    · intro x y
      have hc := sectionY g hg x
      exact integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem commute (g : ℝ → ℝ → ℝ) (hg : Sm g) :
    Base (fun x => ∫ y in (0 : ℝ)..1, g x y) ∧
      ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..1, g x y)
        (∫ y in (0 : ℝ)..1, deriv (fun z => g z y) x) x := by
  refine ⟨⟨smooth (fun p : ℝ × ℝ => g p.1 p.2) hg.1,
    fun x => integral_congr (fun y _ => hg.2.1 x y)⟩, fun x => ?_⟩
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2) := hg.1.of_le (by exact_mod_cast le_top)
  have D := (diff (fun p : ℝ × ℝ => g p.1 p.2) h1 x).hasDerivAt
  have cD : Continuous (fun s : ℝ => (fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (x, s)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
    ((h1.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (cD.intervalIntegrable _ _)] at D
  have e : ∀ y, deriv (fun z => g z y) x
      = (fderiv ℝ (fun p : ℝ × ℝ => g p.1 p.2) (x, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) 1 :=
    fun y => (partialD (fun p : ℝ × ℝ => g p.1 p.2) h1 x y).hasDerivAt.deriv
  simp only [e]
  exact D

theorem base (h : ℝ → ℝ) (hb : Base h) : Sm (fun _ y => h y) :=
  ⟨hb.1.comp contDiff_snd, fun _ _ => rfl, fun _ y => hb.2 y⟩

end Work430154

theorem OMA.solution : type_of% @OMA.S_mo_430154.main := by
  refine ⟨fun f _ => Work430154.vert0 f, Work430154.vert1, fun h hb => ?_, Work430154.commute,
    fun h hb => ⟨⟨fun H x => Work430154.const_of h H x, fun H x => ?_⟩, ?_⟩⟩
  · refine ⟨fun x _ => h x, ⟨hb.1.comp contDiff_fst, fun x _ => hb.2 x, fun _ _ => rfl⟩,
      fun x => ?_⟩
    simp
  · have e : h = fun _ => h 0 := funext H
    rw [e]
    exact hasDerivAt_const _ _
  · constructor
    · rintro ⟨k, hk, hd⟩
      rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hb.1.continuous.intervalIntegrable _ _)]
      have := hk.2 0
      rw [zero_add] at this
      rw [this, sub_self]
    · intro h0
      obtain ⟨f, hf, hd⟩ := (Work430154.vert1 _ (Work430154.base h hb)).2 (fun _ => h0)
      refine ⟨f 0, ⟨?_, hf.2.2 0⟩, hd 0⟩
      exact hf.1.comp (contDiff_const.prodMk contDiff_id)
