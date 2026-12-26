import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2

/-! Localization of energy concentration on compact cells. -/

open scoped ContDiff

namespace PeriodicEndpoint


theorem jets_continuous {v : (EuclideanSpace ℝ (Fin 3)) → ℝ → (EuclideanSpace ℝ (Fin 3))} {T : ℝ} (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ico 0 T)) (m : ℕ) :
    ContinuousOn (fun z : (EuclideanSpace ℝ (Fin 3)) × ℝ => ‖iteratedFDeriv ℝ m (v · z.2) z.1‖)
      (Set.univ ×ˢ Set.Ico 0 T) := by
  let S : Set ((EuclideanSpace ℝ (Fin 3)) × ℝ) := Set.univ ×ˢ Set.Ico 0 T
  have hI : UniqueDiffOn ℝ (Set.Ico 0 T) := by
    apply uniqueDiffOn_convex (convex_Ico 0 T)
    rw [interior_Ico]
    exact Set.nonempty_Ioo.mpr hT
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hI
  have hm : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hp := hv.ftaylorSeriesWithin hS
  let ι := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have hc := (ContinuousMultilinearMap.continuous_precomp (fun _ : Fin m => ι)).comp_continuousOn
    (hp.cont m hm)
  refine hc.norm.congr ?_
  intro z hz
  let a := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).toContinuousAffineMap.prod
    (ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) z.2)
  have ha : (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) × ℝ) ⁻¹' S = Set.univ := by
    ext x
    exact iff_of_true ⟨Set.mem_univ x, hz.2⟩ (Set.mem_univ x)
  have hpa := hp.comp_continuousAffineMap a
  rw [ha] at hpa
  have heq := hpa.eq_iteratedFDerivWithin_of_uniqueDiffOn hm uniqueDiffOn_univ (Set.mem_univ z.1)
  rw [iteratedFDerivWithin_univ] at heq
  have hlinear : a.contLinear = ι := by simp [a, ι, ContinuousLinearMap.inl]
  rw [hlinear] at heq
  exact congrArg norm heq.symm

end PeriodicEndpoint
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace PeriodicEndpoint

/-- A single spatial point sees arbitrarily large mass arbitrarily late, in every ball. -/
theorem mass_concentration {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) {T : ℝ} (μ : ℝ → Measure (EuclideanSpace ℝ (Fin 3)))
    (hbad : ∀ S < T, ∀ B : ℝ≥0, ∃ t ∈ Ico S T, (B : ℝ≥0∞) < μ t K) :
    ∃ x ∈ K, ∀ r > (0:ℝ), ∀ S < T, ∀ B : ℝ≥0,
      ∃ t ∈ Ico S T, (B : ℝ≥0∞) < μ t (Metric.ball x r) := by
  classical
  by_contra! h
  choose r hr s hs b hb using fun x : K => h x x.2
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x:(EuclideanSpace ℝ (Fin 3))) (r x))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩)
  let G := insert (T-1) (F.image s)
  have hG : G.Nonempty := Finset.insert_nonempty ..
  have hGT : G.sup' hG id < T := (Finset.sup'_lt_iff hG).mpr (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha; exact hs x)
  obtain ⟨t,ht,hbig⟩ := hbad _ hGT (∑ x ∈ F, b x)
  apply hbig.not_ge
  calc
    μ t K ≤ μ t (⋃ x ∈ F, Metric.ball (x:(EuclideanSpace ℝ (Fin 3))) (r x)) := measure_mono hF
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ F, ((b x : ℝ≥0) : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hb x t ⟨(Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem s hx))).trans ht.1,ht.2⟩
    _ = _ := by simp

end PeriodicEndpoint
open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology
namespace PeriodicEndpoint

/-- Uniform bounds on compact subcylinders follow from continuity alone. -/
theorem compact_energy {K : Set (EuclideanSpace ℝ (Fin 3))} {T S : ℝ} {f : (EuclideanSpace ℝ (Fin 3)) × ℝ → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f (K ×ˢ Ico 0 T)) (hS : S < T) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, (∫ x in K, f (x,t)) ≤ C := by
  have hs : K ×ˢ Icc 0 S ⊆ K ×ˢ Ico 0 T := fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_lt hS⟩
  obtain ⟨b,hb⟩ := (hK.prod isCompact_Icc).bddAbove_image (hf.norm.mono hs)
  refine ⟨b * volume.real K,fun t ht => (le_abs_self _).trans ?_⟩
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx => hb ⟨(x,t),⟨hx,ht⟩,rfl⟩

/-- The local integral itself becomes unbounded on every ball, even for shrinking time windows. -/
theorem energy_balls {K : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ} {f : (EuclideanSpace ℝ (Fin 3)) × ℝ → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f (K ×ˢ Ico 0 T)) (hpos : ∀ z, 0 ≤ f z)
    (hbad : ∀ C : ℝ, ∃ t ∈ Ico 0 T, C < ∫ x in K, f (x,t)) :
    ∃ a ∈ K, ∀ r > (0:ℝ), ∀ S < T, ∀ C : ℝ≥0, ∃ t ∈ Ico 0 T,
      S ≤ t ∧ (C:ℝ) < ∫ x in K ∩ Metric.ball a r, f (x,t) := by
  let μ (t : ℝ) := (volume.withDensity fun x : (EuclideanSpace ℝ (Fin 3)) => ENNReal.ofReal (f (x,t))).restrict K
  have hμ (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : MeasurableSet U) (t : ℝ) (ht : t ∈ Ico 0 T) :
      μ t U = ENNReal.ofReal (∫ x in K ∩ U, f (x,t)) := by
    have hcont : ContinuousOn (fun x : (EuclideanSpace ℝ (Fin 3)) => f (x,t)) K :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,ht⟩)
    have hi : IntegrableOn (fun x : (EuclideanSpace ℝ (Fin 3)) => f (x,t)) K volume := hcont.integrableOn_compact hK
    dsimp only [μ]
    rw [Measure.restrict_apply hU,inter_comm U K,withDensity_apply _ (hK.measurableSet.inter hU)]
    exact (ofReal_integral_eq_lintegral_ofReal (hi.mono_set inter_subset_left) (Eventually.of_forall fun x => hpos (x,t))).symm
  have hlate (S : ℝ) (hS : S < T) (C : ℝ≥0) :
      ∃ t ∈ Ico (max 0 S) T, (C:ℝ) < ∫ x in K, f (x,t) := by
    obtain ⟨b,hb⟩ := compact_energy hK hf hS
    obtain ⟨t,ht,h⟩ := hbad (max b C)
    have hSt : S < t := by by_contra! hh; exact h.not_ge ((hb t ⟨ht.1,hh⟩).trans (le_max_left ..))
    exact ⟨t,⟨max_le ht.1 hSt.le,ht.2⟩,(le_max_right ..).trans_lt h⟩
  obtain ⟨a,ha,H⟩ := mass_concentration hK μ (T:=T) (by
    intro S hS C
    obtain ⟨t,ht,h⟩ := hlate S hS C
    refine ⟨t,⟨(le_max_right ..).trans ht.1,ht.2⟩,?_⟩
    rw [hμ K hK.measurableSet t ⟨(le_max_left ..).trans ht.1,ht.2⟩,inter_self]
    simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg C.coe_nonneg).mpr h)
  refine ⟨a,ha,fun r hr S hS C => ?_⟩
  obtain ⟨t,ht,h⟩ := H r hr (max 0 S) (max_lt (by obtain ⟨u,hu,_⟩ := hbad 0; exact hu.1.trans_lt hu.2) hS) C
  have ht' : t ∈ Ico 0 T := ⟨(le_max_left ..).trans ht.1,ht.2⟩
  refine ⟨t,ht',(le_max_right ..).trans ht.1,?_⟩
  rw [hμ _ Metric.isOpen_ball.measurableSet t ht'] at h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg C.coe_nonneg).mp (by simpa using h)

end PeriodicEndpoint
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
namespace PeriodicEndpoint
noncomputable def jet (v : (EuclideanSpace ℝ (Fin 3)) → ℝ → (EuclideanSpace ℝ (Fin 3))) (m : ℕ) (z : (EuclideanSpace ℝ (Fin 3)) × ℝ) := ‖iteratedFDeriv ℝ m (v · z.2) z.1‖

theorem bad_order {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) {T : ℝ} (hT : 0<T) {v : (EuclideanSpace ℝ (Fin 3)) → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hbad : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T, (∫ x in K,
      ‖v x t‖^2 + ‖fderiv ℝ (v · t) x‖^2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖^2) ≤ C) :
    ∃ m : ℕ, m ≤ 2 ∧ ∀ B : ℝ, ∃ t ∈ Ico 0 T, B < ∫ x in K, jet v m (x,t)^2 := by
  by_contra! h
  obtain ⟨A,hA⟩ := h 0 (by decide)
  obtain ⟨B,hB⟩ := h 1 (by decide)
  obtain ⟨C,hC⟩ := h 2 (by decide)
  apply hbad
  refine ⟨max 0 (A+B+C), le_max_left .., fun t ht => ?_⟩
  have hi (m : ℕ) : IntegrableOn (fun x : (EuclideanSpace ℝ (Fin 3)) => jet v m (x,t)^2) K :=
    (((jets_continuous hT hv m).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x (_ : x ∈ K) => ⟨mem_univ _, ht⟩)).pow 2).integrableOn_compact hK
  have he := integral_add (μ:=volume.restrict K) ((hi 0).add (hi 1)) (hi 2)
  simp only [Pi.add_apply] at he
  rw [integral_add (hi 0) (hi 1)] at he
  calc
    _ = (∫ x in K, jet v 0 (x,t)^2) + (∫ x in K, jet v 1 (x,t)^2) + (∫ x in K, jet v 2 (x,t)^2) := by
      simpa only [Pi.add_apply,jet,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one] using he
    _ ≤ _ := (add_le_add (add_le_add (hA t ht) (hB t ht)) (hC t ht)).trans (le_max_right ..)


end PeriodicEndpoint

open PeriodicEndpoint Set

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2.H1 := by
  intro K hK T hT v hv hbad
  obtain ⟨m,hm,H⟩ := bad_order hK hT hv hbad
  obtain ⟨a,ha,h⟩ := energy_balls hK (f:=fun z => jet v m z ^ 2)
    (((jets_continuous hT hv m).pow 2).mono (Set.prod_mono (subset_univ _) Subset.rfl))
    (fun z => sq_nonneg _) H
  exact ⟨m,hm,a,ha,h⟩
