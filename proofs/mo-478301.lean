import OMAStatements.S_mo_478301

namespace OMA.P_mo_478301

open OMA.S_mo_478301 MeasureTheory Set

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma const_norm_iff (m i : ℕ) (c : ℝ) (hc : c ≠ 0) :
    IntegrableOn (fun r : ℝ => c * r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) (Ioo 0 1) ↔ i < m := by
  have h1 : (fun r : ℝ => r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) = fun r : ℝ => r ^ (((2 * (m : ℤ) - 1 - 2 * (i : ℤ) : ℤ)) : ℝ) := by
    funext r
    rw [Real.rpow_intCast]
  have h2 : IntegrableOn (fun r : ℝ => c * r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) (Ioo 0 1) ↔
      IntegrableOn (fun r : ℝ => r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) (Ioo 0 1) :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _
  rw [h2, h1, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
  have h3 : (-1 : ℝ) = ((-1 : ℤ) : ℝ) := by norm_num
  rw [h3, Int.cast_lt]
  omega

/-- The inequality of Cauchy and Schwarz on a set of measure at most 1. -/
lemma cs {S : Set ℝ} (hS : volume.real S ≤ 1) (hS' : volume S ≠ ⊤) {g : ℝ → V}
    (hm : AEStronglyMeasurable g (volume.restrict S)) (hg : IntegrableOn (fun r => ‖g r‖ ^ 2) S) :
    IntegrableOn g S ∧ ‖∫ r in S, g r‖ ^ 2 ≤ ∫ r in S, ‖g r‖ ^ 2 := by
  have hone : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) S := fun c => integrableOn_const hS'
  have hgi : IntegrableOn g S := by
    refine Integrable.mono' ((hone 1).add hg) hm (Filter.Eventually.of_forall fun r => ?_)
    show ‖g r‖ ≤ 1 + ‖g r‖ ^ 2
    nlinarith [sq_nonneg (‖g r‖ - 1), norm_nonneg (g r)]
  refine ⟨hgi, ?_⟩
  set c := ∫ r in S, ‖g r‖ with hc
  have h0 : 0 ≤ c := integral_nonneg fun r => norm_nonneg _
  have h1 : ‖∫ r in S, g r‖ ≤ c := norm_integral_le_integral_norm _
  have h2 : ∫ r in S, (2 * c * ‖g r‖ - c ^ 2) ≤ ∫ r in S, ‖g r‖ ^ 2 := by
    refine integral_mono ((hgi.norm.const_mul (2 * c)).sub (hone (c ^ 2))) hg fun r => ?_
    show 2 * c * ‖g r‖ - c ^ 2 ≤ ‖g r‖ ^ 2
    nlinarith [sq_nonneg (‖g r‖ - c)]
  have h3 : ∫ r in S, (2 * c * ‖g r‖ - c ^ 2) = 2 * c * c - volume.real S * c ^ 2 := by
    rw [integral_sub (hgi.norm.const_mul (2 * c)) (hone (c ^ 2)), integral_const_mul, setIntegral_const, smul_eq_mul]
  rw [h3] at h2
  have h4 : ‖∫ r in S, g r‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [mul_le_mul_of_nonneg_right hS (sq_nonneg c)]

/-- The estimate for a primitive with a suitable base point. -/
lemma estimate {a : ℤ} {g : ℝ → V} (hg : ContinuousOn g (Ioo 0 1))
    (hn : IntegrableOn (fun r => ‖g r‖ ^ 2 * r ^ a) (Ioo 0 1)) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ioo 0 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hrS : ∀ s ∈ S, r ^ a ≤ s ^ a) :
    IntegrableOn g S ∧ ‖∫ s in S, g s‖ ^ 2 * r ^ a ≤ ∫ s in Ioo (0 : ℝ) 1, ‖g s‖ ^ 2 * s ^ a := by
  have hra : 0 < r ^ a := zpow_pos hr.1 a
  have hle : volume S ≤ 1 := by
    refine (measure_mono hS).trans ?_
    rw [Real.volume_Ioo]
    simp
  have hfin : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hreal : volume.real S ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle
    simpa [Measure.real] using this
  have hgS : AEStronglyMeasurable g (volume.restrict S) := (hg.mono hS).aestronglyMeasurable hSm
  have hnS := hn.mono_set hS
  have hsq : IntegrableOn (fun s => ‖g s‖ ^ 2) S := by
    refine Integrable.mono' (hnS.const_mul (r ^ a)⁻¹) (hgS.norm.pow 2) ?_
    refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), inv_mul_eq_div, le_div_iff₀ hra]
    exact mul_le_mul_of_nonneg_left (hrS s hs) (sq_nonneg _)
  obtain ⟨h1, h2⟩ := cs hreal hfin hgS hsq
  refine ⟨h1, ?_⟩
  calc ‖∫ s in S, g s‖ ^ 2 * r ^ a ≤ (∫ s in S, ‖g s‖ ^ 2) * r ^ a := mul_le_mul_of_nonneg_right h2 hra.le
    _ = ∫ s in S, ‖g s‖ ^ 2 * r ^ a := (integral_mul_const _ _).symm
    _ ≤ ∫ s in S, ‖g s‖ ^ 2 * s ^ a :=
        setIntegral_mono_on (hsq.mul_const _) hnS hSm fun s hs => mul_le_mul_of_nonneg_left (hrS s hs) (sq_nonneg _)
    _ ≤ ∫ s in Ioo (0 : ℝ) 1, ‖g s‖ ^ 2 * s ^ a := by
        refine setIntegral_mono_set hn ?_ hS.eventuallyLE
        refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
        exact mul_nonneg (sq_nonneg _) (zpow_pos hs.1 a).le

lemma primitive {a : ℤ} {g : ℝ → V} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo 0 1))
    (hn : IntegrableOn (fun r => ‖g r‖ ^ 2 * r ^ a) (Ioo 0 1)) :
    ∃ f : ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo 0 1) ∧ IntegrableOn (fun r => ‖f r‖ ^ 2 * r ^ a) (Ioo 0 1) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g r) r := by
  have hgc := hg.continuousOn
  have key : ∃ b : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, IntervalIntegrable g volume b r ∧
      ‖∫ s in b..r, g s‖ ^ 2 * r ^ a ≤ ∫ s in Ioo (0 : ℝ) 1, ‖g s‖ ^ 2 * s ^ a := by
    rcases le_or_gt 0 a with ha | ha
    · refine ⟨1, fun r hr => ?_⟩
      have h := estimate hgc hn (S := Ioo r 1) measurableSet_Ioo (Ioo_subset_Ioo_left hr.1.le) hr
        fun s hs => zpow_le_zpow_left₀ ha hr.1.le hs.1.le
      refine ⟨?_, ?_⟩
      · refine IntervalIntegrable.symm ?_
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2.le, integrableOn_Ioc_iff_integrableOn_Ioo]
        exact h.1
      · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hr.2.le, integral_Ioc_eq_integral_Ioo]
        exact h.2
    · refine ⟨0, fun r hr => ?_⟩
      have h := estimate hgc hn (S := Ioo 0 r) measurableSet_Ioo (Ioo_subset_Ioo_right hr.2.le) hr (fun s hs => by
        obtain ⟨b, hb⟩ : ∃ b : ℤ, a = -b := ⟨-a, by ring⟩
        have hb0 : 0 ≤ b := by omega
        rw [hb, zpow_neg, zpow_neg]
        exact inv_anti₀ (zpow_pos hs.1 b) (zpow_le_zpow_left₀ hb0 hs.1.le hs.2.le))
      refine ⟨?_, ?_⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le, integrableOn_Ioc_iff_integrableOn_Ioo]
        exact h.1
      · rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
        exact h.2
  obtain ⟨b, hb⟩ := key
  have hder : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => ∫ s in b..r, g s) (g r) r := by
    intro r hr
    exact intervalIntegral.integral_hasDerivAt_right (hb r hr).1
      (hgc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hgc.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hcont : ContinuousOn (fun r => ∫ s in b..r, g s) (Ioo 0 1) := fun r hr => (hder r hr).continuousAt.continuousWithinAt
  refine ⟨fun r => ∫ s in b..r, g s, ?_, ?_, hder⟩
  · refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨fun r hr => (hder r hr).differentiableAt.differentiableWithinAt, ?_⟩
    exact hg.congr fun r hr => (hder r hr).deriv
  · have hz : ContinuousOn (fun r : ℝ => r ^ a) (Ioo 0 1) := fun r hr =>
      (continuousAt_zpow₀ r a (Or.inl hr.1.ne')).continuousWithinAt
    have hfin : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by simp
    have hK : IntegrableOn (fun _ : ℝ => ∫ s in Ioo (0 : ℝ) 1, ‖g s‖ ^ 2 * s ^ a) (Ioo 0 1) volume := integrableOn_const hfin
    refine Integrable.mono' hK
      (((hcont.norm.pow 2).mul hz).aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (zpow_pos hr.1 a).le)]
    exact (hb r hr).2

end OMA.P_mo_478301

open OMA.S_mo_478301 OMA.P_mo_478301 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_478301.main := by
  intro V _ _ _ m i
  refine ⟨fun f hf hd hn => ?_, fun him v => ?_, fun g hg hn => primitive hg hn⟩
  · obtain ⟨v, hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (hf.differentiableOn (by simp)) (fun r hr => hd r hr)
    refine ⟨v, hv, fun hmi => ?_⟩
    by_contra hne
    have h1 : IntegrableOn (fun r : ℝ => ‖v‖ ^ 2 * r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) (Ioo 0 1) := by
      refine IntegrableOn.congr_fun hn (fun r hr => ?_) measurableSet_Ioo
      show ‖f r‖ ^ 2 * _ = _
      rw [hv r hr]
    have h2 := (const_norm_iff m i (‖v‖ ^ 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).1 h1
    omega
  · by_cases hv : v = 0
    · subst hv
      have : (fun r : ℝ => ‖(0 : V)‖ ^ 2 * r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) = fun _ => 0 := by
        funext r; simp
      show IntegrableOn (fun r : ℝ => ‖(0 : V)‖ ^ 2 * r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) (Ioo 0 1)
      rw [this]
      exact integrableOn_zero
    · exact (const_norm_iff m i (‖v‖ ^ 2) (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))).2 him
