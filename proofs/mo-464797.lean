import OMAStatements.S_mo_464797

-- Credit: @CydeWeys, original Lean proof in #110186.
-- Source: https://mathoverflow.net/a/466059 by an_ordinary_mathematician.

/-!
# The scaled diagonal projections do not span the operator-valued L² space

As in the source answer, test against an off-diagonal rank-one operator at each
nonzero parameter. This pointwise orthogonality passes to L² limits along an
almost everywhere convergent subsequence. It suffices to test density on the
countably many constant matrix units restricted to [1, 2], so no measurability
of the varying off-diagonal operator is needed.
-/

noncomputable section

open MeasureTheory Complex Filter OMA.S_mo_464797
open scoped InnerProductSpace ENNReal Topology

private lemma inner_HSOp_eq (e : HilbertBasis ℕ ℂ L2R) (S T : HSOp e) :
    inner ℂ S T = ∑' n : ℕ, inner ℂ (S.toCLM (e n)) (T.toCLM (e n)) := rfl

private lemma map_mul_left_vol {a : ℝ} (ha : a ≠ 0) :
    Measure.map (fun x : ℝ => a * x) volume = ENNReal.ofReal |a⁻¹| • volume := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul a) hs, Real.volume_preimage_mul_left ha,
    Measure.smul_apply, smul_eq_mul]

private lemma norm_scaleVec {a : ℝ} (ha : a ≠ 0) (v : L2R) : ‖scaleVec a v‖ = ‖v‖ := by
  have hcoe : (scaleVec a v : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => (Real.sqrt |a| : ℂ) * v (a * x) := by
    unfold scaleVec
    rw [dif_neg ha]
    exact MemLp.coeFn_toLp _
  rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
  have hm : AEMeasurable (fun x : ℝ => a * x) volume := (measurable_const_mul a).aemeasurable
  have h0 : (fun x : ℝ => (Real.sqrt |a| : ℂ) * v (a * x)) =
      (Real.sqrt |a| : ℂ) • ((v : ℝ → ℂ) ∘ (fun x : ℝ => a * x)) := rfl
  rw [h0, eLpNorm_const_smul,
    ← eLpNorm_map_measure (Lp.stronglyMeasurable v).aestronglyMeasurable hm,
    map_mul_left_vol ha, eLpNorm_smul_measure_of_ne_zero (by simp [ha]), smul_eq_mul, ← mul_assoc]
  have h1 : ‖((Real.sqrt |a| : ℝ) : ℂ)‖ₑ * ENNReal.ofReal |a⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hp, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (abs_nonneg _),
      abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr ha), Real.sqrt_one, ENNReal.ofReal_one]
  rw [h1, one_mul, Lp.norm_def]

private def scaleVecLinear (a : ℝ) : L2R →ₗ[ℂ] L2R where
  toFun := scaleVec a
  map_add' u v := by
    by_cases ha : a = 0
    · simp [scaleVec, ha]
    · unfold scaleVec
      rw [dif_neg ha, dif_neg ha, dif_neg ha]
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
        ⟨measurable_const_mul a, by rw [map_mul_left_vol ha]; exact Measure.smul_absolutelyContinuous⟩
      have huv : (fun x => u (a * x) + v (a * x)) =ᵐ[volume] (fun x => (u + v : L2R) (a * x)) :=
        (hq.ae (Lp.coeFn_add u v)).mono fun x hx => hx.symm
      refine EventuallyEq.trans ?_
        (EventuallyEq.add (MemLp.coeFn_toLp _).symm (MemLp.coeFn_toLp _).symm)
      filter_upwards [huv] with x hx
      show ((Real.sqrt |a| : ℝ) : ℂ) * (u + v : L2R) (a * x) =
        ((Real.sqrt |a| : ℝ) : ℂ) * u (a * x) + ((Real.sqrt |a| : ℝ) : ℂ) * v (a * x)
      rw [← hx, mul_add]
  map_smul' c u := by
    by_cases ha : a = 0
    · simp [scaleVec, ha]
    · unfold scaleVec
      rw [dif_neg ha, dif_neg ha, RingHom.id_apply]
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
      have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
        ⟨measurable_const_mul a, by rw [map_mul_left_vol ha]; exact Measure.smul_absolutelyContinuous⟩
      have hcu : (fun x => c * u (a * x)) =ᵐ[volume] (fun x => (c • u : L2R) (a * x)) :=
        (hq.ae (Lp.coeFn_smul c u)).mono fun x hx => hx.symm
      refine EventuallyEq.trans ?_ ((MemLp.coeFn_toLp _).const_smul c).symm
      filter_upwards [hcu] with x hx
      show ((Real.sqrt |a| : ℝ) : ℂ) * (c • u : L2R) (a * x) =
        c * (((Real.sqrt |a| : ℝ) : ℂ) * u (a * x))
      rw [← hx]; ring

private lemma inner_scaleVec {a : ℝ} (ha : a ≠ 0) (u v : L2R) :
    inner ℂ (scaleVec a u) (scaleVec a v) = inner ℂ u v := by
  let L : L2R →ₗᵢ[ℂ] L2R := ⟨scaleVecLinear a, fun x => norm_scaleVec ha x⟩
  exact L.inner_map_map u v

private lemma inner_rankOneOp (e : HilbertBasis ℕ ℂ L2R) (x₁ y₁ x₂ y₂ : L2R) :
    inner ℂ (rankOneOp e x₁ y₁) (rankOneOp e x₂ y₂) = inner ℂ y₂ y₁ * inner ℂ x₁ x₂ := by
  rw [inner_HSOp_eq]
  have h : (fun n : ℕ => inner ℂ ((rankOneOp e x₁ y₁).toCLM (e n))
      ((rankOneOp e x₂ y₂).toCLM (e n))) =
      fun n : ℕ => (inner ℂ y₂ (e n) * inner ℂ (e n) y₁) * inner ℂ x₁ x₂ := by
    ext n
    simp only [rankOneOp, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      ← inner_conj_symm (e n) y₁]
    ring
  rw [h, tsum_mul_right, e.tsum_inner_mul_inner]

private lemma l2_secondCountable : SecondCountableTopology L2R := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact inferInstance

private lemma orthonormal_countable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [SecondCountableTopology E] {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have hpick : ∀ i : ι, ∃ d ∈ D, dist (v i) d < Real.sqrt 2 / 2 := fun i =>
    Metric.mem_closure_iff.mp (hDd.closure_eq ▸ Set.mem_univ (v i)) (Real.sqrt 2 / 2) (by positivity)
  choose d hd hdist using hpick
  have : Countable D := hDc.to_subtype
  refine Function.Injective.countable (f := fun i => (⟨d i, hd i⟩ : D)) ?_
  intro i j hij
  by_contra hne
  have hdd : d i = d j := congrArg Subtype.val hij
  have h1 : dist (v i) (v j) < Real.sqrt 2 := calc
    dist (v i) (v j) ≤ dist (v i) (d i) + dist (d i) (v j) := dist_triangle _ _ _
    _ = dist (v i) (d i) + dist (v j) (d j) := by rw [dist_comm (d i) (v j), ← hdd]
    _ < Real.sqrt 2 / 2 + Real.sqrt 2 / 2 := add_lt_add (hdist i) (hdist j)
    _ = Real.sqrt 2 := add_halves _
  have h2 : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℂ]
    simp [hv.1 i, hv.1 j, hv.2 hne]
    norm_num
  have h3 : dist (v i) (v j) ^ 2 < (Real.sqrt 2) ^ 2 :=
    pow_lt_pow_left₀ h1 dist_nonneg (by norm_num)
  rw [Real.sq_sqrt (by norm_num), h2] at h3
  exact lt_irrefl 2 h3

private def icoLp (a b : ℝ) : L2R :=
  indicatorConstLp 2 (measurableSet_Ico : MeasurableSet (Set.Ico a b))
    (by rw [Real.volume_Ico]; simp) (1 : ℂ)

private lemma orthonormal_unitIco :
    Orthonormal ℂ (fun n : ℕ => icoLp (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
  rw [orthonormal_iff_ite]
  intro m n
  split_ifs with hmn
  · subst hmn
    have hnorm : ‖icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ)‖ = 1 := by
      rw [icoLp, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, Measure.real_def,
        Real.volume_Ico]
      have hsub : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hsub, ENNReal.ofReal_one, ENNReal.toReal_one, Real.one_rpow, one_mul]
    exact inner_self_eq_one_of_norm_eq_one hnorm
  · rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume)
        (s := Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ))
        (hs := measurableSet_Ico) (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := volume)
        (s := Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ))
        (hs := measurableSet_Ico) (hμs := by rw [Real.volume_Ico]; simp) (c := (1 : ℂ))] with x hxm hxn
    change inner ℂ ((icoLp (m : ℝ) ((m + 1 : ℕ) : ℝ)) x)
      ((icoLp (n : ℝ) ((n + 1 : ℕ) : ℝ)) x) = 0
    simp only [icoLp] at hxm hxn ⊢
    rw [hxm, hxn]
    by_cases hx1 : x ∈ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)
    · have hx2 : x ∉ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
        intro hx2
        rcases lt_or_gt_of_ne hmn with h | h
        · have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          linarith [hx1.2, hx2.1]
        · have hcast : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          linarith [hx2.2, hx1.1]
      rw [Set.indicator_of_notMem hx2, inner_zero_right]
    · rw [Set.indicator_of_notMem hx1, inner_zero_left]

-- The statement quantifies over bases indexed by ℕ. Extend the indicators
-- only to certify existence. The argument below works for any such basis.
private lemma exists_basis : Nonempty (HilbertBasis ℕ ℂ L2R) := by
  let u : ℕ → L2R := fun n => icoLp (n : ℝ) ((n + 1 : ℕ) : ℝ)
  have hu : Orthonormal ℂ u := orthonormal_unitIco
  have hu_inj := hu.linearIndependent.injective
  obtain ⟨w, b, hsub, -⟩ := Orthonormal.exists_hilbertBasis_extension hu.toSubtypeRange
  have : SecondCountableTopology L2R := l2_secondCountable
  have hw_count : Countable w := orthonormal_countable b.orthonormal
  have hw_inf : Infinite w :=
    ((Set.infinite_range_of_injective hu_inj).mono hsub).to_subtype
  let σ : ℕ ≃ w :=
    (@Denumerable.eqv w (@Denumerable.ofEncodableOfInfinite w (Encodable.ofCountable w) hw_inf)).symm
  have hv_ortho : Orthonormal ℂ (fun n : ℕ => b (σ n)) := b.orthonormal.comp _ σ.injective
  have hv_span : ⊤ ≤ (Submodule.span ℂ (Set.range (fun n : ℕ => b (σ n)))).topologicalClosure := by
    have hr : Set.range (fun n : ℕ => b (σ n)) = Set.range b :=
      Set.ext fun x => ⟨fun ⟨n, hn⟩ => ⟨σ n, hn⟩, fun ⟨y, hy⟩ => ⟨σ.symm y, by simpa using hy⟩⟩
    rw [hr, b.dense_span]
  exact ⟨HilbertBasis.mk hv_ortho hv_span⟩

private def testOp (e : HilbertBasis ℕ ℂ L2R) (t : ℝ) : HSOp e :=
  rankOneOp e (scaleVec t (e 0)) (scaleVec t (e 1))

private lemma test_span (e : HilbertBasis ℕ ℂ L2R)
    (F : Lp (HSOp e) 2 (volume : Measure ℝ)) (hF : F ∈ ⨆ n, HSubspace e n) :
    ∀ᵐ t ∂volume, t ≠ 0 → inner ℂ (testOp e t) (F t) = 0 := by
  refine Submodule.iSup_induction (HSubspace e)
    (motive := fun G => ∀ᵐ t ∂volume, t ≠ 0 → inner ℂ (testOp e t) (G t) = 0)
    hF ?_ ?_ ?_
  · rintro n G ⟨f, hf⟩
    filter_upwards [hf] with t ht
    intro hne
    simp only [ht, testOp, projOp, inner_smul_right, inner_rankOneOp, inner_scaleVec hne]
    by_cases hn : n = 0
    · subst n
      rw [e.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), zero_mul, mul_zero]
    · rw [e.orthonormal.2 (Ne.symm hn), mul_zero, mul_zero]
  · filter_upwards [Lp.coeFn_zero (HSOp e) 2 volume] with t ht
    intro _
    rw [ht, Pi.zero_apply, inner_zero_right]
  · intro G H hg hh
    filter_upwards [hg, hh, Lp.coeFn_add G H] with t ht hu hsum
    intro hne
    rw [hsum, Pi.add_apply, inner_add_right, ht hne, hu hne, add_zero]

private lemma test_closure (e : HilbertBasis ℕ ℂ L2R)
    (hd : (⨆ n, HSubspace e n).topologicalClosure = ⊤)
    (F : Lp (HSOp e) 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂volume, t ≠ 0 → inner ℂ (testOp e t) (F t) = 0 := by
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((Submodule.dense_iff_topologicalClosure_eq_top.mpr hd) F)
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ t ∂volume, ∀ n : ℕ, t ≠ 0 → inner ℂ (testOp e t) (g n t) = 0 :=
    ae_all_iff.mpr fun n => test_span e (g n) (hg n)
  filter_upwards [hall, hφ] with t ht hconv
  intro hne
  have hinner : Tendsto (fun n => inner ℂ (testOp e t) (g (φ n) t))
      atTop (𝓝 (inner ℂ (testOp e t) (F t))) :=
    tendsto_const_nhds.inner hconv
  exact tendsto_nhds_unique hinner (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (ht (φ n) hne).symm))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464797.main) := by
  intro hmain
  obtain ⟨e⟩ := exists_basis
  let I := Set.Icc (1 : ℝ) 2
  have hI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
  have hpos : volume I ≠ 0 := by norm_num [I, Real.volume_Icc]
  -- A single parameter in I works for every matrix unit by countability.
  have heach (i j : ℕ) : ∀ᵐ t ∂volume, t ∈ I →
      inner ℂ (testOp e t) (rankOneOp e (e i) (e j)) = 0 := by
    let A := rankOneOp e (e i) (e j)
    have hg := test_closure e (hmain e) (indicatorConstLp 2 measurableSet_Icc hI A)
    filter_upwards [hg, indicatorConstLp_coeFn_mem (p := 2) (hs := measurableSet_Icc)
      (hμs := hI) (c := A)] with t hz ht
    intro htI
    have hne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one htI.1)
    have h := hz hne
    rw [ht htI] at h
    exact h
  have hall : ∀ᵐ t ∂volume, ∀ i j : ℕ, t ∈ I →
      inner ℂ (testOp e t) (rankOneOp e (e i) (e j)) = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (heach i)
  obtain ⟨t, ht, hz⟩ := ((frequently_ae_mem_iff.mpr hpos).and_eventually hall).exists
  have hne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  -- Both scaled unit vectors have a nonzero coordinate by Parseval.
  have pick (k : ℕ) : ∃ i : ℕ, inner ℂ (scaleVec t (e k)) (e i) *
      inner ℂ (e i) (scaleVec t (e k)) ≠ 0 := by
    by_contra! hzero
    have hnorm : ‖scaleVec t (e k)‖ = 1 := (norm_scaleVec hne _).trans (e.orthonormal.1 k)
    have h := e.tsum_inner_mul_inner (scaleVec t (e k)) (scaleVec t (e k))
    rw [inner_self_eq_one_of_norm_eq_one hnorm] at h
    exact zero_ne_one (by simpa only [hzero, tsum_zero] using h : (0 : ℂ) = 1)
  obtain ⟨i, hi⟩ := pick 0
  obtain ⟨j, hj⟩ := pick 1
  have h := hz i j ht
  rw [testOp, inner_rankOneOp] at h
  rcases mul_eq_zero.mp h with h | h
  · exact hj (by rw [h, mul_zero])
  · exact hi (by rw [h, zero_mul])

end
