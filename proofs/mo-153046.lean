import OMAStatements.S_mo_153046

/-!
# Disproof of MathOverflow 153046 (Question 2: smooth submersions of Hilbert manifolds)

We refute the conjunction `Question1 ∧ Question2` by disproving `Question2` on the
separable infinite-dimensional real Hilbert manifold `M = N = H = ℓ²(ℕ, ℝ)` (`HilbertModel`).

Take `f = id : H → H` and `g = leftShift : H → H`, defined by `(leftShift x) n = x (n + 1)`.
Both are bounded linear maps with surjective differential everywhere (`leftShift` has the
right shift as a right inverse), hence smooth submersions, and they are smoothly homotopic
via the affine homotopy `H(t, x) = (1 - t) • x + t • leftShift x`.

If a smooth isotopy `F : U × H → H` through smooth submersions existed on an open
neighborhood `U` of `[0, 1]`, then `T(t) = d(F_t)_0 : H →L[ℝ] H` would be a continuous path
of surjective bounded linear operators on `[0, 1]` with `T(0) = id` (bijective) and
`T(1) = leftShift` (non-injective, since `e₀ ∈ ker(leftShift)`). We show that the set
`S = {t ∈ [0, 1] | Bijective (T t)}` is clopen in `[0, 1]`:
- Openness follows from openness of the unit group in the Banach algebra `H →L[ℝ] H`.
- Closedness follows because any surjective `T(t₀)` on a Hilbert space has a bounded right
  inverse `R` (via the orthogonal complement of `ker(T(t₀))` and the open mapping theorem);
  if `t₀ ∈ closure S`, then `T(t) * R` is invertible for some `t ∈ S` near `t₀`, which forces
  `R` to be surjective and hence `T(t₀)` to be injective.

By connectedness of `[0, 1]`, `0 ∈ S` implies `1 ∈ S`, contradicting non-injectivity of
`leftShift`.
-/

open scoped Manifold ContDiff

namespace MO153046Proof

open OMA.S_mo_153046

private abbrev H := HilbertModel

private lemma memℓp_leftShift (x : H) : Memℓp (fun n : ℕ => x (n + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp x.2
  exact (summable_nat_add_iff 1).mpr hx

private lemma memℓp_rightShift (x : H) :
    Memℓp (fun n : ℕ => match n with | 0 => (0 : ℝ) | k + 1 => x k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp x.2
  exact (summable_nat_add_iff 1).mp hx

private def leftShiftFun (x : H) : H :=
  ⟨fun n => x (n + 1), memℓp_leftShift x⟩

private def rightShiftFun (x : H) : H :=
  ⟨fun n => match n with | 0 => 0 | k + 1 => x k, memℓp_rightShift x⟩

private lemma norm_leftShiftFun_le (x : H) : ‖leftShiftFun x‖ ≤ ‖x‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  have hx : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).mp x.2
  have hle : ∑' n : ℕ, ‖(leftShiftFun x) n‖ ^ (2 : ENNReal).toReal ≤
      ∑' n : ℕ, ‖x n‖ ^ (2 : ENNReal).toReal := by
    have hsplit : ∑' n : ℕ, ‖x n‖ ^ (2 : ENNReal).toReal =
        ‖x 0‖ ^ (2 : ENNReal).toReal + ∑' n : ℕ, ‖x (n + 1)‖ ^ (2 : ENNReal).toReal :=
      hx.tsum_eq_zero_add
    have h0 : 0 ≤ ‖x 0‖ ^ (2 : ENNReal).toReal := Real.rpow_nonneg (norm_nonneg _) _
    change ∑' n : ℕ, ‖x (n + 1)‖ ^ (2 : ENNReal).toReal ≤ _
    linarith
  exact Real.rpow_le_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hle
    (by positivity)

private def leftShiftLM : H →ₗ[ℝ] H where
  toFun := leftShiftFun
  map_add' x y := by ext n; rfl
  map_smul' c x := by ext n; rfl

private noncomputable def leftShift : H →L[ℝ] H :=
  leftShiftLM.mkContinuous 1 (fun x => by simpa [leftShiftLM] using norm_leftShiftFun_le x)

private lemma leftShift_surjective : Function.Surjective leftShift := by
  intro x
  refine ⟨rightShiftFun x, ?_⟩
  ext n
  rfl

private lemma leftShift_not_injective : ¬ Function.Injective leftShift := by
  intro hinj
  let e0 : H := lp.single 2 (0 : ℕ) (1 : ℝ)
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have hval : (e0 : ℕ → ℝ) 0 = (0 : H) 0 := congrArg (fun z : H => z 0) h0
    simp [e0] at hval
  have hshift0 : leftShift e0 = 0 := by
    ext n
    change e0 (n + 1) = 0
    simp [e0]
  exact he0_ne (hinj (hshift0.trans (map_zero leftShift).symm))

private lemma contMDiffOn_prod_iff_contDiffOn {s : Set (ℝ × H)} {F : ℝ × H → H} :
    @ContMDiffOn ℝ _ (ℝ × H) _ _ (ModelProd ℝ H) _ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, H)) (ℝ × H) _
      (@prodChartedSpace ℝ _ ℝ _ (chartedSpaceSelf ℝ) H _ H _ (chartedSpaceSelf H))
      H _ _ H _ 𝓘(ℝ, H) H _ (chartedSpaceSelf H) ∞ F s ↔
    ContDiffOn ℝ ∞ F s := by
  let : ChartedSpace H H := chartedSpaceSelf H
  let : ChartedSpace ℝ ℝ := chartedSpaceSelf ℝ
  rw [contMDiffOn_iff]
  constructor
  · rintro ⟨_, hcd⟩
    have h0 := hcd (0, 0) (F (0, 0))
    simpa [extChartAt_prod, extChartAt_model_space_eq_id, chartAt_self_eq,
      Function.comp_def] using h0
  · intro hcd
    refine ⟨hcd.continuousOn, fun x y => ?_⟩
    simpa [extChartAt_prod, extChartAt_model_space_eq_id, chartAt_self_eq,
      Function.comp_def] using hcd

private lemma isSmoothSubmersion_of_clm (L : H →L[ℝ] H) (hsurj : Function.Surjective L) :
    @IsSmoothSubmersion H H _ (chartedSpaceSelf H) _ (chartedSpaceSelf H) (L : H → H) := by
  let : ChartedSpace H H := chartedSpaceSelf H
  refine ⟨?_, ?_⟩
  · rw [contMDiff_iff_contDiff]
    exact L.contDiff
  · intro x
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact hsurj

private lemma smoothlyHomotopic_id_leftShift :
    @SmoothlyHomotopic H H _ (chartedSpaceSelf H) _ (chartedSpaceSelf H)
      (id : H → H) (leftShift : H → H) := by
  let : ChartedSpace H H := chartedSpaceSelf H
  let : ChartedSpace ℝ ℝ := chartedSpaceSelf ℝ
  refine ⟨fun p : ℝ × H => (1 - p.1) • p.2 + p.1 • leftShift p.2, ?_, ?_, ?_⟩
  · rw [← contMDiffOn_univ, contMDiffOn_prod_iff_contDiffOn, contDiffOn_univ]
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × H => (1 - p.1) • p.2) :=
      (contDiff_const.sub contDiff_fst).smul contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × H => p.1 • leftShift p.2) :=
      contDiff_fst.smul (leftShift.contDiff.comp contDiff_snd)
    exact h1.add h2
  · intro x
    simp
  · intro x
    simp

private lemma secondCountable_H : SecondCountableTopology H := by
  have : TopologicalSpace.SeparableSpace H := by
    let emb : (ℕ →₀ ℚ) → H := fun f =>
      f.sum (fun n q => lp.single 2 n (q : ℝ))
    refine ⟨Set.range emb, Set.countable_range emb, ?_⟩
    rw [Metric.dense_iff]
    intro x ε hε
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have htail : Filter.Tendsto
        (fun N : ℕ => ∑' n : ℕ, ‖x (n + N)‖ ^ (2 : ENNReal).toReal)
        Filter.atTop (nhds 0) :=
      tendsto_sum_nat_add (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal)
    have hε2 : 0 < (ε / 2) ^ (2 : ℝ) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail _ hε2
    have hN_le : ∑' n : ℕ, ‖x (n + N)‖ ^ (2 : ENNReal).toReal < (ε / 2) ^ (2 : ℝ) := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)] at this
      exact this
    have hq_ex : ∀ n : ℕ, ∃ q : ℚ, |x n - (q : ℝ)| < (ε / 2) / (N + 1 : ℝ) := by
      intro n
      have hpos : (0 : ℝ) < (ε / 2) / (N + 1 : ℝ) := by positivity
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (x n) hpos)
      refine ⟨q, ?_⟩
      rw [abs_lt]
      constructor <;> linarith
    choose q hq using hq_ex
    let f : ℕ →₀ ℚ := Finsupp.onFinset (Finset.range N) (fun n => if n < N then q n else 0)
      (fun n hn => by
        by_contra h
        exact hn (if_neg (by simpa [Finset.mem_range] using h)))
    refine ⟨emb f, ?_, ⟨f, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hemb_apply : ∀ n : ℕ, (emb f) n = if n < N then (q n : ℝ) else 0 := by
      intro n
      have hsum_apply : ∀ (s : Finset ℕ) (g : ℕ → ℚ),
          ((∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (g i : ℝ)) : H) n =
            ∑ i ∈ s, (lp.single (E := fun _ : ℕ => ℝ) 2 i (g i : ℝ) : H) n := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
      change (f.sum fun i r => lp.single (E := fun _ : ℕ => ℝ) 2 i (r : ℝ)) n = _
      rw [Finsupp.sum, hsum_apply]
      by_cases hn : n ∈ f.support
      · rw [Finset.sum_eq_single n]
        · have hnlt : n < N := by
            by_contra hge
            have : f n = 0 := by simp [f, hge]
            exact (Finsupp.mem_support_iff.mp hn) this
          simp [f, hnlt]
        · intro b _ hbn
          simp [lp.single_apply, hbn.symm]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · have hfn : f n = 0 := Finsupp.notMem_support_iff.mp hn
          by_cases hnlt : n < N
          · simp [f, hnlt] at hfn
            simp [hnlt, hfn]
          · simp [hnlt]
        · intro b hb
          have hbn : b ≠ n := fun h => hn (h ▸ hb)
          simp [lp.single_apply, hbn.symm]
    have hdiff_sum : Summable (fun n : ℕ => ‖(emb f - x) n‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff hp).mp (emb f - x).2
    rw [lp.norm_eq_tsum_rpow hp]
    have hsplit := hdiff_sum.sum_add_tsum_nat_add N
    have htail_eq : ∑' n : ℕ, ‖(emb f - x) (n + N)‖ ^ (2 : ENNReal).toReal =
        ∑' n : ℕ, ‖x (n + N)‖ ^ (2 : ENNReal).toReal := by
      congr 1; ext n
      have hge : ¬ (n + N < N) := by omega
      simp [hemb_apply, hge]
    have hhead_le : ∑ n ∈ Finset.range N, ‖(emb f - x) n‖ ^ (2 : ENNReal).toReal ≤
        (ε / 2) ^ (2 : ℝ) := by
      have hterm : ∀ n ∈ Finset.range N,
          ‖(emb f - x) n‖ ^ (2 : ENNReal).toReal ≤ ((ε / 2) / (N + 1 : ℝ)) ^ (2 : ℝ) := by
        intro n hn
        have hnlt : n < N := Finset.mem_range.mp hn
        have hlt : ‖(emb f - x) n‖ ≤ (ε / 2) / (N + 1 : ℝ) := by
          have : (emb f - x) n = (q n : ℝ) - x n := by simp [hemb_apply, hnlt]
          rw [this, Real.norm_eq_abs, abs_sub_comm]
          exact (hq n).le
        exact Real.rpow_le_rpow (norm_nonneg _) hlt (by norm_num)
      calc ∑ n ∈ Finset.range N, ‖(emb f - x) n‖ ^ (2 : ENNReal).toReal
          ≤ ∑ _n ∈ Finset.range N, ((ε / 2) / (N + 1 : ℝ)) ^ (2 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (N : ℝ) * (((ε / 2) / (N + 1 : ℝ)) ^ (2 : ℝ)) := by simp
        _ ≤ (N + 1 : ℝ) ^ (2 : ℝ) * (((ε / 2) / (N + 1 : ℝ)) ^ (2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
            have : (N : ℝ) ≤ (N + 1 : ℝ) ^ (2 : ℕ) := by nlinarith
            simpa using this
        _ = (ε / 2) ^ (2 : ℝ) := by
            have hpos : (0 : ℝ) < N + 1 := by positivity
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            field_simp
    have htotal : ∑' n : ℕ, ‖(emb f - x) n‖ ^ (2 : ENNReal).toReal < ε ^ (2 : ℝ) := by
      rw [← hsplit, htail_eq]
      have h1 : (ε / 2) ^ (2 : ℝ) + (ε / 2) ^ (2 : ℝ) < ε ^ (2 : ℝ) := by
        norm_cast
        nlinarith
      linarith
    calc (∑' n : ℕ, ‖(emb f - x) n‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal)
        < (ε ^ (2 : ℝ)) ^ (1 / (2 : ENNReal).toReal) :=
          Real.rpow_lt_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
            htotal (by norm_num)
      _ = ε := by
          rw [← Real.rpow_mul hε.le]
          norm_num
  exact UniformSpace.secondCountable_of_separable H

private lemma bijective_iff_isUnit_clm (A : H →L[ℝ] H) :
    Function.Bijective A ↔ IsUnit A := by
  constructor
  · intro hbij
    let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    refine ⟨⟨A, (e.symm : H →L[ℝ] H), ?_, ?_⟩, rfl⟩
    · exact ContinuousLinearMap.ext fun x => e.apply_symm_apply x
    · exact ContinuousLinearMap.ext fun x => e.symm_apply_apply x
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : ((↑u⁻¹ : H →L[ℝ] H) * (u : H →L[ℝ] H)) = 1 := u.inv_mul
      calc x = (1 : H →L[ℝ] H) x := rfl
        _ = ((↑u⁻¹ : H →L[ℝ] H) * (u : H →L[ℝ] H)) x := by rw [h1]
        _ = (↑u⁻¹ : H →L[ℝ] H) ((u : H →L[ℝ] H) x) := rfl
        _ = (↑u⁻¹ : H →L[ℝ] H) ((u : H →L[ℝ] H) y) := by rw [hxy]
        _ = ((↑u⁻¹ : H →L[ℝ] H) * (u : H →L[ℝ] H)) y := rfl
        _ = (1 : H →L[ℝ] H) y := by rw [h1]
        _ = y := rfl
    · intro y
      refine ⟨(↑u⁻¹ : H →L[ℝ] H) y, ?_⟩
      have h1 : ((u : H →L[ℝ] H) * (↑u⁻¹ : H →L[ℝ] H)) = 1 := u.mul_inv
      calc (u : H →L[ℝ] H) ((↑u⁻¹ : H →L[ℝ] H) y)
          = ((u : H →L[ℝ] H) * (↑u⁻¹ : H →L[ℝ] H)) y := rfl
        _ = (1 : H →L[ℝ] H) y := by rw [h1]
        _ = y := rfl

private lemma exists_right_inv_of_surjective (A : H →L[ℝ] H) (hsurj : Function.Surjective A) :
    ∃ R : H →L[ℝ] H, A * R = 1 := by
  let K : Submodule ℝ H := LinearMap.ker A.toLinearMap
  have hK_closed : IsClosed (K : Set H) := by
    have : (K : Set H) = A ⁻¹' {0} := rfl
    rw [this]
    exact isClosed_singleton.preimage A.continuous
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let A₀ : Kᗮ →L[ℝ] H := A.comp Kᗮ.subtypeL
  have hA₀_inj : Function.Injective A₀ := by
    intro u v huv
    have hsub : A (u.1 - v.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr huv
    have hmemK : u.1 - v.1 ∈ K := hsub
    have hmemO : u.1 - v.1 ∈ Kᗮ := Kᗮ.sub_mem u.2 v.2
    have hzero : u.1 - v.1 = 0 := by
      have : u.1 - v.1 ∈ K ⊓ Kᗮ := ⟨hmemK, hmemO⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hA₀_surj : Function.Surjective A₀ := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    let v : H := x - K.starProjection x
    have hv_mem : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    refine ⟨⟨v, hv_mem⟩, ?_⟩
    change A (x - K.starProjection x) = y
    have hk : A (K.starProjection x) = 0 := Submodule.starProjection_apply_mem K x
    rw [map_sub, hx, hk, sub_zero]
  let e₀ : Kᗮ ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective A₀
    (LinearMap.ker_eq_bot.mpr hA₀_inj) (LinearMap.range_eq_top.mpr hA₀_surj)
  refine ⟨Kᗮ.subtypeL.comp (e₀.symm : H →L[ℝ] Kᗮ), ?_⟩
  exact ContinuousLinearMap.ext fun y => e₀.apply_symm_apply y

private lemma not_smoothlyIsotopic_id_leftShift :
    ¬ @SmoothlyIsotopicThrough H H _ (chartedSpaceSelf H) _ (chartedSpaceSelf H)
        (@IsSmoothSubmersion H H _ (chartedSpaceSelf H) _ (chartedSpaceSelf H))
        (id : H → H) (leftShift : H → H) := by
  let : ChartedSpace H H := chartedSpaceSelf H
  let : ChartedSpace ℝ ℝ := chartedSpaceSelf ℝ
  rintro ⟨U, F, hU_open, hIcc_sub, hF_smooth, hF0, hF1, hF_sub⟩
  have hF_cd : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ) :=
    contMDiffOn_prod_iff_contDiffOn.mp hF_smooth
  let T : ℝ → (H →L[ℝ] H) := fun t => fderiv ℝ (fun x => F (t, x)) 0
  have hT_eq : ∀ t ∈ U, T t = (fderiv ℝ F (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ H) := by
    intro t ht
    have hmem : (t, (0 : H)) ∈ U ×ˢ Set.univ := ⟨ht, Set.mem_univ _⟩
    have hdiff : DifferentiableAt ℝ F (t, (0 : H)) :=
      (hF_cd.differentiableOn (by simp)).differentiableAt
        ((hU_open.prod isOpen_univ).mem_nhds hmem)
    have hlin : HasFDerivAt (fun x : H => (t, x)) (ContinuousLinearMap.inr ℝ ℝ H) 0 :=
      (hasFDerivAt_const t (0 : H)).prodMk (hasFDerivAt_id (0 : H))
    exact (hdiff.hasFDerivAt.comp (0 : H) hlin).fderiv
  have hF_fderiv_cont : ContinuousOn (fderiv ℝ F) (U ×ˢ Set.univ) :=
    hF_cd.continuousOn_fderiv_of_isOpen (hU_open.prod isOpen_univ) (by simp)
  have hT_contOn : ContinuousOn T (Set.Icc (0 : ℝ) 1) := by
    have hcomp_cont : ContinuousOn
        (fun t : ℝ => (fderiv ℝ F (t, (0 : H))).comp (ContinuousLinearMap.inr ℝ ℝ H))
        (Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t : ℝ => fderiv ℝ F (t, (0 : H))) (Set.Icc (0 : ℝ) 1) :=
        hF_fderiv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨hIcc_sub ht, Set.mem_univ _⟩)
      exact ((ContinuousLinearMap.compL ℝ H (ℝ × H) H).flip
        (ContinuousLinearMap.inr ℝ ℝ H)).continuous.comp_continuousOn h1
    exact hcomp_cont.congr (fun t ht => hT_eq t (hIcc_sub ht))
  have hT0 : T 0 = ContinuousLinearMap.id ℝ H := by
    have hfun : (fun x : H => F (0, x)) = id := funext hF0
    change fderiv ℝ (fun x : H => F (0, x)) 0 = _
    rw [hfun]
    exact fderiv_id
  have hT1 : T 1 = leftShift := by
    have hfun : (fun x : H => F (1, x)) = leftShift := funext hF1
    change fderiv ℝ (fun x : H => F (1, x)) 0 = _
    rw [hfun]
    exact leftShift.fderiv
  have hT_surj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Surjective (T t) := by
    intro t ht
    have hsub := (hF_sub t ht).2 0
    rwa [mfderiv_eq_fderiv] at hsub
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let T' : I → (H →L[ℝ] H) := fun t => T t.1
  have hT'_cont : Continuous T' := continuousOn_iff_continuous_domRestrict.mp hT_contOn
  let S : Set I := {t | Function.Bijective (T' t)}
  have hS_eq : S = T' ⁻¹' {A : H →L[ℝ] H | IsUnit A} := by
    ext t
    exact bijective_iff_isUnit_clm (T' t)
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact Units.isOpen.preimage hT'_cont
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro t₀ ht₀
    obtain ⟨R, hR⟩ := exists_right_inv_of_surjective (T' t₀) (hT_surj t₀.1 t₀.2)
    let φ : I → (H →L[ℝ] H) := fun t => T' t * R
    have hφ_cont : Continuous φ := hT'_cont.mul continuous_const
    have hV_open : IsOpen (φ ⁻¹' {A : H →L[ℝ] H | IsUnit A}) :=
      Units.isOpen.preimage hφ_cont
    have ht₀_V : t₀ ∈ φ ⁻¹' {A : H →L[ℝ] H | IsUnit A} := by
      change IsUnit (T' t₀ * R)
      rw [hR]
      exact isUnit_one
    obtain ⟨t, htV, htS⟩ := mem_closure_iff.mp ht₀ _ hV_open ht₀_V
    have hTR_bij : Function.Bijective (T' t * R) :=
      (bijective_iff_isUnit_clm (T' t * R)).mpr htV
    have hR_surj : Function.Surjective R := by
      intro x
      obtain ⟨y, hy⟩ := hTR_bij.2 (T' t x)
      exact ⟨y, htS.1 hy⟩
    have hT₀_inj : Function.Injective (T' t₀) := by
      intro x₁ x₂ hx
      obtain ⟨y₁, rfl⟩ := hR_surj x₁
      obtain ⟨y₂, rfl⟩ := hR_surj x₂
      have hy : y₁ = y₂ := by
        calc y₁ = (1 : H →L[ℝ] H) y₁ := rfl
          _ = (T' t₀ * R) y₁ := by rw [hR]
          _ = T' t₀ (R y₁) := rfl
          _ = T' t₀ (R y₂) := hx
          _ = (T' t₀ * R) y₂ := rfl
          _ = (1 : H →L[ℝ] H) y₂ := by rw [hR]
          _ = y₂ := rfl
      rw [hy]
    exact ⟨hT₀_inj, hT_surj t₀.1 t₀.2⟩
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h0_mem : (0 : ℝ) ∈ I := Set.left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ I := Set.right_mem_Icc.mpr zero_le_one
  have h0S : (⟨0, h0_mem⟩ : I) ∈ S := by
    change Function.Bijective (T 0)
    rw [hT0]
    exact Function.bijective_id
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, h0_mem⟩, h0S⟩
  have h1S : (⟨1, h1_mem⟩ : I) ∈ S := by
    rw [hS_univ]
    trivial
  have hbij1 : Function.Bijective leftShift := by
    change Function.Bijective (T 1) at h1S
    rwa [hT1] at h1S
  exact leftShift_not_injective hbij1.1

private lemma disproof_Q2 : ¬ Question2 := by
  intro hQ2
  let : ChartedSpace H H := chartedSpaceSelf H
  have : SecondCountableTopology H := secondCountable_H
  have hsub_id : IsSmoothSubmersion (id : H → H) :=
    isSmoothSubmersion_of_clm (ContinuousLinearMap.id ℝ H) Function.surjective_id
  have hsub_ls : IsSmoothSubmersion (leftShift : H → H) :=
    isSmoothSubmersion_of_clm leftShift leftShift_surjective
  exact not_smoothlyIsotopic_id_leftShift
    (@hQ2 H H _ _ _ (chartedSpaceSelf H) inferInstance
      _ _ _ (chartedSpaceSelf H) inferInstance
      id leftShift hsub_id hsub_ls smoothlyHomotopic_id_leftShift)

end MO153046Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153046.main) :=
  fun h => MO153046Proof.disproof_Q2 h.2
