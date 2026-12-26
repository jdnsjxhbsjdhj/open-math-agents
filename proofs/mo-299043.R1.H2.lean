import OMAReductions.R_mo_299043_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mo_299043_R1_H2

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

noncomputable section

open OMA.S_mo_299043

/-! ### Section 1: Basic properties of `speedMeasure 1` and `Lp ℝ 2 (speedMeasure 1)` -/

private lemma quartic_ge_abs_sub_one (x : ℝ) : |x| - 1 ≤ x ^ 4 / 4 := by
  have h1 : 0 ≤ (|x| ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
  have h3 : |x| ^ 4 = x ^ 4 := by
    have := sq_abs x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [this]
      _ = x ^ 4 := by ring
  nlinarith

private lemma integrable_speedDensity_one :
    Integrable (fun x : ℝ => Real.exp (-1 * x ^ 4 / 4)) volume := by
  have hdom : Integrable (fun x : ℝ => Real.exp 1 * Real.exp (-1 * |x|)) volume := by
    refine Integrable.const_mul ?_ _
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (1 * x)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine h2.congr_fun (fun x hx => ?_) measurableSet_Iic
      rw [abs_of_nonpos hx]; ring_nf
    · refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hq := quartic_ge_abs_sub_one x
  linarith

private lemma speedMeasure_one_isFinite : IsFiniteMeasure (speedMeasure 1) := by
  unfold speedMeasure
  exact isFiniteMeasure_withDensity_ofReal integrable_speedDensity_one.hasFiniteIntegral

private lemma speedMeasure_one_Ico_pos (n : ℕ) :
    0 < speedMeasure 1 (Ico (n : ℝ) ((n : ℝ) + 1)) := by
  unfold speedMeasure
  rw [withDensity_apply _ measurableSet_Ico]
  set c : ℝ := Real.exp (-1 * ((n : ℝ) + 1) ^ 4 / 4)
  have hc_pos : 0 < c := Real.exp_pos _
  have hle : ENNReal.ofReal c * volume (Ico (n : ℝ) ((n : ℝ) + 1)) ≤
      ∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4)) := by
    calc ENNReal.ofReal c * volume (Ico (n : ℝ) ((n : ℝ) + 1))
        = ∫⁻ _ in Ico (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal c := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4)) := by
          refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx.1
          have hx4 : x ^ 4 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ hx0 hx.2.le 4
          linarith
  have hvol : volume (Ico (n : ℝ) ((n : ℝ) + 1)) = 1 := by
    rw [Real.volume_Ico]
    norm_num
  rw [hvol, mul_one] at hle
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_pos) hle

private lemma L2_inner_eq_integral {μ : Measure ℝ} (u v : Lp ℝ 2 μ) :
    ⟪u, v⟫ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  congr 1
  ext x
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma L2_norm_sq_eq_integral {μ : Measure ℝ} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2_inner_eq_integral]
  simp_rw [sq]

private lemma not_finiteDimensional_L2_speedMeasure_one :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (speedMeasure 1)) := by
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  set μ := speedMeasure 1
  let s : ℕ → Set ℝ := fun n => Ico (n : ℝ) ((n : ℝ) + 1)
  have hs_meas : ∀ n, MeasurableSet (s n) := fun _ => measurableSet_Ico
  let u : ℕ → Lp ℝ 2 μ := fun n =>
    indicatorConstLp 2 (hs_meas n) (measure_ne_top μ (s n)) (1 : ℝ)
  have hu_inner : ∀ m n, ⟪u m, u n⟫ = if m = n then (μ (s n)).toReal else 0 := by
    intro m n
    rw [L2_inner_eq_integral]
    have hfm : (u m : ℝ → ℝ) =ᵐ[μ] (s m).indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hfn : (u n : ℝ → ℝ) =ᵐ[μ] (s n).indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hprod : (fun x => u m x * u n x) =ᵐ[μ]
        (fun x => (s m).indicator (fun _ => (1 : ℝ)) x * (s n).indicator (fun _ => (1 : ℝ)) x) := by
      filter_upwards [hfm, hfn] with x hxm hxn
      rw [hxm, hxn]
    rw [integral_congr_ae hprod]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hsq : (fun x => (s m).indicator (fun _ => (1 : ℝ)) x *
          (s m).indicator (fun _ => (1 : ℝ)) x) = (s m).indicator (fun _ => (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ s m <;> simp [hx]
      rw [hsq, integral_indicator_const _ (hs_meas m)]
      simp [Measure.real]
    · simp only [hmn, ↓reduceIte]
      have hdisj : Disjoint (s m) (s n) := by
        rw [Set.disjoint_left]
        intro x hxm hxn
        dsimp [s] at hxm hxn
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
          linarith [hxm.2, hxn.1]
        · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
          linarith [hxn.2, hxm.1]
      have hzero : (fun x => (s m).indicator (fun _ => (1 : ℝ)) x *
          (s n).indicator (fun _ => (1 : ℝ)) x) = fun _ => (0 : ℝ) := by
        ext x
        by_cases hxm : x ∈ s m
        · have hxn : x ∉ s n := Set.disjoint_left.mp hdisj hxm
          simp [hxm, hxn]
        · simp [hxm]
      rw [hzero, integral_zero]
  have hu_norm_pos : ∀ n, 0 < ‖u n‖ := by
    intro n
    have hsq : ‖u n‖ ^ 2 = (μ (s n)).toReal := by
      rw [← real_inner_self_eq_norm_sq, hu_inner n n, if_pos rfl]
    have hpos : 0 < (μ (s n)).toReal :=
      ENNReal.toReal_pos (speedMeasure_one_Ico_pos n).ne' (measure_ne_top μ (s n))
    nlinarith [norm_nonneg (u n)]
  let v : ℕ → Lp ℝ 2 μ := fun n => (‖u n‖)⁻¹ • u n
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro m n
    dsimp [v]
    rw [inner_smul_left, inner_smul_right, conj_trivial, hu_inner m n]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hsq : ‖u m‖ ^ 2 = (μ (s m)).toReal := by
        rw [← real_inner_self_eq_norm_sq, hu_inner m m, if_pos rfl]
      rw [← hsq]
      have hne : ‖u m‖ ≠ 0 := (hu_norm_pos m).ne'
      field_simp
    · simp [hmn]
  intro hfd
  set d := Module.finrank ℝ (Lp ℝ 2 μ)
  have hli : LinearIndependent ℝ (fun i : Fin (d + 1) => v i.val) :=
    hv_ortho.linearIndependent.comp _ Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  simp [d] at hle

/-! ### Section 2: General Hilbert space helper lemmas -/

private lemma countable_of_orthonormal {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
    {v : ι → H} (hv : Orthonormal ℝ v) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hex : ∀ i : ι, ∃ d : D, dist (d : H) (v i) < 1 / 2 := by
    intro i
    obtain ⟨x, hx_ball, hxD⟩ := hD_dense.inter_open_nonempty
      (Metric.ball (v i) (1 / 2)) Metric.isOpen_ball
      ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨x, hxD⟩, Metric.mem_ball.mp hx_ball⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdist : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j)
          ≤ dist (v i) (f i : H) + dist (f i : H) (v j) := dist_triangle _ _ _
        _ = dist (f i : H) (v i) + dist (f j : H) (v j) := by rw [dist_comm, hij]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
        _ = 1 := by norm_num
    have hnorm_sq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hne]
      norm_num
    have h1 : ‖v i - v j‖ < 1 := by rwa [dist_eq_norm] at hdist
    nlinarith [norm_nonneg (v i - v j)]
  have : Countable D := hD_count.to_subtype
  exact hf_inj.countable

private lemma infinite_of_orthonormal_orthogonal_eq_bot {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H)
    {v : ι → H} (hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥) : Infinite ι := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hclosed : IsClosed ((Submodule.span ℝ (Set.range v)) : Set H) :=
    Submodule.closed_of_finiteDimensional _
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
    calc Submodule.span ℝ (Set.range v)
        = (Submodule.span ℝ (Set.range v)).topologicalClosure :=
          hclosed.submodule_topologicalClosure_eq.symm
      _ = (Submodule.span ℝ (Set.range v))ᗮᗮ :=
          (Submodule.orthogonal_orthogonal_eq_closure (K := Submodule.span ℝ (Set.range v))).symm
      _ = (⊥ : Submodule ℝ H)ᗮ := by rw [hsp]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  apply hinf
  exact Module.Finite.equiv (LinearEquiv.ofTop _ htop)

private lemma exists_nat_hilbertBasis_of_orthonormal {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H)
    {v : ι → H} (hv : Orthonormal ℝ v)
    (hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥) :
    ∃ (e : ℕ ≃ ι) (B : HilbertBasis ℕ ℝ H), ∀ k, B k = v (e k) := by
  have : Countable ι := countable_of_orthonormal hv
  have : Infinite ι := infinite_of_orthonormal_orthogonal_eq_bot hinf hsp
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  have hw : Orthonormal ℝ (v ∘ e) := hv.comp e e.injective
  have hw_sp : (Submodule.span ℝ (Set.range (v ∘ e)))ᗮ = ⊥ := by
    have hrange : Set.range (v ∘ e) = Set.range v := by
      ext x
      simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨n, hn⟩ => ⟨e n, hn⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
    rw [hrange]
    exact hsp
  refine ⟨e, HilbertBasis.mkOfOrthogonalEqBot hw hw_sp, fun k => ?_⟩
  simp [HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma pythagoras_finset_proj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : ℕ → H} (hb : Orthonormal ℝ b) (s : Finset ℕ) (w : H) :
    ‖w - ∑ i ∈ s, ⟪b i, w⟫ • b i‖ ^ 2 = ‖w‖ ^ 2 - ∑ i ∈ s, ⟪b i, w⟫ ^ 2 := by
  set p := ∑ i ∈ s, ⟪b i, w⟫ • b i
  have hinner_wp : ⟪w, p⟫ = ∑ i ∈ s, ⟪b i, w⟫ ^ 2 := by
    dsimp [p]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm, sq]
  have hinner_pp : ⟪p, p⟫ = ∑ i ∈ s, ⟪b i, w⟫ ^ 2 := by
    dsimp [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, conj_trivial, inner_sum]
    have hsum : (∑ j ∈ s, ⟪b i, ⟪b j, w⟫ • b j⟫) = ⟪b i, w⟫ := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, hb.1 i]; ring
      · intro j _ hji
        rw [inner_smul_right, hb.2 hji.symm, mul_zero]
      · intro hni; exact absurd hi hni
    rw [hsum, sq]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm w p, hinner_wp, hinner_pp]
  ring

private lemma inner_sub_finset_proj_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : ℕ → H} (hb : Orthonormal ℝ b) (s : Finset ℕ) (g u : H) :
    ⟪g, u - ∑ i ∈ s, ⟪b i, u⟫ • b i⟫ =
      ⟪g - ∑ i ∈ s, ⟪b i, g⟫ • b i, u - ∑ i ∈ s, ⟪b i, u⟫ • b i⟫ := by
  set r := u - ∑ i ∈ s, ⟪b i, u⟫ • b i
  have hr : ∀ i ∈ s, ⟪b i, r⟫ = 0 := by
    intro i hi
    dsimp [r]
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hb.1 i]; ring
    · intro j _ hji
      rw [inner_smul_right, hb.2 hji.symm, mul_zero]
    · intro hni; exact absurd hi hni
  rw [inner_sub_left, sum_inner]
  have hzero : (∑ i ∈ s, ⟪⟪b i, g⟫ • b i, r⟫) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_smul_left, conj_trivial, hr i hi, mul_zero]
  rw [hzero, sub_zero]

/-! ### Section 3: Hilbert-Schmidt integral operator on `Lp ℝ 2 (speedMeasure 1)` -/

section KernelOp

private lemma slice_memLp (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) (x : ℝ) : MemLp (G x) 2 (speedMeasure 1) := by
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  have hcont : Continuous (G x) := hG_cont.comp (continuous_const.prodMk continuous_id)
  refine (memLp_const |G x x|).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  simpa [Real.norm_eq_abs] using hG_diag x y

private def sliceLp (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) (x : ℝ) : Lp ℝ 2 (speedMeasure 1) :=
  (slice_memLp G hG_cont hG_diag x).toLp (G x)

private lemma integral_kernel_eq_inner (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) (x : ℝ) (u : Lp ℝ 2 (speedMeasure 1)) :
    ∫ y, G x y * u y ∂speedMeasure 1 = ⟪sliceLp G hG_cont hG_diag x, u⟫ := by
  rw [L2_inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [(slice_memLp G hG_cont hG_diag x).coeFn_toLp] with y hy
  dsimp [sliceLp]
  rw [hy]

private lemma sliceLp_norm_sq (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) (x : ℝ) :
    ‖sliceLp G hG_cont hG_diag x‖ ^ 2 = ∫ y, (G x y) ^ 2 ∂speedMeasure 1 := by
  rw [L2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [(slice_memLp G hG_cont hG_diag x).coeFn_toLp] with y hy
  dsimp [sliceLp]
  rw [hy]

private lemma kernel_apply_aestronglyMeasurable (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (u : Lp ℝ 2 (speedMeasure 1)) :
    AEStronglyMeasurable (fun x => ∫ y, G x y * u y ∂speedMeasure 1) (speedMeasure 1) := by
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  have hprod : AEStronglyMeasurable (fun xy : ℝ × ℝ => G xy.1 xy.2 * u xy.2)
      ((speedMeasure 1).prod (speedMeasure 1)) :=
    hG_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).comp_snd
  exact hprod.integral_prod_right'

private lemma kernel_apply_memLp (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_HS : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2)
      ((speedMeasure 1).prod (speedMeasure 1)))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) (u : Lp ℝ 2 (speedMeasure 1)) :
    MemLp (fun x => ∫ y, G x y * u y ∂speedMeasure 1) 2 (speedMeasure 1) := by
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  rw [memLp_two_iff_integrable_sq (kernel_apply_aestronglyMeasurable G hG_cont u)]
  have hint_slice : Integrable (fun x => ∫ y, (G x y) ^ 2 ∂speedMeasure 1) (speedMeasure 1) :=
    hG_HS.integral_prod_left
  refine (hint_slice.mul_const (‖u‖ ^ 2)).mono'
    ((kernel_apply_aestronglyMeasurable G hG_cont u).pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), integral_kernel_eq_inner G hG_cont hG_diag x u,
    ← sliceLp_norm_sq G hG_cont hG_diag x]
  have hcs : |⟪sliceLp G hG_cont hG_diag x, u⟫| ≤ ‖sliceLp G hG_cont hG_diag x‖ * ‖u‖ :=
    abs_real_inner_le_norm _ _
  have hsq : |⟪sliceLp G hG_cont hG_diag x, u⟫| ^ 2 ≤
      (‖sliceLp G hG_cont hG_diag x‖ * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa [sq_abs, mul_pow] using hsq

private lemma kernel_apply_norm_sq_le (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_HS : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2)
      ((speedMeasure 1).prod (speedMeasure 1)))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) (u : Lp ℝ 2 (speedMeasure 1)) :
    ‖(kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _‖ ^ 2 ≤
      (∫ xy, (G xy.1 xy.2) ^ 2 ∂((speedMeasure 1).prod (speedMeasure 1))) * ‖u‖ ^ 2 := by
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  rw [L2_norm_sq_eq_integral]
  have hae : (fun x => ((kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _ x) ^ 2) =ᵐ[speedMeasure 1]
      (fun x => (∫ y, G x y * u y ∂speedMeasure 1) ^ 2) := by
    filter_upwards [(kernel_apply_memLp G hG_cont hG_HS hG_diag u).coeFn_toLp] with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  have hint_lhs : Integrable (fun x => (∫ y, G x y * u y ∂speedMeasure 1) ^ 2) (speedMeasure 1) :=
    (kernel_apply_memLp G hG_cont hG_HS hG_diag u).integrable_sq
  have hint_slice : Integrable (fun x => ∫ y, (G x y) ^ 2 ∂speedMeasure 1) (speedMeasure 1) :=
    hG_HS.integral_prod_left
  calc ∫ x, (∫ y, G x y * u y ∂speedMeasure 1) ^ 2 ∂speedMeasure 1
      ≤ ∫ x, (∫ y, (G x y) ^ 2 ∂speedMeasure 1) * ‖u‖ ^ 2 ∂speedMeasure 1 := by
        refine integral_mono hint_lhs (hint_slice.mul_const (‖u‖ ^ 2)) fun x => ?_
        rw [integral_kernel_eq_inner G hG_cont hG_diag x u, ← sliceLp_norm_sq G hG_cont hG_diag x]
        have hcs : |⟪sliceLp G hG_cont hG_diag x, u⟫| ≤ ‖sliceLp G hG_cont hG_diag x‖ * ‖u‖ :=
          abs_real_inner_le_norm _ _
        have hsq : |⟪sliceLp G hG_cont hG_diag x, u⟫| ^ 2 ≤
            (‖sliceLp G hG_cont hG_diag x‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
        simpa [sq_abs, mul_pow] using hsq
    _ = (∫ x, ∫ y, (G x y) ^ 2 ∂speedMeasure 1 ∂speedMeasure 1) * ‖u‖ ^ 2 :=
        integral_mul_const _ _
    _ = (∫ xy, (G xy.1 xy.2) ^ 2 ∂((speedMeasure 1).prod (speedMeasure 1))) * ‖u‖ ^ 2 := by
        rw [integral_prod _ hG_HS]

private def kernelLinMap (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_HS : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2)
      ((speedMeasure 1).prod (speedMeasure 1)))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) :
    Lp ℝ 2 (speedMeasure 1) →ₗ[ℝ] Lp ℝ 2 (speedMeasure 1) where
  toFun u := (kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(kernel_apply_memLp G hG_cont hG_HS hG_diag (u + v)).coeFn_toLp,
      Lp.coeFn_add ((kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _)
        ((kernel_apply_memLp G hG_cont hG_HS hG_diag v).toLp _),
      (kernel_apply_memLp G hG_cont hG_HS hG_diag u).coeFn_toLp,
      (kernel_apply_memLp G hG_cont hG_HS hG_diag v).coeFn_toLp] with x hxuv hadd hxu hxv
    rw [hxuv, hadd, Pi.add_apply, hxu, hxv]
    rw [integral_kernel_eq_inner G hG_cont hG_diag x (u + v),
      integral_kernel_eq_inner G hG_cont hG_diag x u,
      integral_kernel_eq_inner G hG_cont hG_diag x v,
      inner_add_right]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(kernel_apply_memLp G hG_cont hG_HS hG_diag (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _),
      (kernel_apply_memLp G hG_cont hG_HS hG_diag u).coeFn_toLp] with x hxcu hsmul hxu
    rw [RingHom.id_apply, hxcu, hsmul, Pi.smul_apply, smul_eq_mul, hxu]
    rw [integral_kernel_eq_inner G hG_cont hG_diag x (c • u),
      integral_kernel_eq_inner G hG_cont hG_diag x u,
      inner_smul_right]

private def kernelOp (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_HS : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2)
      ((speedMeasure 1).prod (speedMeasure 1)))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) :
    Lp ℝ 2 (speedMeasure 1) →L[ℝ] Lp ℝ 2 (speedMeasure 1) :=
  (kernelLinMap G hG_cont hG_HS hG_diag).mkContinuous
    (Real.sqrt (∫ xy, (G xy.1 xy.2) ^ 2 ∂((speedMeasure 1).prod (speedMeasure 1))))
    fun u => by
      have hC_nn : 0 ≤ ∫ xy, (G xy.1 xy.2) ^ 2 ∂((speedMeasure 1).prod (speedMeasure 1)) :=
        integral_nonneg fun _ => sq_nonneg _
      have hsq := kernel_apply_norm_sq_le G hG_cont hG_HS hG_diag u
      change ‖(kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _‖ ≤ _
      have h1 : ‖(kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _‖ ^ 2 ≤
          (Real.sqrt (∫ xy, (G xy.1 xy.2) ^ 2 ∂((speedMeasure 1).prod (speedMeasure 1))) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_nn]
        exact hsq
      have hmul_nn :
          0 ≤ Real.sqrt (∫ xy, (G xy.1 xy.2) ^ 2 ∂((speedMeasure 1).prod (speedMeasure 1))) * ‖u‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
      nlinarith [norm_nonneg ((kernel_apply_memLp G hG_cont hG_HS hG_diag u).toLp _), hmul_nn]

private lemma kernelOp_coeFn (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_HS : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2)
      ((speedMeasure 1).prod (speedMeasure 1)))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) (u : Lp ℝ 2 (speedMeasure 1)) :
    (kernelOp G hG_cont hG_HS hG_diag u : ℝ → ℝ) =ᵐ[speedMeasure 1]
      fun x => ∫ y, G x y * u y ∂speedMeasure 1 :=
  (kernel_apply_memLp G hG_cont hG_HS hG_diag u).coeFn_toLp

private lemma kernelOp_isSymmetric (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_symm : ∀ x y, G x y = G y x)
    (hG_HS : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2)
      ((speedMeasure 1).prod (speedMeasure 1)))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) :
    ((kernelOp G hG_cont hG_HS hG_diag :
      Lp ℝ 2 (speedMeasure 1) →L[ℝ] Lp ℝ 2 (speedMeasure 1)) :
      Lp ℝ 2 (speedMeasure 1) →ₗ[ℝ] Lp ℝ 2 (speedMeasure 1)).IsSymmetric := by
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  intro u v
  have hint_prod : Integrable (fun xy : ℝ × ℝ => G xy.1 xy.2 * u xy.2 * v xy.1)
      ((speedMeasure 1).prod (speedMeasure 1)) := by
    have hmeas : AEStronglyMeasurable (fun xy : ℝ × ℝ => G xy.1 xy.2 * u xy.2 * v xy.1)
        ((speedMeasure 1).prod (speedMeasure 1)) :=
      (hG_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).comp_snd).mul
        (Lp.aestronglyMeasurable v).comp_fst
    have hdom : Integrable (fun xy : ℝ × ℝ =>
        (1 / 2 : ℝ) * ((G xy.1 xy.2) ^ 2 + (v xy.1) ^ 2 * (u xy.2) ^ 2))
        ((speedMeasure 1).prod (speedMeasure 1)) :=
      (hG_HS.add ((Lp.memLp v).integrable_sq.mul_prod (Lp.memLp u).integrable_sq)).const_mul _
    refine hdom.mono' hmeas (Eventually.of_forall fun xy => ?_)
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|G xy.1 xy.2| - |v xy.1 * u xy.2|) ^ 2 := sq_nonneg _
    have habs : |G xy.1 xy.2 * u xy.2 * v xy.1| = |G xy.1 xy.2| * |v xy.1 * u xy.2| := by
      rw [abs_mul, abs_mul, abs_mul]; ring
    have hsq1 : |G xy.1 xy.2| ^ 2 = (G xy.1 xy.2) ^ 2 := sq_abs _
    have hsq2 : |v xy.1 * u xy.2| ^ 2 = (v xy.1) ^ 2 * (u xy.2) ^ 2 := by
      rw [sq_abs, mul_pow]
    nlinarith
  have hlhs : ⟪kernelOp G hG_cont hG_HS hG_diag u, v⟫ =
      ∫ x, ∫ y, G x y * u y * v x ∂speedMeasure 1 ∂speedMeasure 1 := by
    rw [L2_inner_eq_integral]
    have hae : (fun x => kernelOp G hG_cont hG_HS hG_diag u x * v x) =ᵐ[speedMeasure 1]
        (fun x => (∫ y, G x y * u y ∂speedMeasure 1) * v x) := by
      filter_upwards [kernelOp_coeFn G hG_cont hG_HS hG_diag u] with x hx
      rw [hx]
    rw [integral_congr_ae hae]
    simp_rw [← integral_mul_const]
  have hrhs : ⟪u, kernelOp G hG_cont hG_HS hG_diag v⟫ =
      ∫ y, ∫ x, G x y * u y * v x ∂speedMeasure 1 ∂speedMeasure 1 := by
    rw [L2_inner_eq_integral]
    have hae : (fun y => u y * kernelOp G hG_cont hG_HS hG_diag v y) =ᵐ[speedMeasure 1]
        (fun y => u y * ∫ x, G y x * v x ∂speedMeasure 1) := by
      filter_upwards [kernelOp_coeFn G hG_cont hG_HS hG_diag v] with y hy
      rw [hy]
    rw [integral_congr_ae hae]
    congr 1
    ext y
    rw [← integral_const_mul]
    congr 1
    ext x
    rw [hG_symm x y]
    ring
  change ⟪kernelOp G hG_cont hG_HS hG_diag u, v⟫ = ⟪u, kernelOp G hG_cont hG_HS hG_diag v⟫
  rw [hlhs, hrhs]
  exact integral_integral_swap hint_prod

private lemma kernelOp_isCompact (G : ℝ → ℝ → ℝ)
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_HS : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2)
      ((speedMeasure 1).prod (speedMeasure 1)))
    (hG_diag : ∀ x y, |G x y| ≤ |G x x|) :
    IsCompactOperator (kernelOp G hG_cont hG_HS hG_diag) := by
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Lp ℝ 2 (speedMeasure 1)) := inferInstance
  set T := kernelOp G hG_cont hG_HS hG_diag
  -- Obtain a countable orthonormal Hilbert basis of Lp ℝ 2 (speedMeasure 1)
  obtain ⟨w, bw, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 (speedMeasure 1))
  have hbw_orth : (Submodule.span ℝ (Set.range (bw : w → Lp ℝ 2 (speedMeasure 1))))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp bw.dense_span
  obtain ⟨_, b, _⟩ := exists_nat_hilbertBasis_of_orthonormal
    not_finiteDimensional_L2_speedMeasure_one bw.orthonormal hbw_orth
  -- Finite-rank approximations T_n
  let rankOne : ℕ → (Lp ℝ 2 (speedMeasure 1) →L[ℝ] Lp ℝ 2 (speedMeasure 1)) := fun i =>
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (T (b i))).comp (innerSL ℝ (b i))
  let Tn : ℕ → (Lp ℝ 2 (speedMeasure 1) →L[ℝ] Lp ℝ 2 (speedMeasure 1)) := fun n =>
    ∑ i ∈ Finset.range n, rankOne i
  have hTn_compact : ∀ n, IsCompactOperator (Tn n) := by
    intro n
    induction n with
    | zero =>
      simpa [Tn] using isCompactOperator_zero
    | succ n ih =>
      rw [show Tn (n + 1) = Tn n + rankOne n by simp [Tn, Finset.sum_range_succ]]
      have hr : IsCompactOperator (rankOne n) :=
        (isCompactOperator_of_locallyCompactSpace_rng
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (T (b n)))).comp_clm
          (innerSL ℝ (b n))
      exact ih.add hr
  -- Tail energy function F n x = ‖g_x‖^2 - ∑_{i < n} ⟪b i, g_x⟫^2
  let F : ℕ → ℝ → ℝ := fun n x =>
    ‖sliceLp G hG_cont hG_diag x‖ ^ 2 -
      ∑ i ∈ Finset.range n, ⟪b i, sliceLp G hG_cont hG_diag x⟫ ^ 2
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (speedMeasure 1) := by
    intro n
    have h1 : AEStronglyMeasurable (fun x => ‖sliceLp G hG_cont hG_diag x‖ ^ 2) (speedMeasure 1) := by
      simp_rw [sliceLp_norm_sq G hG_cont hG_diag]
      exact hG_HS.integral_prod_left.aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun x => ∑ i ∈ Finset.range n, ⟪b i, sliceLp G hG_cont hG_diag x⟫ ^ 2)
        (speedMeasure 1) := by
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range n)
        (f := fun i x => ⟪b i, sliceLp G hG_cont hG_diag x⟫ ^ 2) fun i _ => ?_
      have heq : (fun x => ⟪b i, sliceLp G hG_cont hG_diag x⟫ ^ 2) =
          (fun x => (∫ y, G x y * b i y ∂speedMeasure 1) ^ 2) := by
        ext x
        rw [real_inner_comm, ← integral_kernel_eq_inner G hG_cont hG_diag x (b i)]
      rw [heq]
      exact (kernel_apply_aestronglyMeasurable G hG_cont (b i)).pow 2
    exact h1.sub h2
  have hF_nonneg : ∀ n x, 0 ≤ F n x := by
    intro n x
    dsimp [F]
    rw [← pythagoras_finset_proj b.orthonormal (Finset.range n) (sliceLp G hG_cont hG_diag x)]
    exact sq_nonneg _
  have hF_le : ∀ n x, F n x ≤ ∫ y, (G x y) ^ 2 ∂speedMeasure 1 := by
    intro n x
    dsimp [F]
    rw [sliceLp_norm_sq G hG_cont hG_diag x]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, ⟪b i, sliceLp G hG_cont hG_diag x⟫ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hF_int : ∀ n, Integrable (F n) (speedMeasure 1) := by
    intro n
    refine hG_HS.integral_prod_left.mono' (hF_meas n) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hF_nonneg n x)]
    exact hF_le n x
  -- Operator norm bound: ‖T - Tn n‖ ≤ √(∫ F n)
  have hnorm_le : ∀ n, ‖T - Tn n‖ ≤ Real.sqrt (∫ x, F n x ∂speedMeasure 1) := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
    set r := u - ∑ i ∈ Finset.range n, ⟪b i, u⟫ • b i
    have hsub_eq : (T - Tn n) u = T r := by
      simp only [sub_apply, Tn, FunLike.coe_sum,
        Finset.sum_apply, rankOne, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, innerSL_apply_apply]
      dsimp [r]
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    have hr_norm : ‖r‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      dsimp [r]
      rw [pythagoras_finset_proj b.orthonormal (Finset.range n) u]
      have : 0 ≤ ∑ i ∈ Finset.range n, ⟪b i, u⟫ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hsq_bound : ‖(T - Tn n) u‖ ^ 2 ≤ (∫ x, F n x ∂speedMeasure 1) * ‖u‖ ^ 2 := by
      rw [hsub_eq, L2_norm_sq_eq_integral]
      have hae : (fun x => (T r x) ^ 2) =ᵐ[speedMeasure 1]
          (fun x => (∫ y, G x y * r y ∂speedMeasure 1) ^ 2) := by
        filter_upwards [kernelOp_coeFn G hG_cont hG_HS hG_diag r] with x hx
        rw [hx]
      rw [integral_congr_ae hae]
      calc ∫ x, (∫ y, G x y * r y ∂speedMeasure 1) ^ 2 ∂speedMeasure 1
          ≤ ∫ x, F n x * ‖u‖ ^ 2 ∂speedMeasure 1 := by
            refine integral_mono (kernel_apply_memLp G hG_cont hG_HS hG_diag r).integrable_sq
              ((hF_int n).mul_const (‖u‖ ^ 2)) fun x => ?_
            rw [integral_kernel_eq_inner G hG_cont hG_diag x r]
            dsimp [r]
            rw [inner_sub_finset_proj_eq b.orthonormal (Finset.range n)
              (sliceLp G hG_cont hG_diag x) u]
            have hcs := abs_real_inner_le_norm
              (sliceLp G hG_cont hG_diag x -
                ∑ i ∈ Finset.range n, ⟪b i, sliceLp G hG_cont hG_diag x⟫ • b i) r
            have hsq1 : |⟪sliceLp G hG_cont hG_diag x -
                ∑ i ∈ Finset.range n, ⟪b i, sliceLp G hG_cont hG_diag x⟫ • b i, r⟫| ^ 2 ≤
                (‖sliceLp G hG_cont hG_diag x -
                  ∑ i ∈ Finset.range n, ⟪b i, sliceLp G hG_cont hG_diag x⟫ • b i‖ * ‖r‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcs 2
            rw [sq_abs, mul_pow,
              pythagoras_finset_proj b.orthonormal (Finset.range n)
                (sliceLp G hG_cont hG_diag x)] at hsq1
            exact le_trans hsq1 (mul_le_mul_of_nonneg_left hr_norm (hF_nonneg n x))
        _ = (∫ x, F n x ∂speedMeasure 1) * ‖u‖ ^ 2 := integral_mul_const _ _
    have hint_nn : 0 ≤ ∫ x, F n x ∂speedMeasure 1 :=
      integral_nonneg (hF_nonneg n)
    have hsq2 : ‖(T - Tn n) u‖ ^ 2 ≤
        (Real.sqrt (∫ x, F n x ∂speedMeasure 1) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hint_nn]
      exact hsq_bound
    have hmul_nn : 0 ≤ Real.sqrt (∫ x, F n x ∂speedMeasure 1) * ‖u‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
    nlinarith [norm_nonneg ((T - Tn n) u), hmul_nn]
  -- Dominated convergence: ∫ F n → 0
  have hF_tendsto_zero : Tendsto (fun n => ∫ x, F n x ∂speedMeasure 1) atTop (𝓝 0) := by
    have hlim : ∀ᵐ x ∂speedMeasure 1, Tendsto (fun n => F n x) atTop (𝓝 0) := by
      refine Eventually.of_forall fun x => ?_
      have hhas := b.hasSum_inner_mul_inner (sliceLp G hG_cont hG_diag x)
        (sliceLp G hG_cont hG_diag x)
      have hhas' : HasSum (fun i => ⟪b i, sliceLp G hG_cont hG_diag x⟫ ^ 2)
          (‖sliceLp G hG_cont hG_diag x‖ ^ 2) := by
        have hfun : (fun i => ⟪b i, sliceLp G hG_cont hG_diag x⟫ ^ 2) =
            fun i => ⟪sliceLp G hG_cont hG_diag x, b i⟫ * ⟪b i, sliceLp G hG_cont hG_diag x⟫ := by
          ext i
          rw [real_inner_comm (b i) (sliceLp G hG_cont hG_diag x), sq]
        rw [hfun]
        rwa [real_inner_self_eq_norm_sq] at hhas
      have ht := hhas'.tendsto_sum_nat
      have hsub := (tendsto_const_nhds (x := ‖sliceLp G hG_cont hG_diag x‖ ^ 2)).sub ht
      rw [sub_self] at hsub
      exact hsub
    have hdom := tendsto_integral_of_dominated_convergence
      (fun x => ∫ y, (G x y) ^ 2 ∂speedMeasure 1) hF_meas hG_HS.integral_prod_left
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hF_nonneg n x)]
        exact hF_le n x)
      hlim
    simpa using hdom
  -- Hence Tn → T in operator norm
  have hTn_tendsto : Tendsto Tn atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => Real.sqrt (∫ x, F n x ∂speedMeasure 1))
      (fun n => norm_nonneg _)
      (fun n => by rw [norm_sub_rev]; exact hnorm_le n) ?_
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hF_tendsto_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt
  exact isCompactOperator_of_tendsto hTn_tendsto (Eventually.of_forall hTn_compact)

end KernelOp

end

end OMA.P_mo_299043_R1_H2

theorem OMA.solution : OMA.R_mo_299043_R1.H2 := by
  classical
  open MeasureTheory Filter Set Topology OMA.S_mo_299043 OMA.P_mo_299043_R1_H2 in
  open scoped ENNReal NNReal BigOperators RealInnerProductSpace in
  intro G hG_cont hG_symm hG_HS hG_diag hG_inj
  have : IsFiniteMeasure (speedMeasure 1) := speedMeasure_one_isFinite
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Lp ℝ 2 (speedMeasure 1)) := inferInstance
  set μ := speedMeasure 1
  set H := Lp ℝ 2 μ
  set T : H →L[ℝ] H := kernelOp G hG_cont hG_HS hG_diag
  have hT_symm : (T : H →ₗ[ℝ] H).IsSymmetric := kernelOp_isSymmetric G hG_cont hG_symm hG_HS hG_diag
  have hT_compact : IsCompactOperator T := kernelOp_isCompact G hG_cont hG_HS hG_diag
  have hT_inj : ∀ u : H, T u = 0 → u = 0 := by
    intro u hu
    have hae : (fun x => ∫ y, G x y * u y ∂μ) =ᵐ[μ] 0 := by
      filter_upwards [kernelOp_coeFn G hG_cont hG_HS hG_diag u,
        show (T u : ℝ → ℝ) =ᵐ[μ] 0 from by rw [hu]; exact Lp.coeFn_zero ℝ 2 μ] with x h1 h2
      rw [← h1, h2]
    have hu0 : (u : ℝ → ℝ) =ᵐ[μ] 0 := hG_inj (u : ℝ → ℝ) (Lp.memLp u) hae
    exact Lp.ext (hu0.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  -- Eigenspace at 0 is ⊥
  have heig0 : Module.End.eigenspace (T : Module.End ℝ H) 0 = ⊥ := by
    ext u
    simp only [Module.End.mem_eigenspace_iff, zero_smul, Submodule.mem_bot]
    exact ⟨fun h => hT_inj u h, fun h => by rw [h, map_zero]⟩
  -- Every eigenvalue is nonzero and its eigenspace is finite-dimensional
  have heig_ne_zero : ∀ lam : Module.End.Eigenvalues (T : Module.End ℝ H), (lam : ℝ) ≠ 0 := by
    intro lam h0
    have hhas : Module.End.HasEigenvalue (T : Module.End ℝ H) 0 := by
      rw [← h0]; exact lam.2
    rw [Module.End.hasEigenvalue_iff] at hhas
    exact hhas heig0
  have : ∀ lam : Module.End.Eigenvalues (T : Module.End ℝ H),
      FiniteDimensional ℝ (Module.End.eigenspace (T : Module.End ℝ H) lam) := fun lam =>
    T.finite_dimensional_eigenspace hT_compact lam (heig_ne_zero lam)
  -- Pick an orthonormal basis for each eigenspace
  let d : Module.End.Eigenvalues (T : Module.End ℝ H) → ℕ := fun lam =>
    Module.finrank ℝ (Module.End.eigenspace (T : Module.End ℝ H) lam)
  let eb : ∀ lam : Module.End.Eigenvalues (T : Module.End ℝ H),
      OrthonormalBasis (Fin (d lam)) ℝ (Module.End.eigenspace (T : Module.End ℝ H) lam) :=
    fun lam => stdOrthonormalBasis ℝ (Module.End.eigenspace (T : Module.End ℝ H) lam)
  -- Combine into a single orthonormal family of eigenvectors
  let ι := Σ lam : Module.End.Eigenvalues (T : Module.End ℝ H), Fin (d lam)
  let v : ι → H := fun p => ((eb p.1 p.2 : Module.End.eigenspace (T : Module.End ℝ H) p.1) : H)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨lam1, j1⟩ ⟨lam2, j2⟩
    by_cases hlam : lam1 = lam2
    · subst hlam
      have h12 := orthonormal_iff_ite.mp (eb lam1).orthonormal j1 j2
      by_cases hj : j1 = j2
      · subst hj
        rw [if_pos rfl]
        rw [if_pos rfl] at h12
        exact h12
      · have hne : (⟨lam1, j1⟩ : ι) ≠ ⟨lam1, j2⟩ := fun h => hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [if_neg hne]
        rw [if_neg hj] at h12
        exact h12
    · have hne : (⟨lam1, j1⟩ : ι) ≠ ⟨lam2, j2⟩ := fun h => hlam (congrArg Sigma.fst h)
      rw [if_neg hne]
      have hval_ne : (lam1 : ℝ) ≠ (lam2 : ℝ) := fun h => hlam (Subtype.ext h)
      have h1 : T (v ⟨lam1, j1⟩) = (lam1 : ℝ) • v ⟨lam1, j1⟩ :=
        Module.End.mem_eigenspace_iff.mp (eb lam1 j1).2
      have h2 : T (v ⟨lam2, j2⟩) = (lam2 : ℝ) • v ⟨lam2, j2⟩ :=
        Module.End.mem_eigenspace_iff.mp (eb lam2 j2).2
      have hsym := hT_symm (v ⟨lam1, j1⟩) (v ⟨lam2, j2⟩)
      change ⟪T (v ⟨lam1, j1⟩), v ⟨lam2, j2⟩⟫ = ⟪v ⟨lam1, j1⟩, T (v ⟨lam2, j2⟩)⟫ at hsym
      rw [h1, h2, inner_smul_left, inner_smul_right, conj_trivial] at hsym
      have hdiff : ((lam1 : ℝ) - (lam2 : ℝ)) * ⟪v ⟨lam1, j1⟩, v ⟨lam2, j2⟩⟫ = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hval_ne)
  -- Spectral theorem: span of v has trivial orthogonal complement
  have hv_span : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    have hspec := T.orthogonalComplement_iSup_eigenspaces_eq_bot hT_compact hT_symm
    have hle : (⨆ lam : ℝ, Module.End.eigenspace (T : Module.End ℝ H) lam) ≤
        Submodule.span ℝ (Set.range v) := by
      refine iSup_le fun lam => ?_
      by_cases hhas : Module.End.HasEigenvalue (T : Module.End ℝ H) lam
      · let lam' : Module.End.Eigenvalues (T : Module.End ℝ H) := ⟨lam, hhas⟩
        intro x hx
        have hrepr := (eb lam').sum_repr ⟨x, hx⟩
        have hx_eq : x = ∑ j : Fin (d lam'), ((eb lam').repr ⟨x, hx⟩ j) • v ⟨lam', j⟩ := by
          have := congrArg (Subtype.val : Module.End.eigenspace (T : Module.End ℝ H) lam' → H) hrepr
          simpa [v] using this.symm
        rw [hx_eq]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨lam', j⟩, rfl⟩
      · rw [Module.End.hasEigenvalue_iff, not_not] at hhas
        rw [hhas]
        exact bot_le
    exact le_antisymm (le_trans (Submodule.orthogonal_le hle) hspec.le) bot_le
  -- Index by ℕ
  obtain ⟨e, B, hB⟩ := exists_nat_hilbertBasis_of_orthonormal
    not_finiteDimensional_L2_speedMeasure_one hv_ortho hv_span
  let ν : ℕ → ℝ := fun k => ((e k).1 : ℝ)
  have hν_ne : ∀ k, ν k ≠ 0 := fun k => heig_ne_zero (e k).1
  have hTB : ∀ k, T (B k) = ν k • B k := by
    intro k
    rw [hB k]
    exact Module.End.mem_eigenspace_iff.mp (eb (e k).1 (e k).2).2
  -- Define pointwise eigenfunctions ψ k
  let ψ : ℕ → ℝ → ℝ := fun k x => (ν k)⁻¹ * ∫ y, G x y * (B k : ℝ → ℝ) y ∂μ
  have hψ_ae : ∀ k, ψ k =ᵐ[μ] (B k : ℝ → ℝ) := by
    intro k
    filter_upwards [kernelOp_coeFn G hG_cont hG_HS hG_diag (B k),
      show (T (B k) : ℝ → ℝ) =ᵐ[μ] fun x => ν k * (B k : ℝ → ℝ) x by
        rw [hTB k]; exact Lp.coeFn_smul (ν k) (B k)] with x h1 h2
    dsimp [ψ]
    rw [← h1, h2, inv_mul_cancel_left₀ (hν_ne k)]
  refine ⟨ν, ψ, hν_ne, ?_, ?_, ?_, ?_, ?_⟩
  · -- Summable (fun k => (ν k) ^ 2)
    refine summable_of_sum_le (fun k => sq_nonneg (ν k))
      (c := ∫ xy, (G xy.1 xy.2) ^ 2 ∂(μ.prod μ)) fun s => ?_
    have hterm : ∀ k, (ν k) ^ 2 = ∫ x, (∫ y, G x y * (B k : ℝ → ℝ) y ∂μ) ^ 2 ∂μ := by
      intro k
      have h1 : ‖T (B k)‖ ^ 2 = (ν k) ^ 2 := by
        rw [hTB k, norm_smul, Real.norm_eq_abs, B.orthonormal.1 k, mul_one, sq_abs]
      rw [← h1, L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [kernelOp_coeFn G hG_cont hG_HS hG_diag (B k)] with x hx
      rw [hx]
    simp_rw [hterm]
    rw [← integral_finsetSum _ fun k _ => (kernel_apply_memLp G hG_cont hG_HS hG_diag (B k)).integrable_sq]
    have hle : ∫ x, (∑ k ∈ s, (∫ y, G x y * (B k : ℝ → ℝ) y ∂μ) ^ 2) ∂μ ≤
        ∫ x, (∫ y, (G x y) ^ 2 ∂μ) ∂μ := by
      refine integral_mono
        (integrable_finsetSum _ fun k _ => (kernel_apply_memLp G hG_cont hG_HS hG_diag (B k)).integrable_sq)
        hG_HS.integral_prod_left fun x => ?_
      rw [← sliceLp_norm_sq G hG_cont hG_diag x]
      have hpyth := pythagoras_finset_proj B.orthonormal s (sliceLp G hG_cont hG_diag x)
      have hnn : 0 ≤ ‖sliceLp G hG_cont hG_diag x -
          ∑ i ∈ s, ⟪B i, sliceLp G hG_cont hG_diag x⟫ • B i‖ ^ 2 := sq_nonneg _
      have heq_sum : ∑ k ∈ s, (∫ y, G x y * (B k : ℝ → ℝ) y ∂μ) ^ 2 =
          ∑ k ∈ s, ⟪B k, sliceLp G hG_cont hG_diag x⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_kernel_eq_inner G hG_cont hG_diag x (B k), real_inner_comm]
      rw [heq_sum]
      linarith
    rw [integral_prod (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2) hG_HS]
    exact hle
  · -- ∀ k, MemLp (ψ k) 2 μ
    intro k
    exact (Lp.memLp (B k)).ae_eq (hψ_ae k).symm
  · -- Orthonormality
    intro j k
    have hae : (fun x => ψ j x * ψ k x) =ᵐ[μ] (fun x => (B j : ℝ → ℝ) x * (B k : ℝ → ℝ) x) := by
      filter_upwards [hψ_ae j, hψ_ae k] with x hj hk
      rw [hj, hk]
    rw [integral_congr_ae hae, ← L2_inner_eq_integral]
    exact orthonormal_iff_ite.mp B.orthonormal j k
  · -- Pointwise eigenfunction equation
    intro k x
    have hae : (fun y => G x y * ψ k y) =ᵐ[μ] (fun y => G x y * (B k : ℝ → ℝ) y) := by
      filter_upwards [hψ_ae k] with y hy
      rw [hy]
    rw [integral_congr_ae hae]
    dsimp [ψ]
    rw [mul_inv_cancel_left₀ (hν_ne k)]
  · -- Parseval identity
    intro f hf
    set u : H := hf.toLp f
    have hhas := B.hasSum_inner_mul_inner u u
    have hterm : (fun k => ⟪u, B k⟫ * ⟪B k, u⟫) = fun k => (∫ x, f x * ψ k x ∂μ) ^ 2 := by
      ext k
      rw [real_inner_comm (B k) u, ← sq, L2_inner_eq_integral]
      congr 1
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hψ_ae k] with x hx1 hx2
      rw [hx1, hx2, mul_comm]
    have hrhs : ⟪u, u⟫ = ∫ x, (f x) ^ 2 ∂μ := by
      rw [L2_inner_eq_integral]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, sq]
    rwa [hterm, hrhs] at hhas
