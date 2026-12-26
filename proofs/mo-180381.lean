import OMAStatements.S_mo_180381
import Mathlib

namespace OMA.Weier
open Filter Topology Set
open OMA.S_mo_180381

/-! ### the lattice sum behind `ζ` -/

/-- One summand of `ζ`. -/
noncomputable def gz (l z : ℂ) : ℂ := if l = 0 then 0 else (1 / (z - l) + 1 / l + z / l ^ 2)

/-- The lattice sum in `ζ`, without the polar part at the origin. -/
noncomputable def Sz (L : PeriodPair) (z : ℂ) : ℂ := ∑' l : L.lattice, gz (l : ℂ) z

theorem zeta_eq (L : PeriodPair) (z : ℂ) : zeta L z = 1 / z + Sz L z := rfl

theorem gz_bound (r : ℝ) (hr : 0 < r) (s l : ℂ) (hs : ‖s‖ < r) (h : 2 * r ≤ ‖l‖) :
    ‖gz l s‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith
  have hl0 : l ≠ 0 := norm_pos_iff.1 hl
  have h2 : ‖l‖ / 2 ≤ ‖s - l‖ := by
    have h3 : ‖l‖ - ‖s‖ ≤ ‖l - s‖ := norm_sub_norm_le l s
    rw [norm_sub_rev s l]
    linarith
  have h4 : 0 < ‖s - l‖ := by linarith
  have hsl : s - l ≠ 0 := norm_pos_iff.1 h4
  have e1 : gz l s = s ^ 2 / (l ^ 2 * (s - l)) := by
    unfold gz
    rw [if_neg hl0]
    field_simp <;> ring
  have e2 : ‖l‖ ^ (-3 : ℝ) = (‖l‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hl.le]
    norm_cast
  rw [e1, e2, norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  have h5 : ‖s‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg s) hs.le 2
  have h6 : 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) = r ^ 2 := by
    field_simp <;> ring
  have h7 : 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) ≤
      2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖s - l‖) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

theorem summable_cube (L : PeriodPair) : Summable fun l : L.lattice => ‖l‖ ^ (-3 : ℝ) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)

theorem hasSumLU_Sz (L : PeriodPair) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) => gz (l : ℂ) z) (Sz L) := by
  refine L.hasSumLocallyUniformly_aux (fun (l : L.lattice) (z : ℂ) => gz (l : ℂ) z)
    (fun r l => 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ)) (fun r _ => (summable_cube L).mul_left _)
    fun r hr => Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  intro R hR s hs l hl
  exact gz_bound r hr s l hs (by rw [hl]; exact hR)

theorem hasSum_Sz (L : PeriodPair) (z : ℂ) :
    HasSum (fun l : L.lattice => gz (l : ℂ) z) (Sz L z) :=
  (hasSumLU_Sz L).hasSum

theorem hasDerivAt_gz (l z : ℂ) (h : l = 0 ∨ z ≠ l) :
    HasDerivAt (gz l) (-(if l = 0 then 0 else (1 / (z - l) ^ 2 - 1 / l ^ 2))) z := by
  by_cases hl : l = 0
  · have e : gz l = fun _ => (0 : ℂ) := by
      funext w
      simp [gz, hl]
    rw [e, if_pos hl, neg_zero]
    exact hasDerivAt_const z (0 : ℂ)
  · have hz : z - l ≠ 0 := sub_ne_zero.2 (h.resolve_left hl)
    have e : gz l = fun w => (w - l)⁻¹ + 1 / l + w / l ^ 2 := by
      funext w
      simp only [gz, if_neg hl, one_div]
    rw [e, if_neg hl]
    have h1 : HasDerivAt (fun w : ℂ => (w - l)⁻¹) (-1 / (z - l) ^ 2) z :=
      ((hasDerivAt_id' z).sub_const l).fun_inv hz
    have h2 : HasDerivAt (fun w : ℂ => w / l ^ 2) (1 / l ^ 2) z :=
      (hasDerivAt_id' z).div_const (l ^ 2)
    have h3 := (h1.add_const (1 / l)).fun_add h2
    refine h3.congr_deriv ?_
    ring

theorem mem_U (L : PeriodPair) {z : ℂ} (hz : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ) (l : L.lattice) :
    (l : ℂ) = 0 ∨ z ≠ l := by
  by_cases h : (l : ℂ) = 0
  · exact Or.inl h
  · refine Or.inr fun e => hz ⟨?_, ?_⟩
    · rw [e]
      exact l.2
    · intro h0
      exact h (e ▸ h0)

theorem hasDerivAt_Sz (L : PeriodPair) (z : ℂ) (hz : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ) :
    HasDerivAt (Sz L) (-(L.weierstrassPExcept 0 z)) z := by
  have hU : IsOpen (((L.lattice : Set ℂ) \ {0})ᶜ) := L.isOpen_compl_lattice_sdiff
  have hT : TendstoLocallyUniformlyOn
      (fun (s : Finset L.lattice) (w : ℂ) => ∑ l ∈ s, gz (l : ℂ) w) (Sz L) atTop
      (((L.lattice : Set ℂ) \ {0})ᶜ) :=
    (hasSumLocallyUniformly_iff_tendstoLocallyUniformly.1
      (hasSumLU_Sz L)).tendstoLocallyUniformlyOn
  have hd : ∀ (s : Finset L.lattice), ∀ w ∈ (((L.lattice : Set ℂ) \ {0})ᶜ),
      HasDerivAt (fun w : ℂ => ∑ l ∈ s, gz (l : ℂ) w)
        (∑ l ∈ s, -(if (l : ℂ) = 0 then 0 else (1 / (w - l) ^ 2 - 1 / (l : ℂ) ^ 2))) w :=
    fun s w hw => HasDerivAt.fun_sum fun l _ => hasDerivAt_gz (l : ℂ) w (mem_U L hw l)
  have hdiff : ∀ᶠ s : Finset L.lattice in atTop,
      DifferentiableOn ℂ (fun w : ℂ => ∑ l ∈ s, gz (l : ℂ) w) (((L.lattice : Set ℂ) \ {0})ᶜ) :=
    Filter.Eventually.of_forall fun s w hw => (hd s w hw).differentiableAt.differentiableWithinAt
  have h2 : Tendsto (fun s : Finset L.lattice =>
      ∑ l ∈ s, -(if (l : ℂ) = 0 then 0 else (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))) atTop
      (𝓝 (deriv (Sz L) z)) :=
    ((hT.deriv hdiff hU).tendsto_at hz).congr fun s => (hd s z hz).deriv
  have h3 : Tendsto (fun s : Finset L.lattice =>
      ∑ l ∈ s, -(if (l : ℂ) = 0 then 0 else (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))) atTop
      (𝓝 (-(L.weierstrassPExcept 0 z))) := by
    have h4 := (L.hasSum_weierstrassPExcept 0 z).neg
    rw [HasSum, SummationFilter.unconditional_filter] at h4
    exact h4
  rw [← tendsto_nhds_unique h2 h3]
  exact ((hT.differentiableOn hdiff hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

theorem wpEx_zero (L : PeriodPair) (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have h := L.weierstrassPExcept_def (0 : L.lattice) z
  have e : (((0 : L.lattice) : L.lattice) : ℂ) = 0 := rfl
  rw [e] at h
  have e2 : (1 : ℂ) / 0 ^ 2 = 0 := by simp
  rw [h, e2, sub_zero]
  ring

theorem hasDerivAt_zeta (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (zeta L) (-(L.weierstrassP z)) z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ L.lattice.zero_mem)
  have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-1 / z ^ 2) z := (hasDerivAt_id' z).fun_inv hz0
  have h2 := hasDerivAt_Sz L z (fun h => hz h.1)
  have e : zeta L = fun w => w⁻¹ + Sz L w := by
    funext w
    rw [zeta_eq, one_div]
  rw [e]
  refine (h1.fun_add h2).congr_deriv ?_
  rw [wpEx_zero]
  ring

theorem Sz_neg (L : PeriodPair) (z : ℂ) : Sz L (-z) = -Sz L z := by
  have h1 : Sz L (-z) = ∑' l : L.lattice, gz (((Equiv.neg L.lattice) l : L.lattice) : ℂ) (-z) :=
    ((Equiv.neg L.lattice).tsum_eq (fun l : L.lattice => gz (l : ℂ) (-z))).symm
  have h2 : ∀ l : L.lattice, gz (((Equiv.neg L.lattice) l : L.lattice) : ℂ) (-z) =
      -gz (l : ℂ) z := by
    intro l
    have e : (((Equiv.neg L.lattice) l : L.lattice) : ℂ) = -(l : ℂ) := rfl
    rw [e]
    unfold gz
    by_cases h : (l : ℂ) = 0
    · rw [if_pos h, if_pos (by rw [h, neg_zero]), neg_zero]
    · rw [if_neg h, if_neg (neg_ne_zero.2 h)]
      have e1 : -z - -(l : ℂ) = -(z - l) := by ring
      have e2 : (-(l : ℂ)) ^ 2 = (l : ℂ) ^ 2 := by ring
      rw [e1, e2, div_neg, div_neg, neg_div]
      ring
  rw [h1, tsum_congr h2, tsum_neg]
  rfl

theorem zeta_neg (L : PeriodPair) (z : ℂ) : zeta L (-z) = -zeta L z := by
  rw [zeta_eq, zeta_eq, Sz_neg, div_neg]
  ring

/-! ### the complement of the lattice -/

theorem open_compl (L : PeriodPair) : IsOpen ((L.lattice : Set ℂ)ᶜ) :=
  L.isClosed_lattice.isOpen_compl

theorem conn_compl (L : PeriodPair) : IsPreconnected ((L.lattice : Set ℂ)ᶜ) := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  have hc : (L.lattice : Set ℂ).Countable := Set.to_countable _
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  exact (hc.isConnected_compl_of_one_lt_rank hr).isPreconnected

theorem ev_notMem (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, t ∉ L.lattice := by
  have h := L.compl_lattice_sdiff_singleton_mem_nhds x
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with t ht hne hL
  exact ht ⟨hL, hne⟩

theorem ev_notMem' (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) : ∀ᶠ t in 𝓝 x, t ∉ L.lattice :=
  (open_compl L).mem_nhds hx

/-- translation of punctured neighbourhoods -/
theorem tendsto_shift (x u : ℂ) : Tendsto (fun t : ℂ => t + u) (𝓝[≠] x) (𝓝[≠] (x + u)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((show Continuous fun t : ℂ => t + u by fun_prop).tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht h
    exact ht (add_right_cancel h)

theorem zeta_quasi (L : PeriodPair) (l : ℂ) (hl : l ∈ L.lattice) :
    ∃ η : ℂ, ∀ w, w ∉ L.lattice → zeta L (w + l) = zeta L w + η := by
  have hd : ∀ w ∈ ((L.lattice : Set ℂ)ᶜ),
      HasDerivAt (fun w => zeta L (w + l) - zeta L w) 0 w := by
    intro w hw
    have hwl : w + l ∉ L.lattice := fun h => hw ((L.lattice.add_mem_iff_left hl).1 h)
    have h1 := (hasDerivAt_zeta L (w + l) hwl).comp_add_const w l
    have h2 := hasDerivAt_zeta L w hw
    refine (h1.fun_sub h2).congr_deriv ?_
    have e : L.weierstrassP (w + l) = L.weierstrassP w := L.weierstrassP_add_coe w ⟨l, hl⟩
    rw [e]
    ring
  obtain ⟨η, h⟩ := (open_compl L).exists_is_const_of_deriv_eq_zero (conn_compl L)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv)
  refine ⟨η, fun w hw => ?_⟩
  have h1 : zeta L (w + l) - zeta L w = η := h w hw
  rw [← h1]
  ring

theorem zeta_an (L : PeriodPair) (x u : ℂ) (h : x + u ∉ L.lattice) :
    AnalyticAt ℂ (fun t => zeta L (t + u)) x := by
  have h1 : DifferentiableOn ℂ (zeta L) ((L.lattice : Set ℂ)ᶜ) := fun w hw =>
    (hasDerivAt_zeta L w hw).differentiableAt.differentiableWithinAt
  have h2 : AnalyticAt ℂ (zeta L) (x + u) := h1.analyticAt ((open_compl L).mem_nhds h)
  have h3 : AnalyticAt ℂ (fun t : ℂ => t + u) x := by fun_prop
  exact AnalyticAt.fun_comp (g := zeta L) (f := fun t : ℂ => t + u) h2 h3

theorem zeta_pole (L : PeriodPair) (x u : ℂ) (h : x + u ∈ L.lattice) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T x ∧ ∀ᶠ t in 𝓝[≠] x, zeta L (t + u) = 1 / (t - x) + T t := by
  obtain ⟨η, hη⟩ := zeta_quasi L (x + u) h
  have h1 : DifferentiableOn ℂ (Sz L) (((L.lattice : Set ℂ) \ {0})ᶜ) := fun w hw =>
    (hasDerivAt_Sz L w hw).differentiableAt.differentiableWithinAt
  have h2 : AnalyticAt ℂ (Sz L) (x + -x) := by
    rw [add_neg_cancel]
    exact h1.analyticAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  have h3 : AnalyticAt ℂ (fun t : ℂ => t + -x) x := by fun_prop
  refine ⟨fun t => Sz L (t + -x) + η, (AnalyticAt.fun_comp (g := Sz L) (f := fun t : ℂ => t + -x) h2 h3).fun_add
    analyticAt_const, ?_⟩
  have h4 : ∀ᶠ t in 𝓝[≠] x, t + -x ∉ L.lattice := by
    have h5 := tendsto_shift x (-x)
    exact h5.eventually (ev_notMem L (x + -x))
  filter_upwards [h4] with t ht
  have h5 := hη (t + -x) ht
  have e : t + -x + (x + u) = t + u := by ring
  rw [e, zeta_eq L (t + -x)] at h5
  rw [h5, ← sub_eq_add_neg]
  ring

theorem wp_an (L : PeriodPair) (x u : ℂ) (h : x + u ∉ L.lattice) :
    AnalyticAt ℂ (fun t => L.weierstrassP (t + u)) x := by
  have h3 : AnalyticAt ℂ (fun t : ℂ => t + u) x := by fun_prop
  exact AnalyticAt.fun_comp (g := L.weierstrassP) (f := fun t : ℂ => t + u)
    (L.analyticOnNhd_weierstrassP (x + u) h) h3

theorem wp_pole (L : PeriodPair) (x u : ℂ) (h : x + u ∈ L.lattice) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q x ∧ ∀ t, L.weierstrassP (t + u) = 1 / (t - x) ^ 2 + Q t := by
  have h2 : AnalyticAt ℂ (L.weierstrassPExcept (x + u)) (x + u) :=
    L.analyticAt_weierstrassPExcept (x + u)
  have h3 : AnalyticAt ℂ (fun t : ℂ => t + u) x := by fun_prop
  refine ⟨fun t => L.weierstrassPExcept (x + u) (t + u) - 1 / (x + u) ^ 2,
    (AnalyticAt.fun_comp (g := L.weierstrassPExcept (x + u)) (f := fun t : ℂ => t + u) h2 h3).fun_sub
      analyticAt_const, fun t => ?_⟩
  have h4 := L.weierstrassPExcept_add ⟨x + u, h⟩ (t + u)
  have e : t + u - (x + u) = t - x := by ring
  simp only [e] at h4
  rw [← h4]
  ring

theorem hasDerivAt_wp (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have h := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at h
  exact h

/-! ### Liouville for functions with removable singularities -/

theorem liou (L : PeriodPair) (E : ℂ → ℂ)
    (hloc : ∀ x, ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧ ∀ᶠ t in 𝓝[≠] x, E t = A t)
    (hper : ∀ x, ∀ l ∈ L.lattice, ∀ᶠ t in 𝓝[≠] x, E (t + l) = E t) :
    ∃ c : ℂ, ∀ (x : ℂ) (A : ℂ → ℂ), ContinuousAt A x → (∀ᶠ t in 𝓝[≠] x, E t = A t) → A x = c := by
  choose A hA hEA using hloc
  have key : ∀ (x : ℂ) (B : ℂ → ℂ), ContinuousAt B x → (∀ᶠ t in 𝓝[≠] x, E t = B t) →
      Tendsto E (𝓝[≠] x) (𝓝 (B x)) := by
    intro x B hB hEB
    have h1 : Tendsto B (𝓝[≠] x) (𝓝 (B x)) := hB.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.congr' (hEB.mono fun t ht => ht.symm)
  have hlim : ∀ x, Tendsto E (𝓝[≠] x) (𝓝 (A x x)) := fun x =>
    key x (A x) (hA x).continuousAt (hEA x)
  have hFA : ∀ x, ∀ᶠ y in 𝓝 x, A y y = A x y := by
    intro x
    have h2 : ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝[({x}ᶜ : Set ℂ)] y, E z = A x z :=
      eventually_eventually_nhdsWithin.2 (hEA x)
    have h3 : ∀ᶠ y in 𝓝[≠] x, AnalyticAt ℂ (A x) y :=
      nhdsWithin_le_nhds (hA x).eventually_analyticAt
    have h4 : ∀ᶠ y in 𝓝[≠] x, A y y = A x y := by
      filter_upwards [h2, h3, self_mem_nhdsWithin] with y hy2 hy3 hyne
      have h5 : 𝓝[({x}ᶜ : Set ℂ)] y = 𝓝 y := isOpen_compl_singleton.nhdsWithin_eq hyne
      rw [h5] at hy2
      have h6 : ∀ᶠ z in 𝓝[≠] y, E z = A x z := nhdsWithin_le_nhds hy2
      exact tendsto_nhds_unique (hlim y) (key y (A x) hy3.continuousAt h6)
    have h5 := eventually_nhdsWithin_iff.1 h4
    filter_upwards [h5] with y hy
    by_cases hyx : y = x
    · rw [hyx]
    · exact hy hyx
  have hF : Differentiable ℂ (fun x => A x x) := by
    intro x
    have h1 : (fun y => A y y) =ᶠ[𝓝 x] A x := hFA x
    exact (hA x).differentiableAt.congr_of_eventuallyEq h1
  have hP : ∀ z w, w ∈ L.lattice → A (z + w) (z + w) = A z z := by
    intro z w hw
    have h1 : Tendsto (fun t => E (t + w)) (𝓝[≠] z) (𝓝 (A (z + w) (z + w))) :=
      (hlim (z + w)).comp (tendsto_shift z w)
    exact tendsto_nhds_unique (h1.congr' (hper z w hw)) (hlim z)
  have hb : Bornology.IsBounded (Set.range fun x => A x x) :=
    (IsZLattice.isCompact_range_of_periodic L.lattice (fun x => A x x) hF.continuous hP).isBounded
  refine ⟨A 0 0, fun x B hB hEB => ?_⟩
  have h1 : B x = A x x := tendsto_nhds_unique (key x B hB hEB) (hlim x)
  rw [h1]
  exact hF.apply_eq_apply_of_bounded hb x 0

/-! ### zeros against poles -/

theorem dslope_an {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (dslope f x) x := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

theorem fac1 {f : ℂ → ℂ} {x : ℂ} (h0 : f x = 0) (t : ℂ) : f t = (t - x) * dslope f x t := by
  have h := sub_smul_dslope f x t
  rw [smul_eq_mul, h0, sub_zero] at h
  exact h.symm

theorem key1 {f p Q : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (hQ : AnalyticAt ℂ Q x) (hp : ∀ᶠ t in 𝓝[≠] x, p t = 1 / (t - x) + Q t) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧ A x = deriv f x ∧ ∀ᶠ t in 𝓝[≠] x, p t * f t = A t := by
  refine ⟨fun t => dslope f x t + Q t * f t, (dslope_an hf).fun_add (hQ.fun_mul hf), ?_, ?_⟩
  · show dslope f x x + Q x * f x = deriv f x
    rw [h0, dslope_same, mul_zero, add_zero]
  · filter_upwards [hp, self_mem_nhdsWithin] with t ht hne
    have h1 : t - x ≠ 0 := sub_ne_zero.2 hne
    have h2 : 1 / (t - x) * f t = dslope f x t := by
      rw [fac1 h0 t]
      field_simp <;> ring
    show p t * f t = dslope f x t + Q t * f t
    rw [ht, add_mul, h2]

theorem key2 {f p Q : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (h1 : deriv f x = 0) (hQ : AnalyticAt ℂ Q x)
    (hp : ∀ᶠ t in 𝓝[≠] x, p t = 1 / (t - x) ^ 2 + Q t) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧ A x = deriv (deriv f) x / 2 ∧
      ∀ᶠ t in 𝓝[≠] x, p t * f t = A t := by
  have hg : AnalyticAt ℂ (dslope f x) x := dslope_an hf
  have hg0 : dslope f x x = 0 := by rw [dslope_same, h1]
  have hh : AnalyticAt ℂ (dslope (dslope f x) x) x := dslope_an hg
  have hfac : ∀ t, f t = (t - x) ^ 2 * dslope (dslope f x) x t := by
    intro t
    rw [fac1 h0 t, fac1 hg0 t]
    ring
  refine ⟨fun t => dslope (dslope f x) x t + Q t * f t, hh.fun_add (hQ.fun_mul hf), ?_, ?_⟩
  · show dslope (dslope f x) x x + Q x * f x = deriv (deriv f) x / 2
    rw [h0, mul_zero, add_zero]
    have hd1 : ∀ t, AnalyticAt ℂ (dslope (dslope f x) x) t →
        HasDerivAt f ((t - x) * (2 * dslope (dslope f x) x t +
          (t - x) * deriv (dslope (dslope f x) x) t)) t := by
      intro t ht
      have a1 : HasDerivAt (fun t : ℂ => t - x) 1 t := (hasDerivAt_id' t).sub_const x
      have a2 := (a1.fun_mul a1).fun_mul ht.differentiableAt.hasDerivAt
      have e : f = fun t => (t - x) * (t - x) * dslope (dslope f x) x t := by
        funext t
        rw [hfac t]
        ring
      have e' : f =ᶠ[𝓝 t] fun t => (t - x) * (t - x) * dslope (dslope f x) x t :=
        Filter.Eventually.of_forall fun s => congrFun e s
      refine (a2.congr_of_eventuallyEq e').congr_deriv ?_
      ring
    have hd2 : deriv f =ᶠ[𝓝 x] fun t => (t - x) * (2 * dslope (dslope f x) x t +
          (t - x) * deriv (dslope (dslope f x) x) t) := by
      filter_upwards [hh.eventually_analyticAt] with t ht
      exact (hd1 t ht).deriv
    have a1 : HasDerivAt (fun t : ℂ => t - x) 1 x := (hasDerivAt_id' x).sub_const x
    have a3 : DifferentiableAt ℂ (fun t => 2 * dslope (dslope f x) x t +
          (t - x) * deriv (dslope (dslope f x) x) t) x :=
      (hh.differentiableAt.const_mul 2).fun_add
        (a1.differentiableAt.fun_mul hh.deriv.differentiableAt)
    have a4 := a1.fun_mul a3.hasDerivAt
    have a5 : deriv (deriv f) x = 2 * dslope (dslope f x) x x := by
      rw [hd2.deriv_eq, a4.deriv]
      simp
    rw [a5]
    ring
  · filter_upwards [hp, self_mem_nhdsWithin] with t ht hne
    have h2 : t - x ≠ 0 := sub_ne_zero.2 hne
    have h3 : 1 / (t - x) ^ 2 * f t = dslope (dslope f x) x t := by
      rw [hfac t]
      field_simp <;> ring
    show p t * f t = dslope (dslope f x) x t + Q t * f t
    rw [ht, add_mul, h3]

/-! ### `℘` is onto -/

theorem wp_onto (L : PeriodPair) (c : ℂ) : ∃ a : ℂ, a ∉ L.lattice ∧ L.weierstrassP a = c := by
  by_contra hcon
  have hne : ∀ a : ℂ, a ∉ L.lattice → L.weierstrassP a - c ≠ 0 := fun a ha h =>
    hcon ⟨a, ha, sub_eq_zero.1 h⟩
  have hpole : ∀ x ∈ L.lattice, ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧ A x = 0 ∧
      ∀ᶠ t in 𝓝[≠] x, (L.weierstrassP t - c)⁻¹ = A t := by
    intro x hx
    obtain ⟨Q, hQ, hQt⟩ := wp_pole L x 0 (by rw [add_zero]; exact hx)
    have a1 : AnalyticAt ℂ (fun t : ℂ => (t - x) ^ 2) x :=
      by fun_prop
    have a2 : AnalyticAt ℂ (fun t : ℂ => 1 + (t - x) ^ 2 * (Q t - c)) x :=
      analyticAt_const.fun_add (a1.fun_mul (hQ.fun_sub analyticAt_const))
    refine ⟨fun t => (t - x) ^ 2 / (1 + (t - x) ^ 2 * (Q t - c)), a1.fun_div a2 ?_, ?_, ?_⟩
    · simp
    · simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 : t - x ≠ 0 := sub_ne_zero.2 ht
      have h2 := hQt t
      rw [add_zero] at h2
      have h3 : L.weierstrassP t - c = (1 + (t - x) ^ 2 * (Q t - c)) / (t - x) ^ 2 := by
        rw [h2]
        field_simp <;> ring
      rw [h3, inv_div]
  have hreg : ∀ x, x ∉ L.lattice → AnalyticAt ℂ (fun t => (L.weierstrassP t - c)⁻¹) x := by
    intro x hx
    exact ((L.analyticOnNhd_weierstrassP x hx).fun_sub analyticAt_const).fun_inv (hne x hx)
  obtain ⟨c', hc'⟩ := liou L (fun t => (L.weierstrassP t - c)⁻¹) (by
    intro x
    by_cases hx : x ∈ L.lattice
    · obtain ⟨A, h1, _, h3⟩ := hpole x hx
      exact ⟨A, h1, h3⟩
    · exact ⟨_, hreg x hx, Filter.Eventually.of_forall fun t => rfl⟩) (by
    intro x l hl
    refine Filter.Eventually.of_forall fun t => ?_
    have e : L.weierstrassP (t + l) = L.weierstrassP t := L.weierstrassP_add_coe t ⟨l, hl⟩
    show (L.weierstrassP (t + l) - c)⁻¹ = (L.weierstrassP t - c)⁻¹
    rw [e])
  obtain ⟨A, h1, h2, h3⟩ := hpole 0 L.lattice.zero_mem
  have h4 : c' = 0 := by rw [← hc' 0 A h1.continuousAt h3, h2]
  have h5 := hc' (L.ω₁ / 2) _ (hreg _ L.ω₁_div_two_notMem_lattice).continuousAt
    (Filter.Eventually.of_forall fun t => rfl)
  rw [h4] at h5
  exact inv_ne_zero (hne _ L.ω₁_div_two_notMem_lattice) h5

theorem wp_nonconst (L : PeriodPair) (a c : ℂ) (ha : a ∉ L.lattice) :
    ¬ ∀ᶠ z in 𝓝 a, L.weierstrassP z = c := by
  intro h
  have h1 : EqOn L.weierstrassP (fun _ => c) ((L.lattice : Set ℂ)ᶜ) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq L.analyticOnNhd_weierstrassP
      analyticOnNhd_const (conn_compl L) ha h
  obtain ⟨b, hb, hbc⟩ := wp_onto L (c + 1)
  have h2 : L.weierstrassP b = c := h1 hb
  rw [h2] at hbc
  have h3 : (1 : ℂ) = 0 := by linear_combination -hbc
  exact one_ne_zero h3

/-- `℘'' = 6 ℘² - g₂ / 2`. -/
theorem wp_second (L : PeriodPair) (a : ℂ) (ha : a ∉ L.lattice) :
    deriv L.derivWeierstrassP a = 6 * L.weierstrassP a ^ 2 - L.g₂ / 2 := by
  have hprod : ∀ z, z ∉ L.lattice → L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    intro z hz
    have d1 := hasDerivAt_wp L z hz
    have d2 := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
    have e1 : (fun w => L.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
        fun w => 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃ := by
      filter_upwards [ev_notMem' L hz] with w hw
      exact L.derivWeierstrassP_sq w hw
    have d3 := d2.fun_pow 2
    have d4 := (((d1.fun_pow 3).const_mul 4).fun_sub (d1.const_mul L.g₂)).sub_const L.g₃
    have d5 := d3.unique (d4.congr_of_eventuallyEq e1)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at d5
    linear_combination d5
  have hcont : AnalyticAt ℂ
      (fun z => 2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) a := by
    have b1 := (L.analyticOnNhd_derivWeierstrassP a ha).deriv
    have b2 := L.analyticOnNhd_weierstrassP a ha
    exact ((analyticAt_const.fun_mul b1).fun_sub (analyticAt_const.fun_mul (b2.fun_pow 2))).fun_add
      analyticAt_const
  have hR : 2 * deriv L.derivWeierstrassP a - 12 * L.weierstrassP a ^ 2 + L.g₂ = 0 := by
    rcases (L.analyticOnNhd_derivWeierstrassP a ha).eventually_eq_zero_or_eventually_ne_zero
      with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ev_notMem' L ha))
      refine wp_nonconst L a (L.weierstrassP a) ha ?_
      filter_upwards [Metric.ball_mem_nhds a hε] with z hz
      refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
        (fun w hw => (hasDerivAt_wp L w (hball w hw).2).differentiableAt.differentiableWithinAt)
        (fun w hw => ?_) hz (Metric.mem_ball_self hε)
      exact (hasDerivAt_wp L w (hball w hw).2).deriv.trans (hball w hw).1
    · have t1 : Tendsto (fun z => 2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂)
          (𝓝[≠] a) (𝓝 (2 * deriv L.derivWeierstrassP a - 12 * L.weierstrassP a ^ 2 + L.g₂)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun z => 2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂)
          (𝓝[≠] a) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h, ev_notMem L a] with z hz1 hz2
        exact ((mul_eq_zero.1 (hprod z hz2)).resolve_left hz1).symm
      exact tendsto_nhds_unique t1 t2
  linear_combination hR / 2

/-! ### the two identities -/

theorem wp_shift (L : PeriodPair) (z l : ℂ) (hl : l ∈ L.lattice) :
    L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩

theorem dwp_shift (L : PeriodPair) (z l : ℂ) (hl : l ∈ L.lattice) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z := L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem ev_shift (L : PeriodPair) (x u : ℂ) : ∀ᶠ t in 𝓝[≠] x, t + u ∉ L.lattice :=
  (tendsto_shift x u).eventually (ev_notMem L (x + u))

/-- The generic identity. -/
theorem generic (L : PeriodPair) (a : ℂ) (ha : a ∉ L.lattice) (hd : L.derivWeierstrassP a ≠ 0)
    (t : ℂ) (ht : t ∉ L.lattice) (h1 : t + -a ∉ L.lattice) (h2 : t + a ∉ L.lattice) :
    (zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) *
      (L.weierstrassP t - L.weierstrassP a) = L.derivWeierstrassP a := by
  have h2a : a + a ∉ L.lattice := by
    intro h
    have e1 : L.derivWeierstrassP (-a + (a + a)) = L.derivWeierstrassP (-a) :=
      dwp_shift L (-a) (a + a) h
    have e2 : -a + (a + a) = a := by ring
    rw [e2, L.derivWeierstrassP_neg] at e1
    refine hd ?_
    linear_combination e1 / 2
  have hB : ∀ x, x + -a ∉ L.lattice → x + a ∉ L.lattice →
      AnalyticAt ℂ (fun t => zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) x := fun x h1 h2 =>
    ((zeta_an L x (-a) h1).fun_sub (zeta_an L x a h2)).fun_add analyticAt_const
  have hW : ∀ x, x ∉ L.lattice →
      AnalyticAt ℂ (fun t => L.weierstrassP t - L.weierstrassP a) x := fun x hx =>
    (L.analyticOnNhd_weierstrassP x hx).fun_sub analyticAt_const
  -- near a pole of the first zeta term
  have hcase : ∀ x, x + -a ∈ L.lattice → ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧
      A x = L.derivWeierstrassP a ∧ ∀ᶠ t in 𝓝[≠] x,
        (zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) *
          (L.weierstrassP t - L.weierstrassP a) = A t := by
    intro x hx
    have ex : x = a + (x + -a) := by ring
    have hxL : x ∉ L.lattice := by
      intro h
      apply ha
      have h3 := L.lattice.sub_mem h hx
      have e : x - (x + -a) = a := by ring
      rwa [e] at h3
    have hxa : x + a ∉ L.lattice := by
      intro h
      apply h2a
      have h3 := L.lattice.sub_mem h hx
      have e : x + a - (x + -a) = a + a := by ring
      rwa [e] at h3
    obtain ⟨T, hT, hTt⟩ := zeta_pole L x (-a) hx
    have hv : L.weierstrassP x = L.weierstrassP a := by
      rw [ex]
      exact wp_shift L a (x + -a) hx
    have hv' : L.derivWeierstrassP x = L.derivWeierstrassP a := by
      rw [ex]
      exact dwp_shift L a (x + -a) hx
    obtain ⟨A, hA1, hA2, hA3⟩ := key1 (f := fun t => L.weierstrassP t - L.weierstrassP a)
      (p := fun t => zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a)
      (Q := fun t => T t - zeta L (t + a) + 2 * zeta L a) (x := x) (hW x hxL)
      (by show L.weierstrassP x - L.weierstrassP a = 0; rw [hv, sub_self])
      ((hT.fun_sub (zeta_an L x a hxa)).fun_add analyticAt_const)
      (by
        filter_upwards [hTt] with t ht
        show zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a =
          1 / (t - x) + (T t - zeta L (t + a) + 2 * zeta L a)
        rw [ht]
        ring)
    refine ⟨A, hA1, ?_, hA3⟩
    rw [hA2, ((hasDerivAt_wp L x hxL).sub_const (L.weierstrassP a)).deriv, hv']
  obtain ⟨c, hc⟩ := liou L (fun t => (zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) *
      (L.weierstrassP t - L.weierstrassP a)) (by
    intro x
    by_cases hx : x ∈ L.lattice
    · have hx1 : x + -a ∉ L.lattice := by
        intro h
        apply ha
        have h3 := L.lattice.sub_mem hx h
        have e : x - (x + -a) = a := by ring
        rwa [e] at h3
      have hx2 : x + a ∉ L.lattice := by
        intro h
        apply ha
        have h3 := L.lattice.sub_mem h hx
        have e : x + a - x = a := by ring
        rwa [e] at h3
      obtain ⟨Q, hQ, hQt⟩ := wp_pole L x 0 (by rw [add_zero]; exact hx)
      have hv0 : zeta L (x + -a) - zeta L (x + a) + 2 * zeta L a = 0 := by
        obtain ⟨η, hη⟩ := zeta_quasi L x hx
        have e1 := hη a ha
        have e2 := hη (-a) (fun h => ha (by simpa using L.lattice.neg_mem h))
        rw [add_comm x (-a), add_comm x a, e1, e2, zeta_neg]
        ring
      have hv1 : deriv (fun t => zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) x = 0 := by
        have d1 := (hasDerivAt_zeta L (x + -a) hx1).comp_add_const x (-a)
        have d2 := (hasDerivAt_zeta L (x + a) hx2).comp_add_const x a
        refine ((d1.fun_sub d2).add_const (2 * zeta L a)).deriv.trans ?_
        rw [add_comm x (-a), add_comm x a, wp_shift L (-a) x hx, wp_shift L a x hx, L.weierstrassP_neg]
        ring
      obtain ⟨A, hA1, _, hA3⟩ := key2 (p := fun t => L.weierstrassP t - L.weierstrassP a)
        (Q := fun t => Q t - L.weierstrassP a) (hB x hx1 hx2) hv0 hv1 (hQ.fun_sub analyticAt_const)
        (Filter.Eventually.of_forall fun t => by
          have h3 := hQt t
          rw [add_zero] at h3
          show L.weierstrassP t - L.weierstrassP a = 1 / (t - x) ^ 2 + (Q t - L.weierstrassP a)
          rw [h3]
          ring)
      exact ⟨A, hA1, hA3.mono fun t ht => (mul_comm _ _).trans ht⟩
    · by_cases hx1 : x + -a ∈ L.lattice
      · obtain ⟨A, h3, _, h5⟩ := hcase x hx1
        exact ⟨A, h3, h5⟩
      · by_cases hx2 : x + a ∈ L.lattice
        · obtain ⟨T, hT, hTt⟩ := zeta_pole L x a hx2
          have hv : L.weierstrassP x = L.weierstrassP a := by
            have e1 := wp_shift L (-a) (x + a) hx2
            have e2 : -a + (x + a) = x := by ring
            rw [e2, L.weierstrassP_neg] at e1
            exact e1
          obtain ⟨A, hA1, _, hA3⟩ := key1 (f := fun t => L.weierstrassP t - L.weierstrassP a)
            (p := fun t => -(zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a))
            (Q := fun t => T t - zeta L (t + -a) - 2 * zeta L a) (x := x) (hW x hx)
            (by show L.weierstrassP x - L.weierstrassP a = 0; rw [hv, sub_self])
            ((hT.fun_sub (zeta_an L x (-a) hx1)).fun_sub analyticAt_const)
            (by
              filter_upwards [hTt] with t ht
              show -(zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) =
                1 / (t - x) + (T t - zeta L (t + -a) - 2 * zeta L a)
              rw [ht]
              ring)
          refine ⟨fun t => -A t, hA1.fun_neg, hA3.mono fun t ht => ?_⟩
          have ht' : -(zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) *
            (L.weierstrassP t - L.weierstrassP a) = A t := ht
          show (zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) *
            (L.weierstrassP t - L.weierstrassP a) = -A t
          rw [← ht']
          ring
        · exact ⟨_, (hB x hx1 hx2).fun_mul (hW x hx), Filter.Eventually.of_forall fun t => rfl⟩) (by
    intro x l hl
    obtain ⟨η, hη⟩ := zeta_quasi L l hl
    filter_upwards [ev_shift L x (-a), ev_shift L x a] with t ht1 ht2
    have e1 : t + l + -a = t + -a + l := by ring
    have e2 : t + l + a = t + a + l := by ring
    show (zeta L (t + l + -a) - zeta L (t + l + a) + 2 * zeta L a) *
      (L.weierstrassP (t + l) - L.weierstrassP a) = _
    rw [e1, e2, hη _ ht1, hη _ ht2, wp_shift L t l hl]
    ring)
  obtain ⟨A, hA1, hA2, hA3⟩ := hcase a (by rw [add_neg_cancel]; exact L.lattice.zero_mem)
  have hcv : c = L.derivWeierstrassP a := by rw [← hc a A hA1.continuousAt hA3, hA2]
  rw [← hcv]
  exact hc t (fun t => (zeta L (t + -a) - zeta L (t + a) + 2 * zeta L a) *
      (L.weierstrassP t - L.weierstrassP a)) ((hB t h1 h2).fun_mul (hW t ht)).continuousAt
    (Filter.Eventually.of_forall fun t => rfl)

/-- The half-period identity, with nonzero constant. -/
theorem halfPeriod (L : PeriodPair) (a : ℂ) (ha : a ∉ L.lattice) (hd : L.derivWeierstrassP a = 0) :
    3 * L.weierstrassP a ^ 2 - L.g₂ / 4 ≠ 0 ∧ ∀ t, t ∉ L.lattice → t + a ∉ L.lattice →
      (L.weierstrassP t - L.weierstrassP a) * (L.weierstrassP (t + a) - L.weierstrassP a) =
        3 * L.weierstrassP a ^ 2 - L.g₂ / 4 := by
  have hW : ∀ x, x ∉ L.lattice →
      AnalyticAt ℂ (fun t => L.weierstrassP t - L.weierstrassP a) x := fun x hx =>
    (L.analyticOnNhd_weierstrassP x hx).fun_sub analyticAt_const
  have hV : ∀ x, x + a ∉ L.lattice →
      AnalyticAt ℂ (fun t => L.weierstrassP (t + a) - L.weierstrassP a) x := fun x hx =>
    (wp_an L x a hx).fun_sub analyticAt_const
  have hcase : ∀ x, x ∈ L.lattice → ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧
      A x = 3 * L.weierstrassP a ^ 2 - L.g₂ / 4 ∧ ∀ᶠ t in 𝓝[≠] x,
        (L.weierstrassP t - L.weierstrassP a) * (L.weierstrassP (t + a) - L.weierstrassP a) =
          A t := by
    intro x hx
    have hxa : ∀ y, y + a ∉ L.lattice → HasDerivAt
        (fun t => L.weierstrassP (t + a) - L.weierstrassP a) (L.derivWeierstrassP (y + a)) y :=
      fun y hy => ((hasDerivAt_wp L (y + a) hy).comp_add_const y a).sub_const _
    have hx2 : x + a ∉ L.lattice := by
      intro h
      apply ha
      have h3 := L.lattice.sub_mem h hx
      have e : x + a - x = a := by ring
      rwa [e] at h3
    obtain ⟨Q, hQ, hQt⟩ := wp_pole L x 0 (by rw [add_zero]; exact hx)
    have d0 : L.weierstrassP (x + a) - L.weierstrassP a = 0 := by
      rw [add_comm x a, wp_shift L a x hx, sub_self]
    have d1 : deriv (fun t => L.weierstrassP (t + a) - L.weierstrassP a) x = 0 := by
      rw [(hxa x hx2).deriv, add_comm x a, dwp_shift L a x hx, hd]
    have hev : ∀ᶠ y in 𝓝 x, y + a ∉ L.lattice := by
      have hc : Tendsto (fun y : ℂ => y + a) (𝓝 x) (𝓝 (x + a)) :=
        (show Continuous fun y : ℂ => y + a by fun_prop).tendsto x
      exact hc.eventually (ev_notMem' L hx2)
    have d2 : deriv (deriv (fun t => L.weierstrassP (t + a) - L.weierstrassP a)) x =
        6 * L.weierstrassP a ^ 2 - L.g₂ / 2 := by
      have e1 : deriv (fun t => L.weierstrassP (t + a) - L.weierstrassP a) =ᶠ[𝓝 x]
          fun y => L.derivWeierstrassP (y + a) := by
        filter_upwards [hev] with y hy
        exact (hxa y hy).deriv
      have e2 := ((L.analyticOnNhd_derivWeierstrassP (x + a)
        hx2).differentiableAt.hasDerivAt).comp_add_const x a
      rw [e1.deriv_eq, e2.deriv, wp_second L (x + a) hx2, add_comm x a, wp_shift L a x hx]
    obtain ⟨A, hA1, hA2, hA3⟩ := key2 (p := fun t => L.weierstrassP t - L.weierstrassP a)
      (Q := fun t => Q t - L.weierstrassP a) (hV x hx2) d0 d1 (hQ.fun_sub analyticAt_const)
      (Filter.Eventually.of_forall fun t => by
        have h3 := hQt t
        rw [add_zero] at h3
        show L.weierstrassP t - L.weierstrassP a = 1 / (t - x) ^ 2 + (Q t - L.weierstrassP a)
        rw [h3]
        ring)
    refine ⟨A, hA1, ?_, hA3⟩
    rw [hA2, d2]
    ring
  obtain ⟨c, hc⟩ := liou L (fun t => (L.weierstrassP t - L.weierstrassP a) *
      (L.weierstrassP (t + a) - L.weierstrassP a)) (by
    intro x
    by_cases hx : x ∈ L.lattice
    · obtain ⟨A, h3, _, h5⟩ := hcase x hx
      exact ⟨A, h3, h5⟩
    · by_cases hx2 : x + a ∈ L.lattice
      · obtain ⟨Q, hQ, hQt⟩ := wp_pole L x a hx2
        have e2 : -a + (x + a) = x := by ring
        have d0 : L.weierstrassP x - L.weierstrassP a = 0 := by
          have e1 := wp_shift L (-a) (x + a) hx2
          rw [e2, L.weierstrassP_neg] at e1
          rw [e1, sub_self]
        have d1 : deriv (fun t => L.weierstrassP t - L.weierstrassP a) x = 0 := by
          have e1 := dwp_shift L (-a) (x + a) hx2
          rw [e2, L.derivWeierstrassP_neg, hd, neg_zero] at e1
          rw [((hasDerivAt_wp L x hx).sub_const (L.weierstrassP a)).deriv, e1]
        obtain ⟨A, hA1, _, hA3⟩ := key2
          (p := fun t => L.weierstrassP (t + a) - L.weierstrassP a)
          (Q := fun t => Q t - L.weierstrassP a) (hW x hx) d0 d1 (hQ.fun_sub analyticAt_const)
          (Filter.Eventually.of_forall fun t => by
            show L.weierstrassP (t + a) - L.weierstrassP a =
              1 / (t - x) ^ 2 + (Q t - L.weierstrassP a)
            rw [hQt t]
            ring)
        exact ⟨A, hA1, hA3.mono fun t ht => (mul_comm _ _).trans ht⟩
      · exact ⟨_, (hW x hx).fun_mul (hV x hx2), Filter.Eventually.of_forall fun t => rfl⟩) (by
    intro x l hl
    refine Filter.Eventually.of_forall fun t => ?_
    have e2 : t + l + a = t + a + l := by ring
    show (L.weierstrassP (t + l) - L.weierstrassP a) *
      (L.weierstrassP (t + l + a) - L.weierstrassP a) = _
    rw [e2, wp_shift L t l hl, wp_shift L (t + a) l hl])
  obtain ⟨A, hA1, hA2, hA3⟩ := hcase 0 L.lattice.zero_mem
  have hcv : c = 3 * L.weierstrassP a ^ 2 - L.g₂ / 4 := by
    rw [← hc 0 A hA1.continuousAt hA3, hA2]
  have hall : ∀ t, t ∉ L.lattice → t + a ∉ L.lattice →
      (L.weierstrassP t - L.weierstrassP a) * (L.weierstrassP (t + a) - L.weierstrassP a) =
        3 * L.weierstrassP a ^ 2 - L.g₂ / 4 := by
    intro t ht1 ht2
    rw [← hcv]
    exact hc t (fun t => (L.weierstrassP t - L.weierstrassP a) *
      (L.weierstrassP (t + a) - L.weierstrassP a)) ((hW t ht1).fun_mul (hV t ht2)).continuousAt
      (Filter.Eventually.of_forall fun t => rfl)
  refine ⟨fun h0 => ?_, hall⟩
  obtain ⟨b, hb, hbv⟩ := wp_onto L (L.weierstrassP a + 1)
  have hba : b + a ∉ L.lattice := by
    intro h
    have e1 := wp_shift L (-a) (b + a) h
    have e2 : -a + (b + a) = b := by ring
    rw [e2, L.weierstrassP_neg, hbv] at e1
    have h3 : (1 : ℂ) = 0 := by linear_combination e1
    exact one_ne_zero h3
  have hne : ∀ᶠ t in 𝓝 b, L.weierstrassP t - L.weierstrassP a ≠ 0 := by
    refine (hW b hb).continuousAt.eventually_ne ?_
    show L.weierstrassP b - L.weierstrassP a ≠ 0
    rw [hbv]
    have h3 : L.weierstrassP a + 1 - L.weierstrassP a = 1 := by ring
    rw [h3]
    exact one_ne_zero
  refine wp_nonconst L (b + a) (L.weierstrassP a) hba ?_
  have hc2 : Tendsto (fun z : ℂ => z + -a) (𝓝 (b + a)) (𝓝 b) := by
    have h3 : Continuous (fun z : ℂ => z + -a) := by fun_prop
    have h4 : Tendsto (fun z : ℂ => z + -a) (𝓝 (b + a)) (𝓝 (b + a + -a)) := h3.tendsto _
    have e : b + a + -a = b := by ring
    rwa [e] at h4
  filter_upwards [hc2.eventually hne, hc2.eventually (ev_notMem' L hb), ev_notMem' L hba]
    with z hz1 hz2 hz3
  have e : z + -a + a = z := by ring
  have h3 := hall (z + -a) hz2 (by rw [e]; exact hz3)
  rw [e, h0] at h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hz1)

/-! ### `σ' = σ ζ` -/

/-- One factor of `σ`. -/
noncomputable def fac (l z : ℂ) : ℂ :=
  if l = 0 then 1 else (1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2))

theorem sigma_eq (L : PeriodPair) (z : ℂ) :
    sigma L z = z * ∏' l : L.lattice, fac (l : ℂ) z := rfl

theorem fac_diff (l : ℂ) : Differentiable ℂ (fac l) := by
  by_cases h : l = 0
  · have e : fac l = fun _ => (1 : ℂ) := by
      funext z
      simp [fac, h]
    rw [e]
    exact differentiable_const _
  · have e : fac l = fun z => (1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2)) := by
      funext z
      simp [fac, h]
    rw [e]
    fun_prop

theorem elem_bound (w : ℂ) (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w) * Complex.exp (w + w ^ 2 / 2) - 1‖ ≤ 3 * ‖w‖ ^ 3 := by
  have hd : ∀ v : ℂ, HasDerivAt (fun v : ℂ => (1 - v) * Complex.exp (v + v ^ 2 / 2))
      (-(v ^ 2 * Complex.exp (v + v ^ 2 / 2))) v := by
    intro v
    have a1 : HasDerivAt (fun v : ℂ => 1 - v) (-1) v := (hasDerivAt_id' v).const_sub 1
    have a2 : HasDerivAt (fun v : ℂ => v + v ^ 2 / 2) (1 + v) v := by
      have b1 := (hasDerivAt_id' v).fun_add (((hasDerivAt_id' v).fun_pow 2).div_const 2)
      refine b1.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    refine (a1.fun_mul a2.cexp).congr_deriv ?_
    ring
  have hb : ∀ v ∈ Metric.closedBall (0 : ℂ) ‖w‖,
      ‖-(v ^ 2 * Complex.exp (v + v ^ 2 / 2))‖ ≤ 3 * ‖w‖ ^ 2 := by
    intro v hv
    have hv1 : ‖v‖ ≤ ‖w‖ := by simpa using hv
    have hv2 : ‖v‖ ≤ 1 / 2 := hv1.trans hw
    have h1 : ‖Complex.exp (v + v ^ 2 / 2)‖ ≤ 3 := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      have h2 : ‖v + v ^ 2 / 2‖ ≤ 1 := by
        refine (norm_add_le _ _).trans ?_
        have h3 : ‖v ^ 2 / 2‖ = ‖v‖ ^ 2 / 2 := by
          rw [norm_div, norm_pow]
          norm_num
        rw [h3]
        nlinarith [norm_nonneg v]
      have h4 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact (Real.exp_le_exp.2 h2).trans h4.le
    rw [norm_neg, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg v) hv1 2) (by positivity) (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hd v).hasDerivWithinAt) hb (convex_closedBall (0 : ℂ) ‖w‖)
    (Metric.mem_closedBall_self (norm_nonneg w))
    (show w ∈ Metric.closedBall (0 : ℂ) ‖w‖ by simp)
  have e : (1 - (0 : ℂ)) * Complex.exp (0 + 0 ^ 2 / 2) = 1 := by simp
  rw [e, sub_zero] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem fac_bound (r : ℝ) (hr : 0 < r) (s l : ℂ) (hs : ‖s‖ < r) (h : 2 * r ≤ ‖l‖) :
    ‖fac l s - 1‖ ≤ 3 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith
  have hl0 : l ≠ 0 := norm_pos_iff.1 hl
  have e1 : fac l s = (1 - s / l) * Complex.exp (s / l + (s / l) ^ 2 / 2) := by
    have e0 : s ^ 2 / (2 * l ^ 2) = (s / l) ^ 2 / 2 := by field_simp <;> ring
    unfold fac
    rw [if_neg hl0, e0]
  have e2 : ‖l‖ ^ (-3 : ℝ) = (‖l‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg hl.le]
    norm_cast
  have h1 : ‖s / l‖ ≤ r / ‖l‖ := by
    rw [norm_div]
    exact div_le_div_of_nonneg_right hs.le hl.le
  have h2 : r / ‖l‖ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hl (by norm_num)]
    linarith
  rw [e1, e2]
  refine (elem_bound _ (h1.trans h2)).trans ?_
  have h3 : ‖s / l‖ ^ 3 ≤ (r / ‖l‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3
  have h4 : 3 * r ^ 3 * (‖l‖ ^ 3)⁻¹ = 3 * (r / ‖l‖) ^ 3 := by
    rw [div_pow]
    ring
  rw [h4]
  linarith

theorem fac_mult (L : PeriodPair) (r : ℝ) (hr : 0 < r) :
    MultipliableLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) => fac (l : ℂ) z)
      (Metric.ball (0 : ℂ) r) := by
  have hfin : ∀ᶠ l : L.lattice in cofinite, ∀ x ∈ Metric.ball (0 : ℂ) r,
      ‖fac (l : ℂ) x - 1‖ ≤ 3 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
    refine Filter.eventually_cofinite.2 ?_
    refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) (2 * r))).subset ?_
    intro l hl
    by_contra hcon
    have hl' : ¬ ∀ x ∈ Metric.ball (0 : ℂ) r,
      ‖fac (l : ℂ) x - 1‖ ≤ 3 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := hl
    apply hl'
    intro x hx
    have h1 : 2 * r < ‖l‖ := by simpa using hcon
    exact fac_bound r hr x l (by simpa using hx) h1.le
  have h := Summable.multipliableLocallyUniformlyOn_one_add
    (f := fun (l : L.lattice) (z : ℂ) => fac (l : ℂ) z - 1) Metric.isOpen_ball
    ((summable_cube L).mul_left (3 * r ^ 3)) hfin
    (fun l => ((fac_diff (l : ℂ)).sub_const 1).continuous.continuousOn)
  have e : (fun (l : L.lattice) (z : ℂ) => 1 + (fac (l : ℂ) z - 1)) =
      fun (l : L.lattice) (z : ℂ) => fac (l : ℂ) z := by
    funext l z
    ring
  rw [e] at h
  exact h

theorem hasDerivAt_sigma (L : PeriodPair) (u : ℂ) (hu : sigma L u ≠ 0) :
    u ∉ L.lattice ∧ HasDerivAt (sigma L) (sigma L u * zeta L u) u := by
  rw [sigma_eq] at hu
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hu
  have hP : ∏' l : L.lattice, fac (l : ℂ) u ≠ 0 := right_ne_zero_of_mul hu
  have hf : ∀ l : L.lattice, fac (l : ℂ) u ≠ 0 := by
    intro l hl
    exact hP (tprod_of_exists_eq_zero ⟨l, hl⟩)
  have huL : u ∉ L.lattice := by
    intro h
    apply hf ⟨u, h⟩
    show fac u u = 0
    unfold fac
    rw [if_neg hu0, div_self hu0, sub_self, zero_mul]
  refine ⟨huL, ?_⟩
  have hr : 0 < ‖u‖ + 1 := by positivity
  have hmem : u ∈ Metric.ball (0 : ℂ) (‖u‖ + 1) := by simp
  have hm := fac_mult L (‖u‖ + 1) hr
  have hlog : ∀ l : L.lattice, logDeriv (fac (l : ℂ)) u = gz (l : ℂ) u := by
    intro l
    by_cases h : (l : ℂ) = 0
    · have e : fac (l : ℂ) = fun _ => (1 : ℂ) := by
        funext z
        simp [fac, h]
      rw [e, logDeriv_apply, deriv_const, zero_div]
      simp [gz, h]
    · have e : fac (l : ℂ) = fun z =>
          (1 - z / (l : ℂ)) * Complex.exp (z / l + z ^ 2 / (2 * (l : ℂ) ^ 2)) := by
        funext z
        simp [fac, h]
      have hul : u - (l : ℂ) ≠ 0 := by
        intro h1
        apply huL
        rw [sub_eq_zero.1 h1]
        exact l.2
      have hul' : (l : ℂ) - u ≠ 0 := by
        intro h1
        apply hul
        linear_combination -h1
      have a1 : HasDerivAt (fun z : ℂ => 1 - z / (l : ℂ)) (-(1 / (l : ℂ))) u :=
        ((hasDerivAt_id' u).div_const (l : ℂ)).const_sub 1
      have a2 : HasDerivAt (fun z : ℂ => z / (l : ℂ) + z ^ 2 / (2 * (l : ℂ) ^ 2))
          (1 / (l : ℂ) + u / (l : ℂ) ^ 2) u := by
        have b1 := ((hasDerivAt_id' u).div_const (l : ℂ)).fun_add
          (((hasDerivAt_id' u).fun_pow 2).div_const (2 * (l : ℂ) ^ 2))
        refine b1.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp <;> ring
      have a3 := a1.fun_mul a2.cexp
      have hex := Complex.exp_ne_zero (u / (l : ℂ) + u ^ 2 / (2 * (l : ℂ) ^ 2))
      rw [logDeriv_apply, e, a3.deriv]
      unfold gz
      beta_reduce
      rw [if_neg h]
      have h1 : 1 - u / (l : ℂ) = (l - u) / l := by field_simp <;> ring
      rw [h1]
      have h2 : 1 / (u - (l : ℂ)) = -(1 / ((l : ℂ) - u)) := by
        rw [← div_neg]
        congr 1
        ring
      rw [h2]
      field_simp <;> ring
  have hsum : Summable fun l : L.lattice => logDeriv (fac (l : ℂ)) u := by
    simp only [hlog]
    exact (hasSum_Sz L u).summable
  have h1 := logDeriv_tprod_eq_tsum (f := fun (l : L.lattice) (z : ℂ) => fac (l : ℂ) z)
    Metric.isOpen_ball hmem hf (fun l => (fac_diff (l : ℂ)).differentiableOn) hsum hm hP
  have h2 : ∑' l : L.lattice, logDeriv (fac (l : ℂ)) u = Sz L u := tsum_congr hlog
  have h3 : logDeriv (fun z => ∏' l : L.lattice, fac (l : ℂ) z) u = Sz L u := h1.trans h2
  have h4 : DifferentiableOn ℂ (fun z => ∏' l : L.lattice, fac (l : ℂ) z)
      (Metric.ball (0 : ℂ) (‖u‖ + 1)) := by
    have h5 := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1
      hm.hasProdLocallyUniformlyOn
    refine h5.differentiableOn (Filter.Eventually.of_forall fun s => ?_) Metric.isOpen_ball
    exact DifferentiableOn.fun_finsetProd fun l _ => (fac_diff (l : ℂ)).differentiableOn
  have h5 := (h4.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
  have h6 : deriv (fun z => ∏' l : L.lattice, fac (l : ℂ) z) u =
      Sz L u * ∏' l : L.lattice, fac (l : ℂ) u := by
    rw [← h3, logDeriv_apply]
    exact (div_mul_cancel₀ _ hP).symm
  rw [h6] at h5
  have e : sigma L = fun z => z * ∏' l : L.lattice, fac (l : ℂ) z := by
    funext z
    exact sigma_eq L z
  rw [e]
  refine ((hasDerivAt_id' u).fun_mul h5).congr_deriv ?_
  rw [zeta_eq]
  field_simp <;> ring

theorem part2 (L : PeriodPair) (a : ℂ) (ha : a ∉ L.lattice) (hd : L.derivWeierstrassP a ≠ 0)
    (t : ℂ) (ht : t ∉ L.lattice) (hs : sigma L (t - a) / sigma L (t + a) ∈ Complex.slitPlane) :
    HasDerivAt (antiderivGeneric L a) (1 / (L.weierstrassP t - L.weierstrassP a)) t := by
  have hq : sigma L (t - a) / sigma L (t + a) ≠ 0 := Complex.slitPlane_ne_zero hs
  have hn : sigma L (t - a) ≠ 0 := fun h => hq (by rw [h, zero_div])
  have hm : sigma L (t + a) ≠ 0 := fun h => hq (by rw [h, div_zero])
  obtain ⟨h1, d1⟩ := hasDerivAt_sigma L (t - a) hn
  obtain ⟨h2, d2⟩ := hasDerivAt_sigma L (t + a) hm
  have hid := generic L a ha hd t ht (by rw [← sub_eq_add_neg]; exact h1) h2
  rw [← sub_eq_add_neg] at hid
  have hne : L.weierstrassP t - L.weierstrassP a ≠ 0 := by
    intro h
    rw [h, mul_zero] at hid
    exact hd hid.symm
  have d3 := ((d1.comp_sub_const t a).fun_div (d2.comp_add_const t a) hm).clog hs
  have d4 : HasDerivAt (fun t : ℂ => 2 * zeta L a * t) (2 * zeta L a) t := by
    refine ((hasDerivAt_id' t).const_mul (2 * zeta L a)).congr_deriv ?_
    ring
  have d5 := (d4.fun_add d3).div_const (L.derivWeierstrassP a)
  have e : antiderivGeneric L a = fun t => (2 * zeta L a * t +
      Complex.log (sigma L (t - a) / sigma L (t + a))) / L.derivWeierstrassP a := rfl
  rw [e]
  refine d5.congr_deriv ?_
  have h3 : (sigma L (t - a) * zeta L (t - a) * sigma L (t + a) -
      sigma L (t - a) * (sigma L (t + a) * zeta L (t + a))) / sigma L (t + a) ^ 2 /
      (sigma L (t - a) / sigma L (t + a)) = zeta L (t - a) - zeta L (t + a) := by
    field_simp <;> ring
  rw [h3, div_eq_div_iff hd hne, one_mul, ← hid]
  ring

theorem part3 (L : PeriodPair) (a : ℂ) (ha : a ∉ L.lattice) (hd : L.derivWeierstrassP a = 0)
    (t : ℂ) (ht : t ∉ L.lattice) (hta : t + a ∉ L.lattice) :
    HasDerivAt (antiderivHalfPeriod L a) (1 / (L.weierstrassP t - L.weierstrassP a)) t := by
  obtain ⟨h0, hall⟩ := halfPeriod L a ha hd
  have hid := hall t ht hta
  have hne : L.weierstrassP t - L.weierstrassP a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hid
    exact h0 hid.symm
  have d1 := (hasDerivAt_zeta L (t + a) hta).comp_add_const t a
  have d2 : HasDerivAt (fun t : ℂ => L.weierstrassP a * t) (L.weierstrassP a) t := by
    refine ((hasDerivAt_id' t).const_mul (L.weierstrassP a)).congr_deriv ?_
    ring
  have d3 := ((d1.fun_add d2).fun_neg).div_const (3 * L.weierstrassP a ^ 2 - L.g₂ / 4)
  have e : antiderivHalfPeriod L a = fun t => -(zeta L (t + a) + L.weierstrassP a * t) /
      (3 * L.weierstrassP a ^ 2 - L.g₂ / 4) := rfl
  rw [e]
  refine d3.congr_deriv ?_
  rw [div_eq_div_iff h0 hne, one_mul, ← hid]
  ring

end OMA.Weier

theorem OMA.solution : type_of% @OMA.S_mo_180381.main :=
  ⟨OMA.Weier.wp_onto, OMA.Weier.part2, OMA.Weier.part3⟩
