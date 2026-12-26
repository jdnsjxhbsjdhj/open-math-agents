import OMAStatements.S_mo_372650
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_372650 Filter Topology

lemma cont_dbar {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) : Continuous (dbar u) := by
  have h : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  unfold dbar
  fun_prop

lemma ibp {w u : ℂ → ℂ} (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (hu : ContDiff ℝ 1 u) :
    ∫ z, w z * dbar u z = - ∫ z, dbar w z * u z := by
  have cw : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by norm_num)
  have cu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have cw0 := hw.continuous
  have cu0 := hu.continuous
  have i1 : ∀ v : ℂ, Integrable (fun z => fderiv ℝ w z v * u z) := fun v =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have i2 : ∀ v : ℂ, Integrable (fun z => w z * fderiv ℝ u z v) := fun v =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right
  have i3 : Integrable (fun z => w z * u z) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_right
  have key : ∀ v : ℂ, ∫ z, w z * fderiv ℝ u z v = - ∫ z, fderiv ℝ w z v * u z := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 v) (i2 v) i3
      (fun x _ => (hw.differentiable (by norm_num)) x)
      (fun x _ => (hu.differentiable (by norm_num)) x)
  have e1 : ∀ z, w z * dbar u z = (1/2) * (w z * fderiv ℝ u z 1)
      + (Complex.I/2) * (w z * fderiv ℝ u z Complex.I) := by
    intro z; unfold dbar; ring
  have e2 : ∀ z, dbar w z * u z = (1/2) * (fderiv ℝ w z 1 * u z)
      + (Complex.I/2) * (fderiv ℝ w z Complex.I * u z) := by
    intro z; unfold dbar; ring
  simp_rw [e1, e2]
  rw [integral_add ((i2 1).const_mul _) ((i2 _).const_mul _),
    integral_add ((i1 1).const_mul _) ((i1 _).const_mul _)]
  simp only [integral_const_mul, key]
  ring

lemma dbar_scale {w : ℂ → ℂ} (hw : ContDiff ℝ 1 w) (r : ℝ) (z : ℂ) :
    dbar (fun z => w (r • z)) z = r * dbar w (r • z) := by
  have h : HasFDerivAt (fun z : ℂ => w (r • z))
      ((fderiv ℝ w (r • z)).comp (r • ContinuousLinearMap.id ℝ ℂ)) z :=
    HasFDerivAt.comp z ((hw.differentiable (by norm_num)) (r • z)).hasFDerivAt
      ((hasFDerivAt_id z).const_smul r)
  have l : ∀ v : ℂ, ((fderiv ℝ w (r • z)).comp (r • ContinuousLinearMap.id ℝ ℂ)) v
      = r * fderiv ℝ w (r • z) v := fun v => by
    rw [← Complex.real_smul, ← map_smul]; rfl
  unfold dbar
  rw [h.fderiv, l, l]
  ring

lemma part1 (u : ℂ → ℂ) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport (dbar u))
    (hne : ∫ z, dbar u z ≠ 0) : ¬ MemLp u 2 volume := by
  intro hL
  have hu2 : Integrable (fun z => ‖u z‖ ^ 2) := by
    simpa using hL.integrable_norm_pow (by norm_num)
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let w : ℂ → ℂ := fun z => (b z : ℂ)
  have hw : ContDiff ℝ 1 w := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hwc : HasCompactSupport w := b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hw1 : ∀ z : ℂ, ‖z‖ ≤ 1 → w z = 1 := by
    intro z hz
    have : b z = 1 := b.one_of_mem_closedBall (by simpa using hz)
    simp [w, this]
  have hd0 : ∀ z : ℂ, ‖z‖ < 1 → dbar w z = 0 := by
    intro z hz
    have : w =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      exact hw1 y (le_of_lt hy)
    unfold dbar
    rw [this.fderiv_eq]
    simp
  have hdc : HasCompactSupport (dbar w) := by
    apply hwc.fderiv (𝕜 := ℝ) |>.mono
    intro z hz h
    apply hz
    simp [dbar, h]
  have cd := cont_dbar hw
  have iG : Integrable (fun z => ‖dbar w z‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hdc.comp_left (g := fun x : ℂ => ‖x‖ ^ 2) (by simp))
  set K := ∫ z, ‖dbar w z‖ ^ 2 with hK
  have hK0 : 0 ≤ K := integral_nonneg fun z => by positivity
  let s : ℕ → Set ℂ := fun n => {z | (n : ℝ) ≤ ‖z‖}
  have hs : ∀ n, MeasurableSet (s n) := fun n => measurableSet_le measurable_const measurable_norm
  have ha : Antitone s := by
    intro m n hmn z hz
    have h1 : (n : ℝ) ≤ ‖z‖ := hz
    have h2 : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    exact h2.trans h1
  have hT : Tendsto (fun n => ∫ z in s n, ‖u z‖ ^ 2) atTop (𝓝 0) := by
    have := tendsto_setIntegral_of_antitone (μ := volume) (f := fun z => ‖u z‖ ^ 2) (s := s) hs
      ha ⟨0, hu2.integrableOn⟩
    have he : ⋂ n, s n = ∅ := by
      ext z
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      simp only [s, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨n, not_le.2 hn⟩
    simpa [he] using this
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have main : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n → R ≤ n →
      ‖∫ z, dbar u z‖ ≤ ε * K + ε⁻¹ * ∫ z in s n, ‖u z‖ ^ 2 := by
    intro ε hε n hn hRn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let r : ℝ := (n : ℝ)⁻¹
    have hr : 0 < r := inv_pos.2 hn'
    have hW : ContDiff ℝ 1 (fun z : ℂ => w (r • z)) := hw.comp (contDiff_const_smul r)
    have hWc : HasCompactSupport (fun z : ℂ => w (r • z)) := hwc.comp_smul hr.ne'
    have h1 : ∫ z, dbar u z = ∫ z, w (r • z) * dbar u z := by
      congr 1; ext z
      by_cases hz : dbar u z = 0
      · simp [hz]
      · have : ‖z‖ ≤ n := (hR z (subset_tsupport _ hz)).trans hRn
        rw [hw1, one_mul]
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (inv_mul_le_one₀ hn').2 this
    have iS : Integrable (fun z => (r^2 * ‖dbar w (r • z)‖ ^ 2)) :=
      (iG.comp_smul hr.ne').const_mul _
    have hI : ∫ z, r^2 * ‖dbar w (r • z)‖ ^ 2 = K := by
      rw [integral_const_mul,
        Measure.integral_comp_smul volume (fun z => ‖dbar w z‖ ^ 2) r, ← hK,
        Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul]
      field_simp
    rw [h1, ibp hW hWc hu, norm_neg, ← hI, ← integral_indicator (hs n), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (iS.const_mul _) ((hu2.indicator (hs n)).const_mul _)]
    apply norm_integral_le_of_norm_le
      ((iS.const_mul _).add ((hu2.indicator (hs n)).const_mul _))
    refine Eventually.of_forall fun z => ?_
    simp only [Pi.add_apply]
    rw [dbar_scale hw, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    by_cases hz : z ∈ s n
    · rw [Set.indicator_of_mem hz]
      have h3 : 0 ≤ ε⁻¹ * (ε * (r * ‖dbar w (r • z)‖) - ‖u z‖)^2 := by positivity
      have h4 : ε⁻¹ * (ε * (r * ‖dbar w (r • z)‖) - ‖u z‖)^2 =
        ε * (r^2 * ‖dbar w (r • z)‖^2) + ε⁻¹ * ‖u z‖^2 - 2 * (r * ‖dbar w (r • z)‖ * ‖u z‖) := by
        field_simp
        ring
      have h5 : 0 ≤ r * ‖dbar w (r • z)‖ * ‖u z‖ := by positivity
      linarith
    · have : dbar w (r • z) = 0 := by
        apply hd0
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (inv_mul_lt_one₀ hn').2 (not_le.1 hz)
      rw [this, Set.indicator_of_notMem hz]
      simp
  have main2 : ∀ ε : ℝ, 0 < ε → ‖∫ z, dbar u z‖ ≤ ε * K := by
    intro ε hε
    have hl : Tendsto (fun n => ε * K + ε⁻¹ * ∫ z in s n, ‖u z‖ ^ 2) atTop (𝓝 (ε * K)) := by
      simpa using (hT.const_mul ε⁻¹).const_add (ε * K)
    refine ge_of_tendsto hl ?_
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    exact main ε hε n (by omega) (hN.trans (by exact_mod_cast (by omega : N ≤ n)))
  have hp : 0 < ‖∫ z, dbar u z‖ := norm_pos_iff.2 hne
  have := main2 (‖∫ z, dbar u z‖ / (2 * (K + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

noncomputable def φ (s : ℝ) : ℝ := Real.smoothTransition (s - 1)
def N (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2
noncomputable def u₀ (z : ℂ) : ℂ := (φ (N z) : ℂ) / z

lemma φ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma φ_mono : Monotone φ := fun a b h => Real.smoothTransition.monotone (by linarith)

lemma dφ_lt {s : ℝ} (hs : s < 1) : deriv φ s = 0 := by
  have : φ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.1 hy])
  rw [this.deriv_eq]; simp

lemma dφ_gt {s : ℝ} (hs : 2 < s) : deriv φ s = 0 := by
  have : φ =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.1 hy])
  rw [this.deriv_eq]; simp

lemma N_smooth : ContDiff ℝ (⊤ : ℕ∞) N :=
  (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

lemma N_eq (z : ℂ) : N z = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, N]; ring

lemma u₀_zero : u₀ =ᶠ[𝓝 0] fun _ => 0 := by
  have : ∀ᶠ z in 𝓝 (0 : ℂ), N z < 1 :=
    N_smooth.continuous.continuousAt.eventually_lt continuousAt_const (by simp [N])
  filter_upwards [this] with z hz
  have : φ (N z) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [u₀, this]

lemma u₀_eq : u₀ = fun z => (Complex.ofRealCLM ∘ (φ ∘ N)) z * z⁻¹ := by
  ext z; simp [u₀, div_eq_mul_inv]

lemma u₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    exact contDiffAt_const.congr_of_eventuallyEq u₀_zero
  · rw [u₀_eq]
    exact (Complex.ofRealCLM.contDiff.comp (φ_smooth.comp N_smooth)).contDiffAt.mul
      (contDiffAt_id.inv hz)

lemma dbar_u₀ (z : ℂ) : dbar u₀ z = ((deriv φ (N z) : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    unfold dbar
    rw [u₀_zero.fderiv_eq, dφ_lt (by simp [N])]
    simp
  · have hN : HasFDerivAt N ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
      have := (Complex.reCLM.hasFDerivAt (x := z)).pow 2 |>.add
        ((Complex.imCLM.hasFDerivAt (x := z)).pow 2)
      convert! this using 1
      ext <;> simp
    have hφ := ((φ_smooth.differentiable (by simp)) (N z)).hasDerivAt.comp_hasFDerivAt z hN
    have h1 := (Complex.ofRealCLM.hasFDerivAt (x := φ (N z))).comp z hφ
    have h2 := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
    have h3 := h1.mul h2
    have h5 := h3.fderiv
    have h6 := Complex.re_add_im z
    unfold dbar
    rw [u₀_eq]
    erw [h5]
    simp
    field_simp
    linear_combination (2 * z * ((deriv φ (N z) : ℝ) : ℂ)) * h6 - (φ (N z) : ℂ) * Complex.I_sq

lemma part2 : ∃ f u₀ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ ∫ z, f z ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) u₀ ∧ (∀ z, dbar u₀ z = f z) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := by
    have := φ_smooth
    rw [contDiff_infty_iff_deriv] at this
    exact this.2
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z => deriv φ (N z)) := hd.comp N_smooth
  have hgc : HasCompactSupport (fun z => deriv φ (N z)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
    intro z hz
    apply dφ_gt
    rw [N_eq]
    have : 2 < ‖z‖ := by simpa using hz
    nlinarith
  refine ⟨fun z => ((deriv φ (N z) : ℝ) : ℂ), u₀, Complex.ofRealCLM.contDiff.comp hg,
    hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp), ?_, u₀_smooth, dbar_u₀⟩
  rw [integral_complex_ofReal]
  intro h
  have h0 : ∫ z, deriv φ (N z) = 0 := by exact_mod_cast h
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => φ_mono.deriv_nonneg)
    (hg.continuous.integrable_of_hasCompactSupport hgc)).1 h0
  have h1 : (fun z => deriv φ (N z)) = 0 :=
    Measure.eq_of_ae_eq hae hg.continuous continuous_zero
  have h2 : ∀ x, deriv φ x = 0 := by
    intro x
    rcases lt_or_ge x 1 with hx | hx
    · exact dφ_lt hx
    · have := congrFun h1 ((Real.sqrt x : ℝ) : ℂ)
      simpa [N, Real.sq_sqrt (by linarith : (0:ℝ) ≤ x)] using this
  have h3 := is_const_of_deriv_eq_zero (φ_smooth.differentiable (by simp)) h2 0 2
  have h4 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h5 : φ 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [h4, h5] at h3
  norm_num at h3

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_372650.main := by
  refine ⟨OMA_Helpers.part1, ?_⟩
  obtain ⟨f, u₀, h1, h2, h3, h4, h5⟩ := OMA_Helpers.part2
  refine ⟨f, u₀, h1, h2, h3, h4, h5, fun u hu h => ?_⟩
  have e : OMA.S_mo_372650.dbar u = f := funext h
  exact OMA_Helpers.part1 u hu (e ▸ h2) (by rw [e]; exact h3)
