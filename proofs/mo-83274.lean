import OMAStatements.S_mo_83274

open OMA.S_mo_83274 Filter Topology Metric Set OnePoint

namespace OMA.P83274

variable {μ ν : ℂ}

/-! ### Orbits in the plane -/

/-- The rational map in the affine coordinate. -/
noncomputable def F (μ ν z : ℂ) : ℂ := z * (z + μ) / (1 + ν * z)

/-- Finite orbits. -/
def Orb (μ ν : ℂ) (z : ℕ → ℂ) : Prop := ∀ n, z (n + 1) * (1 + ν * z n) = z n * (z n + μ)

theorem den_ne (h : μ * ν ≠ 1) {z z' : ℂ} (e : z' * (1 + ν * z) = z * (z + μ)) : 1 + ν * z ≠ 0 := by
  intro h0
  rw [h0, mul_zero] at e
  rcases mul_eq_zero.1 e.symm with h1 | h1
  · rw [h1] at h0; simp at h0
  · apply h
    have h2 : z = -μ := eq_neg_of_add_eq_zero_left h1
    rw [h2] at h0
    linear_combination -h0

theorem mn_ne (hμ : ‖μ‖ ≤ 1) (hν : ‖ν‖ < 1) : μ * ν ≠ 1 := by
  intro h
  have h1 := congrArg norm h
  rw [norm_mul, norm_one] at h1
  nlinarith [norm_nonneg μ, norm_nonneg ν]

theorem F_mul {z : ℂ} (h : 1 + ν * z ≠ 0) : F μ ν z * (1 + ν * z) = z * (z + μ) := div_mul_cancel₀ _ h

theorem eq_F {z z' : ℂ} (h : 1 + ν * z ≠ 0) (e : z' * (1 + ν * z) = z * (z + μ)) : z' = F μ ν z :=
  eq_div_of_mul_eq h e

theorem orb_iter (h : μ * ν ≠ 1) {z : ℕ → ℂ} (hz : Orb μ ν z) (n : ℕ) : z n = (F μ ν)^[n] (z 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact eq_F (den_ne h (hz n)) (hz n)

/-- Outside of the disc of this radius orbits go away. -/
noncomputable def KK (ν : ℂ) : ℝ := 2 / (1 - ‖ν‖)

theorem KK_pos (hν : ‖ν‖ < 1) : 0 < KK ν := div_pos two_pos (by linarith)

theorem esc (hν : ‖ν‖ < 1) (hμ : ‖μ‖ ≤ 1) {z z' : ℂ} (e : z' * (1 + ν * z) = z * (z + μ)) (hz : KK ν < ‖z‖) :
    ‖z‖ ≤ ‖z'‖ := by
  have h1 : 2 < ‖z‖ * (1 - ‖ν‖) := (div_lt_iff₀ (by linarith)).1 hz
  have h2 : ‖1 + ν * z‖ ≤ 1 + ‖ν‖ * ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
  have h3 : ‖z‖ - 1 ≤ ‖z + μ‖ := by
    have := norm_sub_le (z + μ) μ
    rw [add_sub_cancel_right] at this
    linarith
  have h4 : ‖z'‖ * ‖1 + ν * z‖ = ‖z‖ * ‖z + μ‖ := by rw [← norm_mul, ← norm_mul, e]
  have h5 : 0 < 1 + ‖ν‖ * ‖z‖ := by positivity
  refine le_of_mul_le_mul_right ?_ h5
  calc ‖z‖ * (1 + ‖ν‖ * ‖z‖) ≤ ‖z‖ * ‖z + μ‖ := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = ‖z'‖ * ‖1 + ν * z‖ := h4.symm
    _ ≤ ‖z'‖ * (1 + ‖ν‖ * ‖z‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

theorem orb_bound (hν : ‖ν‖ < 1) (hμ : ‖μ‖ ≤ 1) {z : ℕ → ℂ} (hz : Orb μ ν z) (ht : Tendsto z atTop (𝓝 0)) (n : ℕ) :
    ‖z n‖ ≤ KK ν := by
  by_contra h
  push Not at h
  have h1 : ∀ k, KK ν < ‖z (n + k)‖ := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact ih.trans_le (esc hν hμ (hz (n + k)) ih)
  have h2 := ht.norm
  rw [norm_zero] at h2
  obtain ⟨m, hm1, hm2⟩ := ((h2.eventually_lt_const (KK_pos hν)).and (eventually_ge_atTop n)).exists
  have h3 := h1 (m - n)
  rw [Nat.add_sub_cancel' hm2] at h3
  linarith

/-! ### The linearizing limit -/

theorem koenigs {U : Set ℂ} (hU : IsOpen U) (Z : ℕ → ℂ → ℂ) (l : ℂ → ℂ) (hZ : ∀ k, DifferentiableOn ℂ (Z k) U)
    (hl : DifferentiableOn ℂ l U) {m s B : ℝ} (hm : 0 < m) (hsm : s ^ 2 < m) (hB : 0 ≤ B)
    (hlm : ∀ τ ∈ U, m ≤ ‖l τ‖) (hd : ∀ τ ∈ U, ∀ k, ‖Z (k + 1) τ - l τ * Z k τ‖ ≤ B * (s ^ 2) ^ k) :
    ∃ (L : ℂ → ℂ) (C : ℝ), DifferentiableOn ℂ L U ∧
      (∀ τ ∈ U, Tendsto (fun k => Z k τ / l τ ^ k) atTop (𝓝 (L τ))) ∧
      ∀ τ ∈ U, ∀ B' : ℝ, 0 ≤ B' → (∀ k, ‖Z (k + 1) τ - l τ * Z k τ‖ ≤ B' * (s ^ 2) ^ k) → ‖L τ - Z 0 τ‖ ≤ B' * C := by
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  let D : ℕ → ℂ → ℂ := fun k τ => Z (k + 1) τ / l τ ^ (k + 1) - Z k τ / l τ ^ k
  have hl0 : ∀ τ ∈ U, l τ ≠ 0 := fun τ hτ => norm_pos_iff.1 (hm.trans_le (hlm τ hτ))
  have hDle : ∀ τ ∈ U, ∀ B' : ℝ, 0 ≤ B' → (∀ k, ‖Z (k + 1) τ - l τ * Z k τ‖ ≤ B' * (s ^ 2) ^ k) →
      ∀ k, ‖D k τ‖ ≤ B' * m⁻¹ * (s ^ 2 / m) ^ k := by
    intro τ hτ B' hB' h k
    have h0 := hl0 τ hτ
    have e : D k τ = (Z (k + 1) τ - l τ * Z k τ) / l τ ^ (k + 1) := by
      show Z (k + 1) τ / l τ ^ (k + 1) - Z k τ / l τ ^ k = _
      field_simp
      ring
    rw [e, norm_div, norm_pow]
    have h1 : m ^ (k + 1) ≤ ‖l τ‖ ^ (k + 1) := pow_le_pow_left₀ hm.le (hlm τ hτ) _
    calc ‖Z (k + 1) τ - l τ * Z k τ‖ / ‖l τ‖ ^ (k + 1) ≤ B' * (s ^ 2) ^ k / m ^ (k + 1) :=
          div_le_div₀ (by positivity) (h k) (by positivity) h1
      _ = B' * m⁻¹ * (s ^ 2 / m) ^ k := by rw [div_pow]; field_simp; ring
  have hq : s ^ 2 / m < 1 := (div_lt_one hm).2 hsm
  have hq0 : 0 ≤ s ^ 2 / m := by positivity
  have hgeo : ∀ B' : ℝ, HasSum (fun k => B' * m⁻¹ * (s ^ 2 / m) ^ k) (B' * m⁻¹ * (1 - s ^ 2 / m)⁻¹) :=
    fun B' => (hasSum_geometric_of_lt_one hq0 hq).mul_left _
  have hDd : ∀ k, DifferentiableOn ℂ (D k) U := by
    intro k
    exact ((hZ (k + 1)).div (hl.pow _) fun τ hτ => pow_ne_zero _ (hl0 τ hτ)).sub
      ((hZ k).div (hl.pow _) fun τ hτ => pow_ne_zero _ (hl0 τ hτ))
  refine ⟨fun τ => Z 0 τ + ∑' k, D k τ, m⁻¹ * (1 - s ^ 2 / m)⁻¹, ?_, ?_, ?_⟩
  · exact (hZ 0).add (Complex.differentiableOn_tsum_of_summable_norm (hgeo B).summable hDd hU
      fun k τ hτ => hDle τ hτ B hB (hd τ hτ) k)
  · intro τ hτ
    have h1 : Summable fun k => D k τ := Summable.of_norm_bounded (hgeo B).summable (hDle τ hτ B hB (hd τ hτ))
    have h2 := (h1.hasSum.tendsto_sum_nat).const_add (Z 0 τ)
    refine h2.congr fun k => ?_
    have h3 : ∑ i ∈ Finset.range k, D i τ = Z k τ / l τ ^ k - Z 0 τ / l τ ^ 0 :=
      Finset.sum_range_sub (fun i => Z i τ / l τ ^ i) k
    rw [h3, pow_zero, div_one]; ring
  · intro τ hτ B' hB' h
    have h1 := tsum_of_norm_bounded (hgeo B') (hDle τ hτ B' hB' h)
    simp only [add_sub_cancel_left]
    rw [← mul_assoc]; exact h1

theorem contr {η s : ℝ} (hη : η ≤ 1 / 2) (hν : ‖ν‖ ≤ 1) (hμ : ‖μ‖ ≤ 1) (hs0 : 0 ≤ s)
    (hs : ‖μ‖ + η ≤ s * (1 - η)) {z : ℂ} (hz : ‖z‖ ≤ η) :
    1 + ν * z ≠ 0 ∧ ‖F μ ν z‖ ≤ s * ‖z‖ ∧ ‖F μ ν z - μ * z‖ ≤ 4 * ‖z‖ ^ 2 := by
  have h0 := norm_nonneg z
  have h1 : 1 - η ≤ ‖1 + ν * z‖ := by
    have h2 := norm_sub_le (1 + ν * z) (ν * z)
    rw [add_sub_cancel_right, norm_one, norm_mul] at h2
    nlinarith [norm_nonneg ν]
  have h2 : 0 < ‖1 + ν * z‖ := by linarith
  have h3 : 1 + ν * z ≠ 0 := norm_pos_iff.1 h2
  refine ⟨h3, ?_, ?_⟩
  · rw [F, norm_div, norm_mul, div_le_iff₀ h2]
    have h4 : ‖z + μ‖ ≤ s * ‖1 + ν * z‖ := by
      calc ‖z + μ‖ ≤ ‖z‖ + ‖μ‖ := norm_add_le _ _
        _ ≤ s * (1 - η) := by linarith
        _ ≤ s * ‖1 + ν * z‖ := mul_le_mul_of_nonneg_left h1 hs0
    calc ‖z‖ * ‖z + μ‖ ≤ ‖z‖ * (s * ‖1 + ν * z‖) := mul_le_mul_of_nonneg_left h4 h0
      _ = s * ‖z‖ * ‖1 + ν * z‖ := by ring
  · have e : F μ ν z - μ * z = z ^ 2 * (1 - μ * ν) / (1 + ν * z) := by
      rw [F, div_sub' h3]; congr 1; ring
    rw [e, norm_div, norm_mul, norm_pow, div_le_iff₀ h2]
    have h4 : ‖1 - μ * ν‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul]
      nlinarith [norm_nonneg μ, norm_nonneg ν]
    have h5 : 0 ≤ ‖z‖ ^ 2 := by positivity
    nlinarith

theorem iter_small {η s : ℝ} (hη : η ≤ 1 / 2) (hν : ‖ν‖ ≤ 1) (hμ : ‖μ‖ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : ‖μ‖ + η ≤ s * (1 - η)) {z : ℂ} (hz : ‖z‖ ≤ η) (k : ℕ) :
    ‖(F μ ν)^[k] z‖ ≤ s ^ k * ‖z‖ ∧ ‖(F μ ν)^[k] z‖ ≤ η := by
  have key : ∀ k, ‖(F μ ν)^[k] z‖ ≤ s ^ k * ‖z‖ → ‖(F μ ν)^[k] z‖ ≤ η := fun k h =>
    h.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs0 hs1)).trans hz)
  have h : ‖(F μ ν)^[k] z‖ ≤ s ^ k * ‖z‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (contr hη hν hμ hs0 hs (key k ih)).2.1.trans ?_
      calc s * ‖(F μ ν)^[k] z‖ ≤ s * (s ^ k * ‖z‖) := mul_le_mul_of_nonneg_left ih hs0
        _ = s ^ (k + 1) * ‖z‖ := by ring
  exact ⟨h, key k h⟩

theorem params {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ∃ m M s η : ℝ, 0 < m ∧ m < a ∧ a < M ∧ M < 1 ∧ 0 < s ∧ s < 1 ∧
    s ^ 2 < m ∧ 0 < η ∧ η ≤ 1 / 2 ∧ M + η ≤ s * (1 - η) := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = (a ^ 2 + a) / 2 :=
    ⟨√((a ^ 2 + a) / 2), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  have hsa : a < s := by
    by_contra h
    push Not at h
    nlinarith
  have hs1 : s < 1 := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨(s ^ 2 + a) / 2, (a + s) / 2, s, (s - a) / 4, by positivity, by nlinarith, by linarith, by linarith, hs0, hs1,
    by nlinarith, by linarith, by linarith, by nlinarith⟩

theorem F_diff {z : ℂ} (h : 1 + ν * z ≠ 0) : DifferentiableAt ℂ (F μ ν) z := by
  unfold F
  exact (differentiableAt_id.mul (differentiableAt_id.add_const μ)).div
    ((differentiableAt_id.const_mul ν).const_add 1) h

theorem F_zero : F μ ν 0 = 0 := by simp [F]

theorem phi (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) (hν : ‖ν‖ ≤ 1) : ∃ η > 0, ∃ φ : ℂ → ℂ,
    DifferentiableOn ℂ φ (ball 0 η) ∧ φ 0 = 0 ∧ HasDerivAt φ 1 0 ∧
      ∀ z ∈ ball (0 : ℂ) η, F μ ν z ∈ ball (0 : ℂ) η ∧ 1 + ν * z ≠ 0 ∧ φ (F μ ν z) = μ * φ z := by
  obtain ⟨m, M, s, η, hm0, hm, hM, hM1, hs0, hs1, hsm, hη0, hη, hh⟩ := params h0 h1
  have hs : ‖μ‖ + η ≤ s * (1 - η) := by linarith
  have hz' : ∀ z ∈ ball (0 : ℂ) η, ‖z‖ ≤ η := fun z hz => (mem_ball_zero_iff.1 hz).le
  have hmap : ∀ z ∈ ball (0 : ℂ) η, ∀ k, (F μ ν)^[k] z ∈ ball (0 : ℂ) η := by
    intro z hz k
    rw [mem_ball_zero_iff] at hz ⊢
    refine ((iter_small hη hν h1.le hs0.le hs1.le hs hz.le k).1.trans ?_).trans_lt hz
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs0.le hs1.le)
  have hZ : ∀ k, DifferentiableOn ℂ ((F μ ν)^[k]) (ball 0 η) := by
    intro k z hz
    apply DifferentiableAt.differentiableWithinAt
    induction k with
    | zero => exact differentiableAt_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact (F_diff (contr hη hν h1.le hs0.le hs (hz' _ (hmap z hz k))).1).comp z ih
  have hd : ∀ z ∈ ball (0 : ℂ) η, ∀ k, ‖(F μ ν)^[k + 1] z - μ * (F μ ν)^[k] z‖ ≤ 4 * ‖z‖ ^ 2 * (s ^ 2) ^ k := by
    intro z hz k
    rw [Function.iterate_succ_apply']
    refine (contr hη hν h1.le hs0.le hs (hz' _ (hmap z hz k))).2.2.trans ?_
    have h2 := (iter_small hη hν h1.le hs0.le hs1.le hs (hz' z hz) k).1
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc 4 * ‖(F μ ν)^[k] z‖ ^ 2 ≤ 4 * (s ^ k * ‖z‖) ^ 2 := by linarith
      _ = 4 * ‖z‖ ^ 2 * (s ^ 2) ^ k := by ring
  obtain ⟨φ, C, hφ, hlim, hC⟩ := koenigs isOpen_ball (fun k => (F μ ν)^[k]) (fun _ => μ) hZ (differentiableOn_const _)
    hm0 hsm (B := 4 * η ^ 2) (by positivity) (fun _ _ => hm.le) (fun z hz k => (hd z hz k).trans (by
      have := pow_le_pow_left₀ (norm_nonneg _) (hz' z hz) 2
      gcongr))
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) η := mem_ball_self hη0
  have hφ0 : φ 0 = 0 := by
    refine tendsto_nhds_unique (hlim 0 h00) ?_
    have : ∀ k, (F μ ν)^[k] 0 = 0 := fun k => Function.iterate_fixed F_zero k
    simp only [this, zero_div]
    exact tendsto_const_nhds
  refine ⟨η, hη0, φ, hφ, hφ0, ?_, fun z hz => ⟨hmap z hz 1, (contr hη hν h1.le hs0.le hs (hz' z hz)).1, ?_⟩⟩
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h2 : (fun h : ℂ => φ (0 + h) - φ 0 - h • (1 : ℂ)) =O[𝓝 0] fun h : ℂ => h ^ 2 := by
      apply Asymptotics.IsBigO.of_bound (4 * C)
      filter_upwards [ball_mem_nhds (0 : ℂ) hη0] with h hh'
      have h3 := hC h hh' (4 * ‖h‖ ^ 2) (by positivity) (hd h hh')
      simp only [Function.iterate_zero, id] at h3
      rw [zero_add, hφ0, sub_zero, smul_eq_mul, mul_one, norm_pow]
      linarith
    exact h2.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · have h2 := hlim _ (hmap z hz 1)
    have h3 := ((hlim z hz).comp (tendsto_add_atTop_nat 1)).const_mul μ
    refine tendsto_nhds_unique h2 (h3.congr fun k => ?_)
    have hμ0 : μ ≠ 0 := norm_pos_iff.1 h0
    simp only [Function.comp, Function.iterate_one, Function.iterate_succ_apply]
    rw [pow_succ]
    field_simp
    rfl

/-- `ψ` linearizes the map on the disc of radius `r`. -/
structure Lin (μ ν : ℂ) (r : ℝ) (ψ : ℂ → ℂ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ ψ (ball 0 r)
  zero : ψ 0 = 0
  der : HasDerivAt ψ 1 0
  eq : ∀ w ∈ ball (0 : ℂ) r, ψ w * (ψ w + μ) = ψ (μ * w) * (1 + ν * ψ w)

theorem start (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) (hν : ‖ν‖ ≤ 1) : ∃ r ψ, Lin μ ν r ψ := by
  obtain ⟨η, hη, φ, hφ, hφ0, hd, hF⟩ := phi h0 h1 hν
  have han : AnalyticAt ℂ φ 0 := hφ.analyticAt (ball_mem_nhds _ hη)
  have hst : HasStrictDerivAt φ 1 0 := by
    have := han.hasStrictDerivAt; rwa [hd.deriv] at this
  have hst' := hst.hasStrictFDerivAt_equiv one_ne_zero
  let e := hst'.toOpenPartialHomeomorph φ
  have he : ∀ z, e z = φ z := fun z => rfl
  have hmem : (0 : ℂ) ∈ e.source := hst'.mem_toOpenPartialHomeomorph_source
  have hsy : AnalyticAt ℂ e.symm 0 := by
    have := e.analyticAt_symm' hmem han hst'.hasFDerivAt.fderiv
    rwa [he, hφ0] at this
  have h0t : (0 : ℂ) ∈ e.target := by have := e.map_source hmem; rwa [he, hφ0] at this
  have hψ0 : e.symm 0 = 0 := by have := e.left_inv hmem; rwa [he, hφ0] at this
  have hψd : HasDerivAt e.symm 1 0 := by
    have := e.hasDerivAt_symm h0t one_ne_zero (f' := 1) (by rw [hψ0]; exact hd)
    rwa [inv_one] at this
  have hψc : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    have := hψd.continuousAt.tendsto; rwa [hψ0] at this
  have hFc : Tendsto (F μ ν) (𝓝 0) (𝓝 0) := by
    have := (F_diff (μ := μ) (ν := ν) (z := 0) (by simp)).continuousAt.tendsto; rwa [F_zero] at this
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ e.target ∧ AnalyticAt ℂ e.symm w ∧ e.symm w ∈ ball (0 : ℂ) η ∧
      F μ ν (e.symm w) ∈ e.source := by
    refine (show ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ e.target from e.open_target.mem_nhds h0t).and (hsy.eventually_analyticAt.and
      ((hψc.eventually (ball_mem_nhds _ hη)).and ?_))
    exact (hFc.comp hψc).eventually (e.open_source.mem_nhds hmem)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, e.symm, hr, fun w hw => (hball w hw).2.1.differentiableAt.differentiableWithinAt, hψ0, hψd, fun w hw => ?_⟩
  obtain ⟨h2, -, h4, h5⟩ := hball w hw
  obtain ⟨-, h7, h8⟩ := hF _ h4
  have h9 : e (F μ ν (e.symm w)) = μ * w := by
    rw [he, h8, ← he, e.right_inv h2]
  have h10 : e.symm (μ * w) = F μ ν (e.symm w) := by rw [← h9, e.left_inv h5]
  rw [h10, F_mul h7]

theorem Lin.mono {r r' : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (h0 : 0 < r') (hr : r' ≤ r) : Lin μ ν r' ψ :=
  ⟨h0, h.diff.mono (ball_subset_ball hr), h.zero, h.der, fun w hw => h.eq w (ball_subset_ball hr hw)⟩

theorem mul_ball {r : ℝ} (hμ : ‖μ‖ ≤ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) : μ * w ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans_lt hw

theorem pow_ball {r : ℝ} (hμ : ‖μ‖ ≤ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) (n : ℕ) : μ ^ n * w ∈ ball (0 : ℂ) r :=
  mul_ball (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hμ) hw

theorem Lin.orb {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (hμ : ‖μ‖ ≤ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    Orb μ ν fun n => ψ (μ ^ n * w) := by
  intro n
  have := h.eq _ (pow_ball hμ hw n)
  rw [← mul_assoc, ← pow_succ'] at this
  exact this.symm

theorem Lin.tend {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (hμ : ‖μ‖ < 1) (w : ℂ) :
    Tendsto (fun n => ψ (μ ^ n * w)) atTop (𝓝 0) := by
  have h1 := h.der.continuousAt.tendsto
  rw [h.zero] at h1
  have h2 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).mul_const w
  rw [zero_mul] at h2
  exact h1.comp h2

theorem Lin.bound {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (hμ : ‖μ‖ < 1) (hν : ‖ν‖ < 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r) : ‖ψ w‖ ≤ KK ν := by
  have := orb_bound hν hμ.le (h.orb hμ.le hw) (h.tend hμ w) 0
  simpa using this

theorem Lin.rad {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (hμ : ‖μ‖ < 1) (hν : ‖ν‖ < 1) : r ≤ KK ν := by
  have h1 := Complex.norm_deriv_le_div_of_mapsTo_ball h.diff (R₂ := KK ν) (fun w hw => by
    rw [h.zero, mem_closedBall_zero_iff]; exact h.bound hμ hν hw) h.pos
  rw [h.der.deriv, norm_one, le_div_iff₀ h.pos, one_mul] at h1
  exact h1

theorem Lin.uval {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (h0 : 0 < ‖μ‖) (hμ : ‖μ‖ < 1) (hν : ‖ν‖ < 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r) {z : ℕ → ℂ} (hz : Orb μ ν z) (hz0 : z 0 = ψ w) :
    Tendsto (fun n => z n / μ ^ n) atTop (𝓝 w) := by
  have hne := mn_ne hμ.le hν
  have e : ∀ n, z n = ψ (μ ^ n * w) := by
    intro n
    rw [orb_iter hne hz n, orb_iter hne (h.orb hμ.le hw) n, hz0, pow_zero, one_mul]
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 h0
  have h1 : HasDerivAt (fun t : ℂ => ψ (t * w)) w 0 := by
    have h2 : HasDerivAt (fun t : ℂ => t * w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).mul_const w
    have h3 : HasDerivAt ψ 1 ((fun t : ℂ => t * w) 0) := by simpa using h.der
    have := h3.comp 0 h2
    rwa [one_mul] at this
  have h2 := h1.tendsto_slope_zero
  have h3 : Tendsto (fun n : ℕ => μ ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ, Eventually.of_forall fun n => pow_ne_zero _ hμ0⟩
  refine (h2.comp h3).congr fun n => ?_
  simp only [Function.comp, zero_add, zero_mul, h.zero, sub_zero, smul_eq_mul]
  rw [e, div_eq_inv_mul]

/-! ### Extension of the linearization by square roots -/

theorem hsqrt {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 R)) (h0 : ∀ w ∈ ball (0 : ℂ) R, g w ≠ 0)
    (a : ℂ) (ha : a ^ 2 = g 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 R) ∧ q 0 = a ∧ ∀ w ∈ ball (0 : ℂ) R, q w ^ 2 = g w := by
  obtain ⟨h, hh0, hh⟩ := ((hg.deriv isOpen_ball).div hg h0).isExactOn_ball.with_val_at 0 0
  have hgd : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt g (deriv g w) w := fun w hw =>
    (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hG : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt (fun w => g w * Complex.exp (-h w)) 0 w := by
    intro w hw
    have h1 := (hgd w hw).mul (hh w hw).neg.cexp
    refine h1.congr_deriv ?_
    have := h0 w hw
    simp only [Pi.div_apply]
    field_simp
    ring
  have hconst : ∀ w ∈ ball (0 : ℂ) R, g w * Complex.exp (-h w) = g 0 := by
    intro w hw
    have h1 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (fun w hw => (hG w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hG w hw).deriv) hw (mem_ball_self hR)
    simpa [hh0] using h1
  refine ⟨fun w => a * Complex.exp (h w / 2), fun w hw => ?_, by simp [hh0], fun w hw => ?_⟩
  · exact (((hh w hw).div_const 2).cexp.const_mul a).differentiableAt.differentiableWithinAt
  · rw [mul_pow, ha, ← hconst w hw, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    have : -h w + ((2 : ℕ) : ℂ) * (h w / 2) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]

/-- The polynomial whose zeros are the critical values. -/
def Dl (μ ν s : ℂ) : ℂ := ν ^ 2 * s ^ 2 + (4 - 2 * μ * ν) * s + μ ^ 2

theorem ext {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (h0 : 0 < ‖μ‖) (hΔ : ∀ w ∈ ball (0 : ℂ) r, Dl μ ν (ψ w) ≠ 0) :
    ∃ ψ', Lin μ ν (r / ‖μ‖) ψ' := by
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 h0
  have hR : 0 < r / ‖μ‖ := div_pos h.pos h0
  have hm : ∀ w ∈ ball (0 : ℂ) (r / ‖μ‖), μ * w ∈ ball (0 : ℂ) r := by
    intro w hw
    rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hw
    rw [mem_ball_zero_iff, norm_mul, mul_comm]; exact hw
  have hs : DifferentiableOn ℂ (fun w => ψ (μ * w)) (ball 0 (r / ‖μ‖)) :=
    h.diff.comp (differentiableOn_id.const_mul μ) hm
  obtain ⟨q, hq, hq0, hq2⟩ := hsqrt hR (fun w => Dl μ ν (ψ (μ * w)))
    (((hs.pow 2).const_mul (ν ^ 2)).add (hs.const_mul (4 - 2 * μ * ν)) |>.add_const (μ ^ 2))
    (fun w hw => hΔ _ (hm w hw)) μ (by simp [Dl, h.zero])
  let ψ' : ℂ → ℂ := fun w => (q w - (μ - ν * ψ (μ * w))) / 2
  have hd : DifferentiableOn ℂ ψ' (ball 0 (r / ‖μ‖)) := (hq.sub ((hs.const_mul ν).const_sub μ)).div_const 2
  have hz : ψ' 0 = 0 := by simp [ψ', hq0, h.zero]
  have heq : ∀ w ∈ ball (0 : ℂ) (r / ‖μ‖), ψ' w * (ψ' w + μ) = ψ (μ * w) * (1 + ν * ψ' w) := by
    intro w hw
    have h2 : q w ^ 2 = ν ^ 2 * ψ (μ * w) ^ 2 + (4 - 2 * μ * ν) * ψ (μ * w) + μ ^ 2 := hq2 w hw
    show (q w - (μ - ν * ψ (μ * w))) / 2 * ((q w - (μ - ν * ψ (μ * w))) / 2 + μ) =
      ψ (μ * w) * (1 + ν * ((q w - (μ - ν * ψ (μ * w))) / 2))
    linear_combination h2 / 4
  have hd0 : HasDerivAt ψ' (deriv ψ' 0) 0 := (hd.differentiableAt (ball_mem_nhds _ hR)).hasDerivAt
  have hs0 : HasDerivAt (fun w => ψ (μ * w)) μ 0 := by
    have h2 : HasDerivAt (fun w : ℂ => μ * w) μ 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul μ
    have h3 : HasDerivAt ψ 1 ((fun w : ℂ => μ * w) 0) := by simpa using h.der
    have := h3.comp 0 h2
    rwa [one_mul] at this
  have hder : deriv ψ' 0 = 1 := by
    have h2 := hd0.mul (hd0.add_const μ)
    have h3 := hs0.mul ((hd0.const_mul ν).const_add 1)
    have h4 := h3.congr_of_eventuallyEq (f₁ := fun w => ψ' w * (ψ' w + μ))
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hR] with w hw using heq w hw)
    have h5 := h2.unique h4
    simp only [hz, mul_zero, h.zero, zero_mul, add_zero, zero_add, mul_one] at h5
    exact mul_right_cancel₀ hμ0 (h5.trans (one_mul μ).symm)
  rw [hder] at hd0
  -- on the smaller disc both functions satisfy the equation, and `ψ (μ w)` agrees with `ψ' (μ w)`
  have hsame : ∀ w ∈ ball (0 : ℂ) r, ‖μ‖ < 1 → ψ' w = ψ w := by
    intro w hw hμ1
    have hfr : ∀ᶠ w in 𝓝 (0 : ℂ), ψ' w = ψ w := by
      have h2 : ContinuousAt (fun w => ψ' w + ψ w + μ - ν * ψ (μ * w)) 0 :=
        ((hd0.continuousAt.add h.der.continuousAt).add_const μ).sub (hs0.continuousAt.const_mul ν)
      have h3 := h2.eventually_ne (y := 0) (by simp [hz, h.zero, hμ0])
      filter_upwards [h3, ball_mem_nhds (0 : ℂ) hR, ball_mem_nhds (0 : ℂ) h.pos] with w h4 h5 h6
      have h7 : (ψ' w - ψ w) * (ψ' w + ψ w + μ - ν * ψ (μ * w)) = 0 := by
        linear_combination heq w h5 - h.eq w h6
      exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right h4)
    have hsub : ball (0 : ℂ) r ⊆ ball 0 (r / ‖μ‖) :=
      ball_subset_ball ((le_div_iff₀ h0).2 (mul_le_of_le_one_right h.pos.le hμ1.le))
    exact ((hd.mono hsub).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (h.diff.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self h.pos) hfr hw
  by_cases hμ1 : ‖μ‖ < 1
  · refine ⟨ψ', hR, hd, hz, hd0, fun w hw => ?_⟩
    rw [heq w hw, hsame _ (hm w hw) hμ1]
  · refine ⟨ψ, h.mono hR ?_⟩
    rw [div_le_iff₀ h0]
    push Not at hμ1
    exact le_mul_of_one_le_right h.pos.le hμ1

/-- `v` is attracted to `0` along a finite orbit. -/
def Bas (μ ν v : ℂ) : Prop := ∃ z : ℕ → ℂ, Orb μ ν z ∧ z 0 = v ∧ Tendsto z atTop (𝓝 0)

theorem Lin.bas {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) (hμ : ‖μ‖ < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    Bas μ ν (ψ w) :=
  ⟨_, h.orb hμ.le hw, by simp, h.tend hμ w⟩

theorem hit (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) (hν : ‖ν‖ < 1) :
    ∃ r ψ, Lin μ ν r ψ ∧ ∃ w ∈ ball (0 : ℂ) r, Dl μ ν (ψ w) = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, ψ, hψ⟩ := start h0 h1 hν.le
  have h2 : ∀ n : ℕ, ∃ ψ, Lin μ ν (r / ‖μ‖ ^ n) ψ := by
    intro n
    induction n with
    | zero => exact ⟨ψ, by simpa using hψ⟩
    | succ n ih =>
      obtain ⟨ψ₁, h3⟩ := ih
      obtain ⟨ψ₂, h4⟩ := ext h3 h0 (hcon _ _ h3)
      exact ⟨ψ₂, by rwa [div_div, ← pow_succ] at h4⟩
  have hK := KK_pos hν
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hψ.pos (by linarith : (0 : ℝ) < KK ν + 1)) h1
  obtain ⟨ψ₁, h3⟩ := h2 n
  have h4 := h3.rad h1 hν
  have h5 : 0 < ‖μ‖ ^ n := pow_pos h0 n
  rw [div_le_iff₀ h5] at h4
  rw [lt_div_iff₀ (by linarith)] at hn
  nlinarith

theorem clash (h0 : μ * ν ≠ 1) {x y₀ : ℂ} (hx : Bas μ ν x) (hy : Bas ν μ y₀) (hxy : y₀ * x = 1) : False := by
  obtain ⟨z, hz, rfl, hzt⟩ := hx
  obtain ⟨y, hy, rfl, hyt⟩ := hy
  have h1 : ∀ n, y n * z n = 1 := by
    intro n
    induction n with
    | zero => exact hxy
    | succ n ih =>
      have h2 := den_ne h0 (hz n)
      have h3 := den_ne (μ := ν) (ν := μ) (by rwa [mul_comm]) (hy n)
      refine mul_right_cancel₀ (mul_ne_zero h3 h2) ?_
      linear_combination (z (n + 1) * (1 + ν * z n)) * hy n + (y n * (y n + ν)) * hz n + (y n * z n + 1 + μ * y n + ν * z n) * ih
  have h2 := hyt.mul hzt
  simp only [h1, mul_zero] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

theorem uniq (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) (hν : ‖ν‖ < 1) {v₁ v₂ : ℂ} (e₁ : Dl μ ν v₁ = 0) (e₂ : Dl μ ν v₂ = 0)
    (b₁ : Bas μ ν v₁) (b₂ : Bas μ ν v₂) : v₁ = v₂ := by
  by_contra hne
  have hs : v₁ - v₂ ≠ 0 := sub_ne_zero.2 hne
  unfold Dl at e₁ e₂
  have hsum : ν ^ 2 * (v₁ + v₂) + (4 - 2 * μ * ν) = 0 := by
    refine mul_left_cancel₀ hs ?_
    linear_combination e₁ - e₂
  by_cases hν0 : ν = 0
  · rw [hν0] at hsum; norm_num at hsum
  · obtain ⟨r, ψ, hψ, w, hw, hD⟩ := hit (norm_pos_iff.2 hν0) hν h1
    have hb := hψ.bas hν hw
    set v := ψ w
    unfold Dl at hD
    have hv0 : v ≠ 0 := by
      intro h; rw [h] at hD
      apply hν0; simpa using hD
    have hroot : (v⁻¹ - v₁) * (v⁻¹ - v₂) = 0 := by
      have h3 : ν ^ 2 * (v⁻¹) ^ 2 + (4 - 2 * μ * ν) * v⁻¹ + μ ^ 2 = 0 := by
        field_simp
        linear_combination hD
      refine mul_left_cancel₀ (pow_ne_zero 2 hν0) ?_
      linear_combination h3 - e₁ - (v⁻¹ - v₁) * hsum
    have hmn := mn_ne h1.le hν
    rcases mul_eq_zero.1 hroot with h3 | h3
    · exact clash hmn b₁ hb (by rw [← sub_eq_zero.1 h3]; exact mul_inv_cancel₀ hv0)
    · exact clash hmn b₂ hb (by rw [← sub_eq_zero.1 h3]; exact mul_inv_cancel₀ hv0)

theorem grow (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) (hν : ‖ν‖ < 1) {v U : ℂ} (hv : Dl μ ν v = 0) (hb : Bas μ ν v) (hU : U ≠ 0)
    (hlim : ∀ z, Orb μ ν z → z 0 = v → Tendsto (fun n => z n / μ ^ n) atTop (𝓝 U)) : ∃ ψ, Lin μ ν ‖U‖ ψ := by
  obtain ⟨r, ψ, hψ⟩ := start h0 h1 hν.le
  have hU0 := norm_pos_iff.2 hU
  have h2 : ∀ n : ℕ, ∃ ψ, Lin μ ν (min (r / ‖μ‖ ^ n) ‖U‖) ψ := by
    intro n
    induction n with
    | zero => exact ⟨ψ, hψ.mono (lt_min (by simpa using hψ.pos) hU0) (by simp)⟩
    | succ n ih =>
      obtain ⟨ψ₁, h3⟩ := ih
      obtain ⟨ψ₂, h4⟩ := ext h3 h0 (by
        intro w hw hD
        have h5 : ψ₁ w = v := uniq h0 h1 hν hD hv (h3.bas h1 hw) hb
        have h6 := h3.uval h0 h1 hν hw (h3.orb h1.le hw) (by simp)
        have h7 := hlim _ (h3.orb h1.le hw) (by simpa using h5)
        have h8 := tendsto_nhds_unique h6 h7
        rw [mem_ball_zero_iff, h8] at hw
        exact absurd (hw.trans_le (min_le_right _ _)) (lt_irrefl _))
      refine ⟨ψ₂, h4.mono (lt_min (div_pos hψ.pos (pow_pos h0 _)) hU0) ?_⟩
      rw [le_div_iff₀ h0, min_mul_of_nonneg _ _ h0.le]
      refine min_le_min (le_of_eq ?_) (mul_le_of_le_one_right hU0.le h1.le)
      rw [pow_succ]; field_simp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hψ.pos hU0) h1
  obtain ⟨ψ₁, h3⟩ := h2 n
  refine ⟨ψ₁, ?_⟩
  rwa [min_eq_right] at h3
  rw [lt_div_iff₀ hU0] at hn
  rw [le_div_iff₀ (pow_pos h0 n), mul_comm]; exact hn.le

/-- Quantitative open mapping. -/
theorem cover {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) : ∃ δ > 0, ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 ε) → ψ 0 = 0 →
    HasDerivAt ψ 1 0 → (∀ w ∈ ball (0 : ℂ) ε, ‖ψ w‖ ≤ K) → ball (0 : ℂ) δ ⊆ ψ '' ball 0 ε := by
  set B := K / ε + 1 with hB
  have hB1 : 1 ≤ B := by rw [hB]; have := div_pos hK hε; linarith
  have hB0 : 0 < B := by linarith
  set ρ := ε / (2 * B) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ < ε := by
    rw [hρ, div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨ρ / 2 / 2, by positivity, fun ψ hd h0 h1 hb => ?_⟩
  have hs : DifferentiableOn ℂ (fun w => dslope ψ 0 w - 1) (ball 0 ε) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds _ hε)).2 hd).sub_const 1
  have hk0 : dslope ψ 0 0 - 1 = 0 := by rw [dslope_same, h1.deriv, sub_self]
  have hkb : ∀ w ∈ ball (0 : ℂ) ε, ‖dslope ψ 0 w - 1‖ ≤ B := by
    intro w hw
    have := Complex.norm_dslope_le_div_of_mapsTo_ball hd (R₂ := K) (fun w hw => by
      rw [h0, mem_closedBall_zero_iff]; exact hb w hw) hw
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, hB]; linarith
  have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, ρ / 2 ≤ ‖ψ z - ψ 0‖ := by
    intro z hz
    have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.1 hz
    have hzb : z ∈ ball (0 : ℂ) ε := by rw [mem_ball_zero_iff, hzn]; exact hρε
    have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hs (R₂ := B) (fun w hw => by
      simp only [hk0, mem_closedBall_zero_iff]; exact hkb w hw) hzb
    simp only [hk0, dist_zero_right, hzn] at h2
    have h3 : B / ε * ρ = 1 / 2 := by rw [hρ]; field_simp
    rw [h3] at h2
    have h4 : ψ z - ψ 0 = z * dslope ψ 0 z := by
      have := sub_smul_dslope ψ 0 z
      rw [sub_zero, smul_eq_mul] at this; exact this.symm
    have h5 : 1 / 2 ≤ ‖dslope ψ 0 z‖ := by
      have := norm_sub_le (dslope ψ 0 z) (dslope ψ 0 z - 1)
      rw [sub_sub_cancel, norm_one] at this
      linarith
    rw [h4, norm_mul, hzn]
    nlinarith
  have hcl : DiffContOnCl ℂ ψ (ball 0 ρ) := hd.diffContOnCl_ball (closedBall_subset_ball hρε)
  have h6 := hcl.ball_subset_image_closedBall hρ0 hsph
    ((h1.eventually_ne one_ne_zero).frequently.filter_mono nhdsWithin_le_nhds)
  rw [h0] at h6
  exact h6.trans (image_mono (closedBall_subset_ball hρε))

/-! ### Dependence on the multiplier -/

theorem param (hν : ‖ν‖ < 1) {μ₁ : ℂ} (h0 : 0 < ‖μ₁‖) (h1 : ‖μ₁‖ < 1) (v : ℂ → ℂ)
    (hv : ∀ᶠ μ in 𝓝 μ₁, DifferentiableAt ℂ v μ) (hB : Bas μ₁ ν (v μ₁)) :
    ∃ L : ℂ → ℂ, DifferentiableAt ℂ L μ₁ ∧ ∀ᶠ μ in 𝓝 μ₁, ∃ z, Orb μ ν z ∧ z 0 = v μ ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun n => z n / μ ^ n) atTop (𝓝 (L μ)) := by
  obtain ⟨m, M, s, η, hm0, hm, hM, hM1, hs0, hs1, hsm, hη0, hη, hh⟩ := params h0 h1
  obtain ⟨z, hz, hz0, hzt⟩ := hB
  have hne := mn_ne h1.le hν
  let G : ℕ → ℂ → ℂ := fun n μ => (F μ ν)^[n] (v μ)
  have hGz : ∀ n, G n μ₁ = z n := fun n => by rw [orb_iter hne hz n, hz0]
  have hGs : ∀ n μ, G (n + 1) μ = F μ ν (G n μ) := fun n μ => Function.iterate_succ_apply' _ _ _
  have hGd : ∀ n μ, DifferentiableAt ℂ (G n) μ → 1 + ν * G n μ ≠ 0 → DifferentiableAt ℂ (G (n + 1)) μ := by
    intro n μ hd hd0
    have e : G (n + 1) = fun μ => G n μ * (G n μ + μ) / (1 + ν * G n μ) := by
      funext μ; rw [hGs]; rfl
    rw [e]
    exact (hd.mul (hd.add differentiableAt_id)).div ((hd.const_mul ν).const_add 1) hd0
  have h2 : ∀ n, ∀ᶠ μ in 𝓝 μ₁, DifferentiableAt ℂ (G n) μ ∧ ∀ k < n, 1 + ν * G k μ ≠ 0 := by
    intro n
    induction n with
    | zero => filter_upwards [hv] with μ hμ using ⟨hμ, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ n ih =>
      have h3 : ContinuousAt (fun μ => 1 + ν * G n μ) μ₁ :=
        (ih.self_of_nhds.1.continuousAt.const_mul ν).const_add 1
      have h4 := h3.eventually_ne (y := 0) (by rw [hGz]; exact den_ne hne (hz n))
      filter_upwards [ih, h4] with μ h5 h6
      refine ⟨hGd n μ h5.1 h6, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h7 | h7
      · exact h5.2 k h7
      · rw [h7]; exact h6
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ‖z n₀‖ < η := by
    have := hzt.norm; rw [norm_zero] at this
    exact (this.eventually_lt_const hη0).exists
  have h3 : ∀ᶠ μ in 𝓝 μ₁, (DifferentiableAt ℂ (G n₀) μ ∧ ∀ k < n₀, 1 + ν * G k μ ≠ 0) ∧ ‖G n₀ μ‖ < η ∧
      m < ‖μ‖ ∧ ‖μ‖ < M := by
    refine (h2 n₀).and (Eventually.and ?_ (Eventually.and ?_ ?_))
    · exact (h2 n₀).self_of_nhds.1.continuousAt.norm.eventually_lt_const (show ‖G n₀ μ₁‖ < η by rw [hGz]; exact hn₀)
    · exact continuous_norm.continuousAt.eventually_const_lt hm
    · exact continuous_norm.continuousAt.eventually_lt_const hM
  obtain ⟨W, hW, hWo, hμW⟩ := _root_.eventually_nhds_iff.1 h3
  have hsm' : ∀ μ ∈ W, ‖μ‖ ≤ 1 ∧ ‖μ‖ + η ≤ s * (1 - η) := fun μ hμ => by
    have := (hW μ hμ).2.2.2; constructor <;> linarith
  have hit' : ∀ μ ∈ W, ∀ k, ‖G (n₀ + k) μ‖ ≤ s ^ k * η ∧ ‖G (n₀ + k) μ‖ ≤ η := by
    intro μ hμ k
    have e : G (n₀ + k) μ = (F μ ν)^[k] (G n₀ μ) := by
      show (F μ ν)^[n₀ + k] (v μ) = _
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [e]
    have h4 := iter_small hη hν.le (hsm' μ hμ).1 hs0.le hs1.le (hsm' μ hμ).2 (hW μ hμ).2.1.le k
    exact ⟨h4.1.trans (mul_le_mul_of_nonneg_left (hW μ hμ).2.1.le (pow_nonneg hs0.le _)), h4.2⟩
  have hcon : ∀ μ ∈ W, ∀ k, 1 + ν * G (n₀ + k) μ ≠ 0 ∧ ‖G (n₀ + (k + 1)) μ - μ * G (n₀ + k) μ‖ ≤ 4 * η ^ 2 * (s ^ 2) ^ k := by
    intro μ hμ k
    have h4 := contr hη hν.le (hsm' μ hμ).1 hs0.le (hsm' μ hμ).2 (hit' μ hμ k).2
    refine ⟨h4.1, ?_⟩
    rw [← add_assoc, hGs]
    refine h4.2.2.trans ?_
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (hit' μ hμ k).1 2
    calc 4 * ‖G (n₀ + k) μ‖ ^ 2 ≤ 4 * (s ^ k * η) ^ 2 := by linarith
      _ = 4 * η ^ 2 * (s ^ 2) ^ k := by ring
  have hdf : ∀ k, DifferentiableOn ℂ (G (n₀ + k)) W := by
    intro k μ hμ
    apply DifferentiableAt.differentiableWithinAt
    induction k with
    | zero => exact (hW μ hμ).1.1
    | succ k ih => exact hGd (n₀ + k) μ ih (hcon μ hμ k).1
  obtain ⟨L, C, hL, hlim, -⟩ := koenigs hWo (fun k => G (n₀ + k)) (fun μ => μ) hdf differentiableOn_id hm0 hsm
    (B := 4 * η ^ 2) (by positivity) (fun μ hμ => (hW μ hμ).2.2.1.le) (fun μ hμ k => (hcon μ hμ k).2)
  have hμ₁ : μ₁ ≠ 0 := norm_pos_iff.1 h0
  refine ⟨fun μ => L μ / μ ^ n₀, ?_, ?_⟩
  · exact (hL.differentiableAt (hWo.mem_nhds hμW)).div (differentiableAt_id.pow n₀) (pow_ne_zero _ hμ₁)
  · filter_upwards [hWo.mem_nhds hμW] with μ hμ
    have hμ0 : μ ≠ 0 := norm_pos_iff.1 (hm0.trans (hW μ hμ).2.2.1)
    refine ⟨fun n => G n μ, fun n => ?_, rfl, ?_, ?_⟩
    · show G (n + 1) μ * (1 + ν * G n μ) = G n μ * (G n μ + μ)
      rw [hGs]
      apply F_mul
      rcases lt_or_ge n n₀ with h4 | h4
      · exact (hW μ hμ).1.2 n h4
      · have := (hcon μ hμ (n - n₀)).1
        rwa [Nat.add_sub_cancel' h4] at this
    · rw [← tendsto_add_atTop_iff_nat n₀]
      have h4 : Tendsto (fun k : ℕ => s ^ k * η) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).mul_const η
        rwa [zero_mul] at this
      refine squeeze_zero_norm (fun k => ?_) h4
      rw [Nat.add_comm]; exact (hit' μ hμ k).1
    · rw [← tendsto_add_atTop_iff_nat n₀]
      refine ((hlim μ hμ).div_const (μ ^ n₀)).congr fun k => ?_
      rw [Nat.add_comm k n₀, div_div, ← pow_add, Nat.add_comm k n₀]

theorem select (hν : ‖ν‖ < 1) {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩ : ∀ μ ∈ Ω, 0 < ‖μ‖ ∧ ‖μ‖ < 1) :
    ∃ v : ℂ → ℂ, (∀ μ ∈ Ω, DifferentiableAt ℂ v μ) ∧ ∀ μ ∈ Ω, Dl μ ν (v μ) = 0 ∧ Bas μ ν (v μ) := by
  by_cases hν0 : ν = 0
  · refine ⟨fun μ => -(μ ^ 2) / 4, fun μ _ => ((differentiableAt_id.pow 2).neg).div_const 4, fun μ hμ => ?_⟩
    have h1 : Dl μ ν (-(μ ^ 2) / 4) = 0 := by rw [Dl, hν0]; ring
    refine ⟨h1, ?_⟩
    obtain ⟨r, ψ, hψ, w, hw, hD⟩ := hit (hΩ μ hμ).1 (hΩ μ hμ).2 hν
    have h2 : ψ w = -(μ ^ 2) / 4 := by
      rw [Dl, hν0] at hD
      linear_combination hD / 4
    show Bas μ ν (-(μ ^ 2) / 4)
    rw [← h2]; exact hψ.bas (hΩ μ hμ).2 hw
  · let q : ℂ → ℂ := fun μ => Complex.exp (Complex.log (1 - μ * ν) / 2)
    have hmn : ∀ μ ∈ Ω, ‖μ * ν‖ < 1 := fun μ hμ => by
      rw [norm_mul]; nlinarith [(hΩ μ hμ).1, (hΩ μ hμ).2, norm_nonneg ν]
    have hsl : ∀ μ ∈ Ω, 1 - μ * ν ∈ Complex.slitPlane := by
      intro μ hμ
      left
      have := (Complex.re_le_norm (μ * ν)).trans_lt (hmn μ hμ)
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hq2 : ∀ μ ∈ Ω, q μ ^ 2 = 1 - μ * ν := by
      intro μ hμ
      show Complex.exp (Complex.log (1 - μ * ν) / 2) ^ 2 = _
      rw [← Complex.exp_nat_mul]
      have : ((2 : ℕ) : ℂ) * (Complex.log (1 - μ * ν) / 2) = Complex.log (1 - μ * ν) := by push_cast; ring
      rw [this, Complex.exp_log (Complex.slitPlane_ne_zero (hsl μ hμ))]
    have hqd : ∀ μ ∈ Ω, DifferentiableAt ℂ q μ := by
      intro μ hμ
      exact (((differentiableAt_id.mul_const ν).const_sub 1).clog (hsl μ hμ)).div_const 2 |>.cexp
    have hq0 : ∀ μ, q μ ≠ 0 := fun μ => Complex.exp_ne_zero _
    have hq1 : ∀ μ ∈ Ω, 1 + q μ ≠ 0 := by
      intro μ hμ h
      have h1 : q μ = -1 := by linear_combination h
      have h2 := hq2 μ hμ
      rw [h1] at h2
      have h3 : μ * ν = 0 := by linear_combination h2
      exact (mul_ne_zero (norm_pos_iff.1 (hΩ μ hμ).1) hν0) h3
    let v₁ : ℂ → ℂ := fun μ => -(μ ^ 2) / (1 + q μ) ^ 2
    let v₂ : ℂ → ℂ := fun μ => -(1 + q μ) ^ 2 / ν ^ 2
    have hd₁ : ∀ μ ∈ Ω, DifferentiableAt ℂ v₁ μ := fun μ hμ =>
      ((differentiableAt_id.pow 2).neg).div (((hqd μ hμ).const_add 1).pow 2) (pow_ne_zero 2 (hq1 μ hμ))
    have hd₂ : ∀ μ ∈ Ω, DifferentiableAt ℂ v₂ μ := fun μ hμ =>
      ((((hqd μ hμ).const_add 1).pow 2).neg).div_const _
    have hfac : ∀ μ ∈ Ω, ∀ x, ν ^ 2 * ((x - v₁ μ) * (x - v₂ μ)) = Dl μ ν x := by
      intro μ hμ x
      have h1 := hq1 μ hμ
      have h2 := hq2 μ hμ
      have h3 : ν ^ 2 * v₂ μ = -(1 + q μ) ^ 2 := by show ν ^ 2 * (-(1 + q μ) ^ 2 / ν ^ 2) = _; field_simp
      have h4 : v₁ μ * (1 + q μ) ^ 2 = -(μ ^ 2) := div_mul_cancel₀ _ (pow_ne_zero 2 h1)
      have h5 : ν ^ 2 * v₁ μ = -(1 - q μ) ^ 2 := by
        refine mul_right_cancel₀ (pow_ne_zero 2 h1) ?_
        have h6 : μ * ν = 1 - q μ ^ 2 := by linear_combination h2
        have h7 : ν ^ 2 * v₁ μ * (1 + q μ) ^ 2 = -(μ * ν) ^ 2 := by linear_combination ν ^ 2 * h4
        rw [h7, h6]; ring
      rw [Dl]
      linear_combination (-x) * h5 + (-x + v₁ μ) * h3 - h4 + 2 * x * h2
    have hr₁ : ∀ μ ∈ Ω, Dl μ ν (v₁ μ) = 0 := fun μ hμ => by rw [← hfac μ hμ, sub_self, zero_mul, mul_zero]
    have hr₂ : ∀ μ ∈ Ω, Dl μ ν (v₂ μ) = 0 := fun μ hμ => by rw [← hfac μ hμ, sub_self, mul_zero, mul_zero]
    have hop : ∀ v : ℂ → ℂ, (∀ μ ∈ Ω, DifferentiableAt ℂ v μ) → IsOpen {μ | μ ∈ Ω ∧ Bas μ ν (v μ)} := by
      intro v hv
      rw [isOpen_iff_mem_nhds]
      rintro μ ⟨hμ, hb⟩
      have hΩn := hΩo.mem_nhds hμ
      obtain ⟨L, -, h2⟩ := param hν (hΩ μ hμ).1 (hΩ μ hμ).2 v (by filter_upwards [hΩn] with x hx using hv x hx) hb
      filter_upwards [hΩn, h2] with x hx ⟨z, hz1, hz2, hz3, _⟩
      exact ⟨hx, z, hz1, hz2, hz3⟩
    have hdis : Disjoint {μ | μ ∈ Ω ∧ Bas μ ν (v₁ μ)} {μ | μ ∈ Ω ∧ Bas μ ν (v₂ μ)} := by
      rw [Set.disjoint_left]
      rintro μ ⟨hμ, hb₁⟩ ⟨-, hb₂⟩
      have h1 := uniq (hΩ μ hμ).1 (hΩ μ hμ).2 hν (hr₁ μ hμ) (hr₂ μ hμ) hb₁ hb₂
      -- a double zero would force `q μ = 0`
      have h2 := hfac μ hμ
      have h3 := h2 (v₁ μ + 1)
      have h4 := h2 (v₁ μ - 1)
      rw [← h1] at h3 h4
      have h5 := hr₁ μ hμ
      rw [Dl] at h3 h4 h5
      have h6 : (4 - 2 * μ * ν) ^ 2 - 4 * ν ^ 2 * μ ^ 2 = 0 := by
        have h7 : 2 * ν ^ 2 * v₁ μ + (4 - 2 * μ * ν) = 0 := by linear_combination (h4 - h3) / 2
        linear_combination (4 - 2 * μ * ν + 2 * ν ^ 2 * v₁ μ) * h7 - 4 * ν ^ 2 * h5
      have h8 : μ * ν = 1 := by linear_combination -h6 / 16
      have h9 := hmn μ hμ
      rw [h8, norm_one] at h9
      exact lt_irrefl _ h9
    have hcov : Ω ⊆ {μ | μ ∈ Ω ∧ Bas μ ν (v₁ μ)} ∪ {μ | μ ∈ Ω ∧ Bas μ ν (v₂ μ)} := by
      intro μ hμ
      obtain ⟨r, ψ, hψ, w, hw, hD⟩ := hit (hΩ μ hμ).1 (hΩ μ hμ).2 hν
      have hb := hψ.bas (hΩ μ hμ).2 hw
      rw [← hfac μ hμ] at hD
      rcases mul_eq_zero.1 ((mul_eq_zero.1 hD).resolve_left (pow_ne_zero 2 hν0)) with h | h
      · left; exact ⟨hμ, by rw [← sub_eq_zero.1 h]; exact hb⟩
      · right; exact ⟨hμ, by rw [← sub_eq_zero.1 h]; exact hb⟩
    rcases IsPreconnected.subset_or_subset (hop v₁ hd₁) (hop v₂ hd₂) hdis hcov hΩc with h | h
    · exact ⟨v₁, hd₁, fun μ hμ => ⟨hr₁ μ hμ, (h hμ).2⟩⟩
    · exact ⟨v₂, hd₂, fun μ hμ => ⟨hr₂ μ hμ, (h hμ).2⟩⟩

/-! ### The contradiction from the maximum principle -/

theorem contra (hν : ‖ν‖ < 1) {μ₀ : ℂ} (hμ₀ : ‖μ₀‖ = 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (P : ℂ → ℂ → Prop)
    (hP : ∀ μ ∈ ball μ₀ η, ‖μ‖ = 1 → ∀ δ > 0, ∀ᶠ μ' in 𝓝 μ, ∃ y : ℂ, ‖y‖ < δ ∧ P μ' y)
    (hQ : ∀ (μ : ℂ) (r : ℝ) (ψ : ℂ → ℂ), 0 < ‖μ‖ → ‖μ‖ < 1 → Lin μ ν r ψ → ∀ (y : ℂ) (r' : ℝ), 0 < r' →
      ball y r' ⊆ ψ '' ball 0 r → ¬ P μ y) : False := by
  set Ω : Set ℂ := ball 0 1 ∩ ball μ₀ η with hΩdef
  have hΩo : IsOpen Ω := isOpen_ball.inter isOpen_ball
  have hΩc : IsPreconnected Ω := ((convex_ball (0 : ℂ) 1).inter (convex_ball μ₀ η)).isPreconnected
  have hΩ : ∀ μ ∈ Ω, 0 < ‖μ‖ ∧ ‖μ‖ < 1 := by
    rintro μ ⟨h1, h2⟩
    refine ⟨?_, mem_ball_zero_iff.1 h1⟩
    rw [mem_ball, dist_eq_norm] at h2
    have := norm_sub_le μ (μ - μ₀)
    rw [sub_sub_cancel, hμ₀] at this
    linarith
  obtain ⟨v, hvd, hv⟩ := select hν hΩo hΩc hΩ
  have hU : ∀ μ, ∃ U : ℂ, μ ∈ Ω → U ≠ 0 ∧ ∀ z, Orb μ ν z → z 0 = v μ → Tendsto (fun n => z n / μ ^ n) atTop (𝓝 U) := by
    intro μ
    by_cases hμ : μ ∈ Ω
    · obtain ⟨h0, h1⟩ := hΩ μ hμ
      obtain ⟨r, ψ, hψ, w, hw, hD⟩ := hit h0 h1 hν
      have h2 : ψ w = v μ := uniq h0 h1 hν hD (hv μ hμ).1 (hψ.bas h1 hw) (hv μ hμ).2
      refine ⟨w, fun _ => ⟨?_, fun z hz hz0 => hψ.uval h0 h1 hν hw hz (hz0.trans h2.symm)⟩⟩
      rintro rfl
      rw [hψ.zero, Dl] at hD
      apply norm_pos_iff.1 h0
      simpa using hD
    · exact ⟨0, fun h => absurd h hμ⟩
  choose u hu using hU
  have hud : ∀ μ ∈ Ω, DifferentiableAt ℂ u μ := by
    intro μ hμ
    have hΩn := hΩo.mem_nhds hμ
    obtain ⟨L, hL, h2⟩ := param hν (hΩ μ hμ).1 (hΩ μ hμ).2 v (by filter_upwards [hΩn] with x hx using hvd x hx) (hv μ hμ).2
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [hΩn, h2] with x hx ⟨z, hz1, hz2, _, hz4⟩
    exact tendsto_nhds_unique ((hu x hx).2 z hz1 hz2) hz4
  have hgr : ∀ μ ∈ Ω, ∃ ψ, Lin μ ν ‖u μ‖ ψ := fun μ hμ =>
    grow (hΩ μ hμ).1 (hΩ μ hμ).2 hν (hv μ hμ).1 (hv μ hμ).2 (hu μ hμ).1 (hu μ hμ).2
  have hK := KK_pos hν
  have hub : ∀ μ ∈ Ω, ‖u μ‖ ≤ KK ν := fun μ hμ => by
    obtain ⟨ψ, hψ⟩ := hgr μ hμ
    exact hψ.rad (hΩ μ hμ).2 hν
  have harc : ∀ μ ∈ ball μ₀ η, ‖μ‖ = 1 → ∀ ε > 0, ∀ᶠ μ' in 𝓝 μ, μ' ∈ Ω → ‖u μ'‖ < ε := by
    intro μ hμ hμ1 ε hε
    obtain ⟨δ, hδ, hcov⟩ := cover hK hε
    filter_upwards [hP μ hμ hμ1 δ hδ] with μ' ⟨y, hy, hPy⟩ hμ'
    by_contra hcon
    push Not at hcon
    obtain ⟨ψ, hψ⟩ := hgr μ' hμ'
    have hψ' := hψ.mono hε hcon
    have h2 := hcov ψ hψ'.diff hψ'.zero hψ'.der fun w hw => hψ'.bound (hΩ μ' hμ').2 hν hw
    refine hQ μ' ε ψ (hΩ μ' hμ').1 (hΩ μ' hμ').2 hψ' y (δ - ‖y‖) (by linarith) ?_ hPy
    refine Subset.trans ?_ h2
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    have := norm_add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  -- the lens
  set κ : ℝ := η ^ 2 / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 4 := by rw [hκ]; nlinarith
  let R : ℂ → ℝ := fun μ => (μ * (starRingEnd ℂ) μ₀).re
  have hRc : Continuous R := Complex.continuous_re.comp (continuous_id.mul continuous_const)
  let Λ : Set ℂ := {μ | ‖μ‖ < 1 ∧ 1 - κ < R μ}
  have hΛo : IsOpen Λ := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hRc)
  have hball : ∀ μ, ‖μ‖ ≤ 1 → 1 - κ ≤ R μ → μ ∈ ball μ₀ η := by
    intro μ h1 h2
    rw [mem_ball, dist_eq_norm]
    have h3 : ‖μ - μ₀‖ ^ 2 = ‖μ‖ ^ 2 + 1 - 2 * R μ := by
      have h5 := Complex.normSq_sub μ μ₀
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hμ₀] at h5
      show _ = ‖μ‖ ^ 2 + 1 - 2 * (μ * (starRingEnd ℂ) μ₀).re
      rw [h5]; ring
    have h4 : ‖μ - μ₀‖ ^ 2 < η ^ 2 := by
      have : ‖μ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      rw [h3]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hη0.le h4
  have hcl : ∀ μ ∈ closure Λ, ‖μ‖ ≤ 1 ∧ 1 - κ ≤ R μ := by
    have h1 : IsClosed {μ : ℂ | ‖μ‖ ≤ 1 ∧ 1 - κ ≤ R μ} :=
      (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const hRc)
    have h0 : Λ ⊆ {μ : ℂ | ‖μ‖ ≤ 1 ∧ 1 - κ ≤ R μ} := fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact fun μ hμ => closure_minimal h0 h1 hμ
  have hΛΩ : ∀ μ, ‖μ‖ < 1 → 1 - κ ≤ R μ → μ ∈ Ω := fun μ h1 h2 => ⟨mem_ball_zero_iff.2 h1, hball μ h1.le h2⟩
  let U : ℂ → ℂ := fun μ => if ‖μ‖ < 1 then u μ else 0
  have hUin : ∀ μ, ‖μ‖ < 1 → U μ = u μ := fun μ h => if_pos h
  have hUout : ∀ μ, ¬ ‖μ‖ < 1 → U μ = 0 := fun μ h => if_neg h
  have hUd : ∀ μ, ‖μ‖ < 1 → 1 - κ ≤ R μ → DifferentiableAt ℂ U μ := by
    intro μ h1 h2
    refine (hud μ (hΛΩ μ h1 h2)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with x hx using hUin x hx
  have hUc : ContinuousOn U (closure Λ) := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := hcl μ hμ
    rcases h1.lt_or_eq with h3 | h3
    · exact (hUd μ h3 h2).continuousAt.continuousWithinAt
    · apply ContinuousAt.continuousWithinAt
      rw [Metric.continuousAt_iff']
      intro ε hε
      have hb := hball μ h1 h2
      filter_upwards [harc μ hb h3 ε hε, isOpen_ball.mem_nhds hb] with x hx hxb
      rw [hUout μ (by rw [h3]; exact lt_irrefl _), dist_zero_right]
      by_cases hx1 : ‖x‖ < 1
      · rw [hUin x hx1]; exact hx ⟨mem_ball_zero_iff.2 hx1, hxb⟩
      · rw [hUout x hx1, norm_zero]; exact hε
  let a : ℂ := ((1 - κ / 2 : ℝ) : ℂ) * μ₀
  have hRa : R a = 1 - κ / 2 := by
    show ((((1 - κ / 2 : ℝ) : ℂ) * μ₀) * (starRingEnd ℂ) μ₀).re = _
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ₀]
    norm_num
  have hna : ‖a‖ < 1 := by
    show ‖((1 - κ / 2 : ℝ) : ℂ) * μ₀‖ < 1
    rw [norm_mul, hμ₀, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have haΛ : a ∈ Λ := ⟨hna, by rw [hRa]; linarith⟩
  have hmax : ∀ m : ℕ, ‖u a‖ ≤ KK ν * Real.exp (-(κ / 4)) ^ m := by
    intro m
    let g : ℂ → ℂ := fun μ => U μ * Complex.exp (m * (μ * (starRingEnd ℂ) μ₀ - ((1 - 3 * κ / 4 : ℝ) : ℂ)))
    have hgn : ∀ μ, ‖g μ‖ = ‖U μ‖ * Real.exp (m * (R μ - (1 - 3 * κ / 4))) := by
      intro μ
      show ‖U μ * Complex.exp _‖ = _
      rw [norm_mul, Complex.norm_exp]
      congr 2
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    have hexp : Differentiable ℂ fun μ : ℂ => Complex.exp (m * (μ * (starRingEnd ℂ) μ₀ - ((1 - 3 * κ / 4 : ℝ) : ℂ))) :=
      (((differentiable_id.mul_const _).sub_const _).const_mul _).cexp
    have hg : DiffContOnCl ℂ g Λ := by
      refine ⟨fun μ hμ => ?_, hUc.mul hexp.continuous.continuousOn⟩
      exact ((hUd μ hμ.1 hμ.2.le).mul (hexp μ)).differentiableWithinAt
    have hbd : Bornology.IsBounded Λ := (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun μ hμ => mem_ball_zero_iff.2 hμ.1
    have hE : Real.exp (-(κ / 4)) ^ m = Real.exp (m * (-(κ / 4))) := (Real.exp_nat_mul _ _).symm
    have hfr : ∀ μ ∈ frontier Λ, ‖g μ‖ ≤ KK ν * Real.exp (-(κ / 4)) ^ m := by
      intro μ hμ
      rw [hΛo.frontier_eq] at hμ
      obtain ⟨h1, h2⟩ := hcl μ hμ.1
      rw [hgn, hE]
      by_cases h3 : ‖μ‖ < 1
      · have h4 : R μ ≤ 1 - κ := by
          by_contra h; exact hμ.2 ⟨h3, not_le.1 h⟩
        rw [hUin μ h3]
        refine mul_le_mul (hub μ (hΛΩ μ h3 h2)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hK.le
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
      · rw [hUout μ h3, norm_zero, zero_mul]; positivity
    have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hg hfr (subset_closure haΛ)
    refine le_trans ?_ h5
    rw [hgn, hUin a hna, hRa]
    refine le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_)
    exact mul_nonneg (Nat.cast_nonneg m) (by linarith)
  have h6 : Tendsto (fun m : ℕ => KK ν * Real.exp (-(κ / 4)) ^ m) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(κ / 4))).le
      ((Real.exp_lt_exp.2 (by linarith : -(κ / 4) < 0)).trans_eq Real.exp_zero)).const_mul (KK ν)
    rwa [mul_zero] at this
  have h7 : ‖u a‖ ≤ 0 := ge_of_tendsto' h6 hmax
  exact (hu a (hΛΩ a hna haΛ.2.le)).1 (norm_le_zero_iff.1 h7)

/-! ### The Riemann sphere -/

theorem fam_num (z : ℂ) : num (fam μ ν) z = z * (z + μ) := by
  simp [num, fam]; ring

theorem fam_den (z : ℂ) : den (fam μ ν) z = 1 + ν * z := by
  simp [den, fam]

theorem fam_map {z : ℂ} (h : 1 + ν * z ≠ 0) : toMap (fam μ ν) (z : OnePoint ℂ) = (F μ ν z : ℂ) := by
  show (if den (fam μ ν) z = 0 then ∞ else ((num (fam μ ν) z / den (fam μ ν) z : ℂ) : OnePoint ℂ)) = _
  rw [fam_den, if_neg h, fam_num]; rfl

theorem fam_rat : fam μ ν ∈ Rat₂ ↔ μ * ν ≠ 1 := by
  have : fam μ ν ∈ Rat₂ ↔ (1 : ℂ) - ν * μ ≠ 0 := by simp [Rat₂, fam]
  rw [this, sub_ne_zero, mul_comm, ne_comm]

theorem chord_coe (z w : ℂ) : chord (z : OnePoint ℂ) (w : OnePoint ℂ) = ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := rfl

theorem chord_inf (z : ℂ) : chord (z : OnePoint ℂ) ∞ = 1 / √(1 + ‖z‖ ^ 2) := rfl

theorem inf_chord (z : ℂ) : chord ∞ (z : OnePoint ℂ) = 1 / √(1 + ‖z‖ ^ 2) := rfl

theorem one_le_sq (z : ℂ) : 1 ≤ √(1 + ‖z‖ ^ 2) := by
  rw [Real.one_le_sqrt]; nlinarith [norm_nonneg z]

theorem sq_le (z : ℂ) : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ := by
  rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg z]

theorem chord_le (z w : ℂ) : chord (z : OnePoint ℂ) (w : OnePoint ℂ) ≤ ‖z - w‖ := by
  rw [chord_coe]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_sq z) (one_le_sq w))

theorem near {a : ℂ} (ha : ‖a‖ < 1) {ε : ℝ} (hε : ε ≤ 1 / 8) {y : OnePoint ℂ} (h : chord (a : OnePoint ℂ) y < ε) :
    ∃ b : ℂ, y = b ∧ ‖b‖ < 2 * (‖a‖ + 2 * ε) := by
  induction y using OnePoint.rec with
  | infty =>
    exfalso
    rw [chord_inf, div_lt_iff₀ (by linarith [one_le_sq a])] at h
    have h1 := sq_le a
    nlinarith [one_le_sq a]
  | coe b =>
    refine ⟨b, rfl, ?_⟩
    have ha0 := one_le_sq a
    have hb0 := one_le_sq b
    rw [chord_coe, div_lt_iff₀ (by positivity)] at h
    have h1 := sq_le a
    have h2 := sq_le b
    have h3 : √(1 + ‖a‖ ^ 2) * √(1 + ‖b‖ ^ 2) ≤ 2 * (1 + ‖b‖) := by
      nlinarith [norm_nonneg b]
    have hεp : 0 < ε := by
      by_contra hcon
      push Not at hcon
      have : 0 ≤ ‖a - b‖ := norm_nonneg _
      nlinarith [mul_pos (show (0:ℝ) < √(1 + ‖a‖ ^ 2) by linarith) (show (0:ℝ) < √(1 + ‖b‖ ^ 2) by linarith)]
    have h4 : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
      have := norm_sub_le a (a - b); rwa [sub_sub_cancel] at this
    have h5 : ‖a - b‖ < ε * (2 * (1 + ‖b‖)) := h.trans_le (mul_le_mul_of_nonneg_left h3 hεp.le)
    nlinarith [norm_nonneg b]

theorem chord_symm (x y : OnePoint ℂ) : chord x y = chord y x := by
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec with
    | infty => rfl
    | coe w => rfl
  | coe z => induction y using OnePoint.rec with
    | infty => rfl
    | coe w => rw [chord_coe, chord_coe, norm_sub_rev, mul_comm (√(1 + ‖z‖ ^ 2))]

theorem nhds_ball (b : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ((↑) : ℂ → OnePoint ℂ) '' ball b ρ ∈ 𝓝 (b : OnePoint ℂ) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨b, mem_ball_self hρ, rfl⟩

/-- Images of linearizing discs are in the Fatou set. -/
theorem in_fatou (hν : ‖ν‖ < 1) (h1 : ‖μ‖ < 1) {r : ℝ} {ψ : ℂ → ℂ} (h : Lin μ ν r ψ) {y : ℂ} {r' : ℝ} (hr' : 0 < r')
    (hsub : ball y r' ⊆ ψ '' ball 0 r) : ¬ (y : OnePoint ℂ) ∈ julia (fam μ ν) := by
  have hne := mn_ne h1.le hν
  have hK := KK_pos hν
  have key : ∀ x ∈ ψ '' ball 0 r, ∀ n, ‖(F μ ν)^[n] x‖ ≤ KK ν ∧ 1 + ν * (F μ ν)^[n] x ≠ 0 ∧
      (toMap (fam μ ν))^[n] (x : OnePoint ℂ) = ((F μ ν)^[n] x : ℂ) := by
    rintro _ ⟨w, hw, rfl⟩ n
    have ho := h.orb h1.le hw
    have e : ∀ n, (F μ ν)^[n] (ψ w) = ψ (μ ^ n * w) := by
      intro n; have := orb_iter hne ho n; simpa using this.symm
    have hd : ∀ n, 1 + ν * (F μ ν)^[n] (ψ w) ≠ 0 := by
      intro n; rw [e]; exact den_ne hne (ho n)
    refine ⟨by rw [e]; exact h.bound h1 hν (pow_ball h1.le hw n), hd n, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, fam_map (hd n), Function.iterate_succ_apply']
  rw [julia, Set.mem_compl_iff, not_not]
  refine ⟨((↑) : ℂ → OnePoint ℂ) '' ball y r', OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball,
    ⟨y, mem_ball_self hr', rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ ε hε
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 isOpen_ball b hb
  have hA : ball b ρ ⊆ ψ '' ball 0 r := hρs.trans hsub
  have hdf : ∀ n, DifferentiableOn ℂ ((F μ ν)^[n]) (ball b ρ) := by
    intro n x hx
    apply DifferentiableAt.differentiableWithinAt
    induction n with
    | zero => exact differentiableAt_id
    | succ n ih => rw [Function.iterate_succ']; exact (F_diff (key x (hA hx) n).2.1).comp x ih
  have hC : 0 < 2 * KK ν / ρ := by positivity
  refine ⟨((↑) : ℂ → OnePoint ℂ) '' ball b (min ρ (ε / (2 * KK ν / ρ))), nhds_ball b (lt_min hρ (by positivity)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ n
  have hxρ : x ∈ ball b ρ := ball_subset_ball (min_le_left _ _) hx
  have hbρ : b ∈ ball b ρ := mem_ball_self hρ
  rw [(key b (hA hbρ) n).2.2, (key x (hA hxρ) n).2.2]
  refine (chord_le _ _).trans_lt ?_
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hdf n) (R₂ := 2 * KK ν) (fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    have h3 := (key x (hA hx) n).1
    have h4 := (key b (hA hbρ) n).1
    have := norm_sub_le ((F μ ν)^[n] x) ((F μ ν)^[n] b)
    linarith) hxρ
  rw [← dist_eq_norm, dist_comm]
  refine h2.trans_lt ?_
  have h3 : dist x b < ε / (2 * KK ν / ρ) := (mem_ball.1 hx).trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hC] at h3
  linarith

/-- A repelling fixed point is in the Julia set. -/
theorem repel (hν : ‖ν‖ ≤ 1) (h1 : 1 < ‖μ‖) (h2 : ‖μ‖ < 2) : ((0 : ℂ) : OnePoint ℂ) ∈ julia (fam μ ν) := by
  rintro ⟨U, -, h0U, hU⟩
  set h : ℝ := (‖μ‖ - 1) / 4 with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  have hh1 : h < 1 / 4 := by rw [hh]; linarith
  obtain ⟨V, hV, hVe⟩ := hU _ h0U (h / 4) (by linarith)
  rw [OnePoint.nhds_coe_eq, mem_map] at hV
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  let a : ℂ := ((ρ / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = ρ / 2 := by
    show ‖((ρ / 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have haV : (a : OnePoint ℂ) ∈ V := hρV (by rw [mem_ball_zero_iff, hna]; linarith)
  have hfix : ∀ n, (toMap (fam μ ν))^[n] ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    intro n
    apply Function.iterate_fixed
    rw [fam_map (by simp), F_zero]
  have hsm : ∀ n, ∃ b : ℂ, (toMap (fam μ ν))^[n] (a : OnePoint ℂ) = b ∧ ‖b‖ < h := by
    intro n
    have h3 := hVe _ haV n
    rw [hfix] at h3
    obtain ⟨b, hb1, hb2⟩ := near (a := 0) (by simp) (by linarith) h3
    refine ⟨b, hb1, ?_⟩
    rw [norm_zero] at hb2; linarith
  have hgrow : ∀ n : ℕ, ∃ b : ℂ, (toMap (fam μ ν))^[n] (a : OnePoint ℂ) = b ∧ (1 + h) ^ n * ‖a‖ ≤ ‖b‖ := by
    intro n
    induction n with
    | zero => exact ⟨a, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb1, hb2⟩ := ih
      obtain ⟨b', hb1', hb2'⟩ := hsm n
      have e : b' = b := OnePoint.coe_injective (hb1'.symm.trans hb1)
      rw [e] at hb2'
      have hb0 := norm_nonneg b
      have hνb : ‖ν‖ * ‖b‖ ≤ ‖b‖ := mul_le_of_le_one_left hb0 hν
      have h3 : ‖1 + ν * b‖ ≤ 1 + h := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]; linarith
      have h4 : 1 - h ≤ ‖1 + ν * b‖ := by
        have := norm_sub_le (1 + ν * b) (ν * b)
        rw [add_sub_cancel_right, norm_one, norm_mul] at this; linarith
      have h5 : 0 < ‖1 + ν * b‖ := by linarith
      refine ⟨F μ ν b, by rw [Function.iterate_succ_apply', hb1, fam_map (norm_pos_iff.1 h5)], ?_⟩
      have h6 : (1 + h) * (1 + h) ≤ ‖b + μ‖ := by
        have := norm_sub_le (b + μ) b
        rw [add_sub_cancel_left] at this
        nlinarith
      have h7 : (1 + h) * ‖b‖ ≤ ‖F μ ν b‖ := by
        rw [F, norm_div, norm_mul, le_div_iff₀ h5]
        calc (1 + h) * ‖b‖ * ‖1 + ν * b‖ ≤ (1 + h) * ‖b‖ * (1 + h) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = ‖b‖ * ((1 + h) * (1 + h)) := by ring
          _ ≤ ‖b‖ * ‖b + μ‖ := mul_le_mul_of_nonneg_left h6 hb0
      calc (1 + h) ^ (n + 1) * ‖a‖ = (1 + h) * ((1 + h) ^ n * ‖a‖) := by ring
        _ ≤ (1 + h) * ‖b‖ := mul_le_mul_of_nonneg_left hb2 (by linarith)
        _ ≤ _ := h7
  have h3 := (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + h)).atTop_mul_const (by rw [hna]; linarith : 0 < ‖a‖)
  obtain ⟨n, hn⟩ := (h3.eventually_gt_atTop h).exists
  obtain ⟨b, hb1, hb2⟩ := hgrow n
  obtain ⟨b', hb1', hb2'⟩ := hsm n
  have e : b' = b := OnePoint.coe_injective (hb1'.symm.trans hb1)
  rw [e] at hb2'
  linarith

theorem fam_cont (ν : ℂ) : Continuous fun μ => fam μ ν := by
  unfold fam
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

theorem fam_cont' (μ : ℂ) : Continuous fun ν => fam μ ν := by
  unfold fam
  refine Continuous.prodMk continuous_const (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

theorem inner (hν : ‖ν‖ < 1) {μ₀ : ℂ} (hμ₀ : ‖μ₀‖ = 1) : fam μ₀ ν ∈ closure {f | f ∈ Rat₂ ∧ ¬ JCont f} := by
  by_contra hcon
  have hR : ∀ μ : ℂ, ‖μ‖ = 1 → ∀ᶠ μ' in 𝓝 μ, fam μ' ν ∈ Rat₂ := by
    intro μ hμ
    have h1 : ContinuousAt (fun μ' : ℂ => μ' * ν) μ := (continuous_id.mul continuous_const).continuousAt
    filter_upwards [h1.eventually_ne (mn_ne hμ.le hν)] with μ' h using fam_rat.2 h
  have h1 : ∀ᶠ μ in 𝓝 μ₀, fam μ ν ∉ closure {f | f ∈ Rat₂ ∧ ¬ JCont f} :=
    (fam_cont ν).continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hcon)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hJ : ∀ μ ∈ ball μ₀ (min η 1), ‖μ‖ = 1 → JCont (fam μ ν) := by
    intro μ hμ hμ1
    by_contra hc
    exact hball μ (ball_subset_ball (min_le_left _ _) hμ)
      (subset_closure ⟨fam_rat.2 (mn_ne hμ1.le hν), hc⟩)
  refine contra hν hμ₀ (lt_min hη one_pos) (min_le_right _ _) (fun μ y => (y : OnePoint ℂ) ∈ julia (fam μ ν)) ?_ ?_
  · intro μ hμ hμ1 δ hδ
    set ε := min (δ / 16) (1 / 16) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ 1 / 16 := min_le_right _ _
    have hε2 : ε ≤ δ / 16 := min_le_left _ _
    obtain ⟨U, hU, hUc⟩ := hJ μ hμ hμ1 ε hε0
    have h2 : ∀ᶠ μ' in 𝓝 μ, fam μ' ν ∈ U ∧ fam μ' ν ∈ Rat₂ ∧ ‖μ'‖ < 2 := by
      refine ((fam_cont ν).continuousAt.eventually hU).and ((hR μ hμ1).and ?_)
      exact continuous_norm.continuousAt.eventually_lt_const (show ‖μ‖ < 2 by rw [hμ1]; norm_num)
    -- a map with a repelling fixed point nearby
    obtain ⟨μ', hμ', hgt⟩ : ∃ μ', (fam μ' ν ∈ U ∧ fam μ' ν ∈ Rat₂ ∧ ‖μ'‖ < 2) ∧ 1 < ‖μ'‖ := by
      have h3 : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * μ) (𝓝[>] 0) (𝓝 μ) := by
        have h4 : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * μ := by fun_prop
        have h5 := h4.tendsto 0
        simp only [add_zero, Complex.ofReal_one, one_mul] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht1, ht2⟩ := ((h3.eventually h2).and self_mem_nhdsWithin).exists
      refine ⟨_, ht1, ?_⟩
      have ht0 : (0 : ℝ) < t := ht2
      rw [norm_mul, hμ1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨x, hx, hxd⟩ := (hUc _ hμ'.1 hμ'.2.1).2 _ (repel hν.le hgt hμ'.2.2)
    rw [chord_symm] at hxd
    obtain ⟨a, rfl, ha⟩ := near (a := 0) (by simp) (by linarith) hxd
    rw [norm_zero, zero_add] at ha
    filter_upwards [h2] with μ'' hμ''
    obtain ⟨y, hy, hyd⟩ := (hUc _ hμ''.1 hμ''.2.1).1 _ hx
    obtain ⟨b, rfl, hb⟩ := near (a := a) (by linarith) (by linarith) hyd
    exact ⟨b, by linarith, hy⟩
  · intro μ r ψ _ h1 hψ y r' hr' hsub
    exact in_fatou hν h1 hψ hr' hsub

theorem in_X (hν : ‖ν‖ ≤ 1) (hμ : ‖μ‖ = 1) (h : μ * ν ≠ 1) : fam μ ν ∈ X₂ := by
  refine ⟨?_, fam_rat.2 h⟩
  have h1 : Tendsto (fun t : ℝ => fam μ (((1 - t : ℝ) : ℂ) * ν)) (𝓝[>] 0) (𝓝 (fam μ ν)) := by
    have h4 : Continuous fun t : ℝ => fam μ (((1 - t : ℝ) : ℂ) * ν) := (fam_cont' μ).comp (by fun_prop)
    have h5 := h4.tendsto 0
    simp only [sub_zero, Complex.ofReal_one, one_mul] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  refine isClosed_closure.mem_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  apply inner _ hμ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
  have := mul_le_mul_of_nonneg_left hν (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)
  linarith [ht.1]

/-! ### Fixed points and multipliers -/

theorem mult_fam {z : ℂ} (h : 1 + ν * z ≠ 0) :
    mult (fam μ ν) (z : OnePoint ℂ) = (ν * z ^ 2 + 2 * z + μ) / (1 + ν * z) ^ 2 := by
  show deriv (fun w => num (fam μ ν) w / den (fam μ ν) w) z = _
  simp only [fam_num, fam_den]
  have h1 := ((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const μ)).div
    (((hasDerivAt_id z).const_mul ν).const_add 1) h
  refine h1.deriv.trans ?_
  simp only [id, Pi.mul_apply]
  congr 1; ring

theorem coord_fam {τ : ℂ} (h : μ * ν ≠ 1) (hμν : ν = 1 → μ ≠ 1) (hτ : τ * (1 - μ * ν) = 2 - μ - ν) :
    HasCoord (fam μ ν) (μ + ν + τ, μ * ν + (μ + ν) * τ) := by
  have hne : 1 - μ * ν ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h0 : mult (fam μ ν) ((0 : ℂ) : OnePoint ℂ) = μ := by rw [mult_fam (by simp)]; simp
  have hi : mult (fam μ ν) ∞ = ν := by
    show (fam μ ν).2 1 / (fam μ ν).1 2 = ν
    simp [fam]
  by_cases hν : ν = 1
  · have hμ := hμν hν
    have hτ1 : τ = 1 := by
      refine mul_right_cancel₀ hne ?_
      rw [hτ, hν]; ring
    refine ⟨![((0 : ℂ) : OnePoint ℂ), ∞, ∞], ⟨μ - 1, sub_ne_zero.2 hμ, fun x => ?_⟩, ?_⟩
    · rw [fam_num, fam_den]
      show _ = (μ - 1) * ((x - 0) * 1 * 1)
      rw [hν]; ring
    · show _ = (mult (fam μ ν) ((0 : ℂ) : OnePoint ℂ) + mult (fam μ ν) ∞ + mult (fam μ ν) ∞,
        mult (fam μ ν) ((0 : ℂ) : OnePoint ℂ) * mult (fam μ ν) ∞ + mult (fam μ ν) ((0 : ℂ) : OnePoint ℂ) * mult (fam μ ν) ∞ +
          mult (fam μ ν) ∞ * mult (fam μ ν) ∞)
      rw [h0, hi, hτ1, hν]
      exact Prod.ext rfl (by ring)
  · have hν1 : 1 - ν ≠ 0 := sub_ne_zero.2 (Ne.symm hν)
    set z : ℂ := (1 - μ) / (1 - ν) with hz
    have hz1 : z * (1 - ν) = 1 - μ := div_mul_cancel₀ _ hν1
    have hd : (1 + ν * z) * (1 - ν) = 1 - μ * ν := by linear_combination ν * hz1
    have hd0 : 1 + ν * z ≠ 0 := left_ne_zero_of_mul (hd ▸ hne)
    have ht : mult (fam μ ν) (z : OnePoint ℂ) = τ := by
      rw [mult_fam hd0, div_eq_iff (pow_ne_zero 2 hd0)]
      refine mul_right_cancel₀ (pow_ne_zero 2 hν1) ?_
      have h3 : (ν * z ^ 2 + 2 * z + μ) * (1 - ν) ^ 2 = (2 - μ - ν) * (1 - μ * ν) := by
        linear_combination (ν * (z * (1 - ν) + (1 - μ)) + 2 * (1 - ν)) * hz1
      have h4 : τ * (1 + ν * z) ^ 2 * (1 - ν) ^ 2 = τ * (1 - μ * ν) ^ 2 := by rw [← hd]; ring
      rw [h3, h4, ← hτ]; ring
    refine ⟨![((0 : ℂ) : OnePoint ℂ), ∞, (z : OnePoint ℂ)], ⟨1 - ν, hν1, fun x => ?_⟩, ?_⟩
    · rw [fam_num, fam_den]
      show _ = (1 - ν) * ((x - 0) * 1 * (x - z))
      linear_combination x * hz1
    · show _ = (mult (fam μ ν) ((0 : ℂ) : OnePoint ℂ) + mult (fam μ ν) ∞ + mult (fam μ ν) (z : OnePoint ℂ),
        mult (fam μ ν) ((0 : ℂ) : OnePoint ℂ) * mult (fam μ ν) ∞ +
          mult (fam μ ν) ((0 : ℂ) : OnePoint ℂ) * mult (fam μ ν) (z : OnePoint ℂ) +
          mult (fam μ ν) ∞ * mult (fam μ ν) (z : OnePoint ℂ))
      rw [h0, hi, ht]
      exact Prod.ext rfl (by ring)

theorem quad_num (c x : ℂ) : num (quad c) x = x ^ 2 + c := by simp [num, quad]; ring

theorem quad_den (c x : ℂ) : den (quad c) x = 1 := by simp [den, quad]

theorem quad_mult (c z : ℂ) : mult (quad c) (z : OnePoint ℂ) = 2 * z := by
  show deriv (fun w => num (quad c) w / den (quad c) w) z = _
  simp only [quad_num, quad_den, div_one]
  have h1 := ((hasDerivAt_id z).pow 2).add_const c
  refine h1.deriv.trans ?_
  simp

theorem quad_mult_inf (c : ℂ) : mult (quad c) ∞ = 0 := by
  show (quad c).2 1 / (quad c).1 2 = 0
  simp [quad]

theorem two_roots {c k a b : ℂ} (h : ∀ x : ℂ, x ^ 2 + c - x * 1 = k * ((x - a) * (x - b))) : a + b = 1 ∧ a * b = c := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have hk : k = 1 := by linear_combination -(h1 + h2 - 2 * h0) / 2
  subst hk
  constructor
  · linear_combination (h1 - h2) / 2
  · linear_combination -h0

theorem lin_inf (x : ℂ) : lin ∞ x = 1 := rfl
theorem lin_coe (z x : ℂ) : lin (z : OnePoint ℂ) x = x - z := rfl

theorem coord_quad (c : ℂ) (p : ℂ × ℂ) : HasCoord (quad c) p ↔ p = (2, 4 * c) := by
  constructor
  · rintro ⟨z, ⟨k, hk, hz⟩, rfl⟩
    simp only [quad_num, quad_den] at hz
    generalize z 0 = z₀ at *
    generalize z 1 = z₁ at *
    generalize z 2 = z₂ at *
    induction z₀ using OnePoint.rec with
    | infty =>
      induction z₁ using OnePoint.rec with
      | infty =>
        exfalso
        induction z₂ using OnePoint.rec with
        | infty =>
          simp only [lin_inf] at hz
          have h : (2 : ℂ) = 0 := by linear_combination hz 1 + hz (-1) - 2 * hz 0
          exact two_ne_zero h
        | coe b =>
          simp only [lin_inf, lin_coe] at hz
          have h : (2 : ℂ) = 0 := by linear_combination hz 1 + hz (-1) - 2 * hz 0
          exact two_ne_zero h
      | coe a =>
        induction z₂ using OnePoint.rec with
        | infty =>
          exfalso
          simp only [lin_inf, lin_coe] at hz
          have h : (2 : ℂ) = 0 := by linear_combination hz 1 + hz (-1) - 2 * hz 0
          exact two_ne_zero h
        | coe b =>
          simp only [lin_inf, lin_coe] at hz
          obtain ⟨h1, h2⟩ := two_roots (c := c) (k := k) (a := a) (b := b) fun x => by rw [hz x]; ring
          rw [quad_mult_inf, quad_mult, quad_mult]
          exact Prod.ext (by show _ = (2 : ℂ); linear_combination 2 * h1) (by show _ = 4 * c; linear_combination 4 * h2)
    | coe a =>
      induction z₁ using OnePoint.rec with
      | infty =>
        induction z₂ using OnePoint.rec with
        | infty =>
          exfalso
          simp only [lin_inf, lin_coe] at hz
          have h : (2 : ℂ) = 0 := by linear_combination hz 1 + hz (-1) - 2 * hz 0
          exact two_ne_zero h
        | coe b =>
          simp only [lin_inf, lin_coe] at hz
          obtain ⟨h1, h2⟩ := two_roots (c := c) (k := k) (a := a) (b := b) fun x => by rw [hz x]; ring
          rw [quad_mult_inf, quad_mult, quad_mult]
          exact Prod.ext (by show _ = (2 : ℂ); linear_combination 2 * h1) (by show _ = 4 * c; linear_combination 4 * h2)
      | coe b =>
        induction z₂ using OnePoint.rec with
        | infty =>
          simp only [lin_inf, lin_coe] at hz
          obtain ⟨h1, h2⟩ := two_roots (c := c) (k := k) (a := a) (b := b) fun x => by rw [hz x]; ring
          rw [quad_mult_inf, quad_mult, quad_mult]
          exact Prod.ext (by show _ = (2 : ℂ); linear_combination 2 * h1) (by show _ = 4 * c; linear_combination 4 * h2)
        | coe d =>
          exfalso
          simp only [lin_coe] at hz
          apply hk
          linear_combination -(hz 2 - 3 * hz 1 + 3 * hz 0 - hz (-1)) / 6
  · rintro rfl
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = 1 - 4 * c := ⟨_, Complex.cpow_nat_inv_pow (1 - 4 * c) two_ne_zero⟩
    refine ⟨![(((1 + s) / 2 : ℂ) : OnePoint ℂ), (((1 - s) / 2 : ℂ) : OnePoint ℂ), ∞], ⟨1, one_ne_zero, fun x => ?_⟩, ?_⟩
    · rw [quad_num, quad_den]
      show _ = 1 * ((x - (1 + s) / 2) * (x - (1 - s) / 2) * 1)
      linear_combination hs / 4
    · show _ = (mult (quad c) (((1 + s) / 2 : ℂ) : OnePoint ℂ) + mult (quad c) (((1 - s) / 2 : ℂ) : OnePoint ℂ) + mult (quad c) ∞,
        mult (quad c) (((1 + s) / 2 : ℂ) : OnePoint ℂ) * mult (quad c) (((1 - s) / 2 : ℂ) : OnePoint ℂ) +
          mult (quad c) (((1 + s) / 2 : ℂ) : OnePoint ℂ) * mult (quad c) ∞ +
          mult (quad c) (((1 - s) / 2 : ℂ) : OnePoint ℂ) * mult (quad c) ∞)
      rw [quad_mult_inf, quad_mult, quad_mult]
      exact Prod.ext (by show (2 : ℂ) = _; ring) (by show 4 * c = _; linear_combination hs)

end OMA.P83274

open OMA.P83274

theorem OMA.solution : type_of% @OMA.S_mo_83274.main := by
  have key : ∀ μ ν τ : ℂ, ‖μ‖ = 1 → ‖ν‖ ≤ 1 → μ * ν ≠ 1 → τ * (1 - μ * ν) = 2 - μ - ν →
      fam μ ν ∈ X₂ ∧ HasCoord (fam μ ν) (μ + ν + τ, μ * ν + (μ + ν) * τ) ∧
        (μ + ν + τ, μ * ν + (μ + ν) * τ) ∈ Y₂ := by
    intro μ ν τ hμ hν h hτ
    have h1 := in_X hν hμ h
    have h2 := coord_fam h (fun e1 e2 => h (by rw [e1, e2, one_mul])) hτ
    exact ⟨h1, h2, _, h1, h2⟩
  refine ⟨fun c => ⟨by simp [Rat₂, quad], coord_quad c⟩, key, fun μ hμ => ?_⟩
  have h := (key μ 0 (2 - μ) hμ (by simp) (by simp) (by ring)).2.2
  have e : ((μ + 0 + (2 - μ), μ * 0 + (μ + 0) * (2 - μ)) : ℂ × ℂ) = (2, μ * (2 - μ)) := Prod.ext (by ring) (by ring)
  rwa [e] at h
