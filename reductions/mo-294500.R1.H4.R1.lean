import OMAReductions.R_mo_294500_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1.H4`

We isolate the unconditionally valid Stein-Tomas regime (`1 < p ≤ 2(n + 1)/(n + 3)`,
which includes all `q ≥ 2` in the conjectured restriction range) from the remaining
super-Stein-Tomas regime (`2(n + 1)/(n + 3) < p < 2n/(n + 1)` with `1 ≤ q < 2`):
- `H1`: every compact curved hypersurface in `ℝ^n` (`n ≥ 2`) has finite `(n - 1)`-Hausdorff measure.
- `H2`: the Stein-Tomas `L^{2(n+1)/(n+3)} → L^2` restriction endpoint for curved hypersurfaces.
- `H3`: Riesz-Thorin interpolation for Fourier restriction on curved hypersurfaces.
- `H4`: the equivalence inside the remaining super-Stein-Tomas range (`1 ≤ q < 2`).
-/

namespace OMA.R_mo_294500_R1_H4_R1

open OMA.S_mo_294500 MeasureTheory
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

private lemma sphere_curvedHypersurface (n : ℕ) (hn : 1 ≤ n) :
    CurvedHypersurface (Metric.sphere (0 : Space n) 1) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩, isCompact_sphere 0 1, ?_⟩
  · simp
  · intro x hx
    have hxn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    let F : Space n → ℝ := fun y => ‖y‖ ^ 2 - 1
    have hF_deriv : fderiv ℝ F = ⇑((2 : ℝ) • innerSL ℝ (E := Space n)) := by
      ext y v
      change fderiv ℝ (fun z : Space n => ‖z‖ ^ 2 - 1) y v = _
      rw [fderiv_sub_const, fderiv_norm_sq_apply]
      simp
    have hF_hess : fderiv ℝ (fderiv ℝ F) x = (2 : ℝ) • innerSL ℝ (E := Space n) := by
      rw [hF_deriv]
      exact ContinuousLinearMap.fderiv ((2 : ℝ) • innerSL ℝ (E := Space n))
    refine ⟨Set.univ, F, fun _ => (1 : ℝ), isOpen_univ, trivial, ?_, contDiffOn_const, ?_, ?_, ?_⟩
    · exact ((contDiff_id.norm_sq ℝ).sub contDiff_const).contDiffOn
    · intro y _
      simp only [Metric.mem_sphere, dist_zero_right, F]
      constructor
      · intro hy
        exact ⟨by rw [hy]; norm_num, zero_le_one⟩
      · rintro ⟨hy, _⟩
        nlinarith [norm_nonneg y]
    · refine ⟨?_, ?_⟩
      · intro h0
        have hval := congrArg (fun L : Space n →L[ℝ] ℝ => L x) h0
        rw [hF_deriv] at hval
        simp at hval
        rw [hval, norm_zero] at hxn
        norm_num at hxn
      · intro v hv hrad
        have hvv := hrad v hv
        rw [hF_hess] at hvv
        simp at hvv
        change inner ℝ v v = 0 at hvv
        exact inner_self_eq_zero.mp hvv
    · intro h10
      norm_num at h10

private lemma restrictionEstimate_one_top {n : ℕ} (S : Set (Space n)) :
    RestrictionEstimate 1 ⊤ S := by
  refine ⟨1, zero_lt_one, fun f => ?_⟩
  rw [ENNReal.ofReal_one, one_mul, eLpNorm_exponent_top, eLpNorm_one_eq_lintegral_enorm]
  refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun ξ => ?_)
  have hnorm : ‖𝓕 (f : Space n → ℂ) ξ‖ ≤ ∫ x : Space n, ‖f x‖ := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ (Space n)) (f : Space n → ℂ) ξ
  have hint : ∫⁻ x : Space n, ‖f x‖ₑ = ENNReal.ofReal (∫ x : Space n, ‖f x‖) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm f.integrable]
  rw [hint, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm

private lemma restrictionEstimate_mono_right {n : ℕ} {S : Set (Space n)} {p q₁ q₂ : ℝ≥0∞}
    (hfin : Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤)
    (hq₁ : 1 ≤ q₁) (hqle : q₁ ≤ q₂) (hrest : RestrictionEstimate p q₂ S) :
    RestrictionEstimate p q₁ S := by
  rcases hrest with ⟨C, hCpos, hC⟩
  let μ : Measure (Space n) := (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S
  have hμ_univ : μ Set.univ < ⊤ := by
    simpa [μ] using hfin
  have hq₁_ne_zero : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  rcases eq_or_ne q₁ ⊤ with rfl | hq₁_ne_top
  · have hq₂_eq : q₂ = ⊤ := top_unique hqle
    subst hq₂_eq
    exact ⟨C, hCpos, hC⟩
  · let α : ℝ := 1 / q₁.toReal - 1 / q₂.toReal
    have hα_nonneg : 0 ≤ α := by
      dsimp [α]
      by_cases hq₂_top : q₂ = ⊤
      · subst hq₂_top
        simp only [ENNReal.toReal_top, div_zero, sub_zero, one_div, inv_nonneg]
        exact ENNReal.toReal_nonneg
      · have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_ne_zero hq₁_ne_top
        have hqle_real : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂_top hqle
        rw [sub_nonneg, one_div, one_div]
        exact inv_anti₀ hq₁_pos hqle_real
    have hpow_lt_top : μ Set.univ ^ α < ⊤ := ENNReal.rpow_lt_top_of_nonneg hα_nonneg hμ_univ.ne
    let M : ℝ := (μ Set.univ ^ α).toReal
    refine ⟨C * (M + 1), mul_pos hCpos (by positivity), fun f => ?_⟩
    have hcont : Continuous (𝓕 (f : Space n → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) f.integrable
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hqle hcont.aestronglyMeasurable
    have h2 : μ Set.univ ^ α ≤ ENNReal.ofReal (M + 1) := by
      calc μ Set.univ ^ α = ENNReal.ofReal M := (ENNReal.ofReal_toReal hpow_lt_top.ne).symm
        _ ≤ ENNReal.ofReal (M + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    calc eLpNorm (𝓕 (f : Space n → ℂ)) q₁ μ
        ≤ eLpNorm (𝓕 (f : Space n → ℂ)) q₂ μ * μ Set.univ ^ α := h1
      _ ≤ (ENNReal.ofReal C * eLpNorm (f : Space n → ℂ) p volume) * ENNReal.ofReal (M + 1) := by
          gcongr
          exact hC f
      _ = ENNReal.ofReal (C * (M + 1)) * eLpNorm (f : Space n → ℂ) p volume := by
          rw [ENNReal.ofReal_mul hCpos.le]
          ring

private lemma restrictionEstimate_stein_tomas_aux
    {n : ℕ} (hn : 2 ≤ n) {p q : ℝ≥0∞}
    (hp1 : 1 < p)
    (hp_le : p ≤ (2 * ((n : ℝ≥0∞) + 1)) / ((n : ℝ≥0∞) + 3))
    (hq1 : 1 ≤ q)
    (hknapp : ((n : ℝ≥0∞) + 1) * (1 - p⁻¹) ≤ ((n : ℝ≥0∞) - 1) * q⁻¹)
    {S : Set (Space n)}
    (hfin : Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤)
    (hst : RestrictionEstimate ((2 * ((n : ℝ≥0∞) + 1)) / ((n : ℝ≥0∞) + 3)) 2 S)
    (hinterp : ∀ p₀ q₀ p₁ q₁ p' q' : ℝ≥0∞,
      1 ≤ p₀ → p₀ < ⊤ → 1 ≤ q₀ → 1 ≤ p₁ → p₁ < ⊤ → 1 ≤ q₁ →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        p'⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
        q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ →
        RestrictionEstimate p₀ q₀ S → RestrictionEstimate p₁ q₁ S →
        RestrictionEstimate p' q' S) :
    RestrictionEstimate p q S := by
  let p_st : ℝ≥0∞ := (2 * ((n : ℝ≥0∞) + 1)) / ((n : ℝ≥0∞) + 3)
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_st_eq : p_st = ENNReal.ofReal ((2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3)) := by
    dsimp [p_st]
    have hnum : (2 * ((n : ℝ≥0∞) + 1)) = ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
      simp
    have hden : ((n : ℝ≥0∞) + 3) = ENNReal.ofReal ((n : ℝ) + 3) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
  have hp_st_ne_top : p_st ≠ ⊤ := by
    rw [hp_st_eq]
    exact ENNReal.ofReal_ne_top
  have hp_ne_top : p ≠ ⊤ := ne_top_of_le_ne_top hp_st_ne_top hp_le
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq_ne_top : q ≠ ⊤ := by
    intro hqtop
    rw [hqtop, ENNReal.inv_top, mul_zero] at hknapp
    have hpos : 0 < ((n : ℝ≥0∞) + 1) * (1 - p⁻¹) := by
      apply ENNReal.mul_pos
      · exact (by positivity : (0 : ℝ≥0∞) < (n : ℝ≥0∞) + 1).ne'
      · exact (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hp1)).ne'
    exact (not_le_of_gt hpos) hknapp
  have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hp_r_gt1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp_ne_top hp1
  have hp_r_pos : 0 < p.toReal := lt_trans zero_lt_one hp_r_gt1
  have hq_r_ge1 : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hq_ne_top hq1
  have hq_r_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_r_ge1
  have hp_st_r : p_st.toReal = (2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3) := by
    rw [hp_st_eq, ENNReal.toReal_ofReal (by positivity)]
  have hknapp_r : ((n : ℝ) + 1) * (1 - (p.toReal)⁻¹) ≤ ((n : ℝ) - 1) * (q.toReal)⁻¹ := by
    have hR_ne_top : ((n : ℝ≥0∞) - 1) * q⁻¹ ≠ ⊤ := by
      have : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq_ne_zero
      finiteness
    have hmono := ENNReal.toReal_mono hR_ne_top hknapp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp),
        ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp1.le) (by simp),
        ENNReal.toReal_sub_of_le (by exact_mod_cast (by omega : 1 ≤ n)) (by simp),
        ENNReal.toReal_inv, ENNReal.toReal_inv] at hmono
    simpa using hmono
  rcases eq_or_lt_of_le hp_le with rfl | hp_lt
  · have hq_r_le2 : q.toReal ≤ 2 := by
      rw [hp_st_r] at hknapp_r
      have h1_sub : 1 - ((2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3))⁻¹ =
          ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [h1_sub] at hknapp_r
      have hmul : ((n : ℝ) + 1) * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) = ((n : ℝ) - 1) / 2 := by
        field_simp
      rw [hmul] at hknapp_r
      have hinv : (2 : ℝ)⁻¹ ≤ (q.toReal)⁻¹ := by
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        nlinarith
      exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hq_r_pos).mp hinv
    have hq_le2 : q ≤ 2 := by
      rw [← ENNReal.ofReal_toReal hq_ne_top]
      calc ENNReal.ofReal q.toReal ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hq_r_le2
        _ = 2 := by simp
    exact restrictionEstimate_mono_right hfin hq1 hq_le2 hst
  · have hp_r_lt : p.toReal < (2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3) := by
      rw [← hp_st_r]
      exact ENNReal.toReal_strict_mono hp_st_ne_top hp_lt
    let θ : ℝ := (2 * ((n : ℝ) + 1)) / ((n : ℝ) - 1) * (1 - (p.toReal)⁻¹)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hθ_pos : 0 < θ := by
      dsimp [θ]
      have h1p : 0 < 1 - (p.toReal)⁻¹ := by
        rw [sub_pos, inv_lt_one_iff₀]
        exact Or.inr hp_r_gt1
      exact mul_pos (by positivity) h1p
    have hθ_lt1 : θ < 1 := by
      dsimp [θ]
      have hinv : ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) < (p.toReal)⁻¹ := by
        have h := inv_strictAnti₀ hp_r_pos hp_r_lt
        simpa [inv_div] using h
      have h1p : 1 - (p.toReal)⁻¹ < ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) := by
        have : 1 - ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) = ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) := by
          field_simp
          ring
        linarith
      have hmul := mul_lt_mul_of_pos_left h1p (by positivity : (0 : ℝ) < (2 * ((n : ℝ) + 1)) / ((n : ℝ) - 1))
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      have hcancel : (2 * ((n : ℝ) + 1)) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) = 1 := by
        field_simp [hn1_ne]
      linarith
    have hp_interp_r : (p.toReal)⁻¹ = (1 - θ) * 1 + θ * (((2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3))⁻¹) := by
      dsimp [θ]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn1_ne, hp_r_pos.ne']
      ring
    have hp_interp : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * p_st⁻¹ := by
      have hp_inv_eq : p⁻¹ = ENNReal.ofReal (p.toReal)⁻¹ := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp_ne_zero), ENNReal.toReal_inv]
      have hp_st_inv_eq : p_st⁻¹ = ENNReal.ofReal (((2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3))⁻¹) := by
        have hp_st_ne_zero : p_st ≠ 0 := by
          rw [hp_st_eq]
          exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp_st_ne_zero), ENNReal.toReal_inv, hp_st_r]
      rw [hp_inv_eq, hp_st_inv_eq, inv_one, mul_one,
          ← ENNReal.ofReal_mul hθ_pos.le,
          ← ENNReal.ofReal_add (by linarith) (by positivity)]
      congr 1
      linarith
    let q_crit : ℝ≥0∞ := ENNReal.ofReal (2 / θ)
    have hq_crit_inv : q_crit⁻¹ = ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, zero_add]
      have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        simp
      rw [h2inv, ← ENNReal.ofReal_mul hθ_pos.le]
      dsimp [q_crit]
      rw [← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 / θ)]
      congr 1
      field_simp [hθ_pos.ne']
    have hp_st_ge1 : (1 : ℝ≥0∞) ≤ p_st := by
      rw [hp_st_eq]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal ((2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [le_div_iff₀ (by linarith)]
            linarith
    have hrest_crit : RestrictionEstimate p q_crit S :=
      hinterp 1 ⊤ p_st 2 p q_crit
        le_rfl ENNReal.one_lt_top le_top hp_st_ge1 hp_st_ne_top.lt_top (by norm_num)
        θ hθ_pos hθ_lt1 hp_interp hq_crit_inv
        (restrictionEstimate_one_top S) hst
    have hq_r_le_crit : q.toReal ≤ 2 / θ := by
      have hθ_half : θ / 2 ≤ (q.toReal)⁻¹ := by
        dsimp [θ]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hstep : ((n : ℝ) + 1) * (1 - (p.toReal)⁻¹) / ((n : ℝ) - 1) ≤ (q.toReal)⁻¹ :=
          (div_le_iff₀ hn1_pos).mpr (by linarith)
        have heq : (2 * ((n : ℝ) + 1)) / ((n : ℝ) - 1) * (1 - (p.toReal)⁻¹) / 2 =
            ((n : ℝ) + 1) * (1 - (p.toReal)⁻¹) / ((n : ℝ) - 1) := by
          field_simp
        linarith
      have hinv := inv_anti₀ (by positivity : 0 < θ / 2) hθ_half
      simpa [inv_div] using hinv
    have hq_le_crit : q ≤ q_crit := by
      rw [← ENNReal.ofReal_toReal hq_ne_top]
      exact ENNReal.ofReal_le_ofReal hq_r_le_crit
    exact restrictionEstimate_mono_right hfin hq1 hq_le_crit hrest_crit

/-- Every compact curved hypersurface in `ℝ^n` (`n ≥ 2`) has finite `(n - 1)`-Hausdorff measure. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ S : Set (Space n), CurvedHypersurface S →
    Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤

/-- Stein-Tomas `L^2` restriction endpoint for every compact curved hypersurface. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ S : Set (Space n), CurvedHypersurface S →
    RestrictionEstimate ((2 * ((n : ℝ≥0∞) + 1)) / ((n : ℝ≥0∞) + 3)) 2 S

/-- Riesz-Thorin interpolation for the Fourier restriction estimate on curved hypersurfaces. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ S : Set (Space n), CurvedHypersurface S →
    ∀ p₀ q₀ p₁ q₁ p q : ℝ≥0∞,
      1 ≤ p₀ → p₀ < ⊤ → 1 ≤ q₀ → 1 ≤ p₁ → p₁ < ⊤ → 1 ≤ q₁ →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
        q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ →
        RestrictionEstimate p₀ q₀ S → RestrictionEstimate p₁ q₁ S →
        RestrictionEstimate p q S

/-- Equivalence in the remaining super-Stein-Tomas conjectured range (`1 ≤ q < 2`). -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p q : ℝ≥0∞,
    (2 * ((n : ℝ≥0∞) + 1)) / ((n : ℝ≥0∞) + 3) < p →
    p < (2 * (n : ℝ≥0∞)) / ((n : ℝ≥0∞) + 1) →
    1 ≤ q → q < 2 →
    ((n : ℝ≥0∞) + 1) * (1 - p⁻¹) ≤ ((n : ℝ≥0∞) - 1) * q⁻¹ →
    ∀ S : Set (Space n), CurvedHypersurface S →
      (RestrictionEstimate p q S ↔ RestrictionEstimate p q (Metric.sphere (0 : Space n) 1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_294500_R1.H4 := by
  intro h1 h2 h3 h4 n hn p q hp1 hp_lt hq1 hknapp S hS
  have hSph : CurvedHypersurface (Metric.sphere (0 : Space n) 1) :=
    sphere_curvedHypersurface n (by omega)
  let p_st : ℝ≥0∞ := (2 * ((n : ℝ≥0∞) + 1)) / ((n : ℝ≥0∞) + 3)
  by_cases hp_le : p ≤ p_st
  · exact ⟨fun _ => restrictionEstimate_stein_tomas_aux hn hp1 hp_le hq1 hknapp
               (h1 n hn _ hSph) (h2 n hn _ hSph) (h3 n hn _ hSph),
           fun _ => restrictionEstimate_stein_tomas_aux hn hp1 hp_le hq1 hknapp
               (h1 n hn S hS) (h2 n hn S hS) (h3 n hn S hS)⟩
  · push Not at hp_le
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp_ne_top : p ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hp_lt le_top)
    have hp_st_eq : p_st = ENNReal.ofReal ((2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3)) := by
      dsimp [p_st]
      have hnum : (2 * ((n : ℝ≥0∞) + 1)) = ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
        simp
      have hden : ((n : ℝ≥0∞) + 3) = ENNReal.ofReal ((n : ℝ) + 3) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        simp
      rw [hnum, hden, ENNReal.ofReal_div_of_pos (by linarith)]
    have hp_r_gt : (2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3) < p.toReal := by
      have h := ENNReal.toReal_strict_mono hp_ne_top hp_le
      rwa [hp_st_eq, ENNReal.toReal_ofReal (by positivity)] at h
    have hq_ne_top : q ≠ ⊤ := by
      intro hqtop
      rw [hqtop, ENNReal.inv_top, mul_zero] at hknapp
      have hpos : 0 < ((n : ℝ≥0∞) + 1) * (1 - p⁻¹) := by
        apply ENNReal.mul_pos
        · exact (by positivity : (0 : ℝ≥0∞) < (n : ℝ≥0∞) + 1).ne'
        · exact (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hp1)).ne'
      exact (not_le_of_gt hpos) hknapp
    have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_r_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne_zero hq_ne_top
    have hknapp_r : ((n : ℝ) + 1) * (1 - (p.toReal)⁻¹) ≤ ((n : ℝ) - 1) * (q.toReal)⁻¹ := by
      have hR_ne_top : ((n : ℝ≥0∞) - 1) * q⁻¹ ≠ ⊤ := by
        have : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq_ne_zero
        finiteness
      have hmono := ENNReal.toReal_mono hR_ne_top hknapp
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp),
          ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp1.le) (by simp),
          ENNReal.toReal_sub_of_le (by exact_mod_cast (by omega : 1 ≤ n)) (by simp),
          ENNReal.toReal_inv, ENNReal.toReal_inv] at hmono
      simpa using hmono
    have hq_r_lt2 : q.toReal < 2 := by
      have hinv_p : (p.toReal)⁻¹ < ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) := by
        have h := inv_strictAnti₀ (by positivity) hp_r_gt
        simpa [inv_div] using h
      have h1p : ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) < 1 - (p.toReal)⁻¹ := by
        have : 1 - ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) = ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)) := by
          field_simp
          ring
        linarith
      have hmul : ((n : ℝ) - 1) / 2 < ((n : ℝ) + 1) * (1 - (p.toReal)⁻¹) := by
        have h := mul_lt_mul_of_pos_left h1p (by linarith : (0 : ℝ) < (n : ℝ) + 1)
        have hcancel : ((n : ℝ) + 1) * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) = ((n : ℝ) - 1) / 2 := by
          field_simp
        linarith
      have hinv_q : (2 : ℝ)⁻¹ < (q.toReal)⁻¹ := by
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        nlinarith
      exact (inv_lt_inv₀ (by norm_num) hq_r_pos).mp hinv_q
    have hq_lt2 : q < 2 := by
      rw [← ENNReal.ofReal_toReal hq_ne_top]
      calc ENNReal.ofReal q.toReal < ENNReal.ofReal 2 :=
            (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hq_r_lt2
        _ = 2 := by simp
    exact h4 n hn p q hp_le hp_lt hq1 hq_lt2 hknapp S hS

end OMA.R_mo_294500_R1_H4_R1
