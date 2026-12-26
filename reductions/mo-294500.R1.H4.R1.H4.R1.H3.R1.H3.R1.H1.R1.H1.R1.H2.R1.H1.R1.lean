import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ENNReal FourierTransform RealInnerProductSpace

private def horizontal {d : ℕ} (x : Space (d + 1)) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => x i.castSucc)

private noncomputable def localize {n : ℕ} (W : SchwartzMap (Space n) ℂ) (R : ℝ)
    (f : Space n → ℂ) (x : Space n) : ℂ :=
  W (R⁻¹ • x) * f x

private noncomputable def block {d : ℕ} (φ : Space d → ℝ) (U V : Set (Space d))
    (g : Space d → ℂ) (x : Space (d + 1)) : ℂ :=
  (∫ u in U, (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ) * g u) *
  (∫ v in V, (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) (φ v))⟫) : ℂ) * g v)

/-- A Schwartz weight converts uniform local norms into a global norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (r : ℝ≥0∞), 1 < r → r < 2 → ∀ W : SchwartzMap (Space n) ℂ,
    ∃ A : ℝ, 0 < A ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ f : Space n → ℂ, Measurable f →
        eLpNorm (localize W R f) r volume ≤ ENNReal.ofReal A *
          (⨆ y : Space n, eLpNorm f r (volume.restrict (ball y R)))

/-- There is a band-limited Schwartz weight bounded below on the unit ball. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ W : SchwartzMap (Space n) ℂ,
    (∀ x ∈ ball (0 : Space n) 1, 1 ≤ ‖W x‖) ∧
    Function.support (𝓕⁻ (W : Space n → ℂ)) ⊆ closedBall (0 : Space n) 1

/-- After localization the inverse Fourier support lies in the horizontal sum band
expanded by the frequency radius of the window. -/
def H3 : Prop :=
  ∀ (d : ℕ) (W : SchwartzMap (Space (d + 1)) ℂ),
    Function.support (𝓕⁻ (W : Space (d + 1) → ℂ)) ⊆ closedBall (0 : Space (d + 1)) 1 →
    ∀ (φ : Space d → ℝ), ContinuousOn φ (ball (0 : Space d) 1) →
    ∀ (g : Space d → ℂ), Measurable g →
    (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
    ∀ (U V : Set (Space d)), MeasurableSet U → U ⊆ ball (0 : Space d) (1 / 2) →
      MeasurableSet V → V ⊆ ball (0 : Space d) (1 / 2) →
    ∀ (c : Space d) (b : ℝ),
      (∀ u ∈ U, ∀ v ∈ V, ‖(u + v) - c‖ ≤ b) →
    ∀ (R : ℝ), 1 ≤ R →
      Measurable (block φ U V g) ∧ Integrable (localize W R (block φ U V g)) ∧
        ∀ ξ : Space (d + 1), b + R⁻¹ < ‖horizontal ξ - c‖ →
          𝓕⁻ (localize W R (block φ U V g)) ξ = 0

/-- Global synthesis for blocks with inverse Fourier support in horizontal bands.
The packing hypothesis controls the overlap of smooth enlarged bands. -/
def H4 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ≥0∞, 1 < r → r < 2 → ∀ M : ℕ, 1 ≤ M →
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : ℝ, 0 < ρ →
      ∀ (S : Finset ℕ) (F : ℕ → Space (d + 1) → ℂ) (c : ℕ → Space d),
        (∀ α ∈ S, Integrable (F α)) →
        (∀ α ∈ S, ∀ ξ : Space (d + 1), (2 * (d : ℝ) + 1) * ρ < ‖horizontal ξ - c α‖ →
          𝓕⁻ (F α) ξ = 0) →
        (∀ w : Space d, ∀ T : Finset ℕ, T ⊆ S →
          (∀ α ∈ T, ‖w - c α‖ ≤ 10 * (d : ℝ) * ρ) → T.card ≤ M) →
        eLpNorm (fun x => ∑ α ∈ S, F α x) r volume ≤
          ENNReal.ofReal B * (∑ α ∈ S, (eLpNorm (F α) r volume) ^ r.toReal) ^ (1 / r.toReal)

private theorem ennnorm_sum_scale {S : Finset ℕ} {r : ℝ} (hr : 0 < r)
    (a : ℝ≥0∞) (v : ℕ → ℝ≥0∞) :
    (∑ i ∈ S, (a * v i) ^ r) ^ (1 / r) =
      a * (∑ i ∈ S, (v i) ^ r) ^ (1 / r) := by
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← Finset.mul_sum,
    one_div, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 d hd r hr1 hr2 M hM
  obtain ⟨W, hW, hWs⟩ := h2 (d + 1)
  obtain ⟨A, hA, hloc⟩ := h1 (d + 1) r hr1 hr2 W
  obtain ⟨B, hB, hglobal⟩ := h4 d hd r hr1 hr2 M hM
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  intro φ hφ R ρ hR hρ g hg hgle S U V c hU hV hband hoverlap
  let f : ℕ → Space (d + 1) → ℂ := fun α => block φ (U α) (V α) g
  let F : ℕ → Space (d + 1) → ℂ := fun α => localize W R (f α)
  change eLpNorm (fun x => ∑ α ∈ S, f α x) r (volume.restrict (ball 0 R)) ≤
    ENNReal.ofReal (B * A) *
      (∑ α ∈ S, (⨆ y : Space (d + 1), eLpNorm (f α) r (volume.restrict (ball y R))) ^ r.toReal) ^
        (1 / r.toReal)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hρpos : 0 < ρ := (inv_pos.mpr hRpos).trans_le hρ
  have hb α (hα : α ∈ S) :=
    h3 d W hWs φ hφ g hg hgle (U α) (V α)
      (hU α hα).1 (hU α hα).2 (hV α hα).1 (hV α hα).2
      (c α) (2 * (d : ℝ) * ρ) (hband α hα) R hR
  have hsum := hglobal ρ hρpos S F c (fun α hα => (hb α hα).2.1)
    (fun α hα ξ hξ => (hb α hα).2.2 ξ (by linarith)) hoverlap
  have hsmall : eLpNorm (fun x => ∑ α ∈ S, f α x) r (volume.restrict (ball 0 R)) ≤
      eLpNorm (fun x => ∑ α ∈ S, F α x) r volume := by
    refine le_trans (eLpNorm_mono_enorm_ae ?_) (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet : MeasurableSet (ball (0 : Space (d + 1)) R))]
      with x hx
    have hx' : R⁻¹ • x ∈ ball (0 : Space (d + 1)) 1 := by
      rw [mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos), inv_mul_lt_iff₀ hRpos, mul_one]
      exact hx
    have hsumF : ∑ α ∈ S, F α x = W (R⁻¹ • x) * ∑ α ∈ S, f α x :=
      (Finset.mul_sum _ _ _).symm
    rw [hsumF, enorm_mul]
    conv_lhs => rw [← one_mul ‖∑ α ∈ S, f α x‖ₑ]
    exact mul_le_mul_left (by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hW _ hx')) _
  have hr : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans hr1).ne' (hr2.trans (by norm_num)).ne
  have hpow := ENNReal.rpow_le_rpow
    (Finset.sum_le_sum (fun α hα => ENNReal.rpow_le_rpow (hloc R hR (f α) (hb α hα).1) hr.le))
    (one_div_nonneg.mpr hr.le)
  refine hsmall.trans (hsum.trans ?_)
  refine (mul_le_mul_right hpow _).trans_eq ?_
  rw [ennnorm_sum_scale hr, ← mul_assoc, ← ENNReal.ofReal_mul hB.le]

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
