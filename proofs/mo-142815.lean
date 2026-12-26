import OMAStatements.S_mo_142815
import Mathlib

namespace OMA_Helpers
open MeasureTheory ProbabilityTheory OMA.S_mo_142815

lemma meas_cons (n : ℕ) : Measurable (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

lemma meas_tail (n : ℕ) : Measurable (fun p : Fin (n+1) → ℝ => (Fin.tail p : Fin n → ℝ)) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply i.succ

lemma meas_path (g : ℝ → ℝ) (hg : Measurable g) (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => path g n z.1 z.2) := by
  induction n with
  | zero => exact measurable_pi_iff.2 (fun i => i.elim0)
  | succ n ih =>
    have h1 : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => g z.1 + z.2 0) :=
      (hg.comp measurable_fst).add ((measurable_pi_apply 0).comp measurable_snd)
    have h2 := ih.comp (h1.prodMk ((meas_tail n).comp measurable_snd))
    exact (meas_cons n).comp (h1.prodMk h2)

lemma meas_weight (g : ℝ → ℝ) (hg : Measurable g) (v : NNReal) (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => weight g v n z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h0 : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have h2 := ih.comp (h0.prodMk ((meas_tail n).comp measurable_snd))
    have h1 : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => gaussianPDF (g z.1) v (z.2 0)) := by
      unfold gaussianPDF gaussianPDFReal
      have : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => g z.1) := hg.comp measurable_fst
      fun_prop
    exact h1.mul h2

lemma split (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ] (G : (Fin (n+1) → ℝ) → ENNReal)
    (hG : Measurable G) :
    ∫⁻ ξ, G ξ ∂(Measure.pi fun _ : Fin (n+1) => μ)
      = ∫⁻ a, ∫⁻ b, G (Fin.cons a b) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [← h.lintegral_comp hG, lintegral_prod]
  · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  · exact (hG.comp (MeasurableEquiv.measurable _)).aemeasurable

lemma part1 (g : ℝ → ℝ) (hg : Measurable g) (v : NNReal) (hv : v ≠ 0) (n : ℕ) :
    ∀ (x₀ : ℝ) (F : (Fin n → ℝ) → ENNReal), Measurable F →
      ∫⁻ ξ, F (path g n x₀ ξ) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v)
        = ∫⁻ p, weight g v n x₀ p * F p := by
  induction n with
  | zero =>
    intro x F hF
    rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty, lintegral_dirac, lintegral_dirac]
    simp only [weight, one_mul]
    congr 1
  | succ n ih =>
    intro x F hF
    have hc := hF.comp (meas_cons n)
    have hw := (meas_weight g hg v n).mul hc
    have hH : Measurable (fun y : ℝ => ∫⁻ p : Fin n → ℝ, weight g v n y p * F (Fin.cons y p)) :=
      Measurable.lintegral_prod_right' hw
    have m1 : Measurable (fun ξ => F (path g (n+1) x ξ)) :=
      hF.comp ((meas_path g hg (n+1)).comp measurable_prodMk_left)
    have m2 : Measurable (fun p => weight g v (n+1) x p * F p) :=
      ((meas_weight g hg v (n+1)).comp measurable_prodMk_left).mul hF
    rw [split n _ _ m1, volume_pi, split n _ _ m2]
    simp only [path, weight, Fin.cons_zero, Fin.tail_cons]
    have e1 : ∀ a : ℝ, ∫⁻ b, F (Fin.cons (g x + a) (path g n (g x + a) b))
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v)
        = ∫⁻ p : Fin n → ℝ, weight g v n (g x + a) p * F (Fin.cons (g x + a) p) := fun a =>
      ih (g x + a) (fun p => F (Fin.cons (g x + a) p)) (hc.comp measurable_prodMk_left)
    simp only [e1]
    have e2 := lintegral_map (μ := gaussianReal 0 v) hH (measurable_const_add (g x))
    rw [← e2, gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hH]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply, mul_assoc]
    rw [← volume_pi, lintegral_const_mul]
    exact hw.comp measurable_prodMk_left

lemma part2 (m y : ℝ) (v : NNReal) (hv : v ≠ 0) :
      (gaussianPDFReal m v y : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
        ∫ q : ℝ, Complex.exp (Complex.I * q * (y - m)) * Complex.exp (-(v / 2 : ℂ) * q ^ 2) := by
  have hv0 : (0:ℝ) < v := by positivity
  have hb : 0 < ((v:ℂ) / 2).re := by
    have : ((v:ℂ) / 2) = (((v:ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb ((y:ℂ) - m)
  have e : ∀ q : ℝ, Complex.I * q * ((y:ℂ) - m) = Complex.I * ((y:ℂ) - m) * q := fun q => by ring
  simp only [e]
  rw [h]
  have e3 : ((Real.pi : ℂ) / ((v:ℂ) / 2)) ^ (1 / 2 : ℂ) = ((√(Real.pi / ((v:ℝ) / 2)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have e4 : (√(2 * Real.pi * v))⁻¹ = (2 * Real.pi)⁻¹ * √(Real.pi / ((v:ℝ) / 2)) := by
    have hp := Real.pi_pos
    have : Real.pi / ((v:ℝ) / 2) = (2 * Real.pi) ^ 2 / (2 * Real.pi * v) := by
      field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  rw [e3, gaussianPDFReal, e4]
  push_cast
  rw [mul_assoc]
  congr 3
  have : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  field_simp
  try ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_142815.main := by
  exact ⟨fun g hg v hv n x F hF => OMA_Helpers.part1 g hg v hv n x F hF,
    fun m y v hv => OMA_Helpers.part2 m y v hv⟩
