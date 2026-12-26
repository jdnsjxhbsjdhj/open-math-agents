import OMAStatements.S_arxiv_2211_04174
import Mathlib

section
open MeasureTheory ProbabilityTheory Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_04174.main := by
  intro μ v hv x
  have hd {s : Set ℝ} : ∀ y ∈ s, HasDerivAt (-v * gaussianPDFReal μ v ·) ((y - μ) * gaussianPDFReal μ v y) y :=
    fun y _ ↦ ((((((hasDerivAt_id y).sub_const μ).pow 2).neg.div_const _).exp.const_mul _).const_mul
      _).congr_deriv (by simp [gaussianPDFReal]; field)
  have hi {s : Set ℝ} : IntegrableOn ((· - μ) * gaussianPDFReal μ v) s := by
    convert (((integrable_mul_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).comp_sub_right
      μ).const_mul (√(2 * π * v))⁻¹).integrableOn using 2
    simp [gaussianPDFReal]
    ring_nf
  have hf := (integrable_gaussianPDFReal μ v).const_mul (-v)
  have := gaussianPDFReal_pos μ v x hv
  simp [field, integral_Ioi_of_hasDerivAt_of_tendsto' hd hi
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := x) hd hi hf.integrableOn),
    integral_Iic_of_hasDerivAt_of_tendsto' hd hi
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x) hd hi hf.integrableOn)]

end
