import OMAReductions.R_mo_500979_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace OMA.R_mo_500979_R1_H4_R1

private abbrev Paths := Fin 3 → NNReal → ℝ
private abbrev Space := EuclideanSpace ℝ (Fin 3)

private noncomputable def jointLaw (ν : Measure (NNReal → ℝ)) : Measure Paths :=
  Measure.pi (fun _ : Fin 3 ↦ ν)

private noncomputable def scale (f : Paths) : Paths :=
  fun i t ↦ 2 * f i (t / 4)

private def domain (f : Paths) : Set Space :=
  (closure (range (fun q : ℚ ↦ WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ))))))ᶜ

private noncomputable def domainScale (f : Paths) : domain f ≃ₜ domain (scale f) := by
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  let p (q : ℚ) : Space := WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ)))
  let p' (q : ℚ) : Space := WithLp.toLp 2 (fun i ↦ scale f i (Real.toNNReal (q : ℝ)))
  have hp (q : ℚ) : p' q = e (p (q / 4)) := by
    have ht : Real.toNNReal (q : ℝ) / 4 = Real.toNNReal (↑(q / 4 : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_ofNat, Real.toNNReal_div' (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    change WithLp.toLp 2 (fun i ↦ 2 * f i (Real.toNNReal (q : ℝ) / 4)) =
      (2 : ℝ) • p (q / 4)
    rw [ht]
    rfl
  have hr : range p' = e '' range p := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨p (q / 4), mem_range_self _, (hp q).symm⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨q * 4, ?_⟩
      rw [hp, mul_div_cancel_right₀ q (by norm_num : (4 : ℚ) ≠ 0)]
  refine (e.image (domain f)).trans (Homeomorph.setCongr ?_)
  change e '' (closure (range p))ᶜ = (closure (range p'))ᶜ
  rw [image_compl_eq e.bijective, hr, ← e.isClosedEmbedding.closure_image_eq]

private noncomputable def domainIterate (f : Paths) (n : ℕ) : domain f ≃ₜ domain ((scale^[n]) f) := by
  induction n with
  | zero => exact Homeomorph.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (domainScale _)

-- Two independent paths have homeomorphic complements on a measurable event of positive mass.
def H1 : Prop :=
  ∀ ν : Measure (NNReal → ℝ),
    IsProjectiveLimit ν BrownianReal.projectiveFamily →
    let μ := jointLaw ν
    ∃ E : Set (Paths × Paths), MeasurableSet E ∧ (μ.prod μ) E ≠ 0 ∧
      ∀ p ∈ E, Nonempty (domain p.1 ≃ₜ domain p.2)

-- Almost every forward scaling orbit reaches each measurable event of positive mass.
def H2 : Prop :=
  ∀ ν : Measure (NNReal → ℝ), IsProjectiveLimit ν BrownianReal.projectiveFamily →
    ∀ A : Set Paths, MeasurableSet A → jointLaw ν A ≠ 0 →
      ∀ᵐ f ∂jointLaw ν, ∃ n : ℕ, (scale^[n]) f ∈ A

theorem main : H1 → H2 → OMA.R_mo_500979_R1.H4 := by
  intro h₁ h₂ ν hν μ U
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure (jointLaw ν) := by unfold jointLaw; infer_instance
  obtain ⟨E, hE, hpos, htype⟩ := h₁ ν hν
  obtain ⟨f₀, hf₀⟩ : ∃ f : Paths, jointLaw ν (Prod.mk f ⁻¹' E) ≠ 0 := by
    by_contra! hz
    apply hpos
    rw [Measure.prod_apply hE]
    simp only [hz, lintegral_zero]
  let A := Prod.mk f₀ ⁻¹' E
  have hA : MeasurableSet A := measurable_prodMk_left hE
  let good := {f : Paths | Nonempty (domain f₀ ≃ₜ domain f)}
  refine ⟨good, fun _ ↦ ∅, ?_, fun _ ↦ MeasurableSet.empty, fun _ ↦ by simp, ?_⟩
  · filter_upwards [h₂ ν hν A hA hf₀] with f hf
    obtain ⟨n, hn⟩ := hf
    obtain ⟨e⟩ := htype (f₀, (scale^[n]) f) hn
    exact ⟨e.trans (domainIterate f n).symm⟩
  · rintro f ⟨ef⟩ g ⟨eg⟩ _
    exact ⟨ef.symm.trans eg⟩

end OMA.R_mo_500979_R1_H4_R1
