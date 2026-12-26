import OMAReductions.R_mo_500979_R1

/-!
Proof of `OMA.R_mo_500979_R1.H1`: 3D Brownian scaling invariance
`MeasurePreserving (fun f i t ↦ 2 * f i (t / 4)) (Measure.pi fun _ : Fin 3 ↦ ν) (Measure.pi fun _ : Fin 3 ↦ ν)`
for any projective limit `ν` of `ProbabilityTheory.BrownianReal.projectiveFamily`.

Strategy:
1. The coordinate process on `(NNReal → ℝ, ν)` satisfies `IsPreBrownianReal` directly from `hν`.
2. Applying Mathlib's `IsPreBrownianReal.smul` with `c = 1/4 : NNReal` shows that
   `T1 g t := 2 * g (t / 4)` pushes `ν` forward to another projective limit of
   `BrownianReal.projectiveFamily`, hence `ν.map T1 = ν` by `IsProjectiveLimit.unique`.
3. Lifting to `Fin 3` via `Measure.pi_map_pi` yields `MeasurePreserving` on `Measure.pi`.
-/

namespace OMA.Proof_mo_500979_R1_H1

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem proof_H1 : OMA.R_mo_500979_R1.H1 := by
  intro ν hν
  have : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  let T1 : (NNReal → ℝ) → (NNReal → ℝ) := fun g t ↦ 2 * g (t / 4)
  have hT1_meas : Measurable T1 :=
    measurable_pi_lambda _ fun t ↦ measurable_const.mul (measurable_pi_apply (t / 4))
  have hB : IsPreBrownianReal (fun t (g : NNReal → ℝ) ↦ g t) ν :=
    ⟨fun I ↦ ⟨(measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _).aemeasurable, hν I⟩⟩
  have hB_scaled : IsPreBrownianReal (fun t (g : NNReal → ℝ) ↦ 2 * g (t / 4)) ν := by
    have hc : ((1 / 4 : NNReal) : NNReal) ≠ 0 := by norm_num
    have hsm := hB.smul hc
    have heq : (fun t (g : NNReal → ℝ) ↦ (√((1 / 4 : NNReal) : ℝ))⁻¹ * g ((1 / 4 : NNReal) * t)) =
        fun t g ↦ 2 * g (t / 4) := by
      funext t g
      have hsqrt : (√((1 / 4 : NNReal) : ℝ))⁻¹ = (2 : ℝ) := by
        have h1 : ((1 / 4 : NNReal) : ℝ) = (1 / 2 : ℝ) ^ 2 := by push_cast; norm_num
        rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      have hmul : (1 / 4 : NNReal) * t = t / 4 := by
        rw [one_div, inv_mul_eq_div]
      rw [hsqrt, hmul]
    rwa [heq] at hsm
  have hν_map : IsProjectiveLimit (ν.map T1) ProbabilityTheory.BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (g := I.restrict) (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _) hT1_meas]
    exact (hB_scaled.hasLaw I).map_eq
  have hT1_eq : ν.map T1 = ν := IsProjectiveLimit.unique hν_map hν
  refine ⟨?_, ?_⟩
  · exact measurable_pi_lambda _ fun i ↦ hT1_meas.comp (measurable_pi_apply i)
  · have : ∀ _ : Fin 3, SigmaFinite (ν.map T1) := fun _ ↦ by rw [hT1_eq]; infer_instance
    change (Measure.pi fun _ : Fin 3 ↦ ν).map (fun f i ↦ T1 (f i)) = Measure.pi fun _ : Fin 3 ↦ ν
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 ↦ T1) (fun _ ↦ hT1_meas.aemeasurable)]
    simp only [hT1_eq]

end OMA.Proof_mo_500979_R1_H1

theorem OMA.solution : OMA.R_mo_500979_R1.H1 :=
  OMA.Proof_mo_500979_R1_H1.proof_H1
