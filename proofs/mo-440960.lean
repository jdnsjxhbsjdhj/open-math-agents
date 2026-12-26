import OMAStatements.S_mo_440960
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory
open OMA.S_mo_440960

theorem OMA.solution : type_of% @OMA.S_mo_440960.main := by
  intro X m m₀ μ hμ hm A B hA hB
  have indicatorIntegrable (S : Set X) (hS : MeasurableSet S) :
      Integrable (S.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [condCouplingRect, Set.indicator_univ, condExp_const hm, setIntegral_const]
    simp [measureReal_def]
  · rw [condCouplingRect, setIntegral_univ, integral_condExp hm, integral_indicator hB,
      setIntegral_const]
    simp [measureReal_def]
  · intro hAm
    rw [condCouplingRect, setIntegral_condExp hm (indicatorIntegrable B hB) hAm,
      setIntegral_indicator hB, setIntegral_const]
    simp [measureReal_def]
  · have rectProduct (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
        condCouplingRect m μ S T =
          ∫ x, (μ[S.indicator (fun _ => (1 : ℝ)) | m]) x *
            (μ[T.indicator (fun _ => (1 : ℝ)) | m]) x ∂μ := by
      let f : X → ℝ := S.indicator (fun _ => 1)
      let g : X → ℝ := T.indicator (fun _ => 1)
      let G := μ[g | m]
      have hIndicator : f * G = S.indicator G := by
        funext x
        by_cases hx : x ∈ S <;> simp [f, hx]
      have hProduct : Integrable (f * G) μ := by
        rw [hIndicator]
        exact integrable_condExp.indicator hS
      have hPull : μ[f * G | m] =ᵐ[μ] μ[f | m] * G :=
        condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
          hProduct (indicatorIntegrable S hS)
      calc
        condCouplingRect m μ S T = ∫ x in S, G x ∂μ := rfl
        _ = ∫ x, (f * G) x ∂μ := by rw [hIndicator, integral_indicator hS]
        _ = ∫ x, (μ[f * G | m]) x ∂μ := (integral_condExp hm).symm
        _ = ∫ x, (μ[f | m] * G) x ∂μ := integral_congr_ae hPull
    rw [rectProduct A B hA hB, rectProduct B A hB hA]
    simp only [mul_comm]
