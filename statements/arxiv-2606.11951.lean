import Mathlib

/-!
# The law of the modulus of the Brownian bridge: no vector measure in the integration by parts formula

Source: https://arxiv.org/abs/2606.11951
Credit: @Kay0k1

For a measure on L^2(0,1) an integration by parts formula writes the mean of the derivative of F in the direction h as the mean of F
times a drift plus one more term.  For the law of the modulus |b| of the Brownian bridge b the extra term is known as a Hida
distribution.  The article represents such terms, for related measures, by integrals with respect to vector measures of bounded
variation.  The abstract says that this is an open problem for one more case; here this is read as the law of |b|.

main shows that for the law of |b| such a representation does not exist, for each direction h that is not zero.
1. The means of the derivatives of test functions F with |F| ≤ 1 in the direction h are not bounded.
2. So there is no formula with an integrable drift D and a vector measure N of bounded variation on L^2(0,1), with values in any Banach
   space V and tested with any continuous linear form on V (for V = L^2(0,1) the form is the inner product with h).
The test functions are F(z) = f((k_1, z), ..., (k_n, z)), with k_i smooth with compact support in (0,1) and f smooth with bounded
derivatives of all orders.
-/

namespace OMA.S_arxiv_2606_11951

open MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- A Brownian bridge on [0, 1] from 0 to 0 with continuous paths. -/
structure IsBrownianBridge {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : unitInterval → Ω → ℝ) : Prop where
  measurable : ∀ t, Measurable (b t)
  continuous : ∀ o, Continuous fun t => b t o
  gaussian : IsGaussianProcess b P
  mean : ∀ t, ∫ o, b t o ∂P = 0
  cov : ∀ s t : unitInterval, s ≤ t → ∫ o, b s o * b t o ∂P = (s : ℝ) * (1 - t)

/-- The data of a smooth cylindrical test function. -/
structure IsTest {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounded : ∀ m : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ m f y‖ ≤ C
  smooth_k : ∀ i, ContDiff ℝ ∞ (k i)
  compact_k : ∀ i, HasCompactSupport (k i)
  support_k : ∀ i, tsupport (k i) ⊆ Set.Ioo 0 1

/-- The inner products of z with k_1, ..., k_n in L^2(0,1). -/
noncomputable def coords {n : ℕ} (k : Fin n → ℝ → ℝ) (z : unitInterval → ℝ) : Fin n → ℝ := fun i => ∫ t : unitInterval, k i t * z t

/-- The value of the test function at z. -/
noncomputable def value {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ → ℝ) (z : unitInterval → ℝ) : ℝ := f (coords k z)

/-- The derivative of the test function at z in the direction h. -/
noncomputable def dirDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ → ℝ) (h z : unitInterval → ℝ) : ℝ :=
  fderiv ℝ f (coords k z) (coords k h)

/-- The Hilbert space L^2(0,1). -/
abbrev PathSpace : Type := Lp ℝ 2 (volume : Measure unitInterval)

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (b : unitInterval → Ω → ℝ),
    IsBrownianBridge P b → ∀ h : unitInterval → ℝ, Continuous h → (∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ h t ≠ 0) →
    -- the derivatives in the direction h of test functions bounded by 1 have unbounded means
    (∀ K : ℝ, ∃ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ → ℝ), IsTest f k ∧ (∀ y, |f y| ≤ 1) ∧
      K < |∫ o, dirDeriv f k h (fun t => |b t o|) ∂P|) ∧
    -- there is no integration by parts formula with an integrable drift and a vector measure of bounded variation
    (∀ [MeasurableSpace PathSpace] [BorelSpace PathSpace] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (N : VectorMeasure PathSpace V) [IsFiniteMeasure N.variation] (l : V →L[ℝ] ℝ) (D : Ω → ℝ), Integrable D P →
      ¬ ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ → ℝ), IsTest f k →
        ∫ o, dirDeriv f k h (fun t => |b t o|) ∂P =
          ∫ o, value f k (fun t => |b t o|) * D o ∂P +
            l (N.integral (fun z : PathSpace => value f k z) (ContinuousLinearMap.lsmul ℝ ℝ))) := by
  sorry

end OMA.S_arxiv_2606_11951
