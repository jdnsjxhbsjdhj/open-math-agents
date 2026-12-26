import Mathlib

/-!
Source: https://mathoverflow.net/questions/253667
Credit: @Kay0k1

Degree-zero analytic coefficients on the complex line. Compatible holomorphic functions on an arbitrary open cover glue uniquely to a holomorphic function. This verifies descent for global sections only, without spectrum-valued refinement.
-/

namespace OMA.S_mo_253667

theorem main :
  ∀ (I : Type) (U : I → Set ℂ) (f : I → ℂ → ℂ),
    (∀ i, IsOpen (U i)) → (∀ z, ∃ i, z ∈ U i) →
    (∀ i, DifferentiableOn ℂ (f i) (U i)) →
    (∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) →
    ∃! g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ i z, z ∈ U i → g z = f i z := by
  sorry

end OMA.S_mo_253667
