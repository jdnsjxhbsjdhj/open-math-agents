import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
Source: https://mathoverflow.net/questions/160788
Credit: @Kay0k1

Scalar Fourier integral operator ellipticity at the principal-symbol
level. On a coordinate domain of the canonical relation the symbol
is a section of a complex line (Maslov and half-density factors),
not canonically a function. U are open trivializations, g the changes
of frame, a the smooth local coefficients. Ellipticity means a nonzero
symbol in one frame. We prove frame independence, openness, and an
exact maximal-domain characterization by a smooth reciprocal symbol
transforming in the dual line. Only compatibility and invertibility
of transitions are needed. This does not construct the FIO symbol
from oscillatory integrals or quantize the reciprocal as an operator.
-/

namespace OMA.S_mo_160788

open scoped ContDiff

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def elliptic (U : ι → Set E) (a : ι → E → ℂ) : Set E :=
  {x | ∃ i, x ∈ U i ∧ a i x ≠ 0}

def dualOn (U : ι → Set E) (g : ι → ι → E → ℂ) (a : ι → E → ℂ)
    (S : Set E) (b : ι → E → ℂ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (b i) (S ∩ U i)) ∧
  (∀ i x, x ∈ S → x ∈ U i → a i x * b i x = 1) ∧
  (∀ i j x, x ∈ S → x ∈ U i → x ∈ U j → b i x = (g i j x)⁻¹ * b j x)

theorem main :
    ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : ι → Set E) (g : ι → ι → E → ℂ) (a : ι → E → ℂ),
      (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      (∀ i, ContDiffOn ℝ ∞ (a i) (U i)) →
      (∀ i j x, x ∈ U i → x ∈ U j → g i j x ≠ 0 ∧ a i x = g i j x * a j x) →
      IsOpen (elliptic U a) ∧
      (∀ i x, x ∈ U i → (x ∈ elliptic U a ↔ a i x ≠ 0)) ∧
      (∀ S, S ⊆ elliptic U a ↔ ∃ b, dualOn U g a S b) := by
  sorry

end OMA.S_mo_160788
