import Mathlib

/-!
# Localized orthogonal decomposition for coercive sesquilinear forms and curl-curl problems

Source: https://arxiv.org/abs/1910.07390
Credit: @Kay0k1

Henning and Persson transfer the numerical homogenization method of Gallistl, Henning and Verfuerth for curl-curl-problems from
essential to natural boundary conditions, and study how the boundary values of the source term influence the accuracy.

main proves the Hilbert space part of the error analysis. V is the space H(curl), B the sesquilinear form of the problem (first
argument: test function), P the stable projection onto the coarse finite element space, and the kernel of P is the space of fine scales.
No symmetry, periodicity or regularity of B is used.
-/

namespace OMA.S_arxiv_1910_07390

open scoped ComplexConjugate InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- u solves the problem with source functional f. -/
def IsSolution (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (f : V →L⋆[ℂ] ℂ) (u : V) : Prop := ∀ v, B v u = f v

/-- The corrector G v is the fine scale function with the same B-products with fine scale functions as v. -/
def IsCorrector (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (P G : V →L[ℂ] V) : Prop :=
  ∀ v, P (G v) = 0 ∧ ∀ w, P w = 0 → B w (G v) = B w v

/-- The corrector of the adjoint problem. -/
def IsAdjointCorrector (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (P G : V →L[ℂ] V) : Prop :=
  ∀ v, P (G v) = 0 ∧ ∀ w, P w = 0 → B (G v) w = B v w

/-- The multiscale space: the coarse functions, each corrected by G. -/
def MultiscaleSpace (P G : V →L[ℂ] V) : Set V := {x | ∃ v, x = P v - G (P v)}

/-- x is the discrete solution for the given sets of trial and test functions. -/
def IsDiscreteSolution (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (f : V →L⋆[ℂ] ℂ) (trial test : Set V) (x : V) : Prop :=
  x ∈ trial ∧ ∀ v ∈ test, B v x = f v

/-- The source functional is at most r on the fine scales. -/
def FineScaleBound (P : V →L[ℂ] V) (f : V →L⋆[ℂ] ℂ) (r : ℝ) : Prop := ∀ w, P w = 0 → ‖f w‖ ≤ r * ‖w‖

end

theorem main :
    -- V is a Hilbert space, B is bounded and coercive with constant α, P is a bounded projection
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (B : V →L⋆[ℂ] V →L[ℂ] ℂ) (α : ℝ) (P : V →L[ℂ] V), 0 < α → (∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) → (∀ v, P (P v) = P v) →
      -- the problem and the two corrector problems have a unique solution
      (∀ f, ∃! u, IsSolution B f u) ∧ (∃! G, IsCorrector B P G) ∧ (∃! G, IsAdjointCorrector B P G) ∧
      ∀ (f : V →L⋆[ℂ] ℂ) (u : V) (G G' : V →L[ℂ] V) (r : ℝ), IsSolution B f u → IsCorrector B P G → IsAdjointCorrector B P G' →
        0 ≤ r → FineScaleBound P f r →
        -- ideal method: well-posed, the coarse part of u is computed exactly, and the error is at most r / α
        (∃! x, IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') x) ∧
        (∀ x, IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') x → P x = P u ∧ ‖u - x‖ ≤ r / α) ∧
        -- practical method: only one approximate corrector Gm (localized, discretized), used for trial and test functions
        ∀ (Gm : V →L[ℂ] V) (ε : ℝ), (∀ v, P (Gm v) = 0) → (∀ v, ‖Gm (P v) - G (P v)‖ ≤ ε * ‖P v‖) →
          (∃! x, IsDiscreteSolution B f (MultiscaleSpace P Gm) (MultiscaleSpace P Gm) x) ∧
          ∀ x, IsDiscreteSolution B f (MultiscaleSpace P Gm) (MultiscaleSpace P Gm) x →
            ‖u - x‖ ≤ ‖B‖ / α * (r / α + ε * ‖P u‖)) ∧
    -- the source term: f w = (w, F) for a field F with divergence dF and normal trace nF. Every fine scale function is z + grad θ
    -- with z and θ of size H and trace of θ of size H^(1/2). Then the bound r has order H if the normal trace vanishes, else H^(1/2)
    (∀ (V L Q T : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [NormedAddCommGroup T] [InnerProductSpace ℂ T]
      (P : V →L[ℂ] V) (f : V →L⋆[ℂ] ℂ) (ι : V → L) (F : L) (dF : Q) (nF : T) (C H : ℝ), 0 ≤ C → 0 ≤ H →
      (∀ w, f w = ⟪ι w, F⟫_ℂ) →
      (∀ w, P w = 0 → ∃ (z gradθ : L) (θ : Q) (trθ : T), ι w = z + gradθ ∧
        ⟪gradθ, F⟫_ℂ = - ⟪θ, dF⟫_ℂ + ⟪trθ, nF⟫_ℂ ∧
        ‖z‖ ≤ C * H * ‖w‖ ∧ ‖θ‖ ≤ C * H * ‖w‖ ∧ ‖trθ‖ ≤ C * √H * ‖w‖) →
      FineScaleBound P f (C * H * (‖F‖ + ‖dF‖) + C * √H * ‖nF‖)) := by
  sorry

end OMA.S_arxiv_1910_07390
