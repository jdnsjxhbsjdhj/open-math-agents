import OMAStatements.S_mo_423433
import Mathlib

open OMA.S_mo_423433
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_423433.main := by
  refine ⟨fun g => ⟨by ring, by ring⟩, ?_, ?_, ?_⟩
  · -- (2) Level-set and sublevel/superlevel pullback
    intro X Y f φ
    exact ⟨rfl, rfl, rfl⟩
  · -- (3) Critical point equivalence under submersion / diffeomorphism
    intro n f φ x hf hφ
    have hcomp : fderiv ℝ (f ∘ φ) x = (fderiv ℝ f (φ x)).comp (fderiv ℝ φ x) :=
      fderiv_comp x hf hφ
    refine ⟨fun h0 => by rw [hcomp, h0, ContinuousLinearMap.zero_comp], fun hsurj => ?_⟩
    constructor
    · intro h0
      rw [hcomp] at h0
      ext v
      obtain ⟨u, hu⟩ := hsurj v
      have := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L u) h0
      simpa [hu] using this
    · intro h0; rw [hcomp, h0, ContinuousLinearMap.zero_comp]
  · -- (5) Hessian congruence symmetry and non-degeneracy
    intro n H J hsym hJ
    have htr : (Jᵀ * H * J)ᵀ = Jᵀ * H * J := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
          Matrix.mul_assoc]
    have hdet : (Jᵀ * H * J).det = J.det ^ 2 * H.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    exact ⟨htr, hdet, by
      rw [hdet]
      exact mul_ne_zero_iff.trans (and_iff_right (pow_ne_zero 2 hJ))⟩
