import Mathlib

/-!
# Cancellation of the gradient-divergence term in the curl energy

Haifeng Shang, *The stabilizing effect of the microstructure on the 3D
magneto-micropolar equations*, the displayed cancellation following (2.5).
https://arxiv.org/abs/2603.02868

The contracted curl term is the integral of the difference of two contractions.
Here H is the Hessian of the divergence of microrotation, and J has entries
∂ⱼωₖ. The symmetry of H makes the contracted difference vanish.
-/

namespace OMA.S_arxiv_2603_02868

open MeasureTheory

theorem main : ∀ (H J : UnitAddTorus (Fin 3) → Fin 3 → Fin 3 → ℝ),
    (∀ x j k, H x j k = H x k j) →
    (∫ x, ∑ j : Fin 3, ∑ k : Fin 3,
      (H x j k * J x j k - H x j k * J x k j)) = 0 := by
  sorry

end OMA.S_arxiv_2603_02868
