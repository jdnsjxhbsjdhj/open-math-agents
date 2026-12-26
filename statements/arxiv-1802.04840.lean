import Mathlib

/-!
# Differentials of the square-root orbit-volume weights

Juan Camilo Orduz, *The S¹-Equivariant signature for semi-free actions as an
index formula*, Lemma 3.21.
https://arxiv.org/abs/1802.04840

On the regular orbit space, h is the positive volume of an orbit and κ is
the descended mean-curvature one-form. The differential identity dh = -hκ
from Lemma 3.4 gives the differentials of both weight functions h^(±1/2)
used in the unitary conjugation.
-/

open scoped Manifold

namespace OMA.S_arxiv_1802_04840

theorem main : ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    (h : M → ℝ) (κ : M → E →L[ℝ] ℝ),
    (∀ x, 0 < h x) →
    (∀ x, HasMFDerivAt I 𝓘(ℝ, ℝ) h x ((-h x) • κ x)) →
    ∀ x : M,
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y ^ (1 / 2 : ℝ)) x
          ((-(1 / 2 : ℝ) * h x ^ (1 / 2 : ℝ)) • κ x) ∧
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y ^ (-(1 / 2) : ℝ)) x
          (((1 / 2 : ℝ) * h x ^ (-(1 / 2) : ℝ)) • κ x) := by
  sorry

end OMA.S_arxiv_1802_04840
