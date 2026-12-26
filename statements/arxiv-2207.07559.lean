import Mathlib

/-!
# Decomposition of the extrinsic curvature tensor

Anton Petrunin, *Polyhedral approximations of Riemannian manifolds*,
Section 1.C, formula (∗).
https://arxiv.org/abs/2207.07559

The second fundamental form induces a four-tensor by pairing its values in the
normal space. Its difference from its total symmetrization is the stated
combination of two permutations of the intrinsic curvature from the Gauss equation.
-/

namespace OMA.S_arxiv_2207_07559

variable {V N : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]

def extrinsic (s : V →ₗ[ℝ] V →ₗ[ℝ] N) (x y z w : V) : ℝ :=
  inner ℝ (s x y) (s z w)

noncomputable def symmetrization (s : V →ₗ[ℝ] V →ₗ[ℝ] N) (x y z w : V) : ℝ :=
  (extrinsic s x y z w + extrinsic s y z x w + extrinsic s z x y w) / 3

def gaussCurvature (s : V →ₗ[ℝ] V →ₗ[ℝ] N) (x y z w : V) : ℝ :=
  extrinsic s x z y w - extrinsic s x w y z

theorem main :
    ∀ (s : V →ₗ[ℝ] V →ₗ[ℝ] N), (∀ x y, s x y = s y x) → ∀ x y z w : V,
    extrinsic s x y z w = symmetrization s x y z w +
      (gaussCurvature s x z y w + gaussCurvature s x w y z) / 3 := by
  sorry

end OMA.S_arxiv_2207_07559
