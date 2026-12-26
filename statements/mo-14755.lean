import Mathlib

/-!
# Line bundles of a divisor in the smooth and in the holomorphic category

Source: https://mathoverflow.net/questions/14755

A codimension one submanifold D with local equations f_i on a cover U_i gives a line bundle with transition
functions g_ij = f_i / f_j, and its tensor powers have transition functions g_ij ^ n. The post notes that
the construction also works for real smooth manifolds, where the even powers are all trivial and so the
family is not interesting, in contrast with the complex case.

The theorem proves this contrast.
* For every smooth real manifold and every smooth divisor, the powers m and n are isomorphic as soon as
  m - n is even. In particular all even powers are trivial and all odd powers agree with the first one.
* For a point on the real projective line the powers m and n are isomorphic only if m - n is even.
* For a point on the complex projective line the powers m and n are holomorphically isomorphic only if m = n.

Line bundles are given by their transition functions, and an isomorphism is a family of nonvanishing
functions h_i on the U_i with h_i * g'_ij = g_ij * h_j. The projective lines are covered by the two standard
charts with coordinates z and 1/z, and the divisor is the point z = 0.
-/

namespace OMA.S_mo_14755

open scoped Manifold ContDiff

/-- A real smooth divisor on M in local form: an open cover, a local equation in each member whose
differential does not vanish on the zero set, and the smooth nonvanishing quotients of the equations. -/
structure SmoothDivisor {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] (ι : Type*) where
  U : ι → Set M
  isOpen_U : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  f : ι → M → ℝ
  smooth_f : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (U i)
  regular : ∀ i, ∀ x ∈ U i, f i x = 0 → mfderiv I 𝓘(ℝ, ℝ) (f i) x ≠ 0
  g : ι → ι → M → ℝ
  smooth_g : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (g i j) (U i ∩ U j)
  g_ne : ∀ i j, ∀ x ∈ U i ∩ U j, g i j x ≠ 0
  f_eq : ∀ i j, ∀ x ∈ U i ∩ U j, f i x = g i j x * f j x
  cocycle : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x

/-- The line bundles with transition functions g^m and g^n are isomorphic in the smooth category. -/
def SmoothDivisor.PowersIso {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
    (D : SmoothDivisor (M := M) I ι) (m n : ℤ) : Prop :=
  ∃ h : ι → M → ℝ, (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (D.U i)) ∧ (∀ i, ∀ x ∈ D.U i, h i x ≠ 0) ∧
    ∀ i j, ∀ x ∈ D.U i ∩ D.U j, h i x * D.g i j x ^ n = D.g i j x ^ m * h j x

/-- The powers m and n of the line bundle of the point 0 on the real projective line are isomorphic. -/
def RealPointPowersIso (m n : ℤ) : Prop :=
  ∃ h₀ h₁ : ℝ → ℝ, ContDiff ℝ ∞ h₀ ∧ ContDiff ℝ ∞ h₁ ∧ (∀ x, h₀ x ≠ 0) ∧ (∀ x, h₁ x ≠ 0) ∧
    ∀ x : ℝ, x ≠ 0 → h₀ x * x ^ n = x ^ m * h₁ x⁻¹

/-- The powers m and n of the line bundle of the point 0 on the complex projective line are isomorphic. -/
def ComplexPointPowersIso (m n : ℤ) : Prop :=
  ∃ h₀ h₁ : ℂ → ℂ, Differentiable ℂ h₀ ∧ Differentiable ℂ h₁ ∧ (∀ z, h₀ z ≠ 0) ∧ (∀ z, h₁ z ≠ 0) ∧
    ∀ z : ℂ, z ≠ 0 → h₀ z * z ^ n = z ^ m * h₁ z⁻¹

theorem main :
    (∀ (E H M ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (D : SmoothDivisor (M := M) I ι) (m n : ℤ),
      Even (m - n) → D.PowersIso m n) ∧
    (∀ m n : ℤ, RealPointPowersIso m n ↔ Even (m - n)) ∧
    (∀ m n : ℤ, ComplexPointPowersIso m n ↔ m = n) := by
  sorry

end OMA.S_mo_14755
