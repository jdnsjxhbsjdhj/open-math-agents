import Mathlib

/-!
# Vanishing of the K-theoretic index in every degree when the Dirac operator is invertible

Source: https://mathoverflow.net/questions/299383

The question is why positive scalar curvature kills the index of the twisted Dirac operator in
K_n of a C*-algebra for every n, and not only for even n, where the index is a formal difference of
kernels. The operator algebraic setting is this. A is the C*-algebra of adjointable operators on
the Hilbert module of L2 sections, J is the closed ideal of compact operators, and the degree n is
carried by n Clifford generators and a grading operator. The bounded transform F of the
Clifford linear Dirac operator is self adjoint, odd, anticommutes with the generators, and F F - 1
lies in J. Positive scalar curvature gives a spectral gap c for F F (Lichnerowicz).

main: under a gap, F is joined to a symmetry through invertible cycles of the same degree n, all of
them equal to F modulo J, and every operator commuting with F commutes with the whole path. So the
class of F is the class of a degenerate cycle, uniformly in n. In the ungraded picture of odd
degree the index is the class of the unitary - exp (i pi F) of 1 + J, and the same path joins this
unitary to 1 inside the unitaries of 1 + J.
-/

namespace OMA.S_mo_299383

/-- A grading operator and `n` odd Clifford generators, all self adjoint, pairwise anticommuting,
of square one. -/
def IsCliffordSystem {A : Type} [CStarAlgebra A] {n : ℕ} (γ : A) (e : Fin n → A) : Prop :=
  IsSelfAdjoint γ ∧ γ * γ = 1 ∧
    (∀ i, IsSelfAdjoint (e i) ∧ e i * e i = 1 ∧ γ * e i = -(e i * γ)) ∧
    ∀ i j, i ≠ j → e i * e j = -(e j * e i)

/-- A bounded Kasparov cycle of degree `n` for `J`: a self adjoint operator, odd for the grading,
anticommuting with the Clifford generators, whose square is one modulo `J`. -/
def IsCycle {A : Type} [CStarAlgebra A] (J : Ideal A) {n : ℕ} (γ : A) (e : Fin n → A) (F : A) :
    Prop :=
  IsSelfAdjoint F ∧ F * F - 1 ∈ J ∧ γ * F = -(F * γ) ∧ ∀ i, e i * F = -(F * e i)

/-- The unitary `- exp (i π F)` which represents the odd index of `F`. -/
noncomputable def oddIndexUnitary {A : Type} [CStarAlgebra A] (F : A) : A :=
  -NormedSpace.exp (Complex.I • (Real.pi • F))

theorem main :
    ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      (J : Ideal A) [J.IsTwoSided], IsClosed (J : Set A) →
    (∀ (n : ℕ) (γ : A) (e : Fin n → A), IsCliffordSystem γ e →
      ∀ F : A, IsCycle J γ e F → ∀ c : ℝ, 0 < c → algebraMap ℝ A c ≤ F * F →
        ∃ Φ : ℝ → A, Continuous Φ ∧ Φ 0 = F ∧ Φ 1 * Φ 1 = 1 ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, IsCycle J γ e (Φ t) ∧ IsUnit (Φ t) ∧ Φ t - F ∈ J) ∧
          ∀ a : A, Commute a F → ∀ t, Commute a (Φ t)) ∧
    (∀ F : A, IsSelfAdjoint F → F * F - 1 ∈ J → ∀ c : ℝ, 0 < c → algebraMap ℝ A c ≤ F * F →
        ∃ U : ℝ → A, Continuous U ∧ U 0 = oddIndexUnitary F ∧ U 1 = 1 ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, U t ∈ unitary A ∧ U t - 1 ∈ J) := by
  sorry

end OMA.S_mo_299383
