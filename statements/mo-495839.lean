import Mathlib

/-!
# No comparison theorem between the Zariski and the analytic topology for constant sheaves

Source: https://mathoverflow.net/questions/495839

The question lists comparison theorems (Artin, Berkovich, cdh to Berkovich) for the cohomology of
locally constant sheaves on schemes locally of finite type, without smoothness, and asks whether
there are similar comparisons between general schemes and an analytification, or between the
cohomologies for different topologies.

The statement gives the negative answer for the Zariski topology. For every irreducible scheme X
and every abelian group A the Zariski cohomology H^n(X, A) of the constant sheaf vanishes for all
n at least 1. The punctured affine line over the complex numbers, X = Spec C[T, T^-1], is
irreducible, and the space of non-zero complex numbers, which is its analytification, has a
non-zero first cohomology group with integral coefficients. So there is no bijection between the
two groups H^1 with integral coefficients.
-/

namespace OMA.S_mo_495839

open CategoryTheory TopologicalSpace

/-- The n-th cohomology of the topological space X with coefficients in the constant sheaf A, as an
Ext-group from the constant sheaf of integers in the category of abelian sheaves on X. -/
noncomputable def constantCohomology (X : TopCat.{0}) (A : Type) [AddCommGroup A] (n : ℕ) : Type :=
  Sheaf.H ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of A)) n

/-- The punctured affine line over the complex numbers, as a scheme. -/
noncomputable def puncturedLine : AlgebraicGeometry.Scheme.{0} :=
  AlgebraicGeometry.Spec (CommRingCat.of (LaurentPolynomial ℂ))

/-- The space of non-zero complex numbers with its usual topology. -/
noncomputable def puncturedPlane : TopCat.{0} := TopCat.of {z : ℂ // z ≠ 0}

theorem main :
    (∀ X : AlgebraicGeometry.Scheme.{0}, IrreducibleSpace X →
      ∀ (A : Type) [AddCommGroup A] (n : ℕ), 1 ≤ n →
        Subsingleton (constantCohomology X.toTopCat A n)) ∧
    IrreducibleSpace puncturedLine ∧
    Nontrivial (constantCohomology puncturedPlane ℤ 1) ∧
    IsEmpty (constantCohomology puncturedLine.toTopCat ℤ 1 ≃
      constantCohomology puncturedPlane ℤ 1) := by
  sorry

end OMA.S_mo_495839
