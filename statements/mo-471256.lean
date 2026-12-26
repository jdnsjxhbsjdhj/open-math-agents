import Mathlib

/-!
# Wick renormalization as an isomorphism of complexes

Source: https://mathoverflow.net/questions/471256
Credit: @Kay0k1

The post asks for a view of the renormalization procedure through homology, with the Wick renormalization of phi^4 as the
model case.  This file gives such a view for Gaussian fields with finitely many modes, that is with an ultraviolet cutoff.

* The field has the modes X i and the propagator (covariance) G, a symmetric matrix.  Observables are polynomials.
* bv G is the differential of the (Batalin-Vilkovisky or twisted de Rham) complex in the lowest degree.  It sends a vector
  field V to minus its divergence for the Gaussian measure: the sum over i of X i * V i - sum_j G i j * d/dX_j (V i).
  The relation 'p is in the image of bv G' is the relation of Schwinger and Dyson: p is zero in homology.
* For G = 0 this is the Koszul differential of the classical (not quantized) theory.
* heat s G is exp(s Laplace_G), where Laplace_G is the sum of G i j d^2/dX_i dX_j.  The Wick renormalization :p: is
  heat (-1/2) G p.

main says:
1. Wick renormalization is an invertible linear map which carries the classical differential to the quantum one;
2. the homology in degree 0 is one-dimensional: p is homologous to exactly one number, the constant term of heat (1/2) G p;
3. this number is the expectation of p for the Gaussian measure with covariance G;
4. the class of :p: is the constant term of p.  For a linear field q with variance s, :q^4: = q^4 - 6 s q^2 + 3 s^2 has the
   class 0, and q^4 has the class 3 s^2.  So the counterterms remove exactly the class which diverges with the cutoff;
5. a change of the propagator (of the scale) acts by the semigroup law.
-/

namespace OMA.S_mo_471256

open MvPolynomial MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι]

/-- The differential of the quantum complex from vector fields to observables. -/
noncomputable def bv (G : Matrix ι ι ℝ) (V : ι → MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i, (X i * V i - ∑ j, G i j • pderiv j (V i))

/-- The Laplace operator of the propagator G. -/
noncomputable def laplace (G : Matrix ι ι ℝ) : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  ∑ i, ∑ j, G i j • ((pderiv i).toLinearMap ∘ₗ (pderiv j).toLinearMap)

/-- The exponential series exp(s Laplace_G) applied to p.  Only finitely many terms are nonzero. -/
noncomputable def heat (s : ℝ) (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ᶠ n : ℕ, (s ^ n / n.factorial) • (laplace G ^ n) p

/-- Wick renormalization (normal ordering) for the propagator G. -/
noncomputable def wick (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ := heat (-1 / 2) G p

/-- The constant term of heat (1/2) G p. -/
noncomputable def classOf (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) : ℝ := constantCoeff (heat (1 / 2) G p)

theorem main : ∀ (ι : Type) [Fintype ι] (G : Matrix ι ι ℝ), G.IsSymm →
    (∃ W : MvPolynomial ι ℝ ≃ₗ[ℝ] MvPolynomial ι ℝ,
      (∀ p, W p = wick G p) ∧ (∀ p, W.symm p = heat (1 / 2) G p) ∧
      ∀ V : ι → MvPolynomial ι ℝ, wick G (∑ i, X i * V i) = bv G fun i => wick G (V i)) ∧
    (∀ (p : MvPolynomial ι ℝ) (c : ℝ), (∃ V, p = C c + bv G V) ↔ c = classOf G p) ∧
    (∀ (κ : Type) [Fintype κ] (A : Matrix ι κ ℝ), G = A * A.transpose → ∀ p : MvPolynomial ι ℝ,
      ∫ ξ : κ → ℝ, eval (A.mulVec ξ) p ∂(Measure.pi fun _ => gaussianReal 0 1) = classOf G p) ∧
    ((∀ p, classOf G (wick G p) = constantCoeff p) ∧
      ∀ (a : ι → ℝ) (q : MvPolynomial ι ℝ) (s : ℝ), q = ∑ i, a i • X i → s = ∑ i, ∑ j, a i * G i j * a j →
        wick G (q ^ 4) = q ^ 4 - (6 * s) • q ^ 2 + C (3 * s ^ 2) ∧
        classOf G (wick G (q ^ 4)) = 0 ∧ classOf G (q ^ 4) = 3 * s ^ 2) ∧
    (∀ G' : Matrix ι ι ℝ, G'.IsSymm → ∀ p, wick (G + G') p = wick G (wick G' p)) := by
  sorry

end OMA.S_mo_471256
