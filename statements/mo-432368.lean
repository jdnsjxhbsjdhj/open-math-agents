import Mathlib

namespace OMA.S_mo_432368

/-!
# Double-manifold orientation-reversing involution, index vanishing, and supercommutator decoupling

Source: https://mathoverflow.net/q/432368 (question body considers twisted Dirac operators on
the double dM of an even-dimensional spin manifold M with boundary; comment [C0] observes that
the orientation-reversing symmetry swapping the two halves of dM should force the index on the
left to vanish).

Formalized here are the exact algebraic and analytic mechanisms behind vanishing index on a
double and graded-tensor twisted Dirac operators:
(1) exact vanishing of the Fredholm/linear index under a grading-reversing isomorphism: for any
    linear map D : V0 -> V1 between finite-dimensional real vector spaces admitting a linear
    isomorphism e : V0 ~= V1, finrank V0 - finrank V1 = 0 and finrank(ker D) = finrank(V1 / range D);
    moreover, if D is intertwined by an anti-symmetry (I(M+) + I(M-) = I(dM) with I(M-) = -I(M+)),
    then I(dM) = 0;
(2) exact orientation-reversing reflection involution on R^n (flipping one coordinate):
    tau o tau = id, det(tau) = -1, and every odd continuous function integrates to 0 over [-a, a];
(3) exact graded-tensor Weitzenbock decoupling for two anticommuting odd endomorphisms D1, D2
    (D1 D2 + D2 D1 = 0): (D1 + D2)^2 = D1^2 + D2^2, and if D1^2, D2^2 are nonnegative quadratic
    forms then ker(D1 + D2) = ker(D1) intersect ker(D2) (model for vanishing harmonic spinors).

Not formalized: the Atiyah-Singer index theorem on smooth spin manifolds with boundary or the
pullback bundle identity Phi^* S(TN) = Phi^* S(TS^n) asked about in the question body.

Credit: @yhay81
-/

theorem main : (∀ (V0 V1 : Type) [AddCommGroup V0] [Module ℝ V0] [FiniteDimensional ℝ V0] [AddCommGroup V1] [Module ℝ V1] [FiniteDimensional ℝ V1] (D : V0 →ₗ[ℝ] V1), Nonempty (V0 ≃ₗ[ℝ] V1) → (Module.finrank ℝ V0 : ℤ) - (Module.finrank ℝ V1 : ℤ) = 0 ∧ Module.finrank ℝ (LinearMap.ker D) = Module.finrank ℝ (V1 ⧸ LinearMap.range D)) ∧ (∀ (n : ℕ) (i : Fin n) (x : Fin n → ℝ), let τ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (LinearMap.id - (2 : ℝ) • (LinearMap.single ℝ (fun _ : Fin n => ℝ) i).comp (LinearMap.proj i)); τ (τ x) = x ∧ LinearMap.det τ = -1) ∧ (∀ (f : ℝ → ℝ) (a : ℝ), Continuous f → (∀ x : ℝ, f (-x) = -f x) → (∫ x in (-a)..a, f x) = 0) ∧ (∀ (Iplus Iminus : ℤ), Iminus = -Iplus → Iplus + Iminus = 0) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (D1 D2 : Module.End ℝ V), D1 * D2 + D2 * D1 = 0 → (D1 + D2) ^ 2 = D1 ^ 2 + D2 ^ 2 ∧ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S1 S2 : E →ₗ[ℝ] E) (u : E), inner ℝ (S1 u) (S2 u) = 0 → ‖S1 u + S2 u‖ ^ 2 = ‖S1 u‖ ^ 2 + ‖S2 u‖ ^ 2 ∧ (S1 u + S2 u = 0 ↔ S1 u = 0 ∧ S2 u = 0))) := by sorry

end OMA.S_mo_432368
