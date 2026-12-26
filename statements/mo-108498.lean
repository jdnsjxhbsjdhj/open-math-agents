import Mathlib

/-!
# Cohomological criterion for G-equivariant maps (refutation of the smooth/topological claim)

Source: https://mathoverflow.net/q/108498
The claim lives in the question body (original form) and its refutation in the comments on the
question (noting that even for a nontrivial finite group G acting freely on M, G need not map
fibers of f to fibers). The original post asks whether a surjective map f : M -> N from a
4-manifold to a surface with connected fibers and a (multi)section, together with a free action
of a finite group G on M preserving (up to sign) the fiber and multisection classes in H^2(M, Z),
must make f G-equivariant (and preserve fibers).

Conventions and formalization notes:
- We formalize the refutation as an explicit counterexample (in fact real-analytic, hence smooth
  and continuous): there exist compact connected Hausdorff real-analytic manifolds M (dimension 4)
  and N (dimension 2) modelled on real finite-dimensional normed spaces EM, EN (with no boundary,
  via modelWithCornersSelf), a surjective real-analytic map f : M -> N with connected fibers, a
  real-analytic section s : N -> M (f ∘ s = id, hence in particular a 1-section / multisection),
  and a free real-analytic action of the finite group G = Multiplicative (ZMod 2) on M such that
  every element a ∈ G acts by a map homotopic to the identity on M, yet there exist a ∈ G and
  p, q ∈ M with f p = f q and f (a • p) ≠ f (a • q) (hence no G-action on N makes f
  G-equivariant).
- Preservation of the fiber and section classes in H^2(M, Z) is strengthened to the condition
  that every a ∈ G acts by a map homotopic to id_M, which forces a^* = id on H^2(M, Z) (and on
  every homotopy-invariant cohomology theory). The question later pivots to an edited question
  about Gross-Wilson Theorem 2.1 with (anti-)holomorphicity, which is not formalized here.
- Uses model spaces EM, EN in Type with Module.finrank ℝ EM = 4 and Module.finrank ℝ EN = 2.

Credit: @yhay81
-/

namespace OMA.S_mo_108498

open scoped Manifold ContDiff

theorem main : ∃ (M N EM EN : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N) (_ : CompactSpace M) (_ : CompactSpace N) (_ : ConnectedSpace M) (_ : ConnectedSpace N) (_ : T2Space M) (_ : T2Space N) (_ : NormedAddCommGroup EM) (_ : NormedAddCommGroup EN) (_ : NormedSpace ℝ EM) (_ : NormedSpace ℝ EN) (_ : FiniteDimensional ℝ EM) (_ : FiniteDimensional ℝ EN) (_ : ChartedSpace EM M) (_ : ChartedSpace EN N) (_ : IsManifold (modelWithCornersSelf ℝ EM) ω M) (_ : IsManifold (modelWithCornersSelf ℝ EN) ω N) (f : M → N) (s : N → M) (_ : MulAction (Multiplicative (ZMod 2)) M), Module.finrank ℝ EM = 4 ∧ Module.finrank ℝ EN = 2 ∧ ContMDiff (modelWithCornersSelf ℝ EM) (modelWithCornersSelf ℝ EN) ω f ∧ Function.Surjective f ∧ (∀ y : N, IsConnected (f ⁻¹' {y})) ∧ ContMDiff (modelWithCornersSelf ℝ EN) (modelWithCornersSelf ℝ EM) ω s ∧ (∀ y : N, f (s y) = y) ∧ (∀ a : Multiplicative (ZMod 2), a ≠ 1 → ∀ x : M, a • x ≠ x) ∧ (∀ a : Multiplicative (ZMod 2), ContMDiff (modelWithCornersSelf ℝ EM) (modelWithCornersSelf ℝ EM) ω (fun x : M => a • x)) ∧ (∀ a : Multiplicative (ZMod 2), ∃ g : C(M, M), (∀ x : M, g x = a • x) ∧ Nonempty (ContinuousMap.Homotopy (ContinuousMap.id M) g)) ∧ (∃ a : Multiplicative (ZMod 2), ∃ p q : M, f p = f q ∧ f (a • p) ≠ f (a • q)) ∧ (¬ ∃ (_ : MulAction (Multiplicative (ZMod 2)) N), ∀ (a : Multiplicative (ZMod 2)) (x : M), f (a • x) = a • f x) := by sorry

end OMA.S_mo_108498
