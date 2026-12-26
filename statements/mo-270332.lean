import Mathlib

/- Split versus non-split supermanifolds with two odd coordinates.

Part 1 (smooth case): the obstruction to splitting is a Cech 1-cocycle of smooth sections of a smooth
vector bundle (the tangent bundle tensored with the second exterior power of the dual odd bundle).
On a finite dimensional Hausdorff sigma-compact smooth manifold every such cocycle is a coboundary.

Part 2 (holomorphic case): over the projective line with two odd coordinates, glued by
w = 1/z + theta1 theta2 / z^3 and eta_i = theta_i / z^2, no change of even coordinates
z + a(z) theta1 theta2 and w + b(w) eta1 eta2 with a, b entire restores w = 1/z.
The nilpotent product theta1 theta2 is modelled by the dual number epsilon. -/
namespace OMA.S_mo_270332

open scoped Manifold ContDiff Topology

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
      [SigmaCompactSpace M]
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (V : M → Type) [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
      [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
      (ι : Type) (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∀ s : ι → ι → (x : M) → V x,
        (∀ i j, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
          (fun x => Bundle.TotalSpace.mk' F x (s i j x)) (U i ∩ U j)) →
        (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → s i k x = s i j x + s j k x) →
        ∃ t : ι → (x : M) → V x,
          (∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
            (fun x => Bundle.TotalSpace.mk' F x (t i x)) (U i)) ∧
          ∀ i j x, x ∈ U i → x ∈ U j → s i j x = t j x - t i x) ∧
    (¬ ∃ a b : ℂ → ℂ, Differentiable ℂ a ∧ Differentiable ℂ b ∧
      ∀ z : ℂ, z ≠ 0 →
        (TrivSqZeroExt.inl z⁻¹ + TrivSqZeroExt.inr (z⁻¹ ^ 3 + b z⁻¹ * z⁻¹ ^ 4) : DualNumber ℂ) *
          (TrivSqZeroExt.inl z + TrivSqZeroExt.inr (a z)) = 1) := by
  sorry

end OMA.S_mo_270332
