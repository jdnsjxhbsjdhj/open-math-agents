import Mathlib

namespace OMA.S_mo_240324


theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F), ContDiff ℝ 1 f → ∀ (Φ : E → (E →L[ℝ] F)), Continuous Φ →
    (∀ x, ∃ L : F →L[ℝ] E, ∀ v, L (Φ x v) = v) → ∀ ε : ℝ, 0 < ε →
    ∃ (g : E → F × E) (G : ℝ → E → (E →L[ℝ] F × E)),
      ContDiff ℝ 1 g ∧ Topology.IsEmbedding g ∧
      (∀ x, (g x).1 = f x) ∧ (∀ x, ‖g x - (f x, 0)‖ = ε * ‖x‖) ∧
      Continuous (fun p : ℝ × E => G p.1 p.2) ∧
      (∀ x, G 0 x = (Φ x).prod 0) ∧ (∀ x, G 1 x = fderiv ℝ g x) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, ∃ L : F × E →L[ℝ] E, ∀ v, L (G s x v) = v) := by
  sorry

end OMA.S_mo_240324
