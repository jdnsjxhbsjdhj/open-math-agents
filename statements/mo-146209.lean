import Mathlib

/-!
Space of embeddings of a ball (MathOverflow 146209).
Scope: the local contractibility argument in a chart. For a smooth injective immersion f of the open unit ball
of a normed space into a Banach space, H(t,x) = (f(tx) - f(0))/t, extended by the derivative at 0 for t = 0,
is a path of smooth injective immersions from f - f(0) to the linear map Df(0), jointly continuous together
with its x derivative (the formula Df(tx)). Caveat: continuity is pointwise in (t,x), the C-infinity topology on
the embedding space, manifolds and the frame bundle fibration are not formalised.
-/

namespace OMA.S_mo_146209

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] [CompleteSpace F] (f : E → F),
      ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 1) →
      Set.InjOn f (Metric.ball 0 1) →
      (∀ x ∈ Metric.ball (0 : E) 1, Function.Injective (fderiv ℝ f x)) →
      ∃ H : ℝ → E → F,
        (∀ x, H 1 x = f x - f 0) ∧
        (∀ x, H 0 x = fderiv ℝ f 0 x) ∧
        ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Set.Icc 0 1 ×ˢ Metric.ball 0 1) ∧
        ContinuousOn (fun p : ℝ × E => fderiv ℝ f (p.1 • p.2)) (Set.Icc 0 1 ×ˢ Metric.ball 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          H t 0 = 0 ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (H t) (Metric.ball 0 1) ∧
          Set.InjOn (H t) (Metric.ball 0 1) ∧
          ∀ x ∈ Metric.ball (0 : E) 1, HasFDerivAt (H t) (fderiv ℝ f (t • x)) x := by
  sorry

end OMA.S_mo_146209
