import Mathlib

/- Smoothing with the same incidence pattern, graph model. A continuous hypersurface given as the graph of f can be replaced by the graph of a smooth function, uniformly closer than epsilon, meeting exactly the same members of any finite family of compact faces. The surface is assumed to be a global graph and the faces are assumed compact. -/
namespace OMA.S_mo_223512

def graph {E : Type*} (f : E → ℝ) : Set (E × ℝ) := {p | p.2 = f p.1}

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ), Continuous f →
    ∀ (ι : Type) [Finite ι] (F : ι → Set (E × ℝ)), (∀ k, IsCompact (F k)) →
    ∀ ε : ℝ, 0 < ε → ∃ g : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ x, |g x - f x| < ε) ∧ ∀ k, (graph g ∩ F k).Nonempty ↔ (graph f ∩ F k).Nonempty := by
  sorry

end OMA.S_mo_223512
