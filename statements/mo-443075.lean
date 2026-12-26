import Mathlib

namespace OMA.S_mo_443075

/- Given linear comparisons after scalar extension, the Galois action transports uniquely to the comparison spaces. Any map compatible with comparisons and equivariant on the étale side remains equivariant, including compatible cycle maps. This is algebraic transport only. Existence of rational realizations, comparison maps and continuity are outside the result. -/

theorem main : ∀ (K G V W E D : Type) [Field K] [Group G]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup E] [AddCommGroup D]
    [Module K V] [Module K W] [Module K E] [Module K D]
    (e : V ≃ₗ[K] E) (f : W ≃ₗ[K] D)
    (ρ : G →* Module.End K E) (σ : G →* Module.End K D)
    (a : V →ₗ[K] W) (b : E →ₗ[K] D),
    (∀ v, f (a v) = b (e v)) → (∀ g x, b (ρ g x) = σ g (b x)) →
    ∃! τ : G →* Module.End K V, (∀ g v, e (τ g v) = ρ g (e v)) ∧
      ∀ g v, a (τ g v) = f.symm (σ g (f (a v))) := by sorry

end OMA.S_mo_443075
