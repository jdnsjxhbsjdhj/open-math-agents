import Mathlib

/- Computation for the split finite cover model of a geometric point. Every natural permutation family on finite standard sets is the identity, so the fiber automorphism group is trivial. The identification of covers of an algebraically closed perfectoid field with finite sets is external. -/
namespace OMA.S_mo_391304


theorem main : ∀ (σ : ∀ n : ℕ, Equiv.Perm (Fin n)),
    (∀ m n (f : Fin m → Fin n) (x : Fin m), σ n (f x) = f (σ m x)) →
    σ = fun n => Equiv.refl (Fin n) := by
  sorry

end OMA.S_mo_391304
