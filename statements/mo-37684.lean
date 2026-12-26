import Mathlib

namespace OMA.S_mo_37684

/- Evaluation of a simple linear representation of a small category at any object is zero or irreducible under all endomorphisms. The proof constructs the largest subrepresentation evaluating inside an invariant subspace. This covers the irreducibility mechanism on the Schur side only, without classifying functors or identifying canonical bases. -/
theorem main : ∀ (K : Type) [Field K] (C : Type) (H : C → C → Type)
    (V : C → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (F : ∀ {i j}, H i j → V i →ₗ[K] V j)
    (unit : ∀ i, ∃ e : H i i, ∀ v, F e v = v)
    (comp : ∀ {i j k} (f : H i j) (g : H j k), ∃ h : H i k, ∀ v, F h v = F g (F f v))
    (simple : ∀ W : ∀ i, Submodule K (V i),
      (∀ {i j} (f : H i j) v, v ∈ W i → F f v ∈ W j) →
      (∀ i, W i = ⊥) ∨ (∀ i, W i = ⊤))
    (x : C) (U : Submodule K (V x)),
    (∀ f : H x x, ∀ v ∈ U, F f v ∈ U) → U = ⊥ ∨ U = ⊤ := by sorry

end OMA.S_mo_37684
