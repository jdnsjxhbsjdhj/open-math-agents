import Mathlib

namespace OMA.S_mo_257346

/-- Product of two self maps of X transported along a pairing bijection p from X times X to X. -/
def tensor {X : Type} (p : X × X ≃ X) (f g : X → X) : X → X :=
  fun x => p (f (p.symm x).1, g (p.symm x).2)

/- Isbell strictness obstruction in full generality. Every infinite set X admits a bijection p
   from X times X to X, and for every set X with two distinct elements and every such p the
   transported product of maps is not strictly associative: it already fails on the triple
   formed by the identity and two arbitrary constant maps. So a category of sets containing an
   object isomorphic to its own square cannot be made strictly monoidal for the cartesian product
   with that isomorphism as an identity. This does not identify the error in the 1969 paper. -/
theorem main : (∀ X : Type, Infinite X → Nonempty (X × X ≃ X)) ∧
    ∀ (X : Type) [Nontrivial X] (p : X × X ≃ X) (v w : X),
      tensor p (tensor p id (fun _ => v)) (fun _ => w) ≠
        tensor p id (tensor p (fun _ => v) (fun _ => w)) := by
  sorry

end OMA.S_mo_257346
