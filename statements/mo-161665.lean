import Mathlib

/-!
Source: https://mathoverflow.net/questions/161665
Credit: @Kay0k1

Stabilizer-level mechanism behind the finite-cover criterion for global quotient stacks (a stack is a global quotient iff it carries a vector bundle with faithful stabilizer actions, and pushing such a bundle forward along a finite flat cover keeps faithfulness): if a subgroup H of G acts faithfully and additively on a nontrivial abelian group V, then G acts faithfully on the induced module of H-equivariant functions G to V by right translation. Group-level statement only; the normalization map is not flat and the stack question itself is not settled here.
-/

namespace OMA.S_mo_161665

theorem main :
  ∀ (G : Type) [Group G] (H : Subgroup G) (V : Type) [AddCommGroup V] [DistribMulAction H V]
    [FaithfulSMul H V] [Nontrivial V] (g : G),
    (∀ f : G → V, (∀ (h : H) (x : G), f ((h : G) * x) = h • f x) → ∀ x : G, f (x * g) = f x) →
    g = 1 := by
  sorry

end OMA.S_mo_161665
