import Mathlib

/-!
Source: https://mathoverflow.net/questions/430398
Credit: @Kay0k1

Algebraic model. For abelian groups A, B and a symmetric normalized 2-cocycle c from B x B to A, the set of pairs of maps (X to A, X to B) is an abelian group under (a,b)(a',b') = (a + a' + c(b,b'), b + b') applied pointwise, and it is isomorphic to the product group when c is a coboundary. Example showing the set-level splitting need not be additive: A = B = Z/2 with c the product gives Z/4, which is not isomorphic to Z/2 x Z/2.

Caveats: this works with strict maps into discrete groups, not homotopy classes into B^jG and B^kG, and the passage from a spectrum k-invariant to a cocycle is not constructed. The converse (split implies coboundary) is not stated in general.
-/

namespace OMA.S_mo_430398

theorem main :
  (∀ (X A B : Type) [AddCommGroup A] [AddCommGroup B] (c : B → B → A),
    (∀ b b', c b b' = c b' b) → (∀ b, c 0 b = 0) →
    (∀ x y z, c x y + c (x + y) z = c y z + c x (y + z)) →
    ∃ G : AddCommGroup ((X → A) × (X → B)),
      (∀ p q, G.add p q = (fun x => p.1 x + q.1 x + c (p.2 x) (q.2 x), fun x => p.2 x + q.2 x)) ∧
      ((∃ s : B → A, ∀ b b', c b b' = s (b + b') - s b - s b') →
        ∃ e : (X → A) × (X → B) ≃ (X → A) × (X → B),
          ∀ p q, e (G.add p q) = e p + e q)) ∧
  (∃ e : ZMod 2 × ZMod 2 ≃ ZMod 4,
    ∀ p q : ZMod 2 × ZMod 2, e (p.1 + q.1 + p.2 * q.2, p.2 + q.2) = e p + e q) ∧
  IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  sorry

end OMA.S_mo_430398
