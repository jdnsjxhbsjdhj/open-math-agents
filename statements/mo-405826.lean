import Mathlib

/-!
Near-ring spaces (MathOverflow 405826).
Scope: (1) a topological left near-ring (addition a topological group, not assumed commutative) with a
continuous multiplication and a right unit e joined to 0 by a path is contractible; associativity is not needed.
(2) Without a unit no restriction exists: b as the product of a and b is an associative left distributive
multiplication on every additive group. (3) Universal property of the tensor product given by the coproduct of
H copies of G. Caveat: strict point-set near-rings only, no homotopy coherent version.
-/

namespace OMA.S_mo_405826

theorem main :
    (∀ (G : Type) [AddGroup G] [TopologicalSpace G] (mul : G → G → G),
        Continuous (fun p : G × G => mul p.1 p.2) →
        (∀ a b c : G, mul a (b + c) = mul a b + mul a c) →
        ∀ e : G, (∀ a : G, mul a e = a) → Joined e 0 → ContractibleSpace G) ∧
    (∀ (G : Type) [AddGroup G],
        ∃ mul : G → G → G,
          (∀ a b c : G, mul a (b + c) = mul a b + mul a c) ∧
          (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) ∧
          (∀ a b : G, mul a b = b)) ∧
    (∀ (G H K : Type) [Group G] [Group K],
        Nonempty ((H → (G →* K)) ≃ (Monoid.CoprodI (fun _ : H => G) →* K))) := by
  sorry

end OMA.S_mo_405826
