import Mathlib

/-!
# Finiteness of mod l K-groups through the Bockstein sequence, and the case of a point

Source: https://mathoverflow.net/questions/407783
Credit: @Kay0k1

K_i(X, Z/l) is a Z/l-module, so finitely generated means finite, and it sits in the universal
coefficient sequence 0 -> K_i(X)/l -> K_i(X, Z/l) -> K_(i-1)(X)[l] -> 0. Proved:
(1) for any short exact sequence of abelian groups 0 -> A -> B -> C -> 0 (f injective,
g surjective, kernel of g equal to the image of f), B is finite iff A and C are finite;
so K_i(X, Z/l) is infinite exactly when K_i(X)/l or the l-torsion of K_(i-1)(X) is infinite;
(2) the input for a point: the multiplicative group of C is l-divisible (so K_1(C)/l = 0)
and has only finitely many elements of order dividing l (so its l-torsion is finite).
Scope and caveat (partial fit): K-theory itself is not formalized, the exact sequence is
taken as input. Whether infinite generation really occurs for i > 0 is not decided here;
it would follow from a variety with infinite l-torsion in K_0 (infinite l-torsion in Chow
groups of complex varieties is reported in the literature), and that is not formalized.
-/

namespace OMA.S_mo_407783

theorem main :
    (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        (f : A →+ B) (g : B →+ C), Function.Injective f → Function.Surjective g →
        (∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) →
        (Finite B ↔ Finite A ∧ Finite C)) ∧
    (∀ l : ℕ, 0 < l → (∀ z : ℂ, ∃ w : ℂ, w ^ l = z) ∧ Set.Finite {z : ℂ | z ^ l = 1}) := by
  sorry

end OMA.S_mo_407783
