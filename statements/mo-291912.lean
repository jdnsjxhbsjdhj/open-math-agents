import Mathlib

/-!
Source: https://mathoverflow.net/questions/291912
Credit: @Kay0k1

Model of a stack with a tame moduli space and non-finite inertia: over an algebraically closed field the torus G_m x G_m acts on the punctured line through its first factor. The action is transitive, so the quotient stack has a single point over the field and matches the one-point moduli space, every invariant function is constant, and every stabilizer is infinite. Only this point-level model is proved; the good moduli space property itself (exactness of pushforward for the linearly reductive group G_m) is not formalized.
-/

namespace OMA.S_mo_291912

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k],
    (∀ x y : kˣ, ∃ g : kˣ × kˣ, g.1 * x = y) ∧
    (∀ x : kˣ, Set.Infinite {g : kˣ × kˣ | g.1 * x = x}) ∧
    (∀ f : kˣ → k, (∀ (g : kˣ × kˣ) (x : kˣ), f (g.1 * x) = f x) → ∀ x y : kˣ, f x = f y) := by
  sorry

end OMA.S_mo_291912
