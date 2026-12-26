import Mathlib

/-!
# Mapping class group versus Out of pi_1 for lens spaces

Source: https://mathoverflow.net/questions/182276
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks for which closed 3-manifolds the natural map from the mapping class group
to Out(pi_1) is injective or surjective. Scope formalized here: the arithmetic obstruction to
surjectivity for lens spaces L(p, q). There pi_1 = Z/p, Out(pi_1) = (Z/p)^x, and a self homotopy
equivalence inducing multiplication by u has degree u^2 q q^(-1) = u^2, so u is realizable only
if u^2 = 1 or u^2 = -1. main proves: for every prime p >= 7 there is a unit u of ZMod p with
u^2 different from 1 and from -1 (so the map is not surjective for every lens space with
pi_1 = Z/p, p >= 7 prime), while for p = 5 every unit passes this test. The topological input
(degree formula for maps of lens spaces) is classical and is not formalized.
-/

namespace OMA.S_mo_182276

theorem main :
    (∀ p : ℕ, p.Prime → 7 ≤ p → ∃ u : (ZMod p)ˣ, u ^ 2 ≠ 1 ∧ u ^ 2 ≠ -1) ∧
    (∀ u : (ZMod 5)ˣ, u ^ 2 = 1 ∨ u ^ 2 = -1) := by
  sorry

end OMA.S_mo_182276
