import Mathlib

/-!
Source: https://mathoverflow.net/questions/250991
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Degree-zero part of the Serre/Hochschild-Serre spectral sequence with local coefficients: a section of the local system invariant under the fiber group N descends to an action of G/N (depends only on cosets) and the N-invariants are G-stable. Group-action model of pi_1 only, not the full spectral sequence.
-/

namespace OMA.S_mo_250991

theorem main : ∀ {G M : Type*} [Group G] [MulAction G M] (N : Subgroup G) [N.Normal]
    (x : M) (hx : ∀ n ∈ N, n • x = x),
    (∀ g h : G, g⁻¹ * h ∈ N → g • x = h • x) ∧
    (∀ g : G, ∀ n ∈ N, n • (g • x) = g • x) := by
  sorry

end OMA.S_mo_250991
