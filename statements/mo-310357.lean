import Mathlib

/-!
# Averaging: cohomology of invariants equals invariants of cohomology

Source: https://mathoverflow.net/questions/310357
Credit: @Kay0k1

Algebraic mechanism behind the equivariant de Rham theorem for orbifolds. Locally an
orbifold is a quotient by a finite group, and the comparison between forms on the quotient
and invariant forms upstairs rests on averaging over the group, which needs the group order
to be invertible in the coefficients. Main states, for a finite group G acting linearly on
a cochain complex (V, d) over a field in which |G| is nonzero, with d equivariant: (1) an
invariant coboundary is the coboundary of an invariant element, and (2) every cocycle whose
class is G-invariant is cohomologous to an invariant cocycle. Together these say that the
cohomology of the invariant subcomplex maps isomorphically onto the invariants of the
cohomology. Scope and caveat: pure homological algebra of the averaging argument; orbifolds,
the Cartan complex and the Borel construction are not formalized, so the theorem asked about
is not proved, only the step that makes finite isotropy harmless over the reals.
-/

namespace OMA.S_mo_310357

theorem main :
    ∀ (k G V : Type) [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
      [DistribMulAction G V] [SMulCommClass G k V] (d : V →ₗ[k] V),
      ((Fintype.card G : k) ≠ 0) → (∀ v, d (d v) = 0) → (∀ (g : G) v, d (g • v) = g • d v) →
      (∀ v, (∀ g : G, g • v = v) → (∃ u, d u = v) → ∃ u, (∀ g : G, g • u = u) ∧ d u = v) ∧
      (∀ v, d v = 0 → (∀ g : G, ∃ u, g • v - v = d u) →
        ∃ v', (∀ g : G, g • v' = v') ∧ d v' = 0 ∧ ∃ u, v - v' = d u) := by
  sorry

end OMA.S_mo_310357
