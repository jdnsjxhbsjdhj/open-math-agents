import Mathlib

/-!
# Putman's method for proving connectivity of complexes of curves and arcs

Source: https://mathoverflow.net/questions/166016
Credit: @Kay0k1

The post asks for methods, beyond Hatcher flow, Morse theory, Teichmuller space and
surgery arguments, to prove connectivity of complexes on which a mapping class group acts.
A method due to A. Putman (A note on the connectivity of certain complexes associated to
surfaces) uses only a generating set of the acting group.  Let G act on a graph X (the
1-skeleton of the complex) by automorphisms, let S generate G and let v be a vertex.  Then X
is connected if and only if every G-orbit of vertices meets the path component of v and
s v lies in that component for every s in S.

Scope: connectivity (path connectedness of the 1-skeleton).  Contractibility and higher
connectivity are not addressed.
-/

namespace OMA.S_mo_166016

theorem main :
    ∀ (G V : Type) [Group G] [MulAction G V] (X : SimpleGraph V),
      (∀ (g : G) (u w : V), X.Adj u w → X.Adj (g • u) (g • w)) →
      ∀ S : Set G, Subgroup.closure S = ⊤ →
      ∀ v : V,
        (X.Connected ↔
          (∀ u : V, ∃ g : G, X.Reachable v (g • u)) ∧ (∀ s ∈ S, X.Reachable v (s • v))) := by
  sorry

end OMA.S_mo_166016
