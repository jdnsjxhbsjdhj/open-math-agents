import Mathlib

/-!
# A torsor is trivialized by base change to itself

Source: https://mathoverflow.net/questions/394191
Credit: @Kay0k1

The question asks whether a smooth projective family with pairwise isomorphic fibres becomes a
locally trivial bundle after a finite etale base change. The standard mechanism for a positive
answer is that an isotrivial family is twisted by a torsor, and a torsor P over X under a finite
group G (a Galois cover, finite etale) becomes trivial after base change along P itself. Main
formalizes the set theoretic core of that mechanism: if G acts freely on P and the fibres of
pi : P -> X are exactly the G-orbits, then (g, p) |-> (p, g p) is a bijection from G x P onto the
fibre product P x_X P, it commutes with the projection to the new base P, and it intertwines left
multiplication on G with the action on the second factor. Scope: sets and group actions only. No
schemes, etale morphisms or Zariski topology are formalized, and the reduction of the structure
group of a general isotrivial family to a finite group (which can fail, for instance for
Brauer-Severi fibrations) is not addressed. The question itself is not decided. Partial fit.
-/

namespace OMA.S_mo_394191

/-- The comparison map from the trivial torsor G x P to the fibre product P x_X P. -/
def comparison (G P : Type) [Group G] [MulAction G P] (gp : G × P) : P × P :=
  (gp.2, gp.1 • gp.2)

theorem main : ∀ (G P X : Type) [Group G] [MulAction G P] (pr : P → X),
    (∀ (g : G) (p : P), g • p = p → g = 1) →
    (∀ p q : P, pr p = pr q ↔ ∃ g : G, g • p = q) →
    (Set.BijOn (comparison G P) Set.univ {x : P × P | pr x.1 = pr x.2} ∧
     (∀ (g : G) (p : P), (comparison G P (g, p)).1 = p) ∧
     (∀ (h g : G) (p : P), comparison G P (h * g, p) = (p, h • (comparison G P (g, p)).2))) := by
  sorry

end OMA.S_mo_394191
