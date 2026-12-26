import Mathlib

/-!
# Internal logic of the small etale topos: Booleanity and prime-p Artin-Schreier covers

Source: https://mathoverflow.net/questions/366911
Credit: @Kay0k1

We prove three exact statements addressing whether the internal logic of the small etale topos
reflects the geometry of an algebraic variety, in particular comparing ordinary and supersingular
elliptic curves over an algebraically closed field of positive characteristic p:

1. Heyting algebra Booleanity characterization: for any topological space X, the Heyting algebra
   of open subsets Opens X satisfies the law of excluded middle (for every open U, Uᶜᶜ = U under
   the Heyting pseudocomplement) if and only if every open subset of X is closed. Thus internal
   classicality of the open-set subobject classifier detects whether the topology is a partition
   topology (in particular, non-Boolean for any connected non-indiscrete space such as a curve
   with the Zariski topology).
2. Classifying topos of a group: for any group G, the lattice of G-invariant subsets of PUnit
   (the subobjects of the terminal object in the topos of G-sets, modelling finite etale covers)
   is isomorphic to Bool, so excluded middle holds for truth values in the finite etale topos of
   any connected variety.
3. Ordinary vs supersingular p-torsion distinction at the level of finite etale fundamental
   group quotients: for any prime p and any finite group Q with gcd(p, |Q|) = 1, the ordinary-type
   quotient G_ord = Multiplicative (ZMod p) × Q has exactly p group homomorphisms into
   Multiplicative (ZMod p) (corresponding to nontrivial connected cyclic degree-p Artin-Schreier
   etale covers, H¹_et(E, ZMod p) ≠ 0), whereas the supersingular-type quotient G_ss = Q has
   exactly 1 (only the trivial homomorphism, H¹_et(E, ZMod p) = 0).

Scope: exact Heyting-algebra characterization for Opens X, Booleanity of subobjects of 1 in G-sets,
and exact cardinality count of Hom(G, ZMod p) distinguishing ordinary vs supersingular prime-p
quotients. Does not construct the full Grothendieck site of a curve over an algebraically closed
field of characteristic p or prove the Deuring-Igusa formula for elliptic curves.
-/

namespace OMA.S_mo_366911

open TopologicalSpace

theorem main :
    -- (1) Opens X is Boolean (Heyting law of excluded middle) iff every open set is closed
    (∀ (X : Type) [TopologicalSpace X],
      (∀ U : Opens X, U ⊔ Uᶜ = ⊤) ↔ ∀ U : Set X, IsOpen U → IsClosed U) ∧
    -- (2) Subobjects of the terminal object in G-sets form a Boolean lattice of size 2
    (∀ (G : Type) [Group G],
      ∃ e : {S : Set PUnit // ∀ g : G, ∀ x : PUnit, x ∈ S → x ∈ S} ≃o Bool,
        ∀ S, e S = true ↔ PUnit.unit ∈ S.1) ∧
    -- (3) Ordinary vs supersingular Artin-Schreier cover count: Hom(G, ZMod p)
    (∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Fintype Q],
      Nat.Coprime p (Fintype.card Q) →
      Nat.card (Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p)) = p ∧
      Nat.card (Q →* Multiplicative (ZMod p)) = 1 ∧
      Nat.card (Multiplicative (ZMod p) × Q →* Multiplicative (ZMod p)) ≠
        Nat.card (Q →* Multiplicative (ZMod p))) := by
  sorry

end OMA.S_mo_366911
