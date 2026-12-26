import Mathlib

/-!
# Derivations of a node are vector fields on the normalization vanishing at the branch points

Source: https://mathoverflow.net/questions/460757

The question asks for the canonical map from the tangent space of a boundary stratum,
Ext^1 of the twisted differentials of the normalization, to Ext^1 of the differentials of the
nodal curve. The canonical map exists because the tangent sheaf of a nodal curve is the push
forward of the tangent sheaf of the normalization twisted down by the preimages of the nodes.
main proves this local identity at a node over any field k. The local ring of the node is
modeled through its normalization as the algebra nodeRing k of pairs of polynomials (p, q)
with p(0) = q(0), the two branches glued at the origin. main states that every k-derivation
D of nodeRing k is given by a unique pair (a, b) with a(0) = b(0) = 0 as
D(p, q) = (a p', b q'), and that every such pair defines a derivation.
-/

namespace OMA.S_mo_460757

/-- The node, seen inside its normalization: pairs of polynomials agreeing at the origin. -/
noncomputable def nodeRing (k : Type) [Field k] : Subalgebra k (Polynomial k × Polynomial k) :=
  AlgHom.equalizer ((Polynomial.aeval (0 : k)).comp (AlgHom.fst k _ _))
    ((Polynomial.aeval (0 : k)).comp (AlgHom.snd k _ _))

theorem main : ∀ (k : Type) [Field k],
    (∀ D : Derivation k (nodeRing k) (nodeRing k),
      ∃! p : Polynomial k × Polynomial k, p.1.eval 0 = 0 ∧ p.2.eval 0 = 0 ∧
        ∀ z : nodeRing k, ((D z : nodeRing k) : Polynomial k × Polynomial k) =
          (p.1 * Polynomial.derivative (z : Polynomial k × Polynomial k).1,
            p.2 * Polynomial.derivative (z : Polynomial k × Polynomial k).2)) ∧
    (∀ a b : Polynomial k, a.eval 0 = 0 → b.eval 0 = 0 →
      ∃ D : Derivation k (nodeRing k) (nodeRing k), ∀ z : nodeRing k,
        ((D z : nodeRing k) : Polynomial k × Polynomial k) =
          (a * Polynomial.derivative (z : Polynomial k × Polynomial k).1,
            b * Polynomial.derivative (z : Polynomial k × Polynomial k).2)) := by
  sorry

end OMA.S_mo_460757
