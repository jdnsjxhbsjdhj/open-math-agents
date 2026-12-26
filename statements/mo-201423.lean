/-
G-torsors over a base: action-projection isomorphism, trivialization, and quasi-affineness

Source: https://mathoverflow.net/questions/201423
The question cites M. Romagny's assertion that an algebraic-space G-torsor over
a scheme S is automatically a scheme when G is quasi-affine, and asks for
references, non-quasi-affine counterexamples (such as elliptic curves), and
general criteria.

We formalize the exact algebraic and geometric structure of G-torsors and the
quasi-affine vs proper/projective obstruction:
1. Canonical torsor shear bijection (G × P ≃ P ×_S P):
   For any group G and any G-torsor π : P -> S (surjective, G-invariant, and
   free transitive on fibers), the action-projection map
   (g, p) ↦ (g • p, p) is a canonical bijection between G × P and the fiber
   product {(p₁, p₂) ∈ P × P | π p₁ = π p₂}!
2. Section trivialization theorem:
   A G-torsor π : P -> S admits a G-equivariant bundle isomorphism
   P ≃ G × S over S if and only if π admits a section s : S -> P!
3. Quasi-affine vs projective obstruction (Q.2, elliptic curve vs G_m / A^1):
   Define separatesPoints for a ring R of global regular functions on X
   (∀ x ≠ y ∈ X, ∃ f ∈ R, f x ≠ f y):
   - Affine line A^1_k (with regular functions Polynomial k) separates ALL
     pairs of distinct points x ≠ y ∈ k!
   - Multiplicative group G_m = kˣ (with regular functions LaurentPolynomial k)
     separates ALL pairs of distinct points x ≠ y ∈ kˣ!
   - Conversely, on any space X with |X| >= 2 where every global regular
     function is constant (modeling ANY connected proper/projective variety
     such as an elliptic curve E over an algebraically closed field k, where
     H^0(E, O_E) = k!), the ring of global functions fails to separate points,
     hence X is NOT quasi-affine! (In particular, P^1(k) for |k| >= 2 admits
     no nonconstant global regular functions in any constant subalgebra k.)

Not formalized: Raynaud's non-schematic elliptic-curve torsor over a normal
surface or fpqc descent for quasi-affine morphisms (EGA IV / Stacks 0247).

Conventions: Explicit universes u, v, w; fiber products via subtypes;
regular functions on A^1 and G_m via Polynomial k and LaurentPolynomial k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_201423

universe u v w

/-- A G-torsor π : P → S with left G-action free and transitive on fibers. -/
structure GTorsor (G : Type u) [Group G] (S : Type v) (P : Type w)
    [MulAction G P] where
  proj : P → S
  proj_surj : Function.Surjective proj
  proj_smul : ∀ (g : G) (p : P), proj (g • p) = proj p
  fiber_trans : ∀ p₁ p₂ : P, proj p₁ = proj p₂ → ∃! g : G, g • p₁ = p₂

/-- Point-separation property of a family of functions X → k (necessary for quasi-affineness). -/
def SeparatesPoints {X : Type v} {k : Type u} (F : Set (X → k)) : Prop :=
  ∀ x y : X, x ≠ y → ∃ f ∈ F, f x ≠ f y

theorem main : (∀ (G : Type u) [Group G] (S : Type v) (P : Type w) [MulAction G P] (T : GTorsor G S P), ∃ Ψ : G × P ≃ {q : P × P // T.proj q.1 = T.proj q.2}, ∀ g p, (Ψ (g, p)).1 = (g • p, p)) ∧ (∀ (G : Type u) [Group G] (S : Type v) (P : Type w) [MulAction G P] (T : GTorsor G S P), (∃ e : G × S ≃ P, (∀ g s, T.proj (e (g, s)) = s) ∧ (∀ g h s, e (g * h, s) = g • e (h, s))) ↔ (∃ sec : S → P, ∀ s, T.proj (sec s) = s)) ∧ (∀ (k : Type u) [Field k], SeparatesPoints (Set.range fun p : Polynomial k => fun x : k => p.eval x)) ∧ (∀ (k : Type u) [Field k], SeparatesPoints (Set.range fun p : LaurentPolynomial k => fun x : kˣ => LaurentPolynomial.eval₂ (RingHom.id k) x p)) ∧ (∀ (X : Type v) (k : Type u) [Nontrivial X] (F : Set (X → k)), (∀ f ∈ F, ∃ c : k, f = fun _ => c) → ¬ SeparatesPoints F) := by sorry

end OMA.S_mo_201423
