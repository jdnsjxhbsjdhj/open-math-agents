import Mathlib

/-!
# When every atlas of a quotient stack is a scheme, the coarse space is a scheme at all points with a complemented stabilizer

Source: https://mathoverflow.net/questions/186379

For a separated Deligne-Mumford quotient stack X = [P/G] the post asks: if every etale atlas U -> X is a scheme, is the
coarse moduli space of X a scheme? The converse implication holds. The author expects a negative answer, but has no example.

We treat G finite and P a separated quasi-compact scheme and prove a positive result, which restricts all possible
counterexamples of this form. The atlases used are the following: if K is a subgroup of G and V is a K-stable open subset of
P on which K acts freely, then V/K -> [P/G] is etale and V/K is an algebraic space. The hypothesis AtlasesAreSchemes says
that each such V/K is a scheme. (Only an affine K-invariant morphism from V to a scheme is asked for; the quotient morphism
to a scheme V/K is one.) The coarse space P/G is a scheme if and only if P is covered by G-stable affine open sets
(SGA 1, V.1), and this is the definition of CoarseIsScheme used here.

1. If the atlases are schemes and x is a point of P whose stabilizer has a complement in G, then x has a G-stable affine
   open neighbourhood, so P/G is a scheme near the image of x.
2. So the answer to the question is yes if the stabilizers of all closed points have complements in G.
3. In particular it is yes for all commutative G in which every subgroup has a complement, for example for all elementary
   abelian groups and all cyclic groups of squarefree order.

So a counterexample [P/G] with G finite needs a closed point whose stabilizer is not complemented; the smallest group for which
this can happen is cyclic of order 4 with a stabilizer of order 2.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace OMA.S_mo_186379

variable {P : Scheme.{u}} {G : Type} [Group G]

/-- The open set V is stable under the subgroup K. -/
def Stable (ρ : G →* Aut P) (K : Subgroup G) (V : P.Opens) : Prop := ∀ k ∈ K, (ρ k).hom ⁻¹ᵁ V = V

/-- The element g fixes a geometric point (or any scheme-valued point) of P with image x. -/
def FixesPointOver (ρ : G →* Aut P) (g : G) (x : P) : Prop :=
  ∃ (T : Scheme.{u}) (t : T ⟶ P), x ∈ Set.range t ∧ t ≫ (ρ g).hom = t

/-- K acts freely on V. -/
def FreeOn (ρ : G →* Aut P) (K : Subgroup G) (V : P.Opens) : Prop :=
  ∀ k ∈ K, k ≠ 1 → ∀ x ∈ V, ¬ FixesPointOver ρ k x

/-- There is an affine K-invariant morphism from V to a scheme; if the algebraic space V/K is a scheme, then the
quotient morphism is one. -/
def HasSchemeQuotient (ρ : G →* Aut P) (K : Subgroup G) (V : P.Opens) : Prop :=
  ∃ (Y : Scheme.{u}) (π : (V : Scheme.{u}) ⟶ Y), IsAffineHom π ∧
    ∀ k ∈ K, ∀ (T : Scheme.{u}) (s t : T ⟶ V), s ≫ V.ι ≫ (ρ k).hom = t ≫ V.ι → s ≫ π = t ≫ π

/-- The atlases V/K of [P/G] are schemes, for all subgroups K and all K-stable open V on which K acts freely. -/
def AtlasesAreSchemes (ρ : G →* Aut P) : Prop :=
  ∀ (K : Subgroup G) (V : P.Opens), Stable ρ K V → FreeOn ρ K V → HasSchemeQuotient ρ K V

/-- The point x has a G-stable affine open neighbourhood. -/
def GoodAt (ρ : G →* Aut P) (x : P) : Prop := ∃ U : P.Opens, x ∈ U ∧ IsAffineOpen U ∧ Stable ρ ⊤ U

/-- The coarse space P/G is a scheme: P is covered by G-stable affine open sets. -/
def CoarseIsScheme (ρ : G →* Aut P) : Prop := ∀ x : P, GoodAt ρ x

/-- The stabilizer of the point x has a complement in G. -/
def StabilizerComplemented (ρ : G →* Aut P) (x : P) : Prop :=
  ∃ S K : Subgroup G, (∀ g, g ∈ S ↔ (ρ g).hom x = x) ∧ S.IsComplement' K

theorem main :
    ∀ (P : Scheme.{u}) [P.IsSeparated] [CompactSpace P],
      (∀ (G : Type) [Group G] [Finite G] (ρ : G →* Aut P), AtlasesAreSchemes ρ →
        (∀ x : P, StabilizerComplemented ρ x → GoodAt ρ x) ∧
        ((∀ x : P, IsClosed {x} → StabilizerComplemented ρ x) → CoarseIsScheme ρ)) ∧
      (∀ (G : Type) [CommGroup G] [Finite G] [ComplementedLattice (Subgroup G)] (ρ : G →* Aut P),
        AtlasesAreSchemes ρ → CoarseIsScheme ρ) := by
  sorry

end OMA.S_mo_186379
