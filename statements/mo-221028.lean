import Mathlib

/-!
# Failure of surjectivity of H^*(B) -> H^*(B_u) for a special unipotent class

Source: https://mathoverflow.net/questions/221028

For a unipotent u (or a nilpotent e) of a simple group G the inclusion of the Springer fibre B_u into the flag variety B induces
H^*(B) -> H^*(B_u). Hotta and Springer show it is surjective for GL_n; the question asks for examples where surjectivity
fails, in particular for special unipotent classes.

The example here is the subregular class of Sp_4, of Jordan type (2, 2). The subregular class is always special, and the only
non-special class of Sp_4 is the minimal one, of type (2, 1, 1).

G = Sp_4(C) for the form om on C^4 with om(u1, v2) = om(u2, v1) = 1 (basis u1, u2, v1, v2), all other products of basis vectors
being 0 up to antisymmetry; e(v1) = u1, e(v2) = u2, e(u1) = e(u2) = 0. A point of the flag variety B is a line L inside a Lagrangian plane P. A
subspace is represented by the matrix of the orthogonal projection onto it, for the standard Hermitian form; so if (a, b) is
an orthonormal basis of P with a spanning L, the flag is the pair (a a^*, a a^* + b b^*). This embeds B with its classical topology
as a compact set of pairs of matrices. The Springer fibre B_e is the set of the flags with e L in L and e P in P.

Theorem. Let F be any contravariant homotopy invariant functor from topological spaces to abelian groups for which the
reduced group of the projective line P^1(C) is not zero, that is, F(point) -> F(P^1) is not surjective. Then
F(B) -> F(B_e) is not surjective. This applies to F = H^2( - ; A) for every nonzero coefficient group A (singular cohomology), since
P^1(C) is a 2-sphere.

Reason: B_e is a chain of three projective lines, and the two outer ones are exchanged by the component group of the centralizer
of e. They become homotopic in B, as G is connected, but there is a map B_e -> P^1 which is an isomorphism on one of them and constant
on the other one.
-/

open Matrix CategoryTheory

namespace OMA.S_mo_221028

/-- The nilpotent element e: v1 -> u1, v2 -> u2, in the basis u1, u2, v1, v2. -/
def e : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The Gram matrix of the symplectic form. -/
def om : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- For a unit vector a, the orthogonal projection a a^* onto the line spanned by a. -/
noncomputable def proj {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := vecMulVec a (star a)

/-- The complex projective line, as the space of orthogonal projections onto the lines of C^2. -/
def P1 : Set (Matrix (Fin 2) (Fin 2) ℂ) := {r | ∃ c : Fin 2 → ℂ, c ⬝ᵥ star c = 1 ∧ r = proj c}

/-- The flag variety of Sp_4: the pairs (L, P) with L a line in the Lagrangian plane P. -/
def FlagVar : Set (Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) :=
  {x | ∃ a b : Fin 4 → ℂ, a ⬝ᵥ star a = 1 ∧ b ⬝ᵥ star b = 1 ∧ a ⬝ᵥ star b = 0 ∧ a ⬝ᵥ om *ᵥ b = 0 ∧
    x = (proj a, proj a + proj b)}

/-- The Springer fibre of e: the flags with e L in L and e P in P. -/
def Springer : Set (Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) :=
  {x | x ∈ FlagVar ∧ x.1 * (e * x.1) = e * x.1 ∧ x.2 * (e * x.2) = e * x.2}

/-- The inclusion of the Springer fibre in the flag variety. -/
noncomputable def incl : TopCat.of Springer ⟶ TopCat.of FlagVar :=
  TopCat.ofHom ⟨fun x => ⟨x.1, x.2.1⟩, by fun_prop⟩

theorem main :
    -- e is a nilpotent element of the Lie algebra sp_4, of Jordan type (2, 2)
    (eᵀ * om + om * e = 0 ∧ e * e = 0 ∧ e.rank = 2) ∧
    -- the restriction map is not surjective
    ∀ F : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0},
      (∀ (S T : TopCat.{0}) (f g : S ⟶ T), ContinuousMap.Homotopic f.hom g.hom → F.map f.op = F.map g.op) →
      ¬ Function.Surjective (F.map (TopCat.ofHom (ContinuousMap.const P1 PUnit.unit) :
          TopCat.of P1 ⟶ TopCat.of PUnit.{1}).op) →
      ¬ Function.Surjective (F.map incl.op) := by
  sorry

end OMA.S_mo_221028
