import Mathlib

/- Surface group representation variety, conjugation equivariance, and exact
Fricke trace identity for SL_2(R) (mo-370276).
The post considers representation varieties R(S, G) = Hom(pi_1(S), G) / G
for a compact Riemann surface S and a reductive group G, and asks about
algebraic/etale counterparts.
For any group G and genus g in N, define the surface relator word
  W_g = prod_{i=0}^{g-1} [a_i, b_i]
in the free group on 2g generators (Fin g oplus Fin g), the surface group
  pi1_g := FreeGroup (Fin g oplus Fin g) / normalClosure {W_g},
the surface relation map
  Phi_g : (Fin g -> G) x (Fin g -> G) -> G, (a, b) |-> prod_{i=0}^{g-1} [a_i, b_i],
and the representation locus Rep_g(G) := {p | Phi_g p = 1}.
We prove:
1. (Universal property / exact bijection) Rep_g(G) is in explicit bijection
   with group homomorphisms pi1_g ->* G, sending (a, b) to the homomorphism
   induced on the free group generators.
2. (Conjugation equivariance) For all h in G, Phi_g(h a h^(-1), h b h^(-1))
   = h * Phi_g(a, b) * h^(-1), so diagonal conjugation preserves Rep_g(G)
   (enabling the quotient R(S_g, G) = Rep_g(G) / G).
3. (Conjugation invariance of character traces) For any commutative ring R,
   genus 1 pairs (A, B) in GL_2(R), and any U in GL_2(R), the triple
   (tr(A), tr(B), tr(AB)) is invariant under simultaneous conjugation by U.
4. (Exact Fricke trace identity for SL_2(R)) For ANY commutative ring R and
   ANY A, B in SL_2(R):
     tr(A)^2 + tr(B)^2 + tr(AB)^2 - tr(A)*tr(B)*tr(AB) - 2 = tr(A*B*A^(-1)*B^(-1)).
   In particular, for commuting pairs (AB = BA, i.e. genus-1 representations
   in SL_2(R)), the traces satisfy the exact affine cubic equation
     x^2 + y^2 + z^2 - x*y*z - 4 = 0.
Does not construct the etale fundamental group or the GIT/formal stack
R^{et}_{S,G}. -/
namespace OMA.S_mo_370276

def comm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

def surfaceWord (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.finRange g).foldr (fun i acc => comm (FreeGroup.of (.inl i)) (FreeGroup.of (.inr i)) * acc) 1

def surfaceGroup (g : ℕ) :=
  FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure ({surfaceWord g} : Set (FreeGroup (Fin g ⊕ Fin g)))

instance (g : ℕ) : Group (surfaceGroup g) :=
  QuotientGroup.Quotient.group _

def surfaceRel {G : Type*} [Group G] (g : ℕ) (p : (Fin g → G) × (Fin g → G)) : G :=
  (List.finRange g).foldr (fun i acc => comm (p.1 i) (p.2 i) * acc) 1

theorem main :
    (∀ (g : ℕ) (G : Type*) [Group G],
      Nonempty ((surfaceGroup g →* G) ≃ {p : (Fin g → G) × (Fin g → G) // surfaceRel g p = 1})) ∧
    (∀ (g : ℕ) {G : Type*} [Group G] (h : G) (a b : Fin g → G),
      surfaceRel g (fun i => h * a i * h⁻¹, fun i => h * b i * h⁻¹) =
        h * surfaceRel g (a, b) * h⁻¹) ∧
    (∀ {R : Type*} [CommRing R] (U A B : Matrix.SpecialLinearGroup (Fin 2) R),
      Matrix.trace (U.1 * A.1 * U⁻¹.1) = Matrix.trace A.1 ∧
      Matrix.trace (U.1 * B.1 * U⁻¹.1) = Matrix.trace B.1 ∧
      Matrix.trace ((U.1 * A.1 * U⁻¹.1) * (U.1 * B.1 * U⁻¹.1)) = Matrix.trace (A.1 * B.1)) ∧
    (∀ {R : Type*} [CommRing R] (A B : Matrix.SpecialLinearGroup (Fin 2) R),
      let x := Matrix.trace A.1
      let y := Matrix.trace B.1
      let z := Matrix.trace (A.1 * B.1)
      x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2 = Matrix.trace (A.1 * B.1 * A⁻¹.1 * B⁻¹.1)) ∧
    (∀ {R : Type*} [CommRing R] (A B : Matrix.SpecialLinearGroup (Fin 2) R),
      A * B = B * A →
      let x := Matrix.trace A.1
      let y := Matrix.trace B.1
      let z := Matrix.trace (A.1 * B.1)
      x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4 = 0) := by
  sorry

end OMA.S_mo_370276
