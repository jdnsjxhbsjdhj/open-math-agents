/-
Punctual Hilbert scheme of points: A^2 partition bijection vs A^3 tangent obstruction

Source: https://mathoverflow.net/questions/112308
The question asks whether Gottsche's cell decomposition of the punctual Hilbert
scheme of points on A^2 generalizes to A^n for arbitrary n. A comment notes
that Hilbert schemes of points in A^n (n >= 3) are in general neither smooth
nor irreducible.

We formalize BOTH sides of this exact dichotomy:
1. Surface case (A^2): for every n : Nat, the set of finite downward-closed
   subsets S of Nat x Nat of cardinality n (indexing monomial ideals of
   colength n in k[x, y], i.e. the torus-fixed points / Bialynicki-Birula
   cell centers of Hilb^n(A^2)) is in exact bijection with Nat.Partition n.
2. Threefold non-smoothness obstruction (A^3, n = 4):
   Let R = Q[x, y, z] = MvPolynomial (Fin 3) Q, m = Ideal.span {X 0, X 1, X 2},
   and m^2 = m * m (a punctual ideal of colength 4 supported at the origin).
   We prove:
   - Module.finrank Q (R / m^2) = 4 (so colength is 4, smooth dimension 3*4 = 12);
   - the Zariski tangent space Hom_R(m^2, R / m^2) of Hilb^4(A^3) at [m^2] is
     Q-linearly isomorphic to (Fin 6 -> Fin 3 -> Q), hence has exact dimension
     Module.finrank Q (m^2 ->ₗ[R] (R / m^2)) = 18 > 12 = 3 * Module.finrank Q (R / m^2),
     proving [m^2] is a singular point of Hilb^4(A^3).

Not formalized: the Bialynicki-Birula affine cell isomorphism on Hilb^n(A^2)
and Iarrobino's non-irreducibility theorem for large n in A^3.

Conventions: Polynomial ring MvPolynomial (Fin 3) Q; R-module homomorphisms
m^2 ->ₗ[R] (R ⧸ m^2) carry their natural Q-vector-space structure via
IsScalarTower Q R (R ⧸ m^2).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_112308

/-- Downward-closed finite subsets of Nat x Nat of size n (colength-n monomial ideals in k[x,y]). -/
def YoungDiag (n : ℕ) : Type :=
  { S : Finset (ℕ × ℕ) //
      S.card = n ∧ ∀ a b a' b' : ℕ, (a, b) ∈ S → a' ≤ a → b' ≤ b → (a', b') ∈ S }

/-- Polynomial ring Q[x, y, z]. -/
abbrev Poly3 : Type := MvPolynomial (Fin 3) ℚ

/-- Maximal ideal m = (x, y, z) of the origin in Q[x, y, z]. -/
noncomputable def maxIdeal3 : Ideal Poly3 :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2}

/-- The colength-4 punctual ideal m^2 = (x, y, z)^2 in Q[x, y, z]. -/
noncomputable def mSq3 : Ideal Poly3 := maxIdeal3 ^ 2

theorem main : (∀ n : ℕ, Nonempty (YoungDiag n ≃ Nat.Partition n)) ∧ (Module.finrank ℚ (Poly3 ⧸ mSq3) = 4 ∧ Nonempty ((mSq3 →ₗ[Poly3] (Poly3 ⧸ mSq3)) ≃ₗ[ℚ] (Fin 6 → Fin 3 → ℚ)) ∧ Module.finrank ℚ (mSq3 →ₗ[Poly3] (Poly3 ⧸ mSq3)) = 18 ∧ 3 * Module.finrank ℚ (Poly3 ⧸ mSq3) < Module.finrank ℚ (mSq3 →ₗ[Poly3] (Poly3 ⧸ mSq3))) := by sorry

end OMA.S_mo_112308
