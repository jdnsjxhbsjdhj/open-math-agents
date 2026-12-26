import Mathlib

/-!
Drinfeld centres and formal moduli problems (MathOverflow 469399), the check asked for in the case O = E_1.
Let A be an associative algebra over a commutative ring k. Its E_1-centre is the Hochschild cochain complex, whose H^0 is
the ordinary centre of A. The post guesses that the tangent complex of the deformation problem Def_A is the same complex.
Here the first-order part of Def_A is computed from the definition, for deformations over the dual numbers k[ε].

An element of A[ε] is a pair (a, a') = a + ε a', and a deformation of the product has the form
(a, a')(b, b') = (ab, ab' + a'b + m(a, b)) with m bilinear.
(1) This product is associative iff m is a Hochschild 2-cocycle.
(2) Every k[ε]-linear map which is the identity mod ε has the form a + ε a' ↦ a + ε (a' + D a) for a unique linear D, and
    it carries the product of m to the product of m' iff m - m' is the Hochschild coboundary of D. For m = m' = 0 this says
    that infinitesimal automorphisms are derivations.
(3) Conjugation by 1 + ε x is the automorphism given by the inner derivation [x, -], and it is trivial iff x is in the
    centre. So the centre H^0 is exactly what is lost in the map from A to the tangent complex: the fibre sequence is
    centre → A → tangent complex of Def_A.
(4) The two are therefore not equal in general. For A = k the centre is all of k, but every cocycle m is a coboundary and
    every derivation is 0, so there are no nontrivial first-order deformations or automorphisms.
Caveats: A is an ordinary algebra, not a dg or E_1-algebra, only degrees 0, 1, 2 of the complex and first-order
deformations appear, and nothing is proved for a general operad O or for the Lie bracket.
-/

namespace OMA.S_mo_469399

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

/-- The product on A[ε] = A × A with first-order term m. -/
def defMul (m : A →ₗ[k] A →ₗ[k] A) (x y : A × A) : A × A :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + m x.1 y.1)

/-- Multiplication by ε. -/
def eps (x : A × A) : A × A := (0, x.1)

/-- The map a + ε a' ↦ a + ε (a' + D a). -/
def shift (D : A →ₗ[k] A) (x : A × A) : A × A := (x.1, x.2 + D x.1)

/-- Hochschild 2-cocycles. -/
def IsCocycle (m : A →ₗ[k] A →ₗ[k] A) : Prop :=
  ∀ a b c : A, a * m b c - m (a * b) c + m a (b * c) - m a b * c = 0

/-- m - m' is the Hochschild coboundary of D. -/
def IsCobound (m m' : A →ₗ[k] A →ₗ[k] A) (D : A →ₗ[k] A) : Prop :=
  ∀ a b : A, m a b - m' a b = a * D b - D (a * b) + D a * b

theorem main :
    (∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A],
      (∀ m : A →ₗ[k] A →ₗ[k] A,
        (∀ x y z, defMul m (defMul m x y) z = defMul m x (defMul m y z)) ↔ IsCocycle m) ∧
      (∀ Φ : (A × A) →ₗ[k] (A × A), (∀ x, Φ (eps x) = eps (Φ x)) → (∀ x, (Φ x).1 = x.1) →
        ∃! D : A →ₗ[k] A, ∀ x, Φ x = shift D x) ∧
      (∀ (m m' : A →ₗ[k] A →ₗ[k] A) (D : A →ₗ[k] A),
        (∀ x y, shift D (defMul m x y) = defMul m' (shift D x) (shift D y)) ↔ IsCobound m m' D) ∧
      (∀ x : A, ∃ D : A →ₗ[k] A, (∀ a, D a = x * a - a * x) ∧
        IsCobound (0 : A →ₗ[k] A →ₗ[k] A) 0 D ∧
        (∀ y, defMul (0 : A →ₗ[k] A →ₗ[k] A) (defMul (0 : A →ₗ[k] A →ₗ[k] A) (1, x) y) (1, -x) = shift D y) ∧
        ((∀ y, shift D y = y) ↔ x ∈ Subalgebra.center k A))) ∧
    (∀ (k : Type) [CommRing k],
      Subalgebra.center k k = ⊤ ∧
      (∀ D : k →ₗ[k] k, IsCobound (0 : k →ₗ[k] k →ₗ[k] k) 0 D → D = 0) ∧
      ∀ m : k →ₗ[k] k →ₗ[k] k, IsCocycle m → ∃ D : k →ₗ[k] k, IsCobound m 0 D) := by
  sorry

end OMA.S_mo_469399
