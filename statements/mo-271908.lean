import Mathlib

/-!
# An analytic form of the unipotent reduction condition

Source: https://mathoverflow.net/questions/271908

Kawamata's unipotent reduction condition for a fibre space asks that the discriminant D is a normal crossing divisor and
that the local monodromies of the local system R^d pi_* C around D are unipotent. The post asks for an analytic
characterisation. We give one in terms of the growth of flat sections.

Near a point of D which lies on r branches, the base minus D is (punctured disc)^r, with coordinates t_1,...,t_r. A local
system of rank n on it is the same as r commuting invertible matrices T_1,...,T_r. In the logarithmic
coordinates z_i = log t_i / (2 pi i) a frame of multivalued flat sections is a matrix function P(z) with P(0) = 1 and
P(z + e_i) = T_i P(z). For the cohomology of a family the T_i preserve the integral lattice. We prove:

1. all T_i are unipotent if and only if the local system has such a frame P(z) which is polynomial in the logarithms z_i
   (and then P(z) is invertible for each z). This is the unipotent reduction condition at the given point of D;
2. if the T_i have integral entries, then all T_i have moderate growth, that is, the entries of T_i^k are bounded by a
   power of k, if and only if there is one m > 0 such that all T_i^m are unipotent;
3. equivalently, there is one m > 0 such that after the base change t_i = s_i^m of Kawamata's covering, which replaces T_i
   by T_i^m, the local system has a flat frame which is polynomial in the logarithms.

Part 2 contains Kronecker's theorem on algebraic integers. The statement concerns local systems with their lattice; the
monodromy theorem and metrics on the direct image, such as the Hodge or Weil-Petersson metric, are not used.
-/

namespace OMA.S_mo_271908

open MvPolynomial

/-- A square matrix M is unipotent when M - 1 is nilpotent. -/
def IsUnipotent {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop := IsNilpotent (M - 1)

/-- The value at z of a matrix whose entries are polynomials in z_1,...,z_r. -/
noncomputable def valueAt {r n : ℕ} (P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ)) (z : Fin r → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := P.map (eval z)

/-- P is a multivalued flat frame, polynomial in the logarithms z_i, of the local system with monodromies T_i. -/
def IsPolynomialFlatFrame {r n : ℕ} (T : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ)) : Prop :=
  valueAt P 0 = 1 ∧ (∀ z, IsUnit (valueAt P z)) ∧
    ∀ (i : Fin r) (z : Fin r → ℂ), valueAt P (z + Pi.single i 1) = T i * valueAt P z

/-- The entries of the powers of T are bounded by a power of the exponent. -/
def ModerateGrowth {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ C d : ℕ, ∀ (k : ℕ) (a b : Fin n), |(T ^ k) a b| ≤ (C : ℤ) * ((k : ℤ) + 1) ^ d

theorem main :
    (∀ (r n : ℕ) (T : Fin r → Matrix (Fin n) (Fin n) ℂ), (∀ i j, Commute (T i) (T j)) →
      ((∀ i, IsUnipotent (T i)) ↔ ∃ P, IsPolynomialFlatFrame T P)) ∧
    (∀ (r n : ℕ) (T : Fin r → Matrix (Fin n) (Fin n) ℤ), (∀ i j, Commute (T i) (T j)) → (∀ i, IsUnit (T i)) →
      ((∀ i, ModerateGrowth (T i)) ↔ ∃ m : ℕ, 0 < m ∧ ∀ i, IsUnipotent (T i ^ m)) ∧
      ((∀ i, ModerateGrowth (T i)) ↔ ∃ m : ℕ, 0 < m ∧
        ∃ P, IsPolynomialFlatFrame (fun i => (T i).map (Int.castRingHom ℂ) ^ m) P)) := by
  sorry

end OMA.S_mo_271908
