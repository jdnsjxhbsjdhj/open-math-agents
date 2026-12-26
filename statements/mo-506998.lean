import Mathlib

/-
MathOverflow 506998: the Postnikov tower of S^3 with explicit obstruction classes up to degree 6, and
an explanation of secondary and tertiary obstructions and how to detect them.

(1) Homotopy groups.  Let F be the fibre of S^3 -> K(Z, 3).  The fibration K(Z, 2) -> F -> S^3 has
    E_4 term Z[x] tensor Lambda[u], |x| = 2, |u| = 3, with d(x^n) = n x^(n-1) u, that is d is the
    derivative of polynomials.  Its kernel is the constants, a x^n u is a boundary iff n + 1 divides a,
    and the cokernel in that degree is Z/(n+1).  So H^(2n+1)(F) = Z/n and H_(2n)(F) = Z/n: Hurewicz
    gives pi_4(S^3) = H_4(F) = Z/2, the first 3-torsion is H_6(F) = Z/3, and the 3-part of
    pi_6(S^3) = Z/12 comes from there.
(2) The first two k-invariants.  The first one is Sq^2 on the mod 2 class of K(Z, 3), and the next one
    restricts to Sq^2 on the fibre K(Z/2, 4).  On polynomials over F_2 (the cohomology of products of
    RP^infinity) the squares are given by the total square x -> x + x^2, and
    Sq^1 Sq^1 = 0, Sq^1 Sq^2 = Sq^3, Sq^2 Sq^2 = Sq^3 Sq^1.
    So Sq^2 Sq^2 y = 0 if Sq^1 y = 0: this relation makes the second k-invariant possible.
(3) A detected primary obstruction.  For y = Sq^1(x_0 x_1) = x_0^2 x_1 + x_0 x_1^2, the mod 2 reduction of
    an integral class of degree 3 on RP^infinity x RP^infinity, Sq^2 y = x_0^4 x_1 + x_0 x_1^4 is nonzero.
    So this class is not pulled back from the generator by any map to S^3.
(4) Secondary and tertiary obstructions.  F3, F4, F5 are the homotopy classes of maps of Y to the
    stages with top homotopy pi_3, pi_4, pi_5; A4 = H^4(Y; Z/2) and A5 = H^5(Y; Z/2) act transitively on the
    fibres of p4, p5; k4, k5, k6 are the obstructions, in H^5(Y; Z/2), H^6(Y; Z/2), H^7(Y; Z/12), which
    change by additive operations theta (= Sq^2) and psi under the actions.  Then:
    if k4 x = 0 the values of k5 on the lifts of x form one coset of the image of theta, and x lifts to F5
    iff k5 of any one lift lies in that image; the values of k6 on the lifts of a fixed f form one coset
    of the image of psi; and x lifts to F5 with k6 = 0 iff some lift a + f, with a in the kernel of
    theta, has a lift with k6 in the image of psi.  So the tertiary obstruction has to be tested over
    the whole kernel of theta.

Caveats: the spectral sequence, the k-invariants and the fact that the obstructions change by additive
operations for the classes in question are quoted.  The third k-invariant with values in Z/12 is not
computed, and (4) is the algebra of a three stage tower, not a construction of the spaces.
-/

namespace OMA.S_mo_506998

open Polynomial

/-- Total square on a polynomial ring over F_2: the ring map x_i to x_i + x_i^2 T. -/
noncomputable def total : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] (MvPolynomial ℕ (ZMod 2))[X] :=
  MvPolynomial.aeval fun i => C (MvPolynomial.X i) + C (MvPolynomial.X i ^ 2) * X

/-- The k-th Steenrod square: the coefficient of T^k in the total square. -/
noncomputable def Sq (k : ℕ) (p : MvPolynomial ℕ (ZMod 2)) : MvPolynomial ℕ (ZMod 2) :=
  (total p).coeff k

/-- The degree 3 class Sq^1 (x_0 x_1). -/
noncomputable def y : MvPolynomial ℕ (ZMod 2) := Sq 1 (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- p is the quotient by the action of A, and k decides whether x is in the image of p. -/
def Stage {A F F' B : Type} [AddCommGroup A] [AddAction A F] [AddCommGroup B] (p : F → F')
    (k : F' → B) : Prop :=
  (∀ x, (∃ f, p f = x) ↔ k x = 0) ∧ ∀ f g, p f = p g ↔ ∃ a : A, a +ᵥ f = g

theorem main :
    ((∀ f : ℤ[X], derivative f = 0 ↔ ∃ c, f = C c) ∧
      (∀ (a : ℤ) (n : ℕ), (∃ f : ℤ[X], derivative f = C a * X ^ n) ↔ ((n + 1 : ℕ) : ℤ) ∣ a) ∧
      (∀ n : ℕ, Nonempty ((ℤ ⧸ (AddSubgroup.comap (monomial n : ℤ →ₗ[ℤ] ℤ[X]).toAddMonoidHom
        (derivative : ℤ[X] →ₗ[ℤ] ℤ[X]).toAddMonoidHom.range)) ≃+ ZMod (n + 1)))) ∧
    ((∀ p, Sq 0 p = p ∧ Sq 1 (Sq 1 p) = 0 ∧ Sq 1 (Sq 2 p) = Sq 3 p ∧
        Sq 2 (Sq 2 p) = Sq 3 (Sq 1 p)) ∧
      (∀ p, Sq 1 p = 0 → Sq 2 (Sq 2 p) = 0)) ∧
    (y = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 ∧
      Sq 1 y = 0 ∧
      Sq 2 y = MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 4 ∧
      Sq 2 y ≠ 0 ∧ Sq 3 y = y ^ 2) ∧
    (∀ (A4 A5 F3 F4 F5 B5 B6 B7 : Type) [AddCommGroup A4] [AddCommGroup A5] [AddCommGroup B5]
      [AddCommGroup B6] [AddCommGroup B7] [AddAction A4 F4] [AddAction A5 F5]
      (p4 : F4 → F3) (p5 : F5 → F4) (k4 : F3 → B5) (k5 : F4 → B6) (k6 : F5 → B7)
      (theta : A4 →+ B6) (psi : A5 →+ B7),
      Stage (A := A4) p4 k4 → Stage (A := A5) p5 k5 →
      (∀ a f, k5 (a +ᵥ f) = theta a + k5 f) → (∀ a f, k6 (a +ᵥ f) = psi a + k6 f) →
      (∀ f, {b | ∃ g, p4 g = p4 f ∧ k5 g = b} = {b | b - k5 f ∈ theta.range} ∧
        ((∃ g, p4 (p5 g) = p4 f) ↔ k5 f ∈ theta.range)) ∧
      (∀ g, {b | ∃ g', p5 g' = p5 g ∧ k6 g' = b} = {b | b - k6 g ∈ psi.range}) ∧
      (∀ g, (∃ g', p4 (p5 g') = p4 (p5 g) ∧ k6 g' = 0) ↔
        ∃ a ∈ theta.ker, ∃ g', p5 g' = a +ᵥ p5 g ∧ k6 g' ∈ psi.range)) := by
  sorry

end OMA.S_mo_506998
