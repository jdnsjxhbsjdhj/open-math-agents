import Mathlib

/-!
# The classes b_i at an odd prime, as p-fold brackets and as carries

Source: https://mathoverflow.net/questions/307879
Credit: @Kay0k1

The post asks for a geometric meaning of the odd primary Kervaire classes b_i, which are defined as the p-fold Massey products
-⟨h_i, ..., h_i⟩.  main treats the algebra behind the definition, in the smallest place where these classes are visible: the cobar
complex of the quotient F_p[x] of the dual Steenrod algebra, where x = ξ_1 is primitive.  This is the complex which computes the
cohomology of the additive group.  The class h_i is x^(p^i).

1. h_i is a cocycle.
2. The divided powers a_j = x^(j p^i) / j!, for 0 < j < p, form a defining system: a_1 = h_i and the reduced coproduct of a_j is the
   sum of a_l ⊗ a_(j-l).
3. The bracket ∑ a_l ⊗ a_(p-l) of this defining system is -b_i, where b_i is the sum of (1/p) (p choose l) x^(l p^i) ⊗ x^((p-l) p^i).
4. b_i is a cocycle and it is not a coboundary.
5. b_i is the reduction of an integral polynomial B with p B = (x + y)^p - x^p - y^p, for x and y replaced by their powers with exponent
   p^i.  So b_i is the class of the carry in the addition of Witt vectors of length 2.
6. For p = 2 the class b_i is h_i ⊗ h_i, the class of the Kervaire invariant problem.  For p odd the cocycle h_i ⊗ h_i is a coboundary.
   So at odd primes b_i, and not the square of h_i, is the class to look at.
-/

namespace OMA.S_mo_307879

open Finset

/-- The element f ⊗ g of the second term of the cobar complex. -/
noncomputable def tensor {p : ℕ} (f g : Polynomial (ZMod p)) : MvPolynomial (Fin 2) (ZMod p) :=
  Polynomial.aeval (MvPolynomial.X 0) f * Polynomial.aeval (MvPolynomial.X 1) g

/-- The reduced coproduct f(x + y) - f(x) - f(y), which is the first differential up to sign. -/
noncomputable def cop {p : ℕ} (f : Polynomial (ZMod p)) : MvPolynomial (Fin 2) (ZMod p) :=
  Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) f - Polynomial.aeval (MvPolynomial.X 0) f -
    Polynomial.aeval (MvPolynomial.X 1) f

/-- The second differential g(y, z) - g(x + y, z) + g(x, y + z) - g(x, y). -/
noncomputable def diff2 {p : ℕ} (g : MvPolynomial (Fin 2) (ZMod p)) : MvPolynomial (Fin 3) (ZMod p) :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2] g -
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 2] g +
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 2] g -
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] g

/-- The class h_i. -/
noncomputable def h (p i : ℕ) : Polynomial (ZMod p) := Polynomial.X ^ p ^ i

/-- The divided powers. -/
noncomputable def a (p i j : ℕ) : Polynomial (ZMod p) := Polynomial.C ((j.factorial : ZMod p)⁻¹) * Polynomial.X ^ (j * p ^ i)

/-- The integral polynomial B. -/
noncomputable def B (p i : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ l ∈ Ico 1 p, ((p.choose l / p : ℕ) : MvPolynomial (Fin 2) ℤ) *
    ((MvPolynomial.X 0 ^ p ^ i) ^ l * (MvPolynomial.X 1 ^ p ^ i) ^ (p - l))

/-- The class b_i. -/
noncomputable def b (p i : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  ∑ l ∈ Ico 1 p, ((p.choose l / p : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
    tensor (Polynomial.X ^ (l * p ^ i)) (Polynomial.X ^ ((p - l) * p ^ i))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (i : ℕ),
      cop (h p i) = 0 ∧
      a p i 1 = h p i ∧
      (∀ j, 0 < j → j < p → cop (a p i j) = ∑ l ∈ Ico 1 j, tensor (a p i l) (a p i (j - l))) ∧
      ∑ l ∈ Ico 1 p, tensor (a p i l) (a p i (p - l)) = -b p i ∧
      diff2 (b p i) = 0 ∧
      (¬ ∃ f : Polynomial (ZMod p), cop f = b p i) ∧
      (p : MvPolynomial (Fin 2) ℤ) * B p i = (MvPolynomial.X 0 ^ p ^ i + MvPolynomial.X 1 ^ p ^ i) ^ p -
        (MvPolynomial.X 0 ^ p ^ i) ^ p - (MvPolynomial.X 1 ^ p ^ i) ^ p ∧
      MvPolynomial.map (Int.castRingHom (ZMod p)) (B p i) = b p i ∧
      (p = 2 → b p i = tensor (h p i) (h p i)) ∧
      (p ≠ 2 → ∃ f : Polynomial (ZMod p), cop f = tensor (h p i) (h p i)) := by
  sorry

end OMA.S_mo_307879
