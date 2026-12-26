import Mathlib

/-!
# Frobenius values of the Groessencharacter of y^2 = x^3 - x

Source: https://mathoverflow.net/questions/338880

The post asks why, for an elliptic curve E over L with CM by O_K and K not contained in L,
a prime P of L of good reduction that splits in L' = LK as P' P'' satisfies
psi(P') psi(P'') = #(O_L / P), where psi is the Groessencharacter of E over L'.
We treat the basic case L = Q, E : y^2 = x^3 - x, K = L' = Q(i). For a prime p = 1 mod 4
(split in Q(i)) main produces a, b with a^2 + b^2 = p and #E(F_p) = p + 1 - 2a, i.e. the
Frobenius trace is pi + conj(pi) for the Gaussian integer pi = a + b i of norm
pi conj(pi) = p: the two Frobenius eigenvalues are conjugate elements of Z[i] whose product
is the residue cardinality. For p = 3 mod 4 (inert) the trace vanishes, #E(F_p) = p + 1.
ptCount p counts affine solutions over Z/p; the point at infinity adds one.
-/

namespace OMA.S_mo_338880

/-- Number of affine points of y^2 = x^3 - x over Z/p. -/
noncomputable def ptCount (p : ℕ) : ℕ :=
  Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1}

theorem main : ∀ p : ℕ, p.Prime →
    (p % 4 = 1 → ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ (ptCount p : ℤ) + 1 = (p + 1) - 2 * a) ∧
    (p % 4 = 3 → ptCount p + 1 = p + 1) := by
  sorry

end OMA.S_mo_338880
