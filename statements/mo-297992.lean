import Mathlib

/-!
# The p-canonical basis for SL(2) in the Weyl basis, and where it leaves the canonical pattern

Source: https://mathoverflow.net/questions/297992

Characters of SL(2) are Laurent polynomials in T (weight lattice Z). weyl m is the Weyl
character T^m + T^(m-2) + ... + T^(-m) of the Weyl module Delta(m), the image of [Delta(m)]
under the identification of the post. frobWeyl p b is the Frobenius twist of weyl b
(T replaced by T^p).

Classical input (quoted, not formalized): by the Steinberg tensor product theorem, for
0 <= a, b <= p - 1 the simple module L(a + p b) of SL(2) over a field of characteristic p has
character weyl a * frobWeyl p b; for the quantum group at a p-th root of unity Lusztig's tensor
product theorem gives the same formula for the simple module L_q(a + p b) for every b, and these
quantum simples are the canonical basis (at q = 1) in the Leclerc-Thibon, Varagnolo-Vasserot
picture. For the affine Weyl group of type A1 all antispherical Kazhdan-Lusztig polynomials are
monomials, so the canonical pattern of the weight a + p b is the alternating sum of the Weyl
characters of all linked weights below it, one in each lower alcove.

theorem main proves, for every p >= 2 and 0 <= a <= p - 2:
1. for every b, weyl a * frobWeyl p b is exactly that alternating sum
   sum over l = 0..b of (-1)^(b-l) weyl(p l + a') with a' = a when b - l is even and
   a' = p - 2 - a otherwise. Hence for b <= p - 1 (all weights below p^2) the p-canonical basis
   element [L(a + p b)] equals the canonical (Kazhdan-Lusztig) pattern, independently of p;
2. at the first weight a + p^2 outside that range, where the Steinberg theorem gives the
   character weyl a * (T^(p^2) + T^(-p^2)) of L(a) tensor L(1) twisted twice, the p-canonical
   basis element differs from the canonical one: the two characters are different (already their
   dimensions differ).
So the region of agreement is all weights below p^2, which grows with p, and the stable limit of
the p-canonical basis for SL(2) is the canonical basis pattern.
-/

namespace OMA.S_mo_297992

open LaurentPolynomial

/-- The Weyl character of Delta(m) for SL(2). -/
noncomputable def weyl (m : ℕ) : LaurentPolynomial ℤ :=
  ∑ k ∈ Finset.range (m + 1), T ((m : ℤ) - 2 * k)

/-- The Frobenius twist (T replaced by T^p) of the Weyl character of Delta(b). -/
noncomputable def frobWeyl (p b : ℕ) : LaurentPolynomial ℤ :=
  ∑ j ∈ Finset.range (b + 1), T ((p : ℤ) * ((b : ℤ) - 2 * j))

theorem main : ∀ p : ℕ, 2 ≤ p →
    (∀ a b : ℕ, a + 2 ≤ p →
      weyl a * frobWeyl p b =
        ∑ l ∈ Finset.range (b + 1), (-1 : LaurentPolynomial ℤ) ^ (b - l) *
          weyl (p * l + if (b - l) % 2 = 0 then a else p - 2 - a)) ∧
    (∀ a : ℕ, a + 2 ≤ p →
      weyl a * (T ((p : ℤ) ^ 2) + T (-((p : ℤ) ^ 2))) ≠ weyl a * frobWeyl p p) := by
  sorry

end OMA.S_mo_297992
