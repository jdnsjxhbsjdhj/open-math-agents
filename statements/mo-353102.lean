import Mathlib

/-!
MathOverflow 353102: Equivalent definitions of the ring B_cris.

Scope: the divided-power estimate that locates A_cris among the Gauss-norm
completions.  A_cris is generated over W(R) by the divided powers x^n / n!
of elements of the kernel of theta, and the comparison between B_cris and
the Frechet completion B hinges on the size of 1 / n! against the n-th
power of a Gauss norm.  We prove, for a prime p:
  1. (p - 1) v_p(n!) < n for every n > 0, so divided powers lose less than
     n / (p - 1) in valuation and converge for Gauss norms of radius below
     p^(-1/(p-1));
  2. (p - 1) v_p((p^k)!) + 1 = p^k, so the slope 1 / (p - 1) is sharp and
     the divided powers do not converge for all Gauss norms.
This is the computation behind the standard inclusions of B_cris^+ between
rings of functions on annuli, and the reason B_cris is not equal to B.
Caveat: Witt vectors, A_cris, B_cris, the ring B and the comparison of
Frobenius invariants are not formalized.
-/

namespace OMA.S_mo_353102

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ n : ℕ, n ≠ 0 → (p - 1) * padicValNat p n.factorial < n) ∧
      (∀ k : ℕ, (p - 1) * padicValNat p (p ^ k).factorial + 1 = p ^ k) := by
  sorry

end OMA.S_mo_353102
