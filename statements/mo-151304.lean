import Mathlib

/-!
# Degree lower bound d^n for lex Groebner bases of binomial systems

Source: https://mathoverflow.net/questions/151304
Credit: @Kay0k1

In the variables x_0, ..., x_n take the n+1 polynomials x_0 and x_i - x_(i+1)^d. All have degree
at most max(1,d) and at most two terms. Every lexicographic Groebner basis of the ideal they
generate contains a polynomial of total degree at least d^n.
-/

namespace OMA.S_mo_151304

noncomputable def gens (K : Type) [Field K] (n d : ℕ) : Set (MvPolynomial (Fin (n + 1)) K) :=
  insert (MvPolynomial.X 0)
    (Set.range fun i : Fin n => MvPolynomial.X i.castSucc - MvPolynomial.X i.succ ^ d)

theorem main :
    ∀ (K : Type) [Field K] (n d : ℕ), 0 < d →
      ∀ G : Set (MvPolynomial (Fin (n + 1)) K),
        (∀ g ∈ G, g ∈ Ideal.span (gens K n d)) →
        (∀ p ∈ Ideal.span (gens K n d), p ≠ 0 →
          ∃ g ∈ G, g ≠ 0 ∧ MonomialOrder.lex.degree g ≤ MonomialOrder.lex.degree p) →
        ∃ g ∈ G, d ^ n ≤ g.totalDegree := by
  sorry

end OMA.S_mo_151304
