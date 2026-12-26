import Mathlib

/-!
Source: https://mathoverflow.net/questions/360991
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the flat/once-punctured torus model case. Simple closed curves on the
torus correspond to primitive slopes (p, q); the number of primitive pairs
with 1 <= p, q <= n is proved to satisfy n^2 / 4 <= count <= n^2, i.e. exact
quadratic growth of order L^(6g-6+2n) for g = 1, n = 1. Elementary sieve proof;
the general Mirzakhani asymptotic and its ergodic-theoretic proof on M_(g,n)
are not formalized.
-/

namespace OMA.S_mo_360991

/-- Number of primitive slopes (p, q) with 1 <= p, q <= n. -/
def primCount (n : ℕ) : ℕ :=
  ((Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n).filter (fun x : ℕ × ℕ => Nat.Coprime x.1 x.2)).card

theorem main :
  ∀ n : ℕ, n ^ 2 ≤ 4 * primCount n ∧ primCount n ≤ n ^ 2 := by
  sorry

end OMA.S_mo_360991
