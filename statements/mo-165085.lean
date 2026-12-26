import Mathlib

/-!
# Inverse limits computing Cech homology of circle-like continua

Source: https://mathoverflow.net/questions/165085
Credit: @Kay0k1

The Warsaw circle is an inverse limit of circles with bonding maps of degree one, and Cech
homology is continuous, so its first Cech homology is the inverse limit of the tower of
first homology groups of the circles. Main computes the relevant towers: (1) for real
coefficients, a tower R <- R <- ... whose bonding maps are multiplication by nonzero
numbers d n has inverse limit mapped bijectively onto the first term, so the limit is R;
(2) the integral tower with identity bonding maps has limit Z; (3) in contrast the integral
tower with all bonding maps multiplication by 2, which computes the dyadic solenoid, has
zero limit. Scope and caveat: only the algebraic inverse limit computation is formalized;
the Warsaw circle itself, its presentation as an inverse limit of circles and the
continuity of Cech homology are not, and no literature reference is supplied.
-/

namespace OMA.S_mo_165085

theorem main :
    (∀ d : ℕ → ℝ, (∀ n, d n ≠ 0) →
      Function.Bijective
        (fun x : {x : ℕ → ℝ // ∀ n, d n * x (n + 1) = x n} => x.1 0)) ∧
    Function.Bijective (fun x : {x : ℕ → ℤ // ∀ n, x (n + 1) = x n} => x.1 0) ∧
    (∀ x : ℕ → ℤ, (∀ n, 2 * x (n + 1) = x n) → x = 0) := by
  sorry

end OMA.S_mo_165085
