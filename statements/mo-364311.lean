import Mathlib

/-!
# Depth 2 quantum Riemann hypothesis on group subfactors

Source: https://mathoverflow.net/questions/364311

For a finite group G the biprojections of the group subfactor planar algebra P(G) correspond to
the subgroups H of G, with index abs H, and abs P(G) = abs G (as recalled in the post). So the
divisor set D(P(G)) is the set of orders of subgroups of G, and sigma(P(G)) is their sum.

We prove:
(1) sigma(G) is at most the classical divisor sum of abs G, with equality for every abelian G
(an abelian group has a subgroup of every order dividing its order);
(2) for every real C, sigma(G) < C abs G log log abs G holds for all large finite groups if and
only if the classical sigma(n) < C n log log n holds for all large n (for C = exp(gamma) the right
side is Robin's criterion for RH, so this is the post's claim that QRH_2 is equivalent to RH, on
group subfactors);
(3) for G = C_2^n the naive sum over all subgroups is at least 3^n, so the naive ratio tends to
infinity, which is the reason given in the post for rejecting the naive sum.

Planar algebras are not formalized; the group to subfactor dictionary is taken from the post.
Non group members of the depth 2 class (Hopf C* algebras) and Questions 1 and 2 for depth
greater than 2 are not treated.
-/

namespace OMA.S_mo_364311

open scoped Classical in
/-- Sum of the distinct orders of subgroups of `G` (all of them divide the order of `G`). -/
noncomputable def sigma (G : Type) [Group G] [Finite G] : ℕ :=
  ∑ d ∈ (Nat.card G).divisors.filter (fun d => ∃ H : Subgroup G, Nat.card H = d), d

/-- Sum of the orders of all subgroups of `G`, counted individually. -/
noncomputable def sigmaTilde (G : Type) [Group G] : ℕ :=
  ∑ᶠ H : Subgroup G, Nat.card H

theorem main :
    (∀ (G : Type) [Group G] [Finite G],
      sigma G ≤ ∑ d ∈ (Nat.card G).divisors, d ∧
      ((∀ a b : G, a * b = b * a) → sigma G = ∑ d ∈ (Nat.card G).divisors, d)) ∧
    (∀ C : ℝ,
      (∃ N : ℕ, ∀ (G : Type) [Group G] [Finite G], N ≤ Nat.card G →
        (sigma G : ℝ) < C * (Nat.card G : ℝ) * Real.log (Real.log (Nat.card G : ℝ))) ↔
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ((∑ d ∈ n.divisors, d : ℕ) : ℝ) < C * (n : ℝ) * Real.log (Real.log (n : ℝ)))) ∧
    (∀ n : ℕ, 3 ^ n ≤ sigmaTilde (Fin n → Multiplicative (ZMod 2))) ∧
    Filter.Tendsto
      (fun n : ℕ => (sigmaTilde (Fin n → Multiplicative (ZMod 2)) : ℝ) /
        ((Nat.card (Fin n → Multiplicative (ZMod 2)) : ℝ) *
          Real.log (Real.log (Nat.card (Fin n → Multiplicative (ZMod 2)) : ℝ))))
      Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_364311
