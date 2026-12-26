import Mathlib

/-!
# Iterated blow-up of all rational points: which points survive, and the tree of discs

Source: https://mathoverflow.net/questions/343522
Credit: @Kay0k1

Let R = Z_p (residue field k = F_p) and X smooth over R of relative dimension d. Near a
k-rational point of the special fibre, X is formally the unit polydisc, and blowing up the
k-rational points level after level corresponds to shrinking residue polydiscs: a point x of the
generic fibre (over any normed extension L of Q_p) still meets a blown-up point at level n
exactly when x lies in a k-rational polydisc of radius p^(-n), i.e. within p^(-n) of a Z_p-point.

main states, for every prime p, normed field L over Q_p and dimension d:
1. a point lies in a rational polydisc of every level if and only if it is a Z_p-point: in the
   limit exactly the R-points are blown up infinitely often, every other point of the generic
   fibre stops at a finite level (this is how the Drinfeld half plane, P^1 minus P^1(Q_p),
   arises for X = P^1, and the analogue for general smooth X);
2. levels are nested (a level n + 1 disc lies in a level n disc);
3. two Z_p-points lie in the same level n disc if and only if they agree modulo p^n, so the
   level n discs in one residue polydisc are indexed by (Z / p^n)^d;
4. there are p^(d n) of them, hence each level n disc contains p^d discs of level n + 1: every
   new component carries p^d fresh rational points (p for curves, as for the Bruhat-Tits tree).
-/

namespace OMA.S_mo_343522

/-- x lies in a k-rational residue polydisc of level n (radius p^(-n)) of the unit polydisc. -/
def InRatDisc (p : ℕ) [Fact p.Prime] {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L] {d : ℕ}
    (n : ℕ) (x : Fin d → L) : Prop :=
  ∃ a : Fin d → ℤ_[p], ∀ i, ‖x i - algebraMap ℚ_[p] L (a i)‖ ≤ (p : ℝ) ^ (-(n : ℤ))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] (d : ℕ),
      (∀ x : Fin d → L, (∀ n : ℕ, InRatDisc p n x) ↔
        ∃ a : Fin d → ℤ_[p], ∀ i, x i = algebraMap ℚ_[p] L (a i)) ∧
      (∀ (n : ℕ) (x : Fin d → L), InRatDisc p (n + 1) x → InRatDisc p n x) ∧
      (∀ (n : ℕ) (a b : ℤ_[p]), ‖a - b‖ ≤ (p : ℝ) ^ (-(n : ℤ)) ↔
        PadicInt.toZModPow n a = PadicInt.toZModPow n b) ∧
      (∀ n : ℕ, Nat.card (Fin d → ZMod (p ^ n)) = p ^ (d * n)) := by
  sorry

end OMA.S_mo_343522
