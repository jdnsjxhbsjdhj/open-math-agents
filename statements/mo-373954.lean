import Mathlib

/-!
# Why the Kritchman-Raz ladder does not reach a contradiction

Source: https://mathoverflow.net/questions/373954
Credit: @Kay0k1

The post asks why the outline of Nelson fails.  The outline runs the Kritchman-Raz argument inside a
hierarchy of theories (proofs of bounded rank and level): with `N k` the number of `x <= 2 ^ k` of
Kolmogorov complexity greater than `k`, one shows `N k >= 1`, then `N k >= 2`, and so on, each step
using the consistency of the previous level, until `N k` is known exactly and Chaitin's machine
gives a contradiction.

Proved here, with programs the codes of partial recursive functions run on input `0`, and the
length of a program the number of binary digits of its index:
(1) `1 <= N k` for all `k`, the first step of the ladder;
(2) for a recursively enumerable family `T l` of sets of statements `N k >= j` there is a constant
    `k0` such that, for `k >= k0`, if some level contains the exact statement `N k >= N k`, then some
    level contains a false statement.  So if all levels are sound, no level contains it;
(3) hence for `k >= k0` a ladder that starts with `N k >= 1` at level `0` and gains one at each level
    as long as the statement is true must meet a false statement: with sound levels some step of the
    ladder fails;
(4) the constant cannot be chosen before the theory: for every `k` there is a recursively enumerable
    sound set of statements which contains the exact statement for `k`.

Caveat: theories are modelled by the sets of statements `N k >= j` they prove.  The theory `Q_0^*`,
the notions of rank and level, and the text of the outline are not formalized; the theorem describes
the obstruction that any argument of this shape meets, not the line at which the outline breaks.
-/

namespace OMA.S_mo_373954

open Nat.Partrec

/-- The number `x` has Kolmogorov complexity at most `k`: some program of length at most `k` outputs
`x` on input `0`. -/
def Simple (k x : ℕ) : Prop :=
  ∃ e : ℕ, Nat.size e ≤ k ∧ x ∈ Code.eval (Denumerable.ofNat Code e) 0

/-- The number of `x ≤ 2 ^ k` of complexity greater than `k`. -/
noncomputable def N (k : ℕ) : ℕ := {x : ℕ | x ≤ 2 ^ k ∧ ¬ Simple k x}.ncard

/-- A set of pairs `(k, j)`, read as the statements `N k ≥ j`, is sound if all of them are true. -/
def Sound (T : Set (ℕ × ℕ)) : Prop := ∀ k j, (k, j) ∈ T → j ≤ N k

theorem main :
    -- (1) the first step
    (∀ k, 1 ≤ N k) ∧
    -- (2) and (3) hierarchies of theories
    (∀ T : ℕ → Set (ℕ × ℕ), REPred (fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2) ∈ T p.1) →
      ∃ k₀, ∀ k ≥ k₀,
        ((∃ l, (k, N k) ∈ T l) → ∃ l, ¬ Sound (T l)) ∧
        ((∀ l, Sound (T l)) → ∀ l, (k, N k) ∉ T l) ∧
        ((k, 1) ∈ T 0 → (∀ l, (k, l + 1) ∈ T l → l + 1 < N k → (k, l + 2) ∈ T (l + 1)) →
          ∃ l, ¬ Sound (T l))) ∧
    -- (4) the constant depends on the theory
    ∀ k, ∃ T : Set (ℕ × ℕ), REPred (fun p => p ∈ T) ∧ Sound T ∧ (k, N k) ∈ T := by
  sorry

end OMA.S_mo_373954
