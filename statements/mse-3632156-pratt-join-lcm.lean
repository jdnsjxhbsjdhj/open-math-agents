import Mathlib

/-!
# Joins in the prime-subtraction order divide the usual least common multiple

Source: https://math.stackexchange.com/questions/3632156 (Peter Kagey, 2020), third question:
"If this poset is a join-semilattice, it appears that n ∨ k divides lcm(n, k). Is this true?"
See also https://oeis.org/A334231, where the divisibility is recorded as an empirical observation.

The positive integers are ordered by the reflexive transitive closure of the covering relations
n - n / p ⋖ n, one for each prime divisor p of n.

Conventions:
- The ground set is ℕ+, so 0 does not occur. For a prime p dividing n the quotient n / p is exact
  and n - n / p is positive, so neither natural division nor natural subtraction truncates.
- IsJoin a b j says that j is the least upper bound of a and b in this order. The statement is
  about every pair which has a join, so it does not presuppose that all joins exist.
- The conclusion is ordinary divisibility of natural numbers.

Credit: @JJYYY-JJY
-/

namespace OMA.S_mse_3632156_pratt_join_lcm

/-- `Cover m n` is the covering relation `m = n - n / p ⋖ n` for a prime divisor `p` of `n`. -/
def Cover (m n : ℕ+) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ (n : ℕ) ∧ (m : ℕ) = (n : ℕ) - (n : ℕ) / p

/-- The prime-subtraction order: the reflexive transitive closure of the covering relations. -/
def Below : ℕ+ → ℕ+ → Prop :=
  Relation.ReflTransGen Cover

/-- `j` is the join (least upper bound) of `a` and `b` in the prime-subtraction order. -/
def IsJoin (a b j : ℕ+) : Prop :=
  Below a j ∧ Below b j ∧ ∀ u : ℕ+, Below a u → Below b u → Below j u

theorem main : ∀ a b j : ℕ+, IsJoin a b j → (j : ℕ) ∣ Nat.lcm (a : ℕ) (b : ℕ) := by
  sorry

end OMA.S_mse_3632156_pratt_join_lcm
