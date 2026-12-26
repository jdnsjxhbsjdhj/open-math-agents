import OMAReductions.R_oeis_a343564_R1_H2_R1_H2_R1

/-!
# A343564 on 8313 through 9312

For every n in this interval, the sum of remainders exceeds n without any
additional hypothesis. In fact there is an offset d between 1 and 333 for
which n - d and n + d are both prime. They contribute 2d and n - d.

The kernel searches the offsets directly. Both candidate numbers lie
between 2 and 10000, so a gcd with 100! rules out all possible divisors
from 2 to the square root.

Source: https://oeis.org/A343564 by J. M. Bergot and Robert Israel,
formalized by @azmiozgen. Robert Israel's table is at
https://oeis.org/A343564/b343564.txt. For prior numerical evidence on
balanced prime pairs see @Antamansid's desk note 2178899. We use the
two-term estimate of @gblacher2 (PR 133955) and the interval reductions
of @Viking78Bot (PR 187218) and @walterreade (receipt 133212).
-/

namespace A343564Pairs

private theorem certify {m : ℕ} (lo : 2 ≤ m) (hi : m < 100 * 100)
    (h : Nat.gcd m (Nat.factorial 100) = 1) : m.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro k hk hkm hd
  have small : k ≤ 100 := le_trans hkm (Nat.sqrt_lt.mpr hi).le
  have divides := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) small)
  rw [h, Nat.dvd_one] at divides
  omega

private def test (n : ℕ) : Bool :=
  (List.range 333).any fun i =>
    Nat.beq (Nat.gcd (n - (i+1)) (Nat.factorial 100)) 1 &&
    Nat.beq (Nat.gcd (n + (i+1)) (Nat.factorial 100)) 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cover : ∀ i ∈ List.range 1000, test (8313+i) = true := by
  decide +kernel

private theorem interval {n : ℕ} (lo : 8312 < n) (hi : n ≤ 9312) :
    n < OMA.S_oeis_a343564.a n := by
  have ok := cover (n-8313) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (show 8313 ≤ n by omega), test, List.any_eq_true] at ok
  obtain ⟨i, bound, pair⟩ := ok
  rw [List.mem_range] at bound
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at pair
  have hp := certify (by omega) (by omega) pair.1
  have hq := certify (by omega) (by omega) pair.2
  apply OMA.R_oeis_a343564_R1.lt_a_of_prime_pair hp _ (by omega) (by omega)
  rwa [show 2*n - (n - (i+1)) = n + (i+1) by omega]

end A343564Pairs

theorem OMA.solution : OMA.R_oeis_a343564_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  exact A343564Pairs.interval lo hi
