import OMAReductions.R_oeis_a265652_R1_H2_R1_H1_R1

-- Step oeis-a265652.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a265652.R1.H2.R1.H1.R1
-- Credit: @MonMothma1ABY
-- Franklin T. Adams-Watters, OEIS A265652, observes that distinct primes
-- p and q give the value p + q + 1. Statement by Sudharsan Rajendiran.
-- @gblacher2 (#133713) reduced to divisor sums, @gabrielmontufar (#207012)
-- handled the initial interval above 150 and split by parity, and
-- @walterreade (receipt 135999) isolated this odd interval.
-- The factorial primality test adapts #207012, also used by @wholien
-- (#362572) for even values. Here all smaller witnesses are primes ≤ 73.

namespace PrimePairWindow

private lemma prime_of_gcd {p : ℕ} (lo : 72 < p) (hi : p < 73 * 73)
    (test : p.gcd (Nat.factorial 72) = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩
  intro d hd hds hp
  have hs : Nat.sqrt p < 73 := Nat.sqrt_lt.2 hi
  have h := Nat.dvd_gcd hp (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 72))
  rw [test] at h
  exact (by omega : d ≠ 1) (Nat.dvd_one.mp h)

private lemma sum_prime {p : ℕ} (hp : p.Prime) :
    (∑ a ∈ p.divisors, a) = p + 1 := by
  simp [hp.divisors, hp.ne_one.symm, add_comm]

lemma pair {m : ℕ} (lo : 4246 < m) (hi : m ≤ 5246) (odd : m % 2 = 1) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ p.Coprime q ∧
      (∑ a ∈ p.divisors, a) + (∑ a ∈ q.divisors, a) = m + 1 := by
  let small : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71, 73]
  have primes : ∀ q ∈ small, Nat.Prime q ∧ q ≤ 73 := by decide +kernel
  -- Search just the smaller prime for each m = 4247 + 2i.
  have all : ∀ i : Fin 500, small.any (fun q =>
      Nat.beq ((4246 + 2 * i.val - q).gcd (Nat.factorial 72)) 1) = true := by
    decide +kernel
  obtain ⟨q, hq, test⟩ := List.any_eq_true.mp (all ⟨(m - 4247) / 2, by omega⟩)
  obtain ⟨pq, le⟩ := primes q hq
  let p := 4246 + 2 * ((m - 4247) / 2) - q
  have pp : p.Prime := prime_of_gcd (by unfold p; omega) (by unfold p; omega)
    (Nat.eq_of_beq_eq_true test)
  have lt : q < p := by unfold p; omega
  refine ⟨p, q, pq.pos, lt.le, (Nat.coprime_primes pp pq).2 lt.ne', ?_⟩
  rw [sum_prime pp, sum_prime pq]
  unfold p
  omega

end PrimePairWindow

theorem OMA.solution : OMA.R_oeis_a265652_R1_H2_R1_H1_R1.H1 := by
  intro m lo hi odd no_pair
  exact (no_pair (PrimePairWindow.pair lo hi odd)).elim
