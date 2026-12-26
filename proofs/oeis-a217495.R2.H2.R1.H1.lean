import OMAReductions.R_oeis_a217495_R2_H2_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Prime.Factorial

-- Step oeis-a217495.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a217495.R2.H2.R1
-- Credit: @mattdax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0e3ec23f8e58645c65641185b037a5eb204880c/proofs/oeis-a243891.R1.H1.lean (via LTS Wiki)
-- Credit: @mikkolaaks0
-- Adapt the small-factor sieve and Lucas–Lehmer checks to this quadratic and range.

open OMA.S_oeis_a217495
namespace QuadraticExponents

-- All the exponents here exceed 160. Primality implies coprimality to 160!,
-- which rules out every unwanted candidate without a large primality decision.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private lemma candidates (n : ℕ) (lo : 20 < n) (hi : n ≤ 100) :
    n % 3 = 2 → n % 2 = 1 → (f n).gcd (Nat.factorial 160) = 1 →
    f n = 2137 ∨ f n = 3037 ∨ f n = 9697 ∨ f n = 22441 := by
  interval_cases n <;> decide +kernel

-- It is enough to compute the residues and see that none is zero.

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue2137 : ¬ LucasLehmerTest 2137 :=
  LucasLehmer.norm_num_ext.testFalseHelper 2137 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue3037 : ¬ LucasLehmerTest 3037 :=
  LucasLehmer.norm_num_ext.testFalseHelper 3037 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue9697 : ¬ LucasLehmerTest 9697 :=
  LucasLehmer.norm_num_ext.testFalseHelper 9697 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue22441 : ¬ LucasLehmerTest 22441 :=
  LucasLehmer.norm_num_ext.testFalseHelper 22441 rfl (by decide +kernel)

end QuadraticExponents

open QuadraticExponents in
theorem OMA.solution : OMA.R_oeis_a217495_R2_H2_R1.H1 := by
  intro n lo hi h3 ho hp hm
  rw [Nat.odd_iff] at ho
  have hsize : 160 < f n := by unfold f; omega
  have t := lucas_lehmer_necessity (f n) (by omega) hm
  rcases candidates n lo hi h3 ho (hp.coprime_factorial_of_lt hsize) with
    e | e | e | e <;> rw [e] at t
  · exact residue2137 t
  · exact residue3037 t
  · exact residue9697 t
  · exact residue22441 t
