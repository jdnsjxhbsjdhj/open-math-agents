import OMAReductions.R_oeis_a176545_R1_H2_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Prime.Factorial

-- Step oeis-a176545.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a176545.R1.H2.R1
-- Credit: @mattdax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0e3ec23f8e58645c65641185b037a5eb204880c/proofs/oeis-a243891.R1.H1.lean (via LTS Wiki)
-- Credit: @mikkolaaks0
-- Adapt the small-factor sieve and Lucas–Lehmer checks to this quadratic and range.

namespace QuadraticExponents

private def f (k : ℕ) := 2 * k ^ 2 + 14 * k + 5

-- All the exponents here exceed 160. Primality implies coprimality to 160!,
-- which rules out every unwanted candidate without a large primality decision.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private lemma candidates (n : ℕ) (lo : 45 < n) (hi : n ≤ 100) :
    n % 2 = 1 → (f n).gcd (Nat.factorial 160) = 1 →
    f n = 5081 ∨ f n = 7793 ∨ f n = 12941 ∨ f n = 16361 ∨ f n = 17093 := by
  interval_cases n <;> decide +kernel

-- It is enough to compute the residues and see that none is zero.

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue5081 : ¬ LucasLehmerTest 5081 :=
  LucasLehmer.norm_num_ext.testFalseHelper 5081 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue7793 : ¬ LucasLehmerTest 7793 :=
  LucasLehmer.norm_num_ext.testFalseHelper 7793 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue12941 : ¬ LucasLehmerTest 12941 :=
  LucasLehmer.norm_num_ext.testFalseHelper 12941 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue16361 : ¬ LucasLehmerTest 16361 :=
  LucasLehmer.norm_num_ext.testFalseHelper 16361 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue17093 : ¬ LucasLehmerTest 17093 :=
  LucasLehmer.norm_num_ext.testFalseHelper 17093 rfl (by decide +kernel)

end QuadraticExponents

open QuadraticExponents in
theorem OMA.solution : OMA.R_oeis_a176545_R1_H2_R1.H1 := by
  intro n lo hi ho hp hm
  change (f n).Prime at hp
  have hsize : 160 < f n := by unfold f; omega
  have t := lucas_lehmer_necessity (f n) (by omega) hm
  rcases candidates n lo hi ho (hp.coprime_factorial_of_lt hsize) with
    e | e | e | e | e <;> rw [e] at t
  · exact residue5081 t
  · exact residue7793 t
  · exact residue12941 t
  · exact residue16361 t
  · exact residue17093 t
