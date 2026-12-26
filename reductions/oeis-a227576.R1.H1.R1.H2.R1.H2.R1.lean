import OMAReductions.R_oeis_a227576_R1_H1_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a227576.R1.H1.R1.H2.R1 at B = 4.
  For every 2 < B ≤ 4, k = 5 is prime with 5 > B and fib (3 * 5) = fib 15 = 610 = 2 * 5 * 61.
  A prime divisor of 610 is 2, 5 or 61. The prime 2 divides fib 3 = 2 and the prime 5 divides
  fib 5 = 5, so neither is primitive. Thus both primitive prime divisors equal 61.
  The leftover is every B > 4.
-/

namespace OMA.R_oeis_a227576_R1_H1_R1_H2_R1_H2_R1

open Nat (fib)

def H1 : Prop :=
  ∀ B : ℕ, 2 < B → B ≤ 4 → ∃ k > B, k.Prime ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p ∣ fib (3 * k) → q ∣ fib (3 * k) →
    (∀ i, 0 < i → i < 3 * k → ¬ p ∣ fib i) →
    (∀ i, 0 < i → i < 3 * k → ¬ q ∣ fib i) → p = q

def H2 : Prop :=
  ∀ B : ℕ, 4 < B → ∃ k > B, k.Prime ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p ∣ fib (3 * k) → q ∣ fib (3 * k) →
    (∀ i, 0 < i → i < 3 * k → ¬ p ∣ fib i) →
    (∀ i, 0 < i → i < 3 * k → ¬ q ∣ fib i) → p = q

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨5, by omega, by norm_num, ?_⟩
  intro p q hp hq hpdvd hqdvd hpmin hqmin
  have hfib : fib (3 * 5) = 2 * (5 * 61) := by decide
  rw [hfib] at hpdvd hqdvd
  have key : ∀ r : ℕ, r.Prime → r ∣ 2 * (5 * 61) → (∀ i, 0 < i → i < 3 * 5 → ¬ r ∣ fib i) → r = 61 := by
    intro r hr hd hmin
    rcases (Nat.Prime.dvd_mul hr).mp hd with h2 | hrest
    · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
      subst hr2
      exact absurd (by decide : (2 : ℕ) ∣ fib 3) (hmin 3 (by omega) (by omega))
    · rcases (Nat.Prime.dvd_mul hr).mp hrest with h5 | h61
      · have hr5 : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h5
        subst hr5
        exact absurd (by decide : (5 : ℕ) ∣ fib 5) (hmin 5 (by omega) (by omega))
      · exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h61
  rw [key p hp hpdvd hpmin, key q hq hqdvd hqmin]

theorem main : H1 → H2 → OMA.R_oeis_a227576_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 4
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a227576_R1_H1_R1_H2_R1_H2_R1
