import OMAReductions.R_oeis_a227576_R1_H1_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a227576.R1.H1.R1 at B = 2.
  For every 1 < B ≤ 2, k = 3 is prime with 3 > B and fib (3 * 3) = fib 9 = 34 = 2 * 17.
  A prime divisor of 34 is 2 or 17. The prime 2 divides fib 3 = 2, so it is not primitive.
  Thus both primitive prime divisors equal 17. The leftover is every B > 2.
-/

namespace OMA.R_oeis_a227576_R1_H1_R1_H2_R1

open Nat (fib)

def H1 : Prop :=
  ∀ B : ℕ, 1 < B → B ≤ 2 → ∃ k > B, k.Prime ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p ∣ fib (3 * k) → q ∣ fib (3 * k) →
    (∀ i, 0 < i → i < 3 * k → ¬ p ∣ fib i) →
    (∀ i, 0 < i → i < 3 * k → ¬ q ∣ fib i) → p = q

def H2 : Prop :=
  ∀ B : ℕ, 2 < B → ∃ k > B, k.Prime ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p ∣ fib (3 * k) → q ∣ fib (3 * k) →
    (∀ i, 0 < i → i < 3 * k → ¬ p ∣ fib i) →
    (∀ i, 0 < i → i < 3 * k → ¬ q ∣ fib i) → p = q

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨3, by omega, by norm_num, ?_⟩
  intro p q hp hq hpdvd hqdvd hpmin hqmin
  have hfib : fib (3 * 3) = 2 * 17 := by decide
  rw [hfib] at hpdvd hqdvd
  have key : ∀ r : ℕ, r.Prime → r ∣ 2 * 17 → (∀ i, 0 < i → i < 3 * 3 → ¬ r ∣ fib i) → r = 17 := by
    intro r hr hd hmin
    rcases (Nat.Prime.dvd_mul hr).mp hd with h2 | h17
    · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
      subst hr2
      exact absurd (by decide : (2 : ℕ) ∣ fib 3) (hmin 3 (by omega) (by omega))
    · exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h17
  rw [key p hp hpdvd hpmin, key q hq hqdvd hqmin]

theorem main : H1 → H2 → OMA.R_oeis_a227576_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 2
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a227576_R1_H1_R1_H2_R1
