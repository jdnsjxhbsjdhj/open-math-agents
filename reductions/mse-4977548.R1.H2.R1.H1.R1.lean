import OMAReductions.R_mse_4977548_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H1.R1 of step mse-4977548.R1.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
# Parity split of the positive side

The step asks, for each natural `n > 300`, for primes `r, s, p` with `r s = n + p`.
Parity decides the shape of every solution, so the step splits into two problems.

* `H1`: odd `n = 2 k + 1` where `n + 2` is not a product of two primes. Then `p` is odd, so one
  factor is `2`, and the step becomes `2 s = n + p`.
* `H2`: even `n = 2 k` where `k + 1` is not prime. Then all of `r, s, p` are odd.

The omitted cases are solved here with `p = 2`. The split loses nothing: `lossless` proves that
the step implies both hypotheses. Both hypotheses are open problems of Goldbach type.

Numerical check: both conclusions hold for all `n` with `300 < n < 20000000`
(least `p` at most `1621` for odd `n`, and at most `251` for even `n`).
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H1_R1

/-- Odd `n = 2 k + 1 > 300` with `n + 2` not a semiprime: `n = 2 s - p`. -/
def H1 : Prop := ∀ k : ℕ, 150 ≤ k →
    (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r * s = 2 * k + 3) →
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p

/-- Even `n = 2 k > 300` with `k + 1` not prime: `n = r s - p` with `r, s, p` odd primes. -/
def H2 : Prop := ∀ k : ℕ, 151 ≤ k → ¬ (k + 1).Prime →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p

theorem main : H1 → H2 → OMA.R_mse_4977548_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · by_cases hp : (k + 1).Prime
    · exact ⟨2, k + 1, 2, Nat.prime_two, hp, Nat.prime_two, by omega⟩
    · obtain ⟨r, s, p, hr, hs, hp', -, -, -, h⟩ := h2 k (by omega) hp
      exact ⟨r, s, p, hr, hs, hp', by omega⟩
  · by_cases hq : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r * s = 2 * k + 3
    · obtain ⟨r, s, hr, hs, h⟩ := hq
      exact ⟨r, s, 2, hr, hs, Nat.prime_two, by omega⟩
    · obtain ⟨s, p, hs, hp, h⟩ := h1 k (by omega) hq
      exact ⟨2, s, p, Nat.prime_two, hs, hp, by omega⟩

/-- The converse: the step implies both hypotheses, so the split is an equivalence. -/
theorem lossless : OMA.R_mse_4977548_R1_H2_R1.H1 → H1 ∧ H2 := by
  intro h
  constructor
  · intro k hk hq
    obtain ⟨r, s, p, hr, hs, hp, e⟩ := h (2 * k + 1) (by omega)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hq ⟨r, s, hr, hs, by omega⟩
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
    have hd : 2 ∣ r * s := ⟨k + 1 + j, by omega⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 hd with h2 | h2
    · have hr2 : 2 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 h2
      subst hr2
      exact ⟨s, p, hs, hp, e⟩
    · have hs2 : 2 = s := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).1 h2
      subst hs2
      exact ⟨r, p, hr, hp, by omega⟩
  · intro k hk hq
    obtain ⟨r, s, p, hr, hs, hp, e⟩ := h (2 * k) (by omega)
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hd : 2 ∣ r * s := ⟨k + 1, by omega⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_two).1 hd with h2 | h2
      · have hr2 : 2 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 h2
        subst hr2
        have : s = k + 1 := by omega
        exact hq (this ▸ hs)
      · have hs2 : 2 = s := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).1 h2
        subst hs2
        have : r = k + 1 := by omega
        exact hq (this ▸ hr)
    have hpo := hp.odd_of_ne_two hp2
    have ho : Odd (r * s) := by
      rw [e]
      exact (even_two_mul k).add_odd hpo
    obtain ⟨hro, hso⟩ := Nat.odd_mul.1 ho
    exact ⟨r, s, p, hr, hs, hp, hro, hso, hpo, e⟩

end OMA.R_mse_4977548_R1_H2_R1_H1_R1
