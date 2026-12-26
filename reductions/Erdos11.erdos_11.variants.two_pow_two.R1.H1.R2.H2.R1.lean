import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2
import Mathlib

/-! A necessary condition on both sides of the exceptional exponent.
For every stride D, a run of L other positive shifts before or after j
requires a family Q of distinct square obstructions with 2^|Q| > L.
None of these primes divides 2^D-1. Thus even if D is chosen to remove
all primes up to a threshold, a long run still needs many other primes.
The count concerns the full positive range 2^e < n. -/
namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n p j : ℕ, Odd n → p.Prime → n=p^2+2^j → 2^j < p^2 →
    (¬ ∃ k l : ℕ, Squarefree k ∧ n=k+2^l) →
    ∀ D L : ℕ, 0 < D → (D*L < j ∨ 2^(j+D*L) < n) →
      ∃ Q : Finset ℕ, L < 2^Q.card ∧
        ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ q ≠ p ∧ ¬ q ∣ 2^D-1 ∧
          ∃ t e : ℕ, 1 ≤ t ∧ t ≤ L ∧ 0 < e ∧ 2^e < n ∧
            (e=j+D*t ∨ e+D*t=j) ∧ q^2 ∣ n-2^e

def H2 : Prop :=
  ∀ n p j : ℕ, 1073741824 ≤ n → n%8 = 1 → p.Prime → 3 ≤ j →
    2^j ≤ 4*(Nat.sqrt n-2) → n = p^2+2^j → n < p^2*17 →
    (∀ e : ℕ, 3 ≤ e → 2^e ≤ 4*(Nat.sqrt n-2) → e ≠ j →
      ∃ q : ℕ, q.Prime ∧ q^2*17 ≤ n ∧ q^2 ∣ n-2^e) →
    (∀ D L : ℕ, 0 < D → (D*L < j ∨ 2^(j+D*L) < n) →
      ∃ Q : Finset ℕ, L < 2^Q.card ∧
        ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ q ≠ p ∧ ¬ q ∣ 2^D-1 ∧
          ∃ t e : ℕ, 1 ≤ t ∧ t ≤ L ∧ 0 < e ∧ 2^e < n ∧
            (e=j+D*t ∨ e+D*t=j) ∧ q^2 ∣ n-2^e) →
    ∃ k l : ℕ, Squarefree k ∧ n=k+2^l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2.H2 := by
  intro count residual n p j large mod8 pp low cap eq lim bad
  by_contra fail
  apply fail
  apply residual n p j large mod8 pp low cap eq lim bad
  have sm : 2^j < p^2 := by
    have sq := Nat.sqrt_le n
    have bound : 8*(Nat.sqrt n-2) < n := by
      by_cases h : Nat.sqrt n < 10
      · omega
      · nlinarith [show Nat.sqrt n-2 ≤ Nat.sqrt n by omega]
    omega
  exact count n p j (Nat.odd_iff.mpr (by omega)) pp eq sm fail

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H2_R1

