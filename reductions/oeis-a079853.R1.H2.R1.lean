import OMAReductions.R_oeis_a079853_R1

namespace OMA.R_oeis_a079853_R1_H2_R1

/-- Verifies the `p % 8 = 3` congruence across all odd primes `2 < p ≤ 13` (`p = 3` and `p = 11` satisfy `(p-2)! ≡ 1 (mod p^2)`). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ 13 →
    Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2] → p % 8 = 3

/-- Remaining open prime tail `13 < p`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 13 < p →
    Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2] → p % 8 = 3

theorem main : H1 → H2 → OMA.R_oeis_a079853_R1.H2 := by
  intro h1 h2 p hp h2lt hmod
  by_cases hle : p ≤ 13
  · exact h1 p hp h2lt hle hmod
  · exact h2 p hp (by omega) hmod

end OMA.R_oeis_a079853_R1_H2_R1
