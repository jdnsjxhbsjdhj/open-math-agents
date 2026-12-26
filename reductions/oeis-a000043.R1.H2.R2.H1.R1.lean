import OMAReductions.R_oeis_a000043_R1_H2_R2

/-!
Split H1 interval 1 < k at k = 301.
-/

namespace OMA.R_oeis_a000043_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 301 → ¬ k.Prime → k ∣ 2^k - 2 →
    (Odd k ∨ k % 12 = 2) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ k → 2^(p-1) ≡ 1 [MOD p^2]) →
    (¬ ∃ t : ℕ, k-1 = 2^t) →
    ¬ ((k-1) ^ (2^k - 2) ≡ 1 [MOD 2^k - 1])

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ¬ k.Prime → k ∣ 2^k - 2 →
    (Odd k ∨ k % 12 = 2) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ k → 2^(p-1) ≡ 1 [MOD p^2]) →
    (¬ ∃ t : ℕ, k-1 = 2^t) →
    ¬ ((k-1) ^ (2^k - 2) ≡ 1 [MOD 2^k - 1])

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a000043_R1_H2_R2_H1_R1
