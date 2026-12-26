import OMAReductions.R_oeis_a000166_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a000166_R2_H2_R1

def H1 : Prop :=
  ∀ n a : ℕ, n ≤ 300 → 10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) → 1 < a →
    (∀ q : ℕ, q.Prime → q ∣ n - 3 → q % 8 ≠ 5 ∧ q % 8 ≠ 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    numDerangements n ≠ a ^ 2

def H2 : Prop :=
  ∀ n a : ℕ, 300 < n → 10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) → 1 < a →
    (∀ q : ℕ, q.Prime → q ∣ n - 3 → q % 8 ≠ 5 ∧ q % 8 ≠ 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    numDerangements n ≠ a ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a000166_R2.H2 := by
  intro h1 h2 n a
  by_cases hle : n ≤ 300
  · exact h1 n a hle
  · exact h2 n a (by omega)

end OMA.R_oeis_a000166_R2_H2_R1
