import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R2_H1_R1

open AgohGiuga
open scoped Nat

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    65 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, 5 ≤ r) →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = 1) →
    (∃ p q m D A L : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ D < m ∧ A = m - D ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      3 ∣ L ∧ n % 6 = 1 ∧ (∃ r ∈ m.primeFactors, r % 6 = 1) ∧
      p * q < 2 * m * L ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    65 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, 5 ≤ r) →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = 1) →
    (∃ p q m D A L : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ D < m ∧ A = m - D ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      3 ∣ L ∧ n % 6 = 1 ∧ (∃ r ∈ m.primeFactors, r % 6 = 1) ∧
      p * q < 2 * m * L ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R2_H1_R1
