import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      16 ∣ m ^ 2 - A ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      2000000000 ≤ L.primeFactors.card ∧
      n.primeFactors.card - 2 ≤ L.divisors.card ∧ (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      5 ∣ L ∧ n % 60 = 11 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ p * q < 2 * m * L ∧ (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') → 2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      16 ∣ m ^ 2 - A ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      2000000000 ≤ L.primeFactors.card ∧
      n.primeFactors.card - 2 ≤ L.divisors.card ∧ (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      5 ∣ L ∧ n % 60 = 11 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ p * q < 2 * m * L ∧ (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') → 2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
