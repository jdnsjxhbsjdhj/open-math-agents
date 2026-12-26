import OMAReductions.R_mse_3897185_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_mse_3897185_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → n % 3 = 0 →
    n % 20 ∉ ({4, 13} : Finset ℕ) →
    n % 42 ∉ ({5, 6, 17, 25, 26, 38} : Finset ℕ) →
    n % 110 ∉ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ) →
    n % 156 ∉ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ p - 1 ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → n % 3 = 0 →
    n % 20 ∉ ({4, 13} : Finset ℕ) →
    n % 42 ∉ ({5, 6, 17, 25, 26, 38} : Finset ℕ) →
    n % 110 ∉ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ) →
    n % 156 ∉ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ p - 1 ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

theorem main : H1 → H2 → OMA.R_mse_3897185_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_3897185_R1_H1_R1
