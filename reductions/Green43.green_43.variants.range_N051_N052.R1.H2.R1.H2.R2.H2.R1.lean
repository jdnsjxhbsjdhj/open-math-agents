import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2

/-!
Split tail 26 ≤ m at m = 326.
-/

namespace OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 26 ≤ m → m ≤ 326 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    (N ^ (m + 1) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ m) →
      N ^ (m - 1) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ))
        ((N : ℝ) ^ (0.52 : ℝ))) ^ m

def H2 : Prop :=
  ∀ m : ℕ, 326 < m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    (N ^ (m + 1) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ m) →
      N ^ (m - 1) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ))
        ((N : ℝ) ^ (0.52 : ℝ))) ^ m

theorem main : H1 → H2 → OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 326
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2_H2_R1
