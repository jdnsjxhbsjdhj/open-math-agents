import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1

/-!
Split tail 1 ≤ k at k = 10.
-/

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1

open Filter Finset Erdos950
open scoped Topology Asymptotics Nat.Prime BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → (k : ℝ) * (∑ i ∈ range M, f (Nat.nth Nat.Prime i)) ≤ ((k + 1 : ℕ) : ℝ) * (M : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → (k : ℝ) * (∑ i ∈ range M, f (Nat.nth Nat.Prime i)) ≤ ((k + 1 : ℕ) : ℝ) * (M : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1
