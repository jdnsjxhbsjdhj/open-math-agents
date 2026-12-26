import OMAReductions.R_Rule30_centerColumn_frequency_half_R1_H2_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * (∑ n ∈ Finset.range N,
      if (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ)))) then (1 : ℤ) else 0) ≤ (N : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * (∑ n ∈ Finset.range N,
      if (List.range n).all (fun t => !(Rule30.state t ((n : ℤ) - 1 - (t : ℤ)))) then (1 : ℤ) else 0) ≤ (N : ℤ)

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H2_R1
