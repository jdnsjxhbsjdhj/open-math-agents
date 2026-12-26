import OMAReductions.R_Rule30_centerColumn_frequency_half_R1_H2_R1

/-!
Split H1 interval 1 ≤ k at k = 301.
-/

namespace OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * |∑ n ∈ Finset.range N,
      if (Nat.rec (motive := fun _ => ℤ → Bool) (fun z : ℤ => decide ((-z) % (n : ℤ) = 0)) (fun _ row => Rule30.step row) n) 0 then (1 : ℤ) else -1| ≤ (N : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * |∑ n ∈ Finset.range N,
      if (Nat.rec (motive := fun _ => ℤ → Bool) (fun z : ℤ => decide ((-z) % (n : ℤ) = 0)) (fun _ row => Rule30.step row) n) 0 then (1 : ℤ) else -1| ≤ (N : ℤ)

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1_H1_R1
