import OMAReductions.R_mo_390539_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_mo_390539_R1_H2_R1

open OMA.S_mo_390539

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 2 < k → ∀ f : (Fin k → ℕ) → ℤ,
    ∃ N v : ℕ, 0 < N ∧ k ∣ N ∧ v < N ∧ ∃ r : ℤ,
      ∀ a : Fin k → ℕ, StrictMono a → (∀ i, a i < N) → v ∈ Set.range a →
        f a % (M k N : ℤ) ≠ r % (M k N : ℤ)

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 2 < k → ∀ f : (Fin k → ℕ) → ℤ,
    ∃ N v : ℕ, 0 < N ∧ k ∣ N ∧ v < N ∧ ∃ r : ℤ,
      ∀ a : Fin k → ℕ, StrictMono a → (∀ i, a i < N) → v ∈ Set.range a →
        f a % (M k N : ℤ) ≠ r % (M k N : ℤ)

theorem main : H1 → H2 → OMA.R_mo_390539_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_mo_390539_R1_H2_R1
