import OMAReductions.R_mse_1022617_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_mse_1022617_R1_H2_R1

open OMA.S_mse_1022617

def H1 : Prop :=
  ∀ r j : ℕ, r ≤ 300 → ∀ a : ℕ → ℕ → ℕ, ∀ L : ℕ → ℕ,
    0 < r → 0 < j → j < L r →
    (∀ i < L 0, a 0 i=Nat.nth Nat.Prime i) →
    (∀ t < r, ∀ i < L (t+1), ∃ b < L t, i < b ∧ a t i ≤ a t b ∧
      (∀ u, i < u → u < b → a t u < a t i) ∧ a (t+1) i=a t b-a t i) →
    (∀ i, 0 < i → i < j → a r i=0) → a r j ≤ 2

def H2 : Prop :=
  ∀ r j : ℕ, 300 < r → ∀ a : ℕ → ℕ → ℕ, ∀ L : ℕ → ℕ,
    0 < r → 0 < j → j < L r →
    (∀ i < L 0, a 0 i=Nat.nth Nat.Prime i) →
    (∀ t < r, ∀ i < L (t+1), ∃ b < L t, i < b ∧ a t i ≤ a t b ∧
      (∀ u, i < u → u < b → a t u < a t i) ∧ a (t+1) i=a t b-a t i) →
    (∀ i, 0 < i → i < j → a r i=0) → a r j ≤ 2

theorem main : H1 → H2 → OMA.R_mse_1022617_R1.H2 := by
  intro h1 h2 r j
  by_cases hle : r ≤ 300
  · exact h1 r j hle
  · exact h2 r j (by omega)

end OMA.R_mse_1022617_R1_H2_R1
