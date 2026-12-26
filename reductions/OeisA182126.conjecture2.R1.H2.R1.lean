import OMAReductions.R_OeisA182126_conjecture2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA182126_conjecture2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → 10000 < Nat.nth Nat.Prime (k + 2) →
    (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → 10000 < Nat.nth Nat.Prime (k + 2) →
    (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)

theorem main : H1 → H2 → OMA.R_OeisA182126_conjecture2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_OeisA182126_conjecture2_R1_H2_R1
