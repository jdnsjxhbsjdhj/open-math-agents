import OMAReductions.R_OeisA234694_conjecture_5_R1

/-!
Split tail 6000 < n at n = 7000.
-/

namespace OMA.R_OeisA234694_conjecture_5_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 7000 → ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) ∧
      Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

def H2 : Prop :=
  ∀ n : ℕ, 7000 < n → ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) ∧
      Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_5_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 7000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA234694_conjecture_5_R1_H2_R1
