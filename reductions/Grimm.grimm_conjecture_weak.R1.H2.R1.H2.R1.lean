import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1

/-!
Split H2 at j = 300.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1.H2 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1
