import OMAReductions.R_OeisA80326_conjecture_R1_H2_R1

/-!
Split tail 5000 < M at M = 6000.
-/

namespace OMA.R_OeisA80326_conjecture_R1_H2_R1_H2_R1

open OeisA80326

def H1 : Prop :=
  ∀ M : ℕ, 5000 < M → M ≤ 6000 → ∃ n : ℕ, M < n ∧
    ∀ p : ℕ, p.Prime → p ≤ min (n / 6) (n / (Nat.log 16 n + 1)) → p ∣ a n

def H2 : Prop :=
  ∀ M : ℕ, 6000 < M → ∃ n : ℕ, M < n ∧
    ∀ p : ℕ, p.Prime → p ≤ min (n / 6) (n / (Nat.log 16 n + 1)) → p ∣ a n

theorem main : H1 → H2 → OMA.R_OeisA80326_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 6000
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_OeisA80326_conjecture_R1_H2_R1_H2_R1
