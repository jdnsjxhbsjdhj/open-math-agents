import OMAReductions.R_OeisA238902_conjecture_2_R1

/-!
Split tail 5000 < n at n = 6000.
-/

namespace OMA.R_OeisA238902_conjecture_2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 6000 → ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 6000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA238902_conjecture_2_R1_H2_R1
