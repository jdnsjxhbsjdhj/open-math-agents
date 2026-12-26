import OMAReductions.R_OeisA238568_conjecture_4_R2

/-!
Split tail 5000 < n at n = 6000.
-/

namespace OMA.R_OeisA238568_conjecture_4_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 6000 → let total := Nat.primeCounting (n ^ 2)
    ∃ r : ℕ, r.Prime ∧ r < total ∧
      let p := Nat.nth Nat.Prime (total - r - 1)
      n ≤ p + 1 ∧ p + 1 < n ^ 2 ∧ n ∣ p + 1

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → let total := Nat.primeCounting (n ^ 2)
    ∃ r : ℕ, r.Prime ∧ r < total ∧
      let p := Nat.nth Nat.Prime (total - r - 1)
      n ≤ p + 1 ∧ p + 1 < n ^ 2 ∧ n ∣ p + 1

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_4_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 6000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA238568_conjecture_4_R2_H2_R1
