import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 interval 60000 < n at n = 80000.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 60000 < n → n ≤ 80000 → n ≤ 100000 → n ∉ ([61943] : List ℕ) → 0 < OeisA231577.a n

def H2 : Prop :=
  ∀ n : ℕ, 80000 < n → n ≤ 100000 → n ∉ ([61943] : List ℕ) → 0 < OeisA231577.a n

theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 80000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1
