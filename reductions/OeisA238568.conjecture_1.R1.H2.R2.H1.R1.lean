import OMAReductions.R_OeisA238568_conjecture_1_R1_H2_R2

/-!
Split H1 interval 60 < n at n = 360.
-/

namespace OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 360 → (n : ℝ) / 4 <
      ∑ m ∈ (Ico 1 n).image (fun k => n ^ 2 - Nat.primeCounting (k * n)), vonMangoldt m

def H2 : Prop :=
  ∀ n : ℕ, 360 < n → (n : ℝ) / 4 <
      ∑ m ∈ (Ico 1 n).image (fun k => n ^ 2 - Nat.primeCounting (k * n)), vonMangoldt m

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 360
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1
