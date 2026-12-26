import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2

/-!
Split H2 at x = 300.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ x y n : ℕ, x ≤ 300 → 3 ≤ y → y < x → 5 ≤ n → Odd n → y ∣ x * (x + 1) →
    x ^ 2 + x + 1 = Goormaghtigh.repunit y n →
    x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191

def H2 : Prop :=
  ∀ x y n : ℕ, 300 < x → 3 ≤ y → y < x → 5 ≤ n → Odd n → y ∣ x * (x + 1) →
    x ^ 2 + x + 1 = Goormaghtigh.repunit y n →
    x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 x y n
  by_cases h : x ≤ 300
  · exact h1 x y n h
  · exact h2 x y n (Nat.lt_of_not_ge h)

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2_H2_R1
