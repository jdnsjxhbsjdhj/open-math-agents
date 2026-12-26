import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2

/-!
Split H1 at a = 300.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 0 < a → 0 < b → a.Coprime b →
    3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) ≤ a+b →
    a+b ≤ ((a*b*(a+b)).primeFactors.prod id)^2

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 0 < a → 0 < b → a.Coprime b →
    3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) ≤ a+b →
    a+b ≤ ((a*b*(a+b)).primeFactors.prod id)^2

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H1_R1
