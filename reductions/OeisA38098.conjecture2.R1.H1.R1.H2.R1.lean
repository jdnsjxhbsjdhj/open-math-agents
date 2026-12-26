import OMAReductions.R_OeisA38098_conjecture2_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA38098_conjecture2_R1_H1_R1_H2_R1

open OMA.R_OeisA38098_conjecture2_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 1 ≤ m → 1 ≤ n → ¬ Nat.Coprime m n → ¬ m ∣ n → ¬ n ∣ m →
    (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) → m = n

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 1 ≤ m → 1 ≤ n → ¬ Nat.Coprime m n → ¬ m ∣ n → ¬ n ∣ m →
    (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) → m = n

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R1_H1_R1.H2 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_OeisA38098_conjecture2_R1_H1_R1_H2_R1
