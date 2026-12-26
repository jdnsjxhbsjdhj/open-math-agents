import OMAReductions.R_OeisA228425_conjecture_3_R1

/-!
Split H3 interval 6 < m at m = 306.
-/

namespace OMA.R_OeisA228425_conjecture_3_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 6 < m → m ≤ 306 → ¬ m ≡ 6 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 6 x + Nat.polygonalNumber m y)

def H2 : Prop :=
  ∀ m : ℕ, 306 < m → ¬ m ≡ 6 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 6 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_3_R1.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 306
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA228425_conjecture_3_R1_H3_R1
