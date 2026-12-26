import OMAReductions.R_OeisA228425_conjecture_3_R1

/-!
Split H2 interval 4 < m at m = 304.
-/

namespace OMA.R_OeisA228425_conjecture_3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 4 < m → m ≤ 304 → ¬ m ≡ 4 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 4 x + Nat.polygonalNumber m y)

def H2 : Prop :=
  ∀ m : ℕ, 304 < m → ¬ m ≡ 4 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 4 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 304
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA228425_conjecture_3_R1_H2_R1
