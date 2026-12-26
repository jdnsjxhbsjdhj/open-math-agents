import OMAReductions.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1

/-!
Split tail 0 < c at c = 300.
-/

namespace OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ 300 → ∃ B : ℕ, ∀ x y m n : ℕ,
    2 ≤ x → 2 ≤ y →
    ((m = 4 ∧ n.Prime ∧ Odd n) ∨ (n = 4 ∧ m.Prime ∧ Odd m) ∨
      (m.Prime ∧ n.Prime ∧ Odd m ∧ Odd n ∧ m ≠ n)) →
    ¬ x ^ n ∣ y ^ m → ¬ y ^ m ∣ x ^ n → x ^ n = y ^ m + c → y ^ m ≤ B

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → ∃ B : ℕ, ∀ x y m n : ℕ,
    2 ≤ x → 2 ≤ y →
    ((m = 4 ∧ n.Prime ∧ Odd n) ∨ (n = 4 ∧ m.Prime ∧ Odd m) ∨
      (m.Prime ∧ n.Prime ∧ Odd m ∧ Odd n ∧ m ≠ n)) →
    ¬ x ^ n ∣ y ^ m → ¬ y ^ m ∣ x ^ n → x ^ n = y ^ m + c → y ^ m ≤ B

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 c hlo
  by_cases hle : c ≤ 300
  · exact h1 c hlo hle
  · exact h2 c (by omega)

end OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1_H2_R1
