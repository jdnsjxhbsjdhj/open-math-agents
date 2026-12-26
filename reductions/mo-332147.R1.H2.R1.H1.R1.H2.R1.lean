import OMAReductions.R_mo_332147_R1_H2_R1_H1_R1

/-!
Split tail 6 < n at n = 306.
-/

namespace OMA.R_mo_332147_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 306 → n ≠ 7 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → n ≠ 7 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

theorem main : H1 → H2 → OMA.R_mo_332147_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_332147_R1_H2_R1_H1_R1_H2_R1
