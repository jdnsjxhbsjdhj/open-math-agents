import OMAReductions.R_mo_152889_R2_H1_R1

/-!
Split H2 at n = 0.
-/

namespace OMA.R_mo_152889_R2_H1_R1_H2_R1

open OMA.S_mo_152889

def H1 : Prop :=
  ∀ n : ℤ, n ≤ 0 → Odd n → n % 3 = 1 →
    ¬ (((n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) ∧
       (n % 13 = 0 ∨ n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11) ∧ ¬ 91 ∣ n) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧
       (n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11)) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6))) →
    (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

def H2 : Prop :=
  ∀ n : ℤ, 0 < n → Odd n → n % 3 = 1 →
    ¬ (((n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) ∧
       (n % 13 = 0 ∨ n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11) ∧ ¬ 91 ∣ n) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧
       (n % 13 = 2 ∨ n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 7 ∨
         n % 13 = 8 ∨ n % 13 = 11)) ∨
     ((n % 5 = 2 ∨ n % 5 = 3) ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6))) →
    (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

theorem main : H1 → H2 → OMA.R_mo_152889_R2_H1_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 0
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_152889_R2_H1_R1_H2_R1
