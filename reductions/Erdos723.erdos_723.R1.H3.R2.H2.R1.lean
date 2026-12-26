import OMAReductions.R_Erdos723_erdos_723_R1_H3_R2

/-!
Split tail 12 ≤ n at n = 312.
-/

namespace OMA.R_Erdos723_erdos_723_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 312 → ¬ IsPrimePow n → (n % 4 = 1 ∨ n % 4 = 2) →
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

def H2 : Prop :=
  ∀ n : ℕ, 312 < n → ¬ IsPrimePow n → (n % 4 = 1 ∨ n % 4 = 2) →
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) →
    ∀ B : Fin (n ^ 2) → Fin (n + 1) → Fin n,
      ¬ (∀ x y i j, i ≠ j → B x i = B y i → B x j = B y j → x = y)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_R1_H3_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 312
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos723_erdos_723_R1_H3_R2_H2_R1
