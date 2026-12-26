import OMAReductions.R_OeisA262781_conjecture_2_R2_H2_R1

/-!
Split H2 interval 5948 < n at n = 6948.
-/

namespace OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5948 < n → n ≤ 6948 → (∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧
      n = p * (p - 1) + (x ^ 2 + z * z.totient)) →
    ∃ p q : ℕ, p < q ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient))

def H2 : Prop :=
  ∀ n : ℕ, 6948 < n → (∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧
      n = p * (p - 1) + (x ^ 2 + z * z.totient)) →
    ∃ p q : ℕ, p < q ∧
      (p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)) ∧
      (q.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = q * (q - 1) + (x ^ 2 + z * z.totient))

theorem main : H1 → H2 → OMA.R_OeisA262781_conjecture_2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 6948
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H2_R1
