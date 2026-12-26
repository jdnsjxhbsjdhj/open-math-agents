import OMAReductions.R_Erdos675_erdos_675_parts_i_R1_H2_R1

/-!
Split tail 25 ≤ n at n = 325.
-/

namespace OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 25 ≤ n → n ≤ 325 → (∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (a = 1 ∨ a.Prime) → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)) →
    ∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)

def H2 : Prop :=
  ∀ n : ℕ, 325 < n → (∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (a = 1 ∨ a.Prime) → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)) →
    ∃ shift : ℕ, 0 < shift ∧ n.factorial ^ 2 ∣ shift ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) →
      ∀ q : ℕ, q.Prime → q % 4 = 3 → n < q → Even ((a + shift).factorization q)

theorem main : H1 → H2 → OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 325
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R1_H2_R1
