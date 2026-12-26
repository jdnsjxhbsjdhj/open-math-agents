import OMAReductions.R_oeis_a333512_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a333512_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n b : ℕ, n ≤ 300 → n.Prime → 6 ≤ b → (b + 3)^4 ≤ n → n < b^5 →
    ¬ ∀ i < 4, ∃ a c m : ℕ,
      0 < a ∧ a < b + i ∧ c < b + i ∧ m < b + i ∧
        n = a * ((b + i)^4 + 1) + c * ((b + i)^3 + (b + i)) + m * (b + i)^2

def H2 : Prop :=
  ∀ n b : ℕ, 300 < n → n.Prime → 6 ≤ b → (b + 3)^4 ≤ n → n < b^5 →
    ¬ ∀ i < 4, ∃ a c m : ℕ,
      0 < a ∧ a < b + i ∧ c < b + i ∧ m < b + i ∧
        n = a * ((b + i)^4 + 1) + c * ((b + i)^3 + (b + i)) + m * (b + i)^2

theorem main : H1 → H2 → OMA.R_oeis_a333512_R1_H1_R1.H1 := by
  intro h1 h2 n b
  by_cases hle : n ≤ 300
  · exact h1 n b hle
  · exact h2 n b (by omega)

end OMA.R_oeis_a333512_R1_H1_R1_H1_R1
