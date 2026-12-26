import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1

/-!
Split H3 interval 100000000 < n at n = 550000000.
-/

namespace OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 550000000 → n ≤ 1000000000 → n % 4 = 2 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

def H2 : Prop :=
  ∀ n : ℕ, 550000000 < n → n ≤ 1000000000 → n % 4 = 2 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

theorem main : H1 → H2 → OMA.R_oeis_a343411_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 550000000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H3_R1
