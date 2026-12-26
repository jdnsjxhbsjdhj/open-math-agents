import OMAReductions.R_oeis_a280455_R1

/-!
Split H1 interval 0 < n at n = 500000000.
-/

namespace OMA.R_oeis_a280455_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 500000000 → n ≤ 1000000000 →
    ∃ x y z : ℕ, 0 < z ∧
      n = x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 + Fintype.card (Nat.Partition z)

def H2 : Prop :=
  ∀ n : ℕ, 500000000 < n → n ≤ 1000000000 →
    ∃ x y z : ℕ, 0 < z ∧
      n = x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 + Fintype.card (Nat.Partition z)

theorem main : H1 → H2 → OMA.R_oeis_a280455_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 500000000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a280455_R1_H1_R1
