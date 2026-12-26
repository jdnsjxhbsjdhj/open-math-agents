import OMAReductions.R_oeis_a307812_R1

/-!
Split H1 at t = 300.
-/

namespace OMA.R_oeis_a307812_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → (∃ n : ℕ, 0 < n ∧ t = n * (n + 1) / 2 ∧ 0 ∉ Nat.digits 10 t ∧
      (Nat.digits 10 t).prod = n) → t = 1 ∨ t = 15

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → (∃ n : ℕ, 0 < n ∧ t = n * (n + 1) / 2 ∧ 0 ∉ Nat.digits 10 t ∧
      (Nat.digits 10 t).prod = n) → t = 1 ∨ t = 15

theorem main : H1 → H2 → OMA.R_oeis_a307812_R1.H1 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_oeis_a307812_R1_H1_R1
