import OMAReductions.R_oeis_a239328_R1_H2_R1

/-!
Split tail 24 < n at n = 324.
-/

namespace OMA.R_oeis_a239328_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 24 < n → n ≤ 324 → ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 324 < n → ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a239328_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 324
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a239328_R1_H2_R1_H2_R1
