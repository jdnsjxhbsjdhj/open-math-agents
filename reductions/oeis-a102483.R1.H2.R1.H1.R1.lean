import OMAReductions.R_oeis_a102483_R1_H2_R1

/-!
Split H1 interval 500000000 ≤ n at n = 500001000.
-/

namespace OMA.R_oeis_a102483_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 500000000 ≤ n → n ≤ 500001000 → ∀ w : List ℕ, (∀ d ∈ w, d ≤ 1) →
    (4 ^ (n + 1) - 1) / 3 ≠ 3 ^ w.length + 2 * Nat.ofDigits 3 w

def H2 : Prop :=
  ∀ n : ℕ, 500001000 < n → ∀ w : List ℕ, (∀ d ∈ w, d ≤ 1) →
    (4 ^ (n + 1) - 1) / 3 ≠ 3 ^ w.length + 2 * Nat.ofDigits 3 w

theorem main : H1 → H2 → OMA.R_oeis_a102483_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 500001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a102483_R1_H2_R1_H1_R1
