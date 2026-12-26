import OMAReductions.R_oeis_a078615_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a078615_R2_H2_R1

open ArithmeticFunction OMA.S_oeis_a078615

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 5 ≤ n.primeFactors.card → a n = sigma 1 n → n = 1 ∨ n = 1782

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 5 ≤ n.primeFactors.card → a n = sigma 1 n → n = 1 ∨ n = 1782

theorem main : H1 → H2 → OMA.R_oeis_a078615_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a078615_R2_H2_R1
