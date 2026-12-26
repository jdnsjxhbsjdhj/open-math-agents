import OMAReductions.R_oeis_a386888_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a386888_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 905 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 905 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n

theorem main : H1 → H2 → OMA.R_oeis_a386888_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a386888_R1_H1_R1
