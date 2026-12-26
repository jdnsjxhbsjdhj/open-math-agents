import OMAReductions.R_oeis_a386888_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a386888_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → 1466 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + v = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → 1466 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + v = n

theorem main : H1 → H2 → OMA.R_oeis_a386888_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a386888_R1_H2_R1
