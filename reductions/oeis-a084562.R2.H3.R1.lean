import OMAReductions.R_oeis_a084562_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a084562_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → 20000 < n → 3 ≤ OMA.S_oeis_a084562.numPartitions n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → 20000 < n → 3 ≤ OMA.S_oeis_a084562.numPartitions n

theorem main : H1 → H2 → OMA.R_oeis_a084562_R2.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a084562_R2_H3_R1
