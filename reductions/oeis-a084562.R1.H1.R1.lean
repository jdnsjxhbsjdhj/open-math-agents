import OMAReductions.R_oeis_a084562_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a084562_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → n ≤ 2000 →
    (OMA.S_oeis_a084562.numPartitions n ≤ 2 ↔
      n ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → n ≤ 2000 →
    (OMA.S_oeis_a084562.numPartitions n ≤ 2 ↔
      n ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a084562_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a084562_R1_H1_R1
