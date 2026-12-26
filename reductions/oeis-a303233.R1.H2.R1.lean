import OMAReductions.R_oeis_a303233_R1

namespace OMA.R_oeis_a303233_R1_H2_R1

/-- Initial range `1 < n ≤ 40`, certified by power-of-two shifts leaving `4 * m + 1` equal to `1` or a `1 mod 4` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 40 → ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧
    let m := n - (2 ^ c + 2 ^ d)
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

/-- Remaining open range `40 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → ∃ c d : ℕ, 2 ^ c + 2 ^ d ≤ n ∧
    let m := n - (2 ^ c + 2 ^ d)
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem main : H1 → H2 → OMA.R_oeis_a303233_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 40
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a303233_R1_H2_R1
