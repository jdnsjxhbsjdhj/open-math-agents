import OMAReductions.R_oeis_a354074_R1

namespace OMA.R_oeis_a354074_R1_H1_R1

/-- Initial factorials `3 ≤ k ≤ 8`, certified via distinct prime-power geometric-sum factorizations satisfying Hall's marriage condition. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 8 → ∃ (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) ∧ (∏ i, d i) = k.factorial ∧
    ∀ s : Finset (Fin r), s.card ≤ (s.biUnion fun i =>
      ((d i - 1).primeFactors.filter fun p =>
        ((p - 1) * d i + 1).primeFactors = {p})).card

/-- Remaining factorials `9 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k → ∃ (r : ℕ) (d : Fin r → ℕ),
    (∀ i, 2 ≤ d i) ∧ (∏ i, d i) = k.factorial ∧
    ∀ s : Finset (Fin r), s.card ≤ (s.biUnion fun i =>
      ((d i - 1).primeFactors.filter fun p =>
        ((p - 1) * d i + 1).primeFactors = {p})).card

theorem main : H1 → H2 → OMA.R_oeis_a354074_R1.H1 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 8
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a354074_R1_H1_R1
