import OMAReductions.R_oeis_a033286_R1

namespace OMA.R_oeis_a033286_R1_H2_R1

/-- Certified four-prime representations for `3301 ≤ n ≤ 3315`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3300 < n → n ≤ 3315 →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = Nat.primeCounting p * p + Nat.primeCounting q * q +
        Nat.primeCounting r * r + Nat.primeCounting s * s

/-- Open tail above `3315`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3315 < n →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = Nat.primeCounting p * p + Nat.primeCounting q * q +
        Nat.primeCounting r * r + Nat.primeCounting s * s

theorem main : H1 → H2 → OMA.R_oeis_a033286_R1.H2 := by
  intro h1 h2 n hn _
  by_cases hle : n ≤ 3315
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a033286_R1_H2_R1
