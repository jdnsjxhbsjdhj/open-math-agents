import OMAReductions.R_oeis_a023037_R1

open OMA.S_oeis_a023037

namespace OMA.R_oeis_a023037_R1_H2_R1

/-- Exact minimality of the Bell period modulo `p = 2` (`a(2) = 3`) and `p = 3` (`a(3) = 13`). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ 3 → ∀ d : ℕ, 1 ≤ d → d < aSeq p →
    ∃ n : ℕ, ¬ (bell (n + d) ≡ bell n [MOD p])

/-- Minimality of the Bell period modulo primes `p ≥ 5`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → ∀ d : ℕ, 1 ≤ d → d < aSeq p →
    ∃ n : ℕ, ¬ (bell (n + d) ≡ bell n [MOD p])

theorem main : H1 → H2 → OMA.R_oeis_a023037_R1.H2 := by
  intro h1 h2 p hp d hd1 hd2
  by_cases hle : p ≤ 3
  · exact h1 p hp hle d hd1 hd2
  · have hp5 : 5 ≤ p := by
      have hp2 := hp.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      omega
    exact h2 p hp hp5 d hd1 hd2

end OMA.R_oeis_a023037_R1_H2_R1
