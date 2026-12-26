import OMAReductions.R_oeis_a050216_R1

namespace OMA.R_oeis_a050216_R1_H2_R1

open OMA.S_oeis_a050216

/-- Four strictly ordered primes in `(pr(n)^2, pr(n+1)^2)` certify `4 ≤ a(n)` for every `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∃ q₁ q₂ q₃ q₄ : ℕ,
      q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧
      q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      pr n ^ 2 < q₁ ∧ q₄ < pr (n + 1) ^ 2) →
    4 ≤ a n

/-- Existential four-prime formulation of Brocard's tail `n > 200` without `Set.ncard`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    ∃ q₁ q₂ q₃ q₄ : ℕ,
      q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧
      q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      pr n ^ 2 < q₁ ∧ q₄ < pr (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a050216_R1.H2 := by
  intro h1 h2 n hn
  exact h1 n (by omega) (h2 n hn)

end OMA.R_oeis_a050216_R1_H2_R1
