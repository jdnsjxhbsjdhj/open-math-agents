import OMAReductions.R_oeis_a097588_R1_H2_R1

/-!
Split H4 at p = 300.
-/

namespace OMA.R_oeis_a097588_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 10000 < p →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 10000 < p →
    ∃ q : ℕ, 1 < q ∧ q < 8 * p ∧ (q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r →
      r ^ 2 ≤ primorial p - q → ¬ r ∣ primorial p - q)

theorem main : H1 → H2 → OMA.R_oeis_a097588_R1_H2_R1.H4 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a097588_R1_H2_R1_H4_R1
