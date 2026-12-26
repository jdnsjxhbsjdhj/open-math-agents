import OMAReductions.R_oeis_a075248_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a075248_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 1260 = 1 →
    (∀ d ∈ ({4, 9, 14} : Finset ℕ), ∀ u v : ℕ, u ∣ p * ((p + d) / 5) →
      v ∣ p * ((p + d) / 5) → ¬ d ∣ u + v) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (x * y + y * z + z * x)

-- Helper theorems: the identity wrapper, Ghermoul's classes, scaling, then `main`.

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 1260 = 1 →
    (∀ d ∈ ({4, 9, 14} : Finset ℕ), ∀ u v : ℕ, u ∣ p * ((p + d) / 5) →
      v ∣ p * ((p + d) / 5) → ¬ d ∣ u + v) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = p * (x * y + y * z + z * x)

-- Helper theorems: the identity wrapper, Ghermoul's classes, scaling, then `main`.

theorem main : H1 → H2 → OMA.R_oeis_a075248_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a075248_R1_H2_R1_H2_R1
