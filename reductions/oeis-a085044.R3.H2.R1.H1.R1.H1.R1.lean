import OMAReductions.R_oeis_a085044_R3_H2_R1_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → ¬ 4 ∣ m.divisors.card →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1 + p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^2*u) →
    ¬ (3 : ℕ).Coprime m →
    ¬ (35 : ℕ).Coprime m →
    ¬ (65 : ℕ).Coprime m →
    ¬ (1189 : ℕ).Coprime m →
    ¬ (13 * 367 * 797 : ℕ).Coprime m →
    ¬ (37 * 743 * 1613 : ℕ).Coprime m →
    ¬ (89 * 101 * 659 * 773 : ℕ).Coprime m →
    ¬ (173 * 269 * 521 * 1231 : ℕ).Coprime m →
    ¬ (61 * 1493 * 2357 : ℕ).Coprime m →
    ∃ k : ℕ, 1 ≤ k ∧ (4*m).divisors.card + k.divisors.card = (4*m + k).divisors.card

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → ¬ 4 ∣ m.divisors.card →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1 + p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ m = p^2*u) →
    ¬ (3 : ℕ).Coprime m →
    ¬ (35 : ℕ).Coprime m →
    ¬ (65 : ℕ).Coprime m →
    ¬ (1189 : ℕ).Coprime m →
    ¬ (13 * 367 * 797 : ℕ).Coprime m →
    ¬ (37 * 743 * 1613 : ℕ).Coprime m →
    ¬ (89 * 101 * 659 * 773 : ℕ).Coprime m →
    ¬ (173 * 269 * 521 * 1231 : ℕ).Coprime m →
    ¬ (61 * 1493 * 2357 : ℕ).Coprime m →
    ∃ k : ℕ, 1 ≤ k ∧ (4*m).divisors.card + k.divisors.card = (4*m + k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a085044_R3_H2_R1_H1_R1_H1_R1
