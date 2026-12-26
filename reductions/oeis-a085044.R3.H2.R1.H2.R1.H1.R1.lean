import OMAReductions.R_oeis_a085044_R3_H2_R1_H2_R1

/-!
Split H1 at s = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → Odd s →
    (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2+b).Coprime s ∧
      (2 : ℕ).divisors.card + b.divisors.card = (2+b).divisors.card) →
    (¬ ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧
      p^(2*j) + r = 2^(2*j+1)*q ∧ s = p^j*w) →
    ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2 + k).divisors.card

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → Odd s →
    (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2+b).Coprime s ∧
      (2 : ℕ).divisors.card + b.divisors.card = (2+b).divisors.card) →
    (¬ ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧
      p^(2*j) + r = 2^(2*j+1)*q ∧ s = p^j*w) →
    ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2 + k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H1_R1
