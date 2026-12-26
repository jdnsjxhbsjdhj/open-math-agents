import OMAReductions.R_oeis_a085044_R3_H2_R1_H2_R1

/-!
Split H2 at v = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ v s : ℕ, v ≤ 300 → 1 ≤ v → ¬ 4 ∣ (v + 1) → Odd s →
    (v = 2 → ¬ (3 : ℕ).Coprime s) →
    (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2^(2*v+1)+b).Coprime s ∧
      (2^(2*v+1)).divisors.card + b.divisors.card = (2^(2*v+1)+b).divisors.card) →
    (¬ ∃ p q j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      p.Coprime w ∧ q.Coprime w ∧ 1 + p^(2*j+1) = 2^(v+1)*q ∧ s = p^j*w) →
    (¬ ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧
      p^(2*j) + r = 2^((v+1)*(2*j+1))*q ∧ s = p^j*w) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*s^2).divisors.card + k.divisors.card =
      (2^(2*v+1)*s^2 + k).divisors.card

def H2 : Prop :=
  ∀ v s : ℕ, 300 < v → 1 ≤ v → ¬ 4 ∣ (v + 1) → Odd s →
    (v = 2 → ¬ (3 : ℕ).Coprime s) →
    (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2^(2*v+1)+b).Coprime s ∧
      (2^(2*v+1)).divisors.card + b.divisors.card = (2^(2*v+1)+b).divisors.card) →
    (¬ ∃ p q j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      p.Coprime w ∧ q.Coprime w ∧ 1 + p^(2*j+1) = 2^(v+1)*q ∧ s = p^j*w) →
    (¬ ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧
      p^(2*j) + r = 2^((v+1)*(2*j+1))*q ∧ s = p^j*w) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*s^2).divisors.card + k.divisors.card =
      (2^(2*v+1)*s^2 + k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 v s
  by_cases hle : v ≤ 300
  · exact h1 v s hle
  · exact h2 v s (by omega)

end OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H2_R1
