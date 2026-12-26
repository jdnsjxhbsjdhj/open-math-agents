import OMAReductions.R_oeis_a085044_R3_H2_R1_H1_R1

/-!
Split H2 at t = 300.
-/

namespace OMA.R_oeis_a085044_R3_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t a : ℕ, t ≤ 300 → 2 ≤ t → Odd a →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1 + p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ a^2 = p^(2*t)*u) →
    (¬ ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime a ∧ r.Coprime a ∧
      r.divisors.card = 8 ∧ 1 + r = 2^(4*t+2)*q^2) →
    (¬ ∃ x p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧
      p.Coprime a ∧ q.Coprime a ∧ x.Coprime a ∧
      (x^2).divisors.card = 2*t + 5 ∧ 2^t + p = x ∧ x + 2^t = q) →
    (t = 2 → ¬ (3*5*41 : ℕ).Coprime a ∧ ¬ (5*17*53*67 : ℕ).Coprime a ∧
      ¬ (13*41*109*241 : ℕ).Coprime a ∧ ¬ (5*353*997 : ℕ).Coprime a) →
    (t = 3 → ¬ (5*281*419 : ℕ).Coprime a ∧ ¬ (3*7*11*13*107 : ℕ).Coprime a) →
    (t = 4 → ¬ (5*13 : ℕ).Coprime a ∧ ¬ (3*17 : ℕ).Coprime a) →
    (t = 7 → ¬ (5*23*37 : ℕ).Coprime a ∧ ¬ (13*17*43 : ℕ).Coprime a) →
    ∃ k : ℕ, 1 ≤ k ∧ (4^t*a^2).divisors.card + k.divisors.card = (4^t*a^2 + k).divisors.card

def H2 : Prop :=
  ∀ t a : ℕ, 300 < t → 2 ≤ t → Odd a →
    (¬ ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 ≠ p ∧ 2 ≠ q ∧ p ≠ q ∧
      1 + p^2 = 2*q ∧ 0 < u ∧ (2*p*q).Coprime u ∧ a^2 = p^(2*t)*u) →
    (¬ ∃ q r : ℕ, q.Prime ∧ Odd q ∧ Odd r ∧ q.Coprime a ∧ r.Coprime a ∧
      r.divisors.card = 8 ∧ 1 + r = 2^(4*t+2)*q^2) →
    (¬ ∃ x p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧
      p.Coprime a ∧ q.Coprime a ∧ x.Coprime a ∧
      (x^2).divisors.card = 2*t + 5 ∧ 2^t + p = x ∧ x + 2^t = q) →
    (t = 2 → ¬ (3*5*41 : ℕ).Coprime a ∧ ¬ (5*17*53*67 : ℕ).Coprime a ∧
      ¬ (13*41*109*241 : ℕ).Coprime a ∧ ¬ (5*353*997 : ℕ).Coprime a) →
    (t = 3 → ¬ (5*281*419 : ℕ).Coprime a ∧ ¬ (3*7*11*13*107 : ℕ).Coprime a) →
    (t = 4 → ¬ (5*13 : ℕ).Coprime a ∧ ¬ (3*17 : ℕ).Coprime a) →
    (t = 7 → ¬ (5*23*37 : ℕ).Coprime a ∧ ¬ (13*17*43 : ℕ).Coprime a) →
    ∃ k : ℕ, 1 ≤ k ∧ (4^t*a^2).divisors.card + k.divisors.card = (4^t*a^2 + k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 t a
  by_cases hle : t ≤ 300
  · exact h1 t a hle
  · exact h2 t a (by omega)

end OMA.R_oeis_a085044_R3_H2_R1_H1_R1_H2_R1
