import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 300 → 1 < m → Odd m → p.Prime → Odd p → p.Coprime m →
    (sigma 1 m)%2 = 0 →
    (p%4 = 3 → m%4 = 3) →
    (p%4 = 1 → (m%4 = 1 ↔ (sigma 1 m)%4 = 0)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

def H2 : Prop :=
  ∀ m p : ℕ, 300 < m → 1 < m → Odd m → p.Prime → Odd p → p.Coprime m →
    (sigma 1 m)%2 = 0 →
    (p%4 = 3 → m%4 = 3) →
    (p%4 = 1 → (m%4 = 1 ↔ (sigma 1 m)%4 = 0)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 m p
  by_cases hle : m ≤ 300
  · exact h1 m p hle
  · exact h2 m p (by omega)

end OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H2_R1
