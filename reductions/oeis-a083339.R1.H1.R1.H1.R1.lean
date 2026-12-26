import OMAReductions.R_oeis_a083339_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a083339_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1_H1_R1.H1 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_oeis_a083339_R1_H1_R1_H1_R1
