import OMAReductions.R_oeis_a303389_R1_H2_R1_H2_R1

/-!
Split tail 1000000000 < n at n = 1000001000.
-/

namespace OMA.R_oeis_a303389_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n ≤ 1000001000 → n%25 ≠ 6 →
    ∀ c d p q r : ℕ, 5^c+5^d ≤ n →
      4*n+1 - 4*(5^c+5^d) = p*q*r →
      p.Prime → q.Prime → p%4 = 3 → q%4 = 3 → p < q → 4*n+1 < p^3 →
      r < p → (∃ x y : ℕ, r=x^2+y^2) →
      ∃ i j : ℕ, 5^i+5^j ≤ n ∧ ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ p →
        Even (padicValNat t (4*n+1-4*(5^i+5^j)))

def H2 : Prop :=
  ∀ n : ℕ, 1000001000 < n → n%25 ≠ 6 →
    ∀ c d p q r : ℕ, 5^c+5^d ≤ n →
      4*n+1 - 4*(5^c+5^d) = p*q*r →
      p.Prime → q.Prime → p%4 = 3 → q%4 = 3 → p < q → 4*n+1 < p^3 →
      r < p → (∃ x y : ℕ, r=x^2+y^2) →
      ∃ i j : ℕ, 5^i+5^j ≤ n ∧ ∀ t : ℕ, t.Prime → t%4 = 3 → t ≤ p →
        Even (padicValNat t (4*n+1-4*(5^i+5^j)))

theorem main : H1 → H2 → OMA.R_oeis_a303389_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1000001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a303389_R1_H2_R1_H2_R1_H2_R1
