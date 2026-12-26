import OMAReductions.R_oeis_a237819_R1_H2_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → 53 ≤ q → q.Prime → (2*q+1).Prime → q < r →
    r.Prime → (2*r+1).Prime →
    (∀ t : ℕ, q < t → t < r → t.Prime → ¬(2*t+1).Prime) →
    ∀ m : ℕ, 2 ≤ m → m+q^2 < r^2+2 →
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ m ≤ p+2*q

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → 53 ≤ q → q.Prime → (2*q+1).Prime → q < r →
    r.Prime → (2*r+1).Prime →
    (∀ t : ℕ, q < t → t < r → t.Prime → ¬(2*t+1).Prime) →
    ∀ m : ℕ, 2 ≤ m → m+q^2 < r^2+2 →
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ m ≤ p+2*q

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1
