import OMAReductions.R_OeisA135508_conjecture_R2_H2_R1_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_OeisA135508_conjecture_R2_H2_R1_H2_R1_H1_R1

open OeisA135508
open OMA.R_OeisA135508_conjecture_R2 (x_succ_mul_a divides_later target_of_noncoprime)

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → q.Prime → r.Prime → 23 ≤ q → q < r → r < q^2 →
    q % 3 = 1 → r % 3 = 2 → (q*r+2).Prime → ¬ r ∣ q^2+2 →
    (∀ s : ℕ, s.Prime → 7 ≤ s → s ≤ q*r → (q ∣ s+2 ∨ r ∣ s+2) →
      Nat.Coprime 60 (s-2) ∧ ∀ t : ℕ, t.Prime → 7 ≤ t → t+3 ≤ s →
        ¬ Nat.Coprime 60 (t-2) → Nat.Coprime (t+2) (s-2)) → False

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → q.Prime → r.Prime → 23 ≤ q → q < r → r < q^2 →
    q % 3 = 1 → r % 3 = 2 → (q*r+2).Prime → ¬ r ∣ q^2+2 →
    (∀ s : ℕ, s.Prime → 7 ≤ s → s ≤ q*r → (q ∣ s+2 ∨ r ∣ s+2) →
      Nat.Coprime 60 (s-2) ∧ ∀ t : ℕ, t.Prime → 7 ≤ t → t+3 ≤ s →
        ¬ Nat.Coprime 60 (t-2) → Nat.Coprime (t+2) (s-2)) → False

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_OeisA135508_conjecture_R2_H2_R1_H2_R1_H1_R1
