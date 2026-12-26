import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    500 ≤ q - p →
    (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →
    q - p ≤ 2 * p.sqrt →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → 4111 ≤ p → p.Prime → q.Prime → p < q →
    (∀ m : ℕ, p < m → m < q → ¬ m.Prime) →
    500 ≤ q - p →
    (Nat.log 2 (p + 1)) ^ 2 < q - p - 1 →
    q - p ≤ 2 * p.sqrt →
    (q - p - 1) ^ 2 ≤ (Nat.log 2 (p + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R2_H1_R1
