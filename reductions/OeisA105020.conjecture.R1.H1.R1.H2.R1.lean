import OMAReductions.R_OeisA105020_conjecture_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m p q : ℕ, m ≤ 300 → p.Prime → p ≤ q → q.IsSemiprime → p + q = 4 * m →
    ∃ r s : ℕ, r.Prime ∧ r ≤ s ∧ (s.Prime ∨ s.IsSemiprime) ∧
      r + s = 4 * m ∧ q.minFac < s.minFac

def H2 : Prop :=
  ∀ m p q : ℕ, 300 < m → p.Prime → p ≤ q → q.IsSemiprime → p + q = 4 * m →
    ∃ r s : ℕ, r.Prime ∧ r ≤ s ∧ (s.Prime ∨ s.IsSemiprime) ∧
      r + s = 4 * m ∧ q.minFac < s.minFac

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 m p q
  by_cases h : m ≤ 300
  · exact h1 m p q h
  · exact h2 m p q (Nat.lt_of_not_ge h)

end OMA.R_OeisA105020_conjecture_R1_H1_R1_H2_R1
