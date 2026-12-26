import OMAReductions.R_OeisA197630_conjecture_R2_H3_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_OeisA197630_conjecture_R2_H3_R1_H1_R1

open OeisA197630

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 1000 ≤ p → p % 12 = 1 → ((p + 1) / 2).Prime →
    p % 9 ≠ 7 → p % 25 < 21 → p % 49 < 43 →
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p) →
    ¬ (lerchQuotient p).Prime

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 1000 ≤ p → p % 12 = 1 → ((p + 1) / 2).Prime →
    p % 9 ≠ 7 → p % 25 < 21 → p % 49 < 43 →
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p) →
    ¬ (lerchQuotient p).Prime

theorem main : H1 → H2 → OMA.R_OeisA197630_conjecture_R2_H3_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA197630_conjecture_R2_H3_R1_H1_R1
