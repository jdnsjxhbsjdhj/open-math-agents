import OMAReductions.R_OeisA108866_conjecture_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_OeisA108866_conjecture_R2_H1_R1

open Finset OeisA108866

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3 < p →
    ∃ c : ℕ, 2 ≤ c ∧
      (∀ e : ℕ, 2 ≤ e → e < c →
        ¬ p ^ (3 * e) ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs) ∧
      ¬ p ^ (c + 1) ∣ ((p : ℚ) ^ c * ratExpression (p ^ c)).num.natAbs

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3 < p →
    ∃ c : ℕ, 2 ≤ c ∧
      (∀ e : ℕ, 2 ≤ e → e < c →
        ¬ p ^ (3 * e) ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs) ∧
      ¬ p ^ (c + 1) ∣ ((p : ℚ) ^ c * ratExpression (p ^ c)).num.natAbs

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA108866_conjecture_R2_H1_R1
