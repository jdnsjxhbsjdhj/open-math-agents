import OMAReductions.R_oeis_a062518_R1

namespace OMA.R_oeis_a062518_R1_H2_R1

open OMA.S_oeis_a062518

/-- Power-of-ten invariance: if `m ^ e` (`m ≥ 1`) is pandigital, then `(10 * m) ^ e` is also pandigital. -/
def H1 : Prop :=
  ∀ m e : ℕ, 1 ≤ m → Pandigital (m ^ e) → Pandigital ((10 * m) ^ e)

/-- Reduced tail for `e > 1000` restricted to the `63` listed bases not divisible by `10`. -/
def H2 : Prop :=
  ∀ q ∈ data, q.1 % 10 ≠ 0 → ∀ e : ℕ, 1000 < e → Pandigital (q.1 ^ e)

theorem main : H1 → H2 → OMA.R_oeis_a062518_R1.H2 := by
  intro h1 h2 q hq e he
  by_cases hmod : q.1 % 10 ≠ 0
  · exact h2 q hq hmod e he
  · have hmod0 : q.1 % 10 = 0 := by omega
    have hdec : ∀ p ∈ data, p.1 % 10 = 0 →
        p = (20, 168) ∨ p = (30, 106) ∨ p = (40, 84) ∨ p = (50, 65) ∨ p = (60, 64) := by
      decide
    rcases hdec q hq hmod0 with rfl | rfl | rfl | rfl | rfl
    · simpa using h1 2 e (by decide) (h2 (2, 168) (by decide) (by decide) e he)
    · simpa using h1 3 e (by decide) (h2 (3, 106) (by decide) (by decide) e he)
    · simpa using h1 4 e (by decide) (h2 (4, 84) (by decide) (by decide) e he)
    · simpa using h1 5 e (by decide) (h2 (5, 65) (by decide) (by decide) e he)
    · simpa using h1 6 e (by decide) (h2 (6, 64) (by decide) (by decide) e he)

end OMA.R_oeis_a062518_R1_H2_R1
