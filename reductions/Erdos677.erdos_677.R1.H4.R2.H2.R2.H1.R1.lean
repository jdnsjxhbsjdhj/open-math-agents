import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H2.R2.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H1
-- Lean version: 4.33.1
-- Author: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H2.R2.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H1`):

Splits the distance-2 minimal dyadic-cell regime (`2 ≤ e`, `5 ≤ k`,
`k < 2 ^ (e + 1) ≤ 2 * k`, `m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2`)
into three disjoint subgoals:
1. `H1`: finite leaf regime `e = 2`, `5 ≤ k ≤ 7`, `n < 2048` (`n / 8 < 256`).
2. `H2`: large-`n` regime `e = 2`, `5 ≤ k ≤ 7`, `2048 ≤ n`.
3. `H3`: higher-exponent distance-2 minimal regime `3 ≤ e`, `8 ≤ k < 2 ^ (e + 1) ≤ 2 * k`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1

/-- Finite `e = 2` distance-2 minimal-cell leaf (`5 ≤ k ≤ 7`, `n < 2048`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → n < 2048 → n + k + 9 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 2 →
    (m + k) / 8 = n / 8 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-`n` `e = 2` distance-2 minimal-cell regime (`5 ≤ k ≤ 7`, `2048 ≤ n`). -/
def H2 : Prop :=
  ∀ n m k : ℕ, 5 ≤ k → k ≤ 7 → 2048 ≤ n → n + k + 9 ≤ m →
    n / 4 < (n + k) / 4 → m / 4 < (m + k) / 4 →
    n / 8 = (n + k) / 8 →
    m / 8 = n / 8 + 2 →
    (m + k) / 8 = n / 8 + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Higher-exponent distance-2 minimal-cell regime (`3 ≤ e`, `8 ≤ k < 2 ^ (e + 1) ≤ 2 * k`). -/
def H3 : Prop :=
  ∀ n m k e : ℕ, 8 ≤ k → 3 ≤ e → n + k + 2 ^ (e + 1) + 1 ≤ m →
    k < 2 ^ (e + 1) → 2 ^ (e + 1) ≤ 2 * k →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    2 ^ (e + 1) + k + 1 ≤ m - n → m - n ≤ 2 * 2 ^ (e + 1) + k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H1 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2.H1
  try dsimp only
  intro n m k e hk he2 hgap hkB hB2k hnq hmq hndiv hmdiv hmkdiv hlo hhi
  rcases (show e = 2 ∨ 3 ≤ e by omega) with rfl | he3
  · have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    have h23 : (2 : ℕ) ^ (2 + 1) = 8 := by norm_num
    rw [h22] at hnq hmq
    rw [h23] at hgap hkB hndiv hmdiv hmkdiv
    have hk7 : k ≤ 7 := by omega
    have hgap9 : n + k + 9 ≤ m := by omega
    rcases lt_or_ge n 2048 with hn_lt | hn_ge
    · exact h1 n m k hk hk7 hn_lt hgap9 hnq hmq hndiv hmdiv hmkdiv
    · exact h2 n m k hk hk7 hn_ge hgap9 hnq hmq hndiv hmdiv hmkdiv
  · have hB16 : 16 ≤ 2 ^ (e + 1) := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hk8 : 8 ≤ k := by omega
    exact h3 n m k e hk8 he3 hgap hkB hB2k hnq hmq hndiv hmdiv hmkdiv hlo hhi

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1
