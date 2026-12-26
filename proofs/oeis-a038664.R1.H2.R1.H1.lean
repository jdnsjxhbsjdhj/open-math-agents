import OMAReductions.R_oeis_a038664_R1_H2_R1
import Mathlib

private lemma odd_only_gap (n p : ℕ) (hp3 : 3 ≤ p)
    (hodd : ∀ k : ℕ, p < 2 * k + 1 → 2 * k + 1 < p + 2 * n → ¬ Nat.Prime (2 * k + 1)) :
    ∀ q : ℕ, p < q → q < p + 2 * n → ¬ Nat.Prime q := by
  intro q h1 h2 hqp
  rcases hqp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
  · omega
  · exact hodd k h1 h2 hqp

theorem OMA.solution : OMA.R_oeis_a038664_R1_H2_R1.H1 := by
  refine ⟨⟨265621, by norm_num, by norm_num, ?_⟩, odd_only_gap⟩
  apply odd_only_gap 41 265621 (by decide)
  intro k hk1 hk2
  have hlo : 132811 ≤ k := by omega
  have hhi : k ≤ 132850 := by omega
  interval_cases k <;> norm_num
