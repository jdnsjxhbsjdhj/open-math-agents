import OMAReductions.R_oeis_a073411_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a073411.R2.H2.R1.H2.R1.H2.R1 at r = 905 with explicit witnesses. -/

namespace OMA.R_oeis_a073411_R2_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_756 (r : ℕ) (hlo : 756 ≤ r) (hhi : r ≤ 780) :
    r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨11, 1511, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_781 (r : ℕ) (hlo : 781 ≤ r) (hhi : r ≤ 805) :
    r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨11, 1583, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_806 (r : ℕ) (hlo : 806 ≤ r) (hhi : r ≤ 830) :
    r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨17, 1637, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_831 (r : ℕ) (hlo : 831 ≤ r) (hhi : r ≤ 855) :
    r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨11, 1667, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_856 (r : ℕ) (hlo : 856 ≤ r) (hhi : r ≤ 880) :
    r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_881 (r : ℕ) (hlo : 881 ≤ r) (hhi : r ≤ 905) :
    r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r := by
  interval_cases r
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨41, 1733, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ r : ℕ, 755 < r → r ≤ 905 → r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

def H2 : Prop := ∀ r : ℕ, 905 < r → r.Prime → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

theorem H1_holds : H1 := by
  intro r hlo hhi h0 h1 h2 h3
  rcases Nat.lt_or_ge r 781 with g780 | g780
  · exact block_756 r (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge r 806 with g805 | g805
  · exact block_781 r (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge r 831 with g830 | g830
  · exact block_806 r (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge r 856 with g855 | g855
  · exact block_831 r (by omega) (by omega) h0 h1 h2 h3
  rcases Nat.lt_or_ge r 881 with g880 | g880
  · exact block_856 r (by omega) (by omega) h0 h1 h2 h3
  exact block_881 r (by omega) (by omega) h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a073411_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB r hlo h0 h1 h2 h3
  by_cases hle : r ≤ 905
  · exact hA r (by omega) hle h0 h1 h2 h3
  · exact hB r (by omega) h0 h1 h2 h3

end OMA.R_oeis_a073411_R2_H2_R1_H2_R1_H2_R1_H2_R1
