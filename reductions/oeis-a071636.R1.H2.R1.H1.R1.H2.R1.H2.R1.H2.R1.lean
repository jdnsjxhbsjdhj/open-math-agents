import OMAReductions.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a071636.R1.H2.R1.H1.R1.H2.R1.H2.R1 at k = 624 with explicit witnesses. -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1


private theorem block_475 (k : ℕ) (hlo : 475 ≤ k) (hhi : k ≤ 499) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_500 (k : ℕ) (hlo : 500 ≤ k) (hhi : k ≤ 524) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_525 (k : ℕ) (hlo : 525 ≤ k) (hhi : k ≤ 549) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_550 (k : ℕ) (hlo : 550 ≤ k) (hhi : k ≤ 574) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_575 (k : ℕ) (hlo : 575 ≤ k) (hhi : k ≤ 599) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_600 (k : ℕ) (hlo : 600 ≤ k) (hhi : k ≤ 624) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ k : ℕ, 474 < k → k ≤ 624 → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

def H2 : Prop := ∀ k : ℕ, 624 < k → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

theorem H1_holds : H1 := by
  intro k hlo hhi
  rcases Nat.lt_or_ge k 500 with g499 | g499
  · exact block_475 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 525 with g524 | g524
  · exact block_500 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 550 with g549 | g549
  · exact block_525 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 575 with g574 | g574
  · exact block_550 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 600 with g599 | g599
  · exact block_575 k (by omega) (by omega)
  exact block_600 k (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 624
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
