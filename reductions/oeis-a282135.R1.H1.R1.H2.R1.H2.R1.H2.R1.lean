import OMAReductions.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a282135.R1.H1.R1.H2.R1.H2.R1 at m = 831 with explicit witnesses. -/

namespace OMA.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1_H2_R1


private theorem block_757 (m : ℕ) (hlo : 757 ≤ m) (hhi : m ≤ 781) :
    Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
  · intro h0; exact ⟨3, 3, 751, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 5, 751, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 757, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 757, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 761, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 761, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 5, 761, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 7, 761, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 769, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 769, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 773, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 773, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 5, 773, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_782 (m : ℕ) (hlo : 782 ≤ m) (hhi : m ≤ 806) :
    Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 7, 773, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 7, 773, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨7, 7, 773, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 13, 773, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 787, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 787, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 5, 787, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 7, 787, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 7, 787, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 797, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 797, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 5, 797, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_807 (m : ℕ) (hlo : 807 ≤ m) (hhi : m ≤ 831) :
    Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m := by
  interval_cases m
  · intro h0; exact ⟨3, 7, 797, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 7, 797, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨7, 7, 797, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 809, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 811, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 811, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 5, 811, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 7, 811, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, 7, 811, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 821, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 823, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 3, 823, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 2, 827, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

def H1 : Prop := ∀ m : ℕ, 756 < m → m ≤ 831 → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

def H2 : Prop := ∀ m : ℕ, 831 < m → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  rcases Nat.lt_or_ge m 782 with g781 | g781
  · exact block_757 m (by omega) (by omega) h0
  rcases Nat.lt_or_ge m 807 with g806 | g806
  · exact block_782 m (by omega) (by omega) h0
  exact block_807 m (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hA hB m hlo h0
  by_cases hle : m ≤ 831
  · exact hA m (by omega) hle h0
  · exact hB m (by omega) h0

end OMA.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1_H2_R1
