import OMAReductions.R_oeis_a179295_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Threshold split of H2 of oeis-a179295.R1.H2.R1.H2.R1.H4.R1 at n = 41918 with explicit witnesses. -/

namespace OMA.R_oeis_a179295_R1_H2_R1_H2_R1_H4_R1_H2_R1


private theorem block_41769 (n : ℕ) (hlo : 41769 ≤ n) (hhi : n ≤ 41793) :
    n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_41794 (n : ℕ) (hlo : 41794 ≤ n) (hhi : n ≤ 41818) :
    n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨29, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_41819 (n : ℕ) (hlo : 41819 ≤ n) (hhi : n ≤ 41843) :
    n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_41844 (n : ℕ) (hlo : 41844 ≤ n) (hhi : n ≤ 41868) :
    n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_41869 (n : ℕ) (hlo : 41869 ≤ n) (hhi : n ≤ 41893) :
    n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩

private theorem block_41894 (n : ℕ) (hlo : 41894 ≤ n) (hhi : n ≤ 41918) :
    n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime := by
  interval_cases n
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨29, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ n : ℕ, 41768 < n → n ≤ 41918 → n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime

def H2 : Prop := ∀ n : ℕ, 41918 < n → n.Prime → ∃ q : ℕ, q.Prime ∧ (n + q + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 41794 with g41793 | g41793
  · exact block_41769 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 41819 with g41818 | g41818
  · exact block_41794 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 41844 with g41843 | g41843
  · exact block_41819 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 41869 with g41868 | g41868
  · exact block_41844 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 41894 with g41893 | g41893
  · exact block_41869 n (by omega) (by omega) h0
  exact block_41894 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_oeis_a179295_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro hA hB n hlo h0
  by_cases hle : n ≤ 41918
  · exact hA n (by omega) hle h0
  · exact hB n (by omega) h0

end OMA.R_oeis_a179295_R1_H2_R1_H2_R1_H4_R1_H2_R1
