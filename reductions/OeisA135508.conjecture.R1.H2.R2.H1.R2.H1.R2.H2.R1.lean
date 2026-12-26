import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2
import Mathlib

/-! Threshold split of H2 of OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.R2 at q = 2198 with explicit witnesses. -/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2_H2_R1


private theorem block_2049 (q : ℕ) (hlo : 2049 ≤ q) (hhi : q ≤ 2073) :
    q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_2074 (q : ℕ) (hlo : 2074 ≤ q) (hhi : q ≤ 2098) :
    q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_2099 (q : ℕ) (hlo : 2099 ≤ q) (hhi : q ≤ 2123) :
    q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_2124 (q : ℕ) (hlo : 2124 ≤ q) (hhi : q ≤ 2148) :
    q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_2149 (q : ℕ) (hlo : 2149 ≤ q) (hhi : q ≤ 2173) :
    q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_2174 (q : ℕ) (hlo : 2174 ≤ q) (hhi : q ≤ 2198) :
    q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime := by
  interval_cases q
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ q : ℕ, 2048 < q → q ≤ 2198 → q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime

def H2 : Prop := ∀ q : ℕ, 2198 < q → q ≤ 100000000 → q.Prime → q % 6 = 5 → ∃ k : ℕ, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime

theorem H1_holds : H1 := by
  intro q hlo hhi h0 h1 h2
  rcases Nat.lt_or_ge q 2074 with g2073 | g2073
  · exact block_2049 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 2099 with g2098 | g2098
  · exact block_2074 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 2124 with g2123 | g2123
  · exact block_2099 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 2149 with g2148 | g2148
  · exact block_2124 q (by omega) (by omega) h0 h1 h2
  rcases Nat.lt_or_ge q 2174 with g2173 | g2173
  · exact block_2149 q (by omega) (by omega) h0 h1 h2
  exact block_2174 q (by omega) (by omega) h0 h1 h2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2.H2 := by
  intro hA hB q hlo h0 h1 h2
  by_cases hle : q ≤ 2198
  · exact hA q (by omega) hle h0 h1 h2
  · exact hB q (by omega) h0 h1 h2

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2_H2_R1
