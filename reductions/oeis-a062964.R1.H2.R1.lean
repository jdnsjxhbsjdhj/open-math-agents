import OMAReductions.R_oeis_a062964_R1

namespace OMA.R_oeis_a062964_R1_H2_R1

open OMA.S_oeis_a062964

/-- Clears denominators and common `16^n` scaling in the Bailey-Crandall rational certificate inequality. -/
def H1 : Prop :=
  ∀ n k : ℕ, n ≤ k →
    (16 * (x k + 1 / 15) / 16 ^ k < ((⌊16 * x n⌋ : ℚ) + 1) / 16 ^ n ↔
     16 * (15 * x k + 1) < 15 * ((⌊16 * x n⌋ : ℚ) + 1) * 16 ^ (k - n))

/-- Division-free Bailey-Crandall digit-separation certificate using only relative power `16 ^ (k - n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, n ≤ k ∧
    16 * (15 * x k + 1) < 15 * ((⌊16 * x n⌋ : ℚ) + 1) * 16 ^ (k - n)

theorem main : H1 → H2 → OMA.R_oeis_a062964_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k, hnk, hlt⟩ := h2 n hn
  exact ⟨k, hnk, (h1 n k hnk).mpr hlt⟩

end OMA.R_oeis_a062964_R1_H2_R1
