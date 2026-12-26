import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 100000 ≤ p →
    2 * ((Arxiv.«2501.03234».S p : ℤ) : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
    4 * (p : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
      2 * (p : ℤ) < Arxiv.«2501.03234».S p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 100000 ≤ p →
    2 * ((Arxiv.«2501.03234».S p : ℤ) : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
    4 * (p : ℚ) < ∑ a ∈ (Ico 1 p).filter Odd, (p : ℚ) / a →
      2 * (p : ℤ) < Arxiv.«2501.03234».S p

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1
