import OMAReductions.R_oeis_a380974_R1_H2_R1
import Mathlib

private lemma scan_chunk1 :
    ∀ m ∈ Finset.Icc 167 375, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 167 ∨ m = 334 ∨ m = 667 ∨ m = 1000 ∨ m = 1001 := by decide +kernel

private lemma scan_chunk2 :
    ∀ m ∈ Finset.Icc 376 585, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 167 ∨ m = 334 ∨ m = 667 ∨ m = 1000 ∨ m = 1001 := by decide +kernel

private lemma scan_chunk3 :
    ∀ m ∈ Finset.Icc 586 795, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 167 ∨ m = 334 ∨ m = 667 ∨ m = 1000 ∨ m = 1001 := by decide +kernel

private lemma scan_chunk4 :
    ∀ m ∈ Finset.Icc 796 1001, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 167 ∨ m = 334 ∨ m = 667 ∨ m = 1000 ∨ m = 1001 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a380974_R1_H2_R1.H1 := by
  intro m hlo hhi hp
  have hcases : m = 167 ∨ m = 334 ∨ m = 667 ∨ m = 1000 ∨ m = 1001 := by
    by_cases h1 : m ≤ 375
    · exact scan_chunk1 m (Finset.mem_Icc.mpr ⟨hlo, h1⟩) hp
    · by_cases h2 : m ≤ 585
      · exact scan_chunk2 m (Finset.mem_Icc.mpr ⟨by omega, h2⟩) hp
      · by_cases h3 : m ≤ 795
        · exact scan_chunk3 m (Finset.mem_Icc.mpr ⟨by omega, h3⟩) hp
        · exact scan_chunk4 m (Finset.mem_Icc.mpr ⟨by omega, hhi⟩) hp
  refine ⟨0, ?_⟩
  simpa using hcases
