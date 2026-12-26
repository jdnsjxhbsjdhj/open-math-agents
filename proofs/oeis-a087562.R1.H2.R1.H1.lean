import OMAReductions.R_oeis_a087562_R1_H2_R1
import Mathlib

open OMA.S_oeis_a087562

private lemma nextDiff_2_1 : nextDiff 2 1 = 1 := by
  unfold nextDiff
  have hmem : 1 ∈ {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 1 → (2 + k * d).Prime} := by
    refine ⟨by decide, fun k hk1 hkle => ?_⟩
    obtain rfl : k = 1 := by omega
    norm_num
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ fun d hd => hd.1)

private lemma stageEnd_1 : stageEnd 1 = 3 := by
  simp [stageEnd, nextDiff_2_1]

private lemma nextDiff_3_2 : nextDiff 3 2 = 2 := by
  unfold nextDiff
  have hmem : 2 ∈ {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 2 → (3 + k * d).Prime} := by
    refine ⟨by decide, fun k hk1 hkle => ?_⟩
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ fun d hd => ?_)
  have hd0 := hd.1
  by_contra hlt
  obtain rfl : d = 1 := by omega
  have hp4 : (3 + 1 * 1).Prime := hd.2 1 le_rfl (by decide)
  exact absurd hp4 (by norm_num)

private lemma stageEnd_2 : stageEnd 2 = 7 := by
  change stageEnd 1 + 2 * nextDiff (stageEnd 1) 2 = 7
  rw [stageEnd_1, nextDiff_3_2]

theorem OMA.solution : OMA.R_oeis_a087562_R1_H2_R1.H1 := by
  intro n hn1 hle
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · refine ⟨1, by decide, fun k hk1 hkle => ?_⟩
    obtain rfl : k = 1 := by omega
    simp [stageEnd]
    norm_num
  · refine ⟨2, by decide, fun k hk1 hkle => ?_⟩
    rw [show 2 - 1 = 1 from rfl, stageEnd_1]
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num
  · refine ⟨12, by decide, fun k hk1 hkle => ?_⟩
    rw [show 3 - 1 = 2 from rfl, stageEnd_2]
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> norm_num
