import OMAReductions.R_oeis_a186265_R2_H2_R1

-- Step oeis-a186265.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a186265.R2.H2.R1
-- Credit: @xmx-114514

open OMA.S_oeis_a186265

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma zeros :
    (Finset.Icc 107 311).filter (fun n => u n = 0) = {107, 197, 311} := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a186265_R2_H2_R1.H1 := by
  intro x y hx _ hy _ _ huy gap _ _
  -- If the next zero were later, the zero at 311 would break adjacency.
  have end_zero : u 311 = 0 := by
    have h : 311 ∈ (Finset.Icc 107 311).filter (fun n => u n = 0) := by
      rw [zeros]
      decide
    exact (Finset.mem_filter.mp h).2
  have bound : y ≤ 311 := by
    by_contra! h
    exact gap 311 (by omega) h end_zero
  have mem : y ∈ (Finset.Icc 107 311).filter (fun n => u n = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy, bound⟩, huy⟩
  rw [zeros] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl <;> norm_num
