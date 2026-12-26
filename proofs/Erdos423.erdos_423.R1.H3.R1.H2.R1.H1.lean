import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1_H2_R1

open Erdos423 Finset

theorem OMA.solution : OMA.R_Erdos423_erdos_423_R1_H3_R1_H2_R1.H1 := by
  intro a ha i j hi hij
  let s := ∑ t ∈ Icc i j, a t
  have hj : a j ≤ s :=
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hij.le, le_rfl⟩)
  -- At the first index past j exceeding s, the preceding term must equal s.
  have hex : ∃ k : ℕ, j < k ∧ s < a k := by
    have hjs := (ha.le_apply j (by omega)).trans hj
    exact ⟨s + 1, by omega, ha.le_apply (s + 1) (by omega)⟩
  let k := Nat.find hex
  have hk : j < k ∧ s < a k := Nat.find_spec hex
  refine ⟨k - 1, by omega, le_antisymm ?_ ?_⟩
  · by_contra! h
    have hprev : j < k - 1 := by
      by_contra! hle
      rw [show k - 1 = j by omega] at h
      omega
    exact Nat.find_min hex (show k - 1 < k by omega) ⟨hprev, h⟩
  · by_contra! h
    exact (ha.2.2 k (by omega)).2.2 s h hk.2 ⟨i, j, hi, hij, hk.1, rfl⟩
