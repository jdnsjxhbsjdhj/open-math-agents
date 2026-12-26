import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R1.H1 := by
  intro C L k hL hk a ha
  let l : Fin k := ⟨L, by omega⟩
  let S := Finset.univ.filter (fun i : Fin k => L ≤ i.val)
  have hl : l ∈ S := by simp [S, l]
  let score := fun i : Fin k => (a i : ℤ) - ↑(C * i.val)
  obtain ⟨s, hs, best⟩ := Finset.exists_max_image S score ⟨l, hl⟩
  have lower := (Finset.mem_filter.mp hs).2
  refine ⟨s, lower, ?_, ?_⟩
  · have h := best l hl
    change (a l : ℤ) - ↑(C * L) ≤ (a s : ℤ) - ↑(C * s.val) at h
    by_contra! hge
    have hm := Nat.mul_le_mul_left C hge
    rw [two_mul, Nat.mul_add] at hm
    have := ha s
    omega
  · intro j hj
    have hsj : s.val ≤ j.val := hj
    have h := best j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lower.trans hsj⟩)
    unfold score at h
    rw [Nat.mul_sub]
    omega
