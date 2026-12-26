import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro X Y Z B hB
  choose! x hx y hy z hz hxy hzx hzy hline hzL using hB
  refine Finset.card_le_card_of_injOn (fun L => (x L, y L, z L)) ?_ ?_
  · intro L hL
    have hmem : z L ∈ line[ℝ, x L, y L] :=
      (congrArg (fun S => z L ∈ S) (hline L hL)).mpr (hzL L hL)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx L hL, hy L hL, hz L hL⟩, hxy L hL, hzx L hL, hzy L hL, hmem⟩
  · intro L hL L' hL' h
    simp only [Prod.mk.injEq] at h
    rw [← hline L hL, ← hline L' hL', h.1, h.2.1]
