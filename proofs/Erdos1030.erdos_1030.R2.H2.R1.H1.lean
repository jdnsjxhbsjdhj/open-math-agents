import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1

/- Same statement as a step proved earlier (lib: almostmono). -/

open Filter

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R1.H1 := by
  intro u h f
  obtain ⟨n, g⟩ := f 1 one_pos
  have b : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, h⟩
  have c : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨u n + 1, eventually_map.mpr ((eventually_ge_atTop n).mono fun m hm => g n m le_rfl hm)⟩
  refine ⟨liminf u atTop, tendsto_order.2 ⟨fun a ha => eventually_lt_of_lt_liminf ha b, ?_⟩⟩
  intro a ha
  set L := liminf u atTop
  obtain ⟨K, G⟩ := f ((a - L) / 2) (by linarith)
  obtain ⟨k, p, q⟩ := frequently_atTop.mp
    (frequently_lt_of_liminf_lt (b := (a + L) / 2) c.isCoboundedUnder_flip (by linarith)) K
  exact (eventually_ge_atTop k).mono fun m hm => by linarith [G k m p hm]
