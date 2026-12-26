import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1174_erdos_1174_parts_i_R1_H2_R1.H1
  intro I glue linked side obstruction p q r s hpq hpr hps hqr hqs hrs
  have join {x y z : I × Bool} (h : linked x y) (g : linked x z) : linked y z :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) g
  have transport {x y u v : I × Bool} (hx : linked x u) (hy : linked y v)
      (h : side x y) : side u v := by
    obtain ⟨l, d, h₁, h₂⟩ := h
    exact ⟨l, d, join hx h₁, join hy h₂⟩
  obtain ⟨i, a, hi, hq⟩ := hpq
  obtain ⟨j, b, hj, hr⟩ := hpr
  obtain ⟨k, c, hk, hs⟩ := hps
  exact ⟨i, j, k, a, b, c, join hi hj, join hi hk,
    transport hq hr hqr, transport hq hs hqs, transport hr hs hrs⟩
