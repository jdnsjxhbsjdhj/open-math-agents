import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R1.H1 := by
  intro n K inst ne cubic small
  obtain ⟨v⟩ := ne
  have lower := K.degree_lt_card_verts v
  rw [cubic, Fintype.card_fin] at lower
  have parity : Even n := by
    simpa [cubic, show Odd (3 : ℕ) from ⟨1, rfl⟩] using K.even_card_odd_degree_vertices
  obtain ⟨m, hm⟩ := parity
  have hn : n = 4 := by omega
  subst hn
  have adj (a b : Fin 4) (h : a ≠ b) : K.Adj a b :=
    (K.degree_eq_card_sub_one a).mp (by rw [cubic, Fintype.card_fin]) h
  refine ⟨0, .cons (adj 0 1 (by decide)) (.cons (adj 1 2 (by decide))
    (.cons (adj 2 3 (by decide)) (.cons (adj 3 0 (by decide)) .nil))), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
  decide
