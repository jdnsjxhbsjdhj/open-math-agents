import OMAReductions.R_oeis_a374445_R1

-- Credit: @DTitovAI

open OMA.S_oeis_a374445 PrimorialWalk

theorem OMA.solution : OMA.R_oeis_a374445_R1.H2 := by
  classical
  intro S hS x hx hedge
  by_contra hmissing
  obtain ⟨N, hN⟩ := b_escape x
  obtain ⟨n, hn, hs⟩ := hS N
  have hu : x ∉ terms n := fun h => by
    obtain ⟨j, _, hj⟩ := mem_terms.mp h
    exact hmissing ⟨j, hj⟩
  have he := (edge_iff hx (b_pos n)).mp (by simpa only [← hs] using edge_symm hedge)
  exact ((b_step n).2 ⟨hx, hu, he.1, he.2⟩).not_gt (hN _ (hn.trans (Nat.le_succ n)))
