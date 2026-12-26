import OMAStatements.S_mo_124987

/-!
Source: https://mathoverflow.net/questions/124987
Credit: @Kay0k1

Finite holonomy selection for a compactified space of normalized obstruction directions. Continuous real tests separating every point, including limiting directions at reducibles, yield a finite family with a uniform gap stable under perturbations. Compactness and separation remain gauge-theoretic hypotheses.
-/

open OMA.S_mo_124987

theorem OMA.solution : type_of% @OMA.S_mo_124987.main := by
  intro X I _ K hc hn f hf sep
  classical
  choose j hj using fun x : K => sep x x.property
  let r (x : K) := |f (j x) x| / 2
  have pos (x : K) : 0 < r x := half_pos (abs_pos.mpr (hj x))
  let U (x : K) := {y : X | r x < |f (j x) y|}
  have cover : K ⊆ ⋃ x, U x := by
    intro x hx
    let a : K := ⟨x,hx⟩
    exact Set.mem_iUnion.mpr ⟨a, half_lt_self (abs_pos.mpr (hj a))⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U
    (fun x => isOpen_lt continuous_const (hf (j x)).abs) cover
  obtain ⟨y, hy⟩ := hn
  obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.mp (hs hy)
  obtain ⟨b, _, hb⟩ := s.exists_min_image r ⟨a, ha⟩
  refine ⟨s.image j, r b / 2, half_pos (pos b), ?_⟩
  intro g hg x hx
  obtain ⟨c, hc', hh⟩ := Set.mem_iUnion₂.mp (hs hx)
  change r c < |f (j c) x| at hh
  have mem := Finset.mem_image_of_mem j hc'
  refine ⟨j c, mem, ?_⟩
  have ht := abs_sub_le (f (j c) x) (g (j c) x) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  linarith [hb c hc', hg _ mem x hx]
