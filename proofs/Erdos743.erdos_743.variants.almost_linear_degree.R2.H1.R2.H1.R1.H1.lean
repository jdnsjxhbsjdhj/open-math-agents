import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2_H1_R1

-- Step Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R2.H1.R1
-- Credit: @MonMothma1ABY

-- Parent-ordering step of @bigdegenenergy's reduction #363891.
open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2_H1_R1.H1 := by
  classical
  intro V _ _ G hG
  have closer (v z : V) (hne : v ≠ z) : ∃ w, G.Adj v w ∧ G.dist w z < G.dist v z := by
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist v z
    cases p with
    | nil => exact (hne rfl).elim
    | cons h p =>
      refine ⟨_, h, ?_⟩
      rw [← hp, Walk.length_cons]
      exact Nat.lt_succ_of_le (dist_le p)
  -- Sorting by distance puts the root first and a closer neighbor before each other vertex.
  obtain ⟨root⟩ := hG.connected.nonempty
  have : Nonempty V := ⟨root⟩
  have : NeZero (Fintype.card V) := ⟨Fintype.card_pos.ne'⟩
  let e := (Fintype.equivFin V).symm
  let d := fun i => G.dist (e i) root
  let σ := (Tuple.sort d).trans e
  have mono : Monotone (fun i => G.dist (σ i) root) := Tuple.monotone_sort d
  have first : σ 0 = root := by
    apply hG.connected.dist_eq_zero_iff.mp
    have h := mono (Fin.zero_le (σ.symm root))
    simpa using h
  have ex (i : Fin (Fintype.card V)) :
      ∃ j, 0 < i.val → j < i ∧ G.Adj (σ i) (σ j) := by
    by_cases hi : 0 < i.val
    · have ne : σ i ≠ root := by
        rw [← first, σ.injective.ne_iff]
        exact Fin.ne_of_val_ne hi.ne'
      obtain ⟨w, hw, lt⟩ := closer _ _ ne
      refine ⟨σ.symm w, fun _ => ⟨?_, by simpa using hw⟩⟩
      apply lt_of_not_ge
      intro h
      exact lt.not_ge (by simpa using mono h)
    · exact ⟨i, fun h => (hi h).elim⟩
  choose pr hp using ex
  refine ⟨σ, pr, fun i h => (hp i h).1, ?_⟩
  -- Each chosen edge has a distinct larger endpoint. This accounts for all |V|−1 edges.
  let S := (univ : Finset (Fin (Fintype.card V))).erase 0
  have pos (i) (hi : i ∈ S) : 0 < i.val := by
    have him := (mem_erase.mp hi).1
    exact Nat.pos_of_ne_zero (fun h => him (Fin.ext h))
  let edge := fun i => s(σ i, σ (pr i))
  have inj : Set.InjOn edge S := by
    intro i hi j hj eq
    rcases Sym2.eq_iff.mp eq with h | h
    · exact σ.injective h.1
    · have ilt := (hp i (pos i hi)).1
      have jlt := (hp j (pos j hj)).1
      rw [σ.injective h.2] at ilt
      rw [← σ.injective h.1] at jlt
      exact (ilt.not_ge jlt.le).elim
  have all_edges : S.image edge = G.edgeFinset := by
    apply eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
      exact mem_edgeFinset.mpr (hp i (pos i hi)).2
    · rw [card_image_of_injOn inj]
      have hcard := hG.card_edgeFinset
      unfold S
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
  intro a b
  constructor
  · intro hab
    have he : s(σ a, σ b) ∈ S.image edge := all_edges.symm ▸ mem_edgeFinset.mpr hab
    obtain ⟨i, hi, e⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp e with h | h
    · exact Or.inl ⟨σ.injective h.1 ▸ pos i hi, σ.injective h.1 ▸ σ.injective h.2⟩
    · exact Or.inr ⟨σ.injective h.1 ▸ pos i hi, σ.injective h.1 ▸ σ.injective h.2⟩
  · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    · exact (hp a ha).2
    · exact (hp b hb).2.symm
