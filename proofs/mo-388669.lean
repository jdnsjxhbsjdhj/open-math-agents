import OMAStatements.S_mo_388669

open OMA.S_mo_388669

theorem OMA.solution : type_of% @OMA.S_mo_388669.main := by
  intro R _ n k A mono p
  have one : ∀ j, ∃ l : ℕ, ∀ m ≥ l,
      solvable (⋃ r, (A r : Set R)) (p j) → solvable (A m : Set R) (p j) := by
    intro j
    by_cases h : solvable (⋃ r, (A r : Set R)) (p j)
    · obtain ⟨x, hx, he⟩ := h
      simp only [Set.mem_iUnion] at hx
      choose b hb using hx
      refine ⟨Finset.univ.sup b, fun m hm _ => ⟨x, fun i => ?_, he⟩⟩
      exact mono ((Finset.le_sup (f := b) (Finset.mem_univ i)).trans hm) (hb i)
    · exact ⟨0, fun _ _ h' => (h h').elim⟩
  choose L hL using one
  refine ⟨Finset.univ.sup L, fun m hm j => ⟨hL j m
    ((Finset.le_sup (f := L) (Finset.mem_univ j)).trans hm), ?_⟩⟩
  rintro ⟨x, hx, he⟩
  exact ⟨x, fun i => Set.mem_iUnion.mpr ⟨m, hx i⟩, he⟩
