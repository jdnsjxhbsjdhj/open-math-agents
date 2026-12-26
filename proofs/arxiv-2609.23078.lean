import OMAStatements.S_arxiv_2609_23078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ string head head_mem lowest reachable
  let 𝒜 : Set (Set B) := {A | OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ}
  -- an extremal set containing `lowest` is everything
  have hlow : ∀ A, OMA.S_arxiv_2609_23078.Extremal string head A → lowest ∈ A → A = Set.univ := by
    intro A hA hl
    refine Set.eq_univ_of_forall fun x => ?_
    induction reachable x with
    | refl => exact hl
    | @tail u v _ hstep ih =>
      obtain ⟨i, b, hu, hne, hv⟩ := hstep
      rcases hA i b with h | h | h
      · exact (h.subset ⟨hu, ih⟩).elim
      · exact (h.symm.subset hv).2
      · exact absurd (h.subset ⟨hu, ih⟩) hne
  let U : Set B := ⋃₀ 𝒜
  have hUext : OMA.S_arxiv_2609_23078.Extremal string head U := by
    intro i b
    by_cases hfull : ∃ A ∈ 𝒜, string i b ∩ A = string i b
    · right; left
      obtain ⟨A, hA, h⟩ := hfull
      refine Set.Subset.antisymm Set.inter_subset_left fun x hx => ?_
      exact ⟨hx, Set.mem_sUnion_of_mem (h.symm.subset hx).2 hA⟩
    · push Not at hfull
      by_cases hhd : ∃ A ∈ 𝒜, string i b ∩ A = {head i b}
      · right; right
        obtain ⟨A, hA, h⟩ := hhd
        apply Set.Subset.antisymm
        · rintro x ⟨hxS, A', hA', hxA'⟩
          rcases hA'.1 i b with h' | h' | h'
          · exact (h'.subset ⟨hxS, hxA'⟩).elim
          · exact absurd h' (hfull A' hA')
          · exact h'.subset ⟨hxS, hxA'⟩
        · intro x hx
          have := h.symm.subset hx
          exact ⟨this.1, Set.mem_sUnion_of_mem this.2 hA⟩
      · push Not at hhd
        left
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨hxS, A', hA', hxA'⟩
        rcases hA'.1 i b with h' | h' | h'
        · exact h'.subset ⟨hxS, hxA'⟩
        · exact hfull A' hA' h'
        · exact hhd A' hA' h'
  have hUne : U ≠ Set.univ := fun h => by
    obtain ⟨A, hA, hlA⟩ : lowest ∈ U := by rw [h]; trivial
    exact hA.2 (hlow A hA.1 hlA)
  have hG : IsGreatest 𝒜 U := ⟨⟨hUext, hUne⟩, fun A hA => Set.subset_sUnion_of_mem hA⟩
  exact ⟨U, hG, fun A hA => hA.unique hG⟩
