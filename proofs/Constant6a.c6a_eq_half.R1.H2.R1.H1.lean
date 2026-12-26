import OMAReductions.R_Constant6a_c6a_eq_half_R1_H2_R1
import Mathlib

/-!
# Proof of `Constant6a.c6a_eq_half.R1.H2.R1.H1`

Every union-closed finite family `A` of finite sets of natural numbers containing `∅` with
`A ≠ {∅}` and `A.card ≤ 4` has an element belonging to at least half of the sets in `A`.
-/

private lemma biUnion_mem_of_union_closed {A : Finset (Finset ℕ)}
    (hclosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∀ B : Finset (Finset ℕ), B ⊆ A → B.Nonempty → B.biUnion id ∈ A := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ hne
    exact absurd hne Finset.not_nonempty_empty
  | @insert X s hXs ih =>
    intro hsub _
    have hX : X ∈ A := hsub (Finset.mem_insert_self X s)
    have hsA : s ⊆ A := fun Y hY => hsub (Finset.mem_insert_of_mem hY)
    rw [Finset.biUnion_insert, id_eq]
    by_cases hs : s.Nonempty
    · exact hclosed X hX (s.biUnion id) (ih hsA hs)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simpa using hX

theorem OMA.solution : OMA.R_Constant6a_c6a_eq_half_R1_H2_R1.H1 := by
  intro A hAne hEmpty hcard hclosed
  have hU : A.biUnion id ∈ A :=
    biUnion_mem_of_union_closed hclosed A (Finset.Subset.refl A) ⟨∅, hEmpty⟩
  by_cases hle : A.card ≤ 2
  · have ⟨S, hS, hSne⟩ : ∃ S ∈ A, S ≠ ∅ := by
      by_contra h
      apply hAne
      ext X
      simp only [Finset.mem_singleton]
      constructor
      · intro hX
        by_contra hne
        exact h ⟨X, hX, hne⟩
      · rintro rfl
        exact hEmpty
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    refine ⟨i, ?_⟩
    have hpos : 1 ≤ (A.filter fun x => i ∈ x).card :=
      Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hi⟩⟩
    omega
  · have hBne : ((A.erase ∅).erase (A.biUnion id)).Nonempty := by
      apply Finset.card_pos.mp
      have h1 : A.card - 1 ≤ (A.erase ∅).card := by
        rw [Finset.card_erase_of_mem hEmpty]
      have h2 : (A.erase ∅).card - 1 ≤ ((A.erase ∅).erase (A.biUnion id)).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨S, hS⟩ := hBne
    have hSU : S ≠ A.biUnion id := Finset.ne_of_mem_erase hS
    have hS' := Finset.mem_of_mem_erase hS
    have hS0 : S ≠ ∅ := Finset.ne_of_mem_erase hS'
    have hSA := Finset.mem_of_mem_erase hS'
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    have hUi : i ∈ A.biUnion id := Finset.mem_biUnion.mpr ⟨S, hSA, hi⟩
    refine ⟨i, ?_⟩
    have hsub : ({S, A.biUnion id} : Finset (Finset ℕ)) ⊆ A.filter fun x => i ∈ x := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hSA, hi⟩
      · exact Finset.mem_filter.mpr ⟨hU, hUi⟩
    have h2 : 2 ≤ (A.filter fun x => i ∈ x).card := by
      calc
        2 = ({S, A.biUnion id} : Finset (Finset ℕ)).card := (Finset.card_pair hSU).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
