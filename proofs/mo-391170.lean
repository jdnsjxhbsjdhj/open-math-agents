import OMAStatements.S_mo_391170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391170.main := by
  intro X Y _ _ S f Z1 Z2 W
  refine ⟨⟨fun h => ⟨closure S, isClosed_closure, subset_closure, fun h' => h (dense_iff_closure_eq.mpr h')⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨Z, hZ, hS, hne⟩ hd
    apply hne
    have h1 := closure_minimal hS hZ
    rw [hd.closure_eq] at h1
    exact Set.univ_subset_iff.mp h1
  · intro h
    exact ⟨isClosed_closure, subset_closure, fun h' => h (dense_iff_closure_eq.mpr h'),
      fun Z hZ hS => closure_minimal hS hZ⟩
  · intro hX h1 h2 n1 n2 hu
    have hp := (PreirreducibleSpace.isPreirreducible_univ (X := X))
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hp Z1 Z2 h1 h2 hu.ge with h | h
    · exact n1 (Set.univ_subset_iff.mp h)
    · exact n2 (Set.univ_subset_iff.mp h)
  · intro hf hs hW hne hS
    refine ⟨hW.preimage hf, Set.image_subset_iff.mp hS, fun h => hne ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := hs y
    have hx : x ∈ f ⁻¹' W := h ▸ Set.mem_univ x
    exact ⟨fun _ => Set.mem_univ _, fun _ => hx⟩
