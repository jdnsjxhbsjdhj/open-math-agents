import OMAStatements.S_mo_510239
import Mathlib

open OMA.S_mo_510239

theorem OMA.solution : type_of% @OMA.S_mo_510239.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y X B f g m E J b
    refine ⟨rfl, ?_, ?_⟩
    · by_cases hJ : J = ∅
      · exact Or.inr hJ
      · left
        have ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
        ext y
        simp only [stratum, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h1, h2⟩ j hj
          exact ⟨h1 j hj, h2⟩
        · intro h
          exact ⟨fun j hj => (h j hj).1, (h j0 hj0).2⟩
    · intro hempty
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      have hmem : y ∈ stratum E J ∩ fiber (g ∘ f) ((g ∘ f) y) := ⟨hy, rfl⟩
      rw [hempty ((g ∘ f) y)] at hmem
      exact hmem
  · intro Y B _ pi m E
    constructor
    · intro B0 B1 hsub hirr b hb J
      exact hirr b (hsub hb) J
    · intro k Bs hcov hirr b J
      have hb : b ∈ ⋃ α : Fin k, Bs α := by rw [hcov]; trivial
      obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hb
      exact hirr α b hα J
  · intro Y X B f g SuppD
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h b
        by_contra hall
        push Not at hall
        exact h b hall
      · intro h b hsub
        obtain ⟨x, hxf, hxn⟩ := h b
        exact hxn (hsub hxf)
    · intro h hsurj b hsub
      obtain ⟨x, hxf, hxn⟩ : ∃ x ∈ fiber g b, x ∉ SuppD := by
        by_contra hall
        push Not at hall
        exact h b hall
      rw [← hsurj b] at hxf
      obtain ⟨y, hyf, rfl⟩ := hxf
      exact hxn (hsub hyf)
    · intro B' h b _
      exact h b
