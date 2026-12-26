import OMAStatements.S_mo_427893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427893.main := by
  intro R _
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ _ _ ι N _ _ f
    obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := R) (M := M)
    let s : Finset ι := g.biUnion fun x ↦ (f x).support
    refine ⟨s, fun m i hi ↦ ?_⟩
    have hm : m ∈ Submodule.span R (g : Set M) := by rw [hg]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr ⟨x, hx, DFinsupp.mem_support_iff.mpr hne⟩)
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, DirectSum.add_apply, ihx, ihy, add_zero]
    | smul r x _ ihx => rw [map_smul, DirectSum.smul_apply, ihx, smul_zero]
  · intro ι N _ _ _
    exact ⟨∅, fun m i _ ↦ by
      have hm : m = 0 := Subsingleton.elim m 0
      rw [hm, map_zero, DirectSum.zero_apply]⟩
  · intro M₁ M₂ _ _ _ _ h1 h2 ι N _ _ f
    obtain ⟨s1, hs1⟩ := h1 ι N (f.comp (LinearMap.inl R M₁ M₂))
    obtain ⟨s2, hs2⟩ := h2 ι N (f.comp (LinearMap.inr R M₁ M₂))
    refine ⟨s1 ∪ s2, fun ⟨m1, m2⟩ i hi ↦ ?_⟩
    have hi1 : i ∉ s1 := fun h ↦ hi (Finset.mem_union_left _ h)
    have hi2 : i ∉ s2 := fun h ↦ hi (Finset.mem_union_right _ h)
    have hsplit : (m1, m2) = LinearMap.inl R M₁ M₂ m1 + LinearMap.inr R M₁ M₂ m2 := by
      ext <;> simp
    rw [hsplit, map_add, DirectSum.add_apply]
    change (f.comp (LinearMap.inl R M₁ M₂)) m1 i + (f.comp (LinearMap.inr R M₁ M₂)) m2 i = 0
    rw [hs1 m1 i hi1, hs2 m2 i hi2, add_zero]
  · intro M N _ _ _ _ incl proj hpi hN ι Q _ _ f
    obtain ⟨s, hs⟩ := hN ι Q (f.comp proj)
    refine ⟨s, fun m i hi ↦ ?_⟩
    have hpm : proj (incl m) = m := congrArg (fun g : M →ₗ[R] M ↦ g m) hpi
    have hval := hs (incl m) i hi
    simpa only [LinearMap.comp_apply, hpm] using hval
