import OMAStatements.S_mo_215162

open OMA.S_mo_215162

namespace OMA_Helpers

lemma finite_middle {U V W : ExtSpace} [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} (h : Function.Exact f g) :
    FiniteDimensional ℂ V := by
  have : Module.Finite ℂ (LinearMap.ker g) := by
    rw [h.linearMap_ker_eq]
    infer_instance
  have := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

lemma fiber_zero {V W : ExtSpace} {f : Module.End ℂ V}
    (hf : IsUnit f) (seq : FiberSequence V W f) : Subsingleton W := by
  obtain ⟨g, h, hfg, hgh, hhf⟩ := seq
  obtain ⟨hi, hs⟩ := (Module.End.isUnit_iff f).mp hf
  have hz (w : W) : w = 0 := by
    have hw : h w = 0 := hi ((hhf.apply_apply_eq_zero w).trans (map_zero f).symm)
    obtain ⟨v, rfl⟩ := (hgh w).mp hw
    obtain ⟨x, rfl⟩ := hs v
    exact hfg.apply_apply_eq_zero x
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable {X T : Type} [TopologicalSpace X] {D : Operations X T}

lemma compact_test (H : ExtData D) (E : T)
    (fin : ∀ A, FiniteDimensional ℂ (H.H A E)) : IsCompact (D.supp E) := by
  by_contra hn
  obtain ⟨C, Z, p, hc, hp, hu⟩ := H.curve E hn
  obtain ⟨u, seq⟩ := hu E
  have := fin C
  obtain ⟨a, ha⟩ := (Module.End.finite_spectrum u).exists_notMem
  have unit : IsUnit (u - a • 1) := by
    simpa only [neg_sub, Algebra.algebraMap_eq_smul_one] using
      (spectrum.notMem_iff.mp ha).neg
  obtain ⟨pc, pz, fz⟩ := hp a
  have hnt := H.overlap (Z a) E (p a) fz pz (hc pc)
  exact not_nontrivial_iff_subsingleton.mpr (fiber_zero unit (seq a)) hnt

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_215162.main := by
  intro X T inst D n s
  have cover (hc : ∀ i, IsCompact (D.supp (s i))) (full : Full D s) :
      IsCompact (Set.univ : Set X) := by
    let S := ⋃ i, D.supp (s i)
    have sub : ∀ E, D.supp E ⊆ S := by
      refine full (fun E => D.supp E ⊆ S)
        (fun i => Set.subset_iUnion (fun j => D.supp (s j)) i) ?_ ?_ ?_
      · exact fun E i h => (D.shiftSupp E i).trans h
      · exact fun E F r h => (D.retractSupp E F r).trans h
      · exact fun A B C t a c => (D.triangleSupp A B C t).trans (Set.union_subset a c)
    have eq : S = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨E, h⟩ := D.point x
      exact sub E h
    rw [← eq]
    exact isCompact_iUnion hc
  refine ⟨cover, ?_⟩
  intro H diag orth full
  suffices hc : ∀ i, IsCompact (D.supp (s i)) from ⟨hc, cover hc full⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply compact_test H
    refine full (fun A => FiniteDimensional ℂ (H.H A (s i))) ?_ ?_ ?_ ?_
    · intro j
      rcases lt_trichotomy j i with h | rfl | h
      · exact H.proper _ _ (ih j h)
      · exact Module.Finite.equiv (diag j).some.symm
      · have := orth i j h
        infer_instance
    · intro A k ha
      exact Module.Finite.equiv (H.shift A (s i) k).some.symm
    · intro A B r hb
      obtain ⟨f, hf⟩ := H.retract A B (s i) r
      exact FiniteDimensional.of_injective f hf
    · intro A B C t ha hc
      obtain ⟨f, g, h⟩ := H.triangle A B C (s i) t
      exact finite_middle h
