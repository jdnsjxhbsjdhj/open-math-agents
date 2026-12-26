import OMAStatements.S_mo_87109
-- Borel-Cantelli for the preimages of the disjoint pieces of A under integer powers of T.
open MeasureTheory Equiv
theorem OMA.solution : type_of% @OMA.S_mo_87109.main := by
  intro X _ μ _ T hT hTs _ _ n W hW hd _ A hA hf
  have P : ∀ z : ℤ, MeasurePreserving (⇑(T^z)) μ μ
    | .ofNat _ => hT.iterate _
    | .negSucc _ => (hT.symm ⟨T,hT.1,hTs⟩).iterate _
  filter_upwards [ae_all_iff.2 fun k => ae_finite_setOfPred_mem (s:=fun i => (T^(n i-n k))⁻¹' ((T^n i)''W ∩ A)) (ne_top_of_le_ne_top hf.ne ((ENNReal.tsum_le_tsum fun i => (P _).measure_preimage_le _).trans (by
    simp_rw [← Measure.restrict_apply' hA]
    exact (tsum_measure_le_measure_univ (fun i => by
      simpa [image_eq_preimage_symm] using ((P (-n i)).1 hW).nullMeasurableSet) fun i j h => (hd i j h).aedisjoint).trans (by simp))))] with x hx _ k ⟨w,h,e⟩
  exact (hx k).subset fun i ⟨_,j⟩ => ⟨⟨w,h,by simp [← e, ← Perm.mul_apply, ← zpow_add]⟩,j⟩
